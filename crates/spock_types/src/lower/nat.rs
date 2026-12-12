//! Natural numbers (RFD0018). A `Nat` is an `Int` that is never negative.
//!
//! A `Nat` goes wherever an `Int` does, unchanged. An `Int` goes where a `Nat` is declared (a
//! parameter, a result, a field, an annotated `let`, a constant, an element) only through a
//! boundary: a literal the checker can see is `>= 0` is a `Nat` as it is, a negative literal is
//! an error here, and any other `Int` is wrapped in [`ir::Builtin::ToNat`], which fails at run
//! time on a negative value. Nothing clamps or wraps. So every `Nat`-typed value in the IR is
//! `>= 0`, which the engine and `spock prove` rely on.

use super::{BinaryOp, IntoSyntax, Lowerer, R, Span, err};
use spock_ir::{self as ir, Ty, Type};

impl Lowerer<'_> {
    pub(super) fn nat_ty(&mut self) -> Ty {
        self.intern(Type::Nat)
    }

    /// Whether an `Int` that `from` holds, alone, must cross a `Nat` boundary to be a `to`.
    pub(super) fn narrows_to_nat(&self, from: Ty, to: Ty) -> bool {
        matches!(self.program.ty(from), Type::Int | Type::Range { .. })
            && matches!(self.program.ty(to), Type::Nat)
    }

    /// `expr`, an integer, as a `Nat`: retyped if it is a literal `>= 0`, else checked when it
    /// is evaluated.
    pub(super) fn nat_boundary(&mut self, expr: ir::Expr) -> ir::Expr {
        let nat = self.nat_ty();
        if matches!(expr.kind, ir::ExprKind::Int(n) if n >= 0) {
            return ir::Expr { ty: nat, ..expr };
        }
        let span = expr.span.into_syntax();
        self.mk(ir::ExprKind::Builtin(ir::Builtin::ToNat, vec![expr]), nat, span)
    }

    /// Rejects a negative literal where a `Nat` is expected: it can never cross the boundary.
    pub(super) fn reject_negative_nat(&self, expr: &ir::Expr, want: Ty, span: Span) -> R<()> {
        if !matches!(self.program.ty(want), Type::Nat) {
            return Ok(());
        }
        match negative_literal(expr) {
            Some(n) => err(span, format!("expected `Nat`, found {n}: a `Nat` is never negative")),
            None => Ok(()),
        }
    }

    fn is_nat(&self, expr: &ir::Expr) -> bool {
        matches!(self.program.ty(expr.ty), Type::Nat)
    }

    /// Whether `expr` is known to be natural without a check: a `Nat`, or a literal `>= 0`.
    fn natural(&self, expr: &ir::Expr) -> bool {
        self.is_nat(expr) || matches!(expr.kind, ir::ExprKind::Int(n) if n >= 0)
    }

    /// The type of `l op r`, integer arithmetic the checker typed `int`: a `Nat` when an
    /// operand is a `Nat`, the other is natural, and the operation keeps naturals natural (`+`,
    /// `*`, `/` and `%`: `/` truncates and `%` takes the dividend's sign). `-` is always an
    /// `Int`, as `0 - 1` is `-1`, and so is arithmetic without a `Nat`, as it was before `Nat`.
    pub(super) fn arithmetic_ty(
        &mut self,
        op: ir::BinOp,
        l: &ir::Expr,
        r: &ir::Expr,
        int: Ty,
    ) -> Ty {
        let keeps_natural =
            matches!(op, ir::BinOp::Add | ir::BinOp::Mul | ir::BinOp::Div | ir::BinOp::Rem);
        let with_nat = self.is_nat(l) || self.is_nat(r);
        if keeps_natural && with_nat && self.natural(l) && self.natural(r) {
            self.nat_ty()
        } else {
            int
        }
    }

    /// What a sibling (a later `if` branch, `match` arm, or element of a literal) is lowered
    /// against when an earlier one has type `ty` and nothing around says the type: `ty` with
    /// each `Nat` read as `Int`. A `Nat` first sibling then never turns `-1` in a later one into
    /// a failed boundary: `if c { n } else { -1 }` is an `Int`.
    pub(super) fn sibling_ty(&mut self, ty: Ty) -> Ty {
        // Each interned type is walked once, in postorder, without using the Rust stack.
        // Rewalking the first element's full nested type at every enclosing set literal
        // otherwise makes ordinary deep inputs quadratic, even when they contain no Nat.
        let mut todo = vec![(ty, false)];
        while let Some((current, ready)) = todo.pop() {
            if self.sibling_tys.contains_key(&current) {
                continue;
            }
            let original = self.program.ty(current).clone();
            if !ready {
                todo.push((current, true));
                match &original {
                    Type::Def(id) => {
                        if let Some(inner) = self.option_inner.get(id) {
                            todo.push((*inner, false));
                        }
                    }
                    Type::Set(t) | Type::Seq(t) => todo.push((*t, false)),
                    Type::Map(k, v) => todo.extend([(*k, false), (*v, false)]),
                    Type::Tuple(items) => todo.extend(items.iter().map(|t| (*t, false))),
                    Type::Nat
                    | Type::Bool
                    | Type::Int
                    | Type::Range { .. }
                    | Type::BitVec(_)
                    | Type::Float(_)
                    | Type::Rational
                    | Type::Char
                    | Type::String => {}
                }
                continue;
            }
            // Every child is cached before its parent reaches this point.
            let widened = match original {
                Type::Nat => self.int_ty(),
                Type::Bool
                | Type::Int
                | Type::Range { .. }
                | Type::BitVec(_)
                | Type::Float(_)
                | Type::Rational
                | Type::Char
                | Type::String => current,
                Type::Def(id) => match self.option_inner.get(&id).copied() {
                    Some(inner) => {
                        let widened = self.sibling_tys[&inner];
                        if widened == inner { current } else { self.option(widened) }
                    }
                    None => current,
                },
                Type::Set(t) => self.intern(Type::Set(self.sibling_tys[&t])),
                Type::Seq(t) => self.intern(Type::Seq(self.sibling_tys[&t])),
                Type::Map(k, v) => {
                    self.intern(Type::Map(self.sibling_tys[&k], self.sibling_tys[&v]))
                }
                Type::Tuple(items) => {
                    let items = items.into_iter().map(|t| self.sibling_tys[&t]).collect();
                    self.intern(Type::Tuple(items))
                }
            };
            self.sibling_tys.insert(current, widened);
        }
        self.sibling_tys[&ty]
    }

    /// The type a probe is lowered against where it is only compared with values of type
    /// `ty`: an element tested with `in`, a key given to `contains_key` or `remove`, the right
    /// side of `-` and `&` on sets. A `Nat`, or a set of them, reads as `Int` there, so
    /// `-1 in naturals` is false rather than a failed boundary. A compound type that holds a
    /// `Nat` deeper, as `Option<Nat>`, stays as it is: its values must have its exact type to
    /// compare, so a negative `Int` in it still crosses the boundary.
    pub(super) fn probe_ty(&mut self, ty: Ty) -> Ty {
        match *self.program.ty(ty) {
            Type::Nat => self.int_ty(),
            Type::Set(elem) if matches!(self.program.ty(elem), Type::Nat) => {
                let int = self.int_ty();
                self.intern(Type::Set(int))
            }
            _ => ty,
        }
    }

    /// The type the right operand of `left op right` on sets or sequences is lowered against:
    /// `-` and `&` only keep elements of the left, so their right side is a probe.
    pub(super) fn operand_ty(&mut self, op: BinaryOp, left: Ty) -> Ty {
        match op {
            BinaryOp::Sub | BinaryOp::Intersect => self.probe_ty(left),
            _ => left,
        }
    }

    /// The type siblings lowered against `sibling_ty(first)` share: `first` when they all have
    /// it, so `{m, n}` of two `Nat`s is a `Set<Nat>`, and the widened type otherwise.
    pub(super) fn join_siblings<'e>(
        &mut self,
        first: Ty,
        mut types: impl Iterator<Item = &'e ir::Expr>,
    ) -> Ty {
        if types.all(|e| e.ty == first) { first } else { self.sibling_ty(first) }
    }
}

/// The value of a negative integer literal, written `-n`, or folded to one.
fn negative_literal(expr: &ir::Expr) -> Option<i128> {
    match &expr.kind {
        ir::ExprKind::Int(n) if *n < 0 => Some(i128::from(*n)),
        ir::ExprKind::Unary(ir::UnOp::Neg, inner) => match inner.kind {
            ir::ExprKind::Int(n) if n > 0 => Some(-i128::from(n)),
            _ => None,
        },
        _ => None,
    }
}

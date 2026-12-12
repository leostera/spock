/**
 * @file Tree-sitter grammar for Spock, the model-checking language.
 * @license MIT
 *
 * The Rust parser in crates/spock_syntax/src/{lexer,parser}.rs is the source of truth:
 * rule names follow it, and so does the precedence table (parser.rs `infix`).
 */

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

// Binding power, loosest first (parser.rs `infix`, then prefix and postfix).
const PREC = {
  closure: -1,
  implies: 1,
  or: 2,
  and: 3,
  compare: 4,
  union: 5,
  xor: 6,
  intersect: 7,
  range: 8,
  shift: 9,
  sum: 10,
  product: 11,
  unary: 12,
  postfix: 13,
  // `.m(` is a method call, not a call of the field `.m`.
  method: 14,
  // `{ e }` after `=>`, in `any { .. }` or as a bound `any`'s body is a block: braces that
  // would also make a set, an expression block or one arm yield to it.
  yield_to_block: -1,
  // `type T = A;` is an alias of `A`, not a variant with one constructor.
  constructor: -1,
};

/**
 * `rule`, separated by commas, with an optional trailing comma; possibly none.
 * @param {RuleOrLiteral} rule
 */
function commaSep(rule) {
  return optional(commaSep1(rule));
}

/**
 * `rule`, separated by commas, with an optional trailing comma; at least one.
 * @param {RuleOrLiteral} rule
 */
function commaSep1(rule) {
  return seq(rule, repeat(seq(',', rule)), optional(','));
}

module.exports = grammar({
  name: 'spock',

  word: $ => $.identifier,

  // The lexer's keywords are never names (lexer.rs `keywords!`). `random`, `refines` and
  // `via` are keywords only where the parser looks for them, and names everywhere else.
  reserved: {
    global: _ => [
      'action', 'all', 'any', 'as', 'choose', 'const', 'else', 'exists', 'false', 'fn', 'for',
      'if', 'impl', 'in', 'let', 'match', 'model', 'require', 'self', 'spec', 'struct', 'trait',
      'true', 'type', 'use',
    ],
  },

  // `/* .. */` comments nest, which a regular expression can't count (src/scanner.c).
  externals: $ => [$.block_comment],

  extras: $ => [/\s/, $.line_comment, $.block_comment],

  supertypes: $ => [$._item, $._expression, $._type, $._pattern, $._statement],

  inline: $ => [$._path, $._branch, $._binders],

  conflicts: $ => [
    // A struct literal can't be an `if` or `match` scrutinee or a binder's domain, where
    // the `{` after a name starts a block (parser.rs `Restrict`). Both readings are tried.
    [$._expression, $.struct_expression],
    [$._expression, $._type_path],
    [$._expression, $._type_name],
    // `within(k) { .. }` (parser.rs `postfix_step`) against a call before a block.
    [$._expression, $.within_expression],
    // A type's range bounds `lo..hi` against a path, a tuple type or a parenthesized type.
    [$._range_bound, $._expression],
    // `type T = A(Int) | B` against a range bound `f(x)..N`.
    [$.constructor_declaration, $._range_bound],
  ],

  rules: {
    source_file: $ => repeat($._item),

    _item: $ => choice(
      $.use_declaration,
      $.const_declaration,
      $.type_declaration,
      $.struct_declaration,
      $.trait_declaration,
      $.impl_declaration,
      $.function_declaration,
      $.action_declaration,
      $.spec_declaration,
      $.model_declaration,
    ),

    // Words, numbers and comments, as lexer.rs makes them.

    identifier: _ => /[A-Za-z][A-Za-z0-9_]*|_[A-Za-z0-9_]+/,

    integer_literal: _ => /[0-9][0-9_]*/,

    fixed_width_literal: _ => /[0-9][0-9_]*[iu](8|16|32|64)/,

    boolean_literal: _ => choice('true', 'false'),

    self: _ => 'self',

    line_comment: _ => token(seq('//', /[^\n]*/)),

    // A file is a list of items: declarations, models and specs.

    // `use lib/queue as q { type T = Int; const N = 3; }` (RFD0020).
    use_declaration: $ => seq(
      'use',
      field('path', $.module_path),
      optional(seq('as', field('alias', $.identifier))),
      choice(';', field('givens', $.use_givens)),
    ),

    module_path: $ => seq($.identifier, repeat(seq('/', $.identifier))),

    use_givens: $ => seq('{', repeat(choice($.type_given, $.const_given)), '}'),

    type_given: $ => seq('type', field('name', $._type_name), '=', field('type', $._type), ';'),

    const_given: $ => seq('const', field('name', $._constant_name), '=', field('value', $._expression), ';'),

    const_declaration: $ => seq(
      'const',
      field('name', $._constant_name),
      ':',
      field('type', $._type),
      optional(seq('=', field('value', $._expression))),
      ';',
    ),

    type_declaration: $ => seq(
      'type',
      field('name', $._type_name),
      choice(
        ';',
        seq('=', field('type', $._type), ';'),
        seq('=', field('variants', $.variant_list)),
      ),
    ),

    variant_list: $ => seq(
      optional('|'),
      $.constructor_declaration,
      repeat(seq('|', $.constructor_declaration)),
      optional(';'),
    ),

    // A bare `type T = A;` is an alias of `A` (parser.rs `type_item`), hence the precedence.
    constructor_declaration: $ => choice(
      prec(PREC.constructor, field('name', $.identifier)),
      seq(
        field('name', $.identifier),
        field('payload', choice($.ordered_field_declaration_list, $.field_declaration_list)),
      ),
    ),

    ordered_field_declaration_list: $ => seq('(', commaSep($._type), ')'),

    field_declaration_list: $ => seq('{', commaSep($.field_declaration), '}'),

    field_declaration: $ => seq(optional('#'), field('name', $._field_name), ':', field('type', $._type)),

    struct_declaration: $ => seq('struct', field('name', $._type_name), field('body', $.field_declaration_list)),

    trait_declaration: $ => seq(
      'trait',
      field('name', $._type_name),
      field('body', $.trait_declaration_list),
    ),

    trait_declaration_list: $ => seq('{', repeat($.trait_method_signature), '}'),

    trait_method_signature: $ => seq(
      optional('spec'),
      choice('fn', 'action'),
      field('name', $.identifier),
      field('parameters', $.parameters),
      '->',
      field('return_type', $._type),
      ';',
    ),

    impl_declaration: $ => seq(
      'impl',
      optional(seq(field('trait', $._type_name), 'for')),
      field('type', $._type_name),
      field('body', $.declaration_list),
    ),

    declaration_list: $ => seq('{', repeat(choice($.function_declaration, $.action_declaration)), '}'),

    function_declaration: $ => seq('fn', $._function_signature),

    action_declaration: $ => seq('action', $._function_signature),

    _function_signature: $ => seq(
      field('name', $.identifier),
      field('parameters', $.parameters),
      '->',
      field('return_type', $._type),
      field('body', $.block),
    ),

    parameters: $ => seq(
      '(',
      optional(choice(
        seq($.self_parameter, optional(seq(',', commaSep($.parameter)))),
        commaSep1($.parameter),
      )),
      ')',
    ),

    self_parameter: _ => 'self',

    parameter: $ => seq(field('name', $.identifier), ':', field('type', $._type)),

    spec_declaration: $ => seq(
      'spec',
      field('name', $.identifier),
      field('body', $.spec_body),
    ),

    spec_body: $ => seq('{', repeat($.setting), '}'),

    model_declaration: $ => seq(
      'model',
      field('name', $.identifier),
      field('body', $.model_body),
    ),

    model_body: $ => seq(
      '{',
      optional($.model_base),
      repeat(choice($.atoms_entry, $.const_entry, $.spec_entry, $.refines_entry, $.setting)),
      '}',
    ),

    // `..base;` first: the model starts from another.
    model_base: $ => seq('..', field('name', $.identifier), ';'),

    // `type Proc = {a, b, c};`
    atoms_entry: $ => seq(
      'type',
      field('type', $._type_name),
      '=',
      field('atoms', $.atom_list),
      ';',
    ),

    atom_list: $ => seq('{', commaSep($.identifier), '}'),

    const_entry: $ => seq('const', field('name', $._constant_name), '=', field('value', $._expression), ';'),

    spec_entry: $ => seq('spec', '=', field('spec', $._path), ';'),

    // `refines = [consensus::main via State::as_consensus];` (RFD0005). `refines` and `via`
    // are names everywhere else.
    refines_entry: $ => seq('refines', '=', '[', commaSep($.refinement), ']', ';'),

    refinement: $ => seq(field('spec', $._path), 'via', field('map', $._path)),

    // `init = State::init;`, a model's or a spec's setting.
    setting: $ => seq(field('name', $.identifier), '=', field('value', $._expression), ';'),

    _type_name: $ => alias($.identifier, $.type_identifier),

    _constant_name: $ => alias($.identifier, $.constant_identifier),

    _field_name: $ => alias($.identifier, $.field_identifier),

    // Types: names, `Set<Int>`, `(A, B)` and ranges such as `0..N`.

    _type: $ => choice(
      $._type_path,
      $.generic_type,
      $.tuple_type,
      $.range_type,
    ),

    _type_path: $ => choice($._type_name, alias($.scoped_identifier, $.scoped_type_identifier)),

    generic_type: $ => seq(
      field('type', $._type_path),
      field('type_arguments', $.type_arguments),
    ),

    type_arguments: $ => seq('<', commaSep($._type), '>'),

    // `(A, B)`; `(A)` is `A`.
    tuple_type: $ => seq('(', commaSep1($._type), ')'),

    // `0..N`, `(N - 1)..=N`, `0..if c { 1 } else { 2 }`. A bound is an expression at
    // sum precedence or tighter (parser.rs `try_range_type`: `binary(SUM_LEVEL, NO_STRUCT)`),
    // so `if`, `match`, blocks, quantifiers and the other primaries belong here. A struct
    // literal does not: that position forbids one. Shifts and comparisons are looser than
    // a sum, so they are not part of a bound.
    range_type: $ => seq(
      field('start', $._range_bound),
      field('operator', choice('..', '..=')),
      field('end', $._range_bound),
    ),

    _range_bound: $ => choice(
      $.integer_literal,
      $.fixed_width_literal,
      $.boolean_literal,
      $.self,
      $.hole,
      $.identifier,
      $.scoped_identifier,
      $.parenthesized_expression,
      $.tuple_expression,
      $.sequence_expression,
      $.set_expression,
      $.map_expression,
      $.set_comprehension,
      $.map_comprehension,
      alias($._expression_block, $.block),
      $.closure_expression,
      $.if_expression,
      $.match_expression,
      $.quantifier_expression,
      $.any_expression,
      $.random_expression,
      alias($.range_bound_unary, $.unary_expression),
      alias($.range_bound_binary, $.binary_expression),
      alias($.range_bound_call, $.call_expression),
      alias($.range_bound_field, $.field_expression),
      alias($.range_bound_index, $.index_expression),
      alias($.range_bound_method, $.method_call_expression),
    ),

    range_bound_unary: $ => prec(PREC.unary, seq(field('operator', choice('-', '!')), field('operand', $._range_bound))),

    range_bound_binary: $ => choice(
      ...[
        [PREC.sum, choice('+', '-', '++')],
        [PREC.product, choice('*', '/', '%')],
      ].map(([p, op]) => prec.left(/** @type {number} */ (p), seq(
        field('left', $._range_bound),
        field('operator', /** @type {RuleOrLiteral} */ (op)),
        field('right', $._range_bound),
      ))),
    ),

    range_bound_call: $ => prec(PREC.postfix, seq(
      field('function', $._range_bound),
      field('arguments', $.arguments),
    )),

    range_bound_field: $ => prec(PREC.postfix, seq(
      field('value', $._range_bound),
      '.',
      field('field', choice($._field_name, $.integer_literal)),
    )),

    range_bound_method: $ => prec(PREC.method, seq(
      field('receiver', $._range_bound),
      '.',
      field('method', $._field_name),
      field('arguments', $.arguments),
    )),

    range_bound_index: $ => prec(PREC.postfix, seq(
      field('value', $._range_bound),
      '[',
      field('index', $._expression),
      ']',
    )),

    // A block is `let` and `require` statements, then its value.

    block: $ => seq('{', repeat($._statement), field('value', $._expression), '}'),

    // In an expression, braces make a set, a map or a comprehension unless a `let` or a
    // `require` comes first (parser.rs `braces`).
    _expression_block: $ => prec(PREC.yield_to_block, seq('{', repeat1($._statement), field('value', $._expression), '}')),

    _statement: $ => choice($.let_statement, $.require_statement, $.require_let_statement),

    let_statement: $ => seq(
      'let',
      field('pattern', $._pattern),
      optional(seq(':', field('type', $._type))),
      '=',
      field('value', $._expression),
      ';',
    ),

    require_statement: $ => seq('require', field('condition', $._expression), ';'),

    require_let_statement: $ => seq(
      'require',
      'let',
      field('pattern', $._pattern),
      '=',
      field('value', $._expression),
      ';',
    ),

    // Expressions, loosest first (RFD0001, Grammar; parser.rs `infix`).

    _expression: $ => choice(
      $.binary_expression,
      $.range_expression,
      $.unary_expression,
      $.field_expression,
      $.method_call_expression,
      $.index_expression,
      $.call_expression,
      $.try_expression,
      $.integer_literal,
      $.fixed_width_literal,
      $.boolean_literal,
      $.self,
      $.hole,
      $.identifier,
      $.scoped_identifier,
      $.parenthesized_expression,
      $.tuple_expression,
      $.sequence_expression,
      $.set_expression,
      $.map_expression,
      $.set_comprehension,
      $.map_comprehension,
      alias($._expression_block, $.block),
      $.struct_expression,
      $.closure_expression,
      $.if_expression,
      $.match_expression,
      $.quantifier_expression,
      $.any_expression,
      $.random_expression,
      $.within_expression,
    ),

    _path: $ => choice($.identifier, $.scoped_identifier),

    // `Pc::Read`, `State::init`, `q::State`.
    scoped_identifier: $ => seq(
      field('path', $._path),
      '::',
      field('name', $.identifier),
    ),

    hole: _ => '_',

    binary_expression: $ => {
      /** @type {[number, RuleOrLiteral, 'left' | 'right'][]} */
      const table = [
        [PREC.implies, '==>', 'right'],
        [PREC.or, '||', 'left'],
        [PREC.and, '&&', 'left'],
        // Comparisons don't chain in Spock; here they associate to the left.
        [PREC.compare, choice('==', '!=', '<', '<=', '>', '>=', 'in'), 'left'],
        [PREC.union, '|', 'left'],
        [PREC.xor, '^', 'left'],
        [PREC.intersect, '&', 'left'],
        // Only adjacent `<<` and `>>` shift (parser.rs `infix`); `Set<Set<u8>>` closes twice.
        [PREC.shift, choice(token('<<'), token('>>')), 'left'],
        [PREC.sum, choice('+', '-', '++'), 'left'],
        [PREC.product, choice('*', '/', '%'), 'left'],
      ];
      return choice(...table.map(([p, op, assoc]) => prec[assoc](p, seq(
        field('left', $._expression),
        field('operator', op),
        field('right', $._expression),
      ))));
    },

    // `lo..hi` and `lo..=hi`. Ranges don't chain in Spock; here they associate to the left.
    range_expression: $ => prec.left(PREC.range, seq(
      field('start', $._expression),
      field('operator', choice('..', '..=')),
      field('end', $._expression),
    )),

    unary_expression: $ => prec(PREC.unary, seq(
      field('operator', choice('!', '-')),
      field('operand', $._expression),
    )),

    // `s.f`, `s.#g`, `t.0`.
    field_expression: $ => prec(PREC.postfix, seq(
      field('value', $._expression),
      '.',
      field('field', choice(seq(optional('#'), $._field_name), $.integer_literal)),
    )),

    // `s.len()`, `self.read(p)` (parser.rs `postfix_step`).
    method_call_expression: $ => prec(PREC.method, seq(
      field('receiver', $._expression),
      '.',
      field('method', $._field_name),
      field('arguments', $.arguments),
    )),

    index_expression: $ => prec(PREC.postfix, seq(
      field('value', $._expression),
      '[',
      field('index', $._expression),
      ']',
    )),

    call_expression: $ => prec(PREC.postfix, seq(
      field('function', $._expression),
      field('arguments', $.arguments),
    )),

    try_expression: $ => prec(PREC.postfix, seq(
      field('value', $._expression),
      '?',
    )),

    arguments: $ => seq('(', commaSep(choice($._expression, $.named_argument)), ')'),

    named_argument: $ => seq(field('name', $.identifier), ':', field('value', $._expression)),

    // `within(2) { possibly(p) }`: a bounded temporal formula (RFD0012).
    // Spock reads `name(k) {` so only for `within`, and nowhere a struct literal couldn't be.
    within_expression: $ => seq(
      field('call', $.call_expression),
      field('body', $.block),
    ),

    parenthesized_expression: $ => seq('(', $._expression, ')'),

    // `(a, b)` and `(a,)`.
    tuple_expression: $ => seq('(', $._expression, ',', commaSep($._expression), ')'),

    sequence_expression: $ => seq('[', commaSep($._expression), ']'),

    set_expression: $ => prec(PREC.yield_to_block, seq('{', commaSep($._expression), '}')),

    map_expression: $ => seq('{', commaSep1($.map_entry), '}'),

    map_entry: $ => seq(field('key', $._expression), '->', field('value', $._expression)),

    // `{ e for x in S if p }`
    set_comprehension: $ => seq(
      '{',
      field('value', $._expression),
      'for',
      $._binders,
      optional(seq('if', field('filter', $._expression))),
      '}',
    ),

    // `{ k -> v for x in S }`
    map_comprehension: $ => seq(
      '{',
      field('key', $._expression),
      '->',
      field('value', $._expression),
      'for',
      $._binders,
      '}',
    ),

    // `S { f: e, g }`, `Self { ..self, f: e }`.
    struct_expression: $ => seq(
      field('name', choice(alias($.identifier, $.type_identifier), alias($.scoped_identifier, $.scoped_type_identifier))),
      field('body', $.field_initializer_list),
    ),

    field_initializer_list: $ => seq(
      '{',
      optional(seq(
        choice($.base_field_initializer, $.field_initializer),
        repeat(seq(',', $.field_initializer)),
        optional(','),
      )),
      '}',
    ),

    base_field_initializer: $ => seq('..', $._expression),

    field_initializer: $ => seq(
      optional('#'),
      field('field', $._field_name),
      optional(seq(':', field('value', $._expression))),
    ),

    // `|s: State| s.next()`
    closure_expression: $ => prec.right(PREC.closure, seq(
      field('parameters', $.closure_parameters),
      field('body', $._expression),
    )),

    closure_parameters: $ => seq('|', commaSep($.parameter), '|'),

    if_expression: $ => seq(
      'if',
      field('condition', $._expression),
      field('consequence', $.block),
      optional(field('alternative', $.else_clause)),
    ),

    else_clause: $ => seq('else', choice($.block, $.if_expression)),

    match_expression: $ => seq(
      'match',
      field('value', $._expression),
      field('body', $.match_block),
    ),

    // An arm's comma may be left out after a block and before `}`.
    match_block: $ => seq(
      '{',
      repeat($.match_arm),
      optional(alias($.last_match_arm, $.match_arm)),
      '}',
    ),

    match_arm: $ => seq(
      field('pattern', $._pattern),
      '=>',
      choice(
        seq(field('value', $.block), optional(',')),
        seq(field('value', $._expression), ','),
      ),
    ),

    last_match_arm: $ => seq(field('pattern', $._pattern), '=>', field('value', $._expression)),

    // After `=>` and in `any`, braces start a block.
    _branch: $ => choice($.block, $._expression),

    // `all x in S { .. }`, `exists p: Proc { .. }`, `choose v in S { .. }` (RFD0019).
    quantifier_expression: $ => seq(
      choice(
        seq(field('quantifier', choice('all', 'exists')), $._binders),
        seq(field('quantifier', 'choose'), field('binder', $.binder)),
      ),
      field('body', $.block),
    ),

    // `any { a, b }`, `any p: Proc { a(p), b(p) }` or `any p: Proc { require ..; step }`.
    any_expression: $ => seq(
      'any',
      choice(
        field('body', $.any_arms),
        seq($._binders, field('body', choice($.block, $.any_arms))),
      ),
    ),

    any_arms: $ => prec(PREC.yield_to_block, seq('{', $._branch, repeat(seq(',', $._branch)), optional(','), '}')),

    // `random ack in {false, true} { .. }`: `random` is a name everywhere else.
    random_expression: $ => seq(
      alias($.identifier, 'random'),
      field('name', $.identifier),
      'in',
      field('domain', $._expression),
      field('body', $.block),
    ),

    _binders: $ => seq(field('binder', $.binder), repeat(seq(',', field('binder', $.binder)))),

    // `x in S` or `p: Proc`.
    binder: $ => seq(
      field('pattern', $._pattern_one),
      choice(
        seq('in', field('domain', $._expression)),
        seq(':', field('type', $._type)),
      ),
    ),

    // Patterns, in `let`, `require let`, match arms and binders.

    _pattern: $ => choice($._pattern_one, $.or_pattern),

    or_pattern: $ => seq($._pattern_one, repeat1(seq('|', $._pattern_one))),

    _pattern_one: $ => choice(
      $.wildcard_pattern,
      $.integer_literal,
      $.fixed_width_literal,
      $.negative_literal,
      $.boolean_literal,
      $.tuple_pattern,
      $.identifier,
      $.scoped_identifier,
      $.tuple_struct_pattern,
      $.struct_pattern,
    ),

    wildcard_pattern: _ => '_',

    negative_literal: $ => seq('-', choice($.integer_literal, $.fixed_width_literal)),

    // `(a, b)`; `(a)` is `a`.
    tuple_pattern: $ => seq('(', commaSep($._pattern), ')'),

    tuple_struct_pattern: $ => seq(
      field('type', $._path),
      '(',
      commaSep($._pattern),
      ')',
    ),

    struct_pattern: $ => seq(
      field('type', $._path),
      '{',
      optional(choice(
        seq(
          $.field_pattern,
          repeat(seq(',', $.field_pattern)),
          optional(seq(',', optional($.remaining_field_pattern))),
        ),
        $.remaining_field_pattern,
      )),
      '}',
    ),

    field_pattern: $ => seq(
      field('name', $._field_name),
      optional(seq(':', field('pattern', $._pattern))),
    ),

    remaining_field_pattern: _ => '..',
  },
});

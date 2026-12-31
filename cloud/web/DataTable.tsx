import { Button, Input } from "@cloudflare/kumo";
import { CaretLeftIcon, CaretRightIcon, MagnifyingGlassIcon } from "@phosphor-icons/react";
import { type ReactNode, useEffect, useMemo, useState } from "react";

export interface DataTableColumn<T> {
  readonly key: string;
  readonly header: string;
  readonly align?: "left" | "right";
  readonly widthClass?: string;
  readonly render: (row: T) => ReactNode;
}

export function DataTable<T>({
  rows,
  rowKey,
  columns,
  onRowClick,
  searchPlaceholder,
  searchValue,
  onSearchChange,
  filters,
  pageSize = 25,
  emptyState,
  itemLabel = "items",
  selectedKeys,
  onSelectionChange,
  bulkActions,
}: {
  rows: readonly T[];
  rowKey: (row: T) => string;
  columns: readonly DataTableColumn<T>[];
  onRowClick?: (row: T) => void;
  searchPlaceholder?: string;
  searchValue?: string;
  onSearchChange?: (val: string) => void;
  filters?: ReactNode;
  pageSize?: number;
  emptyState?: ReactNode;
  itemLabel?: string;
  selectedKeys?: ReadonlySet<string>;
  onSelectionChange?: (next: Set<string>) => void;
  bulkActions?: (selectedRows: readonly T[], clearSelection: () => void) => ReactNode;
}) {
  const [page, setPage] = useState(1);
  const totalPages = Math.max(1, Math.ceil(rows.length / pageSize));

  useEffect(() => {
    setPage((cur) => (cur > totalPages ? 1 : cur));
  }, [rows.length, totalPages]);

  const safePage = Math.min(page, totalPages);
  const startIdx = (safePage - 1) * pageSize;
  const pageRows = useMemo(
    () => rows.slice(startIdx, startIdx + pageSize),
    [rows, startIdx, pageSize],
  );

  const selectable = Boolean(selectedKeys && onSelectionChange);
  const pageKeys = useMemo(() => pageRows.map(rowKey), [pageRows, rowKey]);
  const allPageSelected =
    selectable && pageKeys.length > 0 && pageKeys.every((k) => selectedKeys!.has(k));
  const somePageSelected =
    selectable && !allPageSelected && pageKeys.some((k) => selectedKeys!.has(k));

  const selectedRows = useMemo(() => {
    if (!selectable || !selectedKeys || selectedKeys.size === 0) return [];
    return rows.filter((r) => selectedKeys.has(rowKey(r)));
  }, [selectable, selectedKeys, rows, rowKey]);

  const allMatchingSelected =
    selectable && rows.length > 0 && selectedRows.length === rows.length;

  const togglePage = () => {
    if (!selectedKeys || !onSelectionChange) return;
    const next = new Set(selectedKeys);
    if (allPageSelected) {
      for (const k of pageKeys) next.delete(k);
    } else {
      for (const k of pageKeys) next.add(k);
    }
    onSelectionChange(next);
  };

  const toggleRow = (key: string) => {
    if (!selectedKeys || !onSelectionChange) return;
    const next = new Set(selectedKeys);
    if (next.has(key)) next.delete(key);
    else next.add(key);
    onSelectionChange(next);
  };

  const selectAllMatching = () => {
    if (!onSelectionChange) return;
    onSelectionChange(new Set(rows.map(rowKey)));
  };

  const clearSelection = () => {
    onSelectionChange?.(new Set());
  };

  return (
    <div className="space-y-3">
      {(onSearchChange || filters) && (
        <div className="flex flex-wrap items-center gap-2">
          {filters}
          {onSearchChange && (
            <div className="relative flex-1 basis-[220px] min-w-0">
              <MagnifyingGlassIcon
                size={14}
                className="absolute left-3 top-1/2 -translate-y-1/2 text-[var(--spock-ink-3)] pointer-events-none z-10"
              />
              <Input
                value={searchValue ?? ""}
                onChange={(e) => {
                  onSearchChange(e.target.value);
                  setPage(1);
                }}
                placeholder={searchPlaceholder ?? `Search ${itemLabel}…`}
                className="pl-8 w-full"
              />
            </div>
          )}
        </div>
      )}

      {selectable && selectedRows.length > 0 && bulkActions && (
        <div className="px-3.5 py-2.5 rounded-lg border border-[var(--spock-teal)]/40 bg-[var(--spock-teal)]/8 flex flex-wrap items-center justify-between gap-2 text-xs">
          <div className="flex flex-wrap items-center gap-2">
            <span className="font-mono font-semibold text-[var(--spock-teal)]">
              {selectedRows.length.toLocaleString()} selected
            </span>
            {!allMatchingSelected && rows.length > selectedRows.length && (
              <button
                type="button"
                onClick={selectAllMatching}
                className="text-[11px] font-mono text-[var(--spock-teal)] underline hover:opacity-80 cursor-pointer"
              >
                Select all {rows.length.toLocaleString()} matching {itemLabel}
              </button>
            )}
            <button
              type="button"
              onClick={clearSelection}
              className="text-[11px] text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
            >
              Clear
            </button>
          </div>
          <div className="flex flex-wrap items-center gap-2">
            {bulkActions(selectedRows, clearSelection)}
          </div>
        </div>
      )}

      {rows.length === 0 ? (
        emptyState ?? (
          <div className="rounded-lg border border-dashed border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] p-10 text-center text-xs text-[var(--spock-ink-2)]">
            No {itemLabel} match the current filters.
          </div>
        )
      ) : (
        <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
          <div className="overflow-x-auto">
            <table className="w-full border-collapse text-left text-xs">
              <thead>
                <tr className="border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[11px] font-medium text-[var(--spock-ink-3)]">
                  {selectable && (
                    <th className="w-10 px-3 py-2.5 text-center">
                      <input
                        type="checkbox"
                        checked={allPageSelected}
                        ref={(el) => {
                          if (el) el.indeterminate = somePageSelected;
                        }}
                        onChange={togglePage}
                        aria-label={`Select all visible ${itemLabel}`}
                        className="accent-[var(--spock-teal)] cursor-pointer"
                      />
                    </th>
                  )}
                  {columns.map((col) => (
                    <th
                      key={col.key}
                      className={`px-4 py-2.5 font-medium whitespace-nowrap ${
                        col.align === "right" ? "text-right" : "text-left"
                      } ${col.widthClass ?? ""}`}
                    >
                      {col.header}
                    </th>
                  ))}
                </tr>
              </thead>
              <tbody className="divide-y divide-[var(--spock-hair)]">
                {pageRows.map((row) => {
                  const key = rowKey(row);
                  const checked = Boolean(selectable && selectedKeys!.has(key));
                  return (
                    <tr
                      key={key}
                      tabIndex={onRowClick ? 0 : undefined}
                      onClick={onRowClick ? () => onRowClick(row) : undefined}
                      onKeyDown={
                        onRowClick
                          ? (e) => {
                              if (e.key !== "Enter" && e.key !== " ") return;
                              const target = e.target as HTMLElement | null;
                              if (
                                target &&
                                target !== e.currentTarget &&
                                target.closest(
                                  "a, button, input, select, textarea, [role='button'], [role='link']",
                                )
                              ) {
                                return;
                              }
                              e.preventDefault();
                              onRowClick(row);
                            }
                          : undefined
                      }
                      className={
                        checked
                          ? "bg-[var(--spock-teal)]/6 hover:bg-[var(--spock-teal)]/10 cursor-pointer transition-colors"
                          : onRowClick
                            ? "hover:bg-[var(--spock-paper)]/70 cursor-pointer transition-colors"
                            : "hover:bg-[var(--spock-paper)]/40 transition-colors"
                      }
                    >
                      {selectable && (
                        <td
                          className="w-10 px-3 py-3 text-center"
                          onClick={(e) => e.stopPropagation()}
                        >
                          <input
                            type="checkbox"
                            checked={checked}
                            onChange={() => toggleRow(key)}
                            aria-label={`Select ${key}`}
                            className="accent-[var(--spock-teal)] cursor-pointer"
                          />
                        </td>
                      )}
                      {columns.map((col) => (
                        <td
                          key={col.key}
                          className={`px-4 py-3 align-middle ${
                            col.align === "right" ? "text-right" : "text-left"
                          } ${col.widthClass ?? ""}`}
                        >
                          {col.render(row)}
                        </td>
                      ))}
                    </tr>
                  );
                })}
              </tbody>
            </table>
          </div>

          <div className="px-4 py-2.5 border-t border-[var(--spock-hair)] bg-[var(--spock-paper)]/50 flex flex-wrap items-center justify-between gap-2 text-[11px] text-[var(--spock-ink-2)] font-mono">
            <span>
              Showing {startIdx + 1}–{Math.min(startIdx + pageSize, rows.length)} of{" "}
              {rows.length.toLocaleString()} {itemLabel}
            </span>
            {totalPages > 1 && (
              <div className="flex items-center gap-1.5">
                <Button
                  variant="secondary"
                  size="sm"
                  disabled={safePage <= 1}
                  onClick={() => setPage((p) => Math.max(1, p - 1))}
                >
                  <CaretLeftIcon size={12} />
                  <span>Prev</span>
                </Button>
                <span className="px-2">
                  Page {safePage} / {totalPages}
                </span>
                <Button
                  variant="secondary"
                  size="sm"
                  disabled={safePage >= totalPages}
                  onClick={() => setPage((p) => Math.min(totalPages, p + 1))}
                >
                  <span>Next</span>
                  <CaretRightIcon size={12} />
                </Button>
              </div>
            )}
          </div>
        </div>
      )}
    </div>
  );
}

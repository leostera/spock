// Quiet keyboard chapter navigation (`[` previous, `]` next) for *The Little Checker*.
document.addEventListener('keydown', (e) => {
  if (e.metaKey || e.ctrlKey || e.altKey) return;
  const tag = document.activeElement?.tagName;
  if (tag === 'INPUT' || tag === 'TEXTAREA') return;
  if (e.key === '[' && document.body.dataset.prevHref) {
    e.preventDefault();
    window.location.href = document.body.dataset.prevHref;
  } else if (e.key === ']' && document.body.dataset.nextHref) {
    e.preventDefault();
    window.location.href = document.body.dataset.nextHref;
  }
});

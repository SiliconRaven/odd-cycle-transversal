import IOCT.Barrier
import IOCT.Pack
import IOCT.Gap
import IOCT.PinnedBarrier
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  for name in [``IOCT.encoded_iff, ``IOCT.effective_clique, ``IOCT.weak_clique,
      ``IOCT.oct_rate_implies_clique, ``IOCT.Selector.ordinary_lower,
      ``IOCT.Pack.lower_bound, ``IOCT.Gap.independent_minimum,
      ``IOCT.Pinned.encoded_iff, ``IOCT.Pinned.effective_clique,
      ``IOCT.Pinned.oct_rate_implies_clique] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses disallowed axiom {ax}"
    logInfo m!"{name} axioms: {axs}"

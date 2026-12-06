import IOCT.Result
import IOCT.Gap
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  for name in [``IOCT.subexp_iff_pinned, ``IOCT.clique_consequence,
      ``IOCT.conditional_lower_bound, ``IOCT.oct_rate_excluded,
      ``IOCT.encoded_iff, ``IOCT.effective_clique, ``IOCT.weak_clique,
      ``IOCT.oct_rate_implies_clique, ``IOCT.Selector.ordinary_lower,
      ``IOCT.Pack.lower_bound, ``IOCT.Gap.independent_minimum,
      ``IOCT.Pinned.encoded_iff, ``IOCT.Pinned.effective_clique,
      ``IOCT.Pinned.oct_rate_implies_clique] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses disallowed axiom {ax}"
    logInfo m!"{name} axioms: {axs}"

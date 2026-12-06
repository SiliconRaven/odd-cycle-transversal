import Cover
import OCT.Main
import OCT.Result
import OCT.Quantitative
import OCT.Peeling
import OCT.Trace
import Lean.Util.CollectAxioms

/-! The default build also checks the transitive axioms of every exported
result below. Missing or renamed declarations fail at elaboration. -/
open Lean in
run_cmd do
  for name in [``OCT.Tape.vertex_time, ``OCT.Tape.edge_time, ``OCT.Tape.input_injective,
      ``OCT.Tape.ValidOutput.positive, ``OCT.Tape.EdgeValidOutput.positive,
      ``OCT.general_graph, ``OCT.edge_bipartization, ``OCT.Fixed.oct,
      ``OCT.Peeling.build_spec, ``OCT.BitWork.execute_polynomial,
      ``OCT.solves_iff_portCut, ``OCT.Closest.extra_target, ``OCT.Cover.small_cover] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses disallowed axiom {ax}"
    logInfo m!"{name} axioms: {axioms}"

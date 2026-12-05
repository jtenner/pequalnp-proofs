import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159831_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_159831_aux

open PEqualNP.Outside.L_meta_159831_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_159831 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71214251456069884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

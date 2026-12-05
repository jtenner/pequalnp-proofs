import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159526_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_159526_aux

open PEqualNP.Outside.L_meta_159526_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_159526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6143003354512555776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

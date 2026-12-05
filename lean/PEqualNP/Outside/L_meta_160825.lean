import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160825_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_160825_aux

open PEqualNP.Outside.L_meta_160825_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_160825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459566825682379519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

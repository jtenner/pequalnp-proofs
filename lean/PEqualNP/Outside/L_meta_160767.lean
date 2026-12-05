import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160767_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_160767_aux

open PEqualNP.Outside.L_meta_160767_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_160767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (279263068618237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

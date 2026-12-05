import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160535_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩
end PEqualNP.Outside.L_meta_160535_aux

open PEqualNP.Outside.L_meta_160535_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_160535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17307598281567633408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

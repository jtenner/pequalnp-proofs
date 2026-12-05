import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161147_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_161147_aux

open PEqualNP.Outside.L_meta_161147_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_161147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388849893965808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

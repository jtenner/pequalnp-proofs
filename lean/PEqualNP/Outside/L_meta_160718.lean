import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160718_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [9, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_160718_aux

open PEqualNP.Outside.L_meta_160718_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_160718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610613456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

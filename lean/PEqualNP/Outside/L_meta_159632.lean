import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159632_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_159632_aux

open PEqualNP.Outside.L_meta_159632_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_159632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777197098008570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

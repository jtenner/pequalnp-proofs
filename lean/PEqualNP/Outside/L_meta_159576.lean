import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159576_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_159576_aux

open PEqualNP.Outside.L_meta_159576_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_159576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914693240835276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

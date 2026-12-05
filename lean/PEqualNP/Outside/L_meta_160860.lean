import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160860_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_160860_aux

open PEqualNP.Outside.L_meta_160860_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_160860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13510798885453875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

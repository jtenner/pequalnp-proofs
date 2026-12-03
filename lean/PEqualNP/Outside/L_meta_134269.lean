import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11140245620092055804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

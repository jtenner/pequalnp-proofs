import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442916020897884847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

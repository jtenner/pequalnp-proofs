import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221482333181378288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

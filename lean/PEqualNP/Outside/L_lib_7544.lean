import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7544 : let P : ℕ → ℚ → ℚ := fun c p =>
  (1 - 3 * p) * (1 - p) ^ c - (2 - 3 * p) * (1 - 2 * p) ^ c + (1 - p) * (1 - 3 * p) ^ c
let gain5 : ℚ → ℚ := fun p =>
  2 * ((1 - p) ^ 3 - (1 - 2 * p) ^ 3) /
    (3 * (1 - p) ^ 4 - 3 * (1 - 2 * p) ^ 4 + (1 - 3 * p) ^ 4)
(∀ p : ℚ, 0 < p → 3 * p ≤ 1 →
  9 * P 3 p = -p * (1 + 2 * (1 - 3 * p) ^ 2 * (4 - 3 * p)) ∧ P 3 p < 0) ∧
P 4 (1 / 4) = 1 / 256 ∧
0 < P 4 (1 / 4) ∧
P 4 (7 / 25) = -(77 : ℚ) / 9765625 ∧
P 4 (7 / 25) < 0 ∧
gain5 (7 / 25) = 225050 / 271261 ∧
gain5 (7 / 25) < 83 / 100 := by
  dsimp only
  constructor
  · intro p hp hp3
    have fac : 9 * ((1 - 3 * p) * (1 - p) ^ 3 - (2 - 3 * p) * (1 - 2 * p) ^ 3 + (1 - p) * (1 - 3 * p) ^ 3) =
        -p * (1 + 2 * (1 - 3 * p) ^ 2 * (4 - 3 * p)) := by ring
    refine ⟨fac, ?_⟩
    have h4 : 0 < 4 - 3 * p := by linarith
    have h1 : 0 < 1 + 2 * (1 - 3 * p) ^ 2 * (4 - 3 * p) := by positivity
    nlinarith [mul_pos hp h1]
  · norm_num

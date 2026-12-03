import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7542

open scoped BigOperators

private theorem telescope {R : Type} [CommRing R] (n : ℕ) (A B : Fin n → R)
    (X : Fin (n+1) → R) :
    X 0 * (∏ j, B j) - X (Fin.last n) * (∏ j, A j) =
      ∑ t, (∏ j, if j < t then A j else 1) *
        (∏ j, if t < j then B j else 1) *
        (X t.castSucc * B t - A t * X t.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let AA : Fin n → R := fun i => A i.succ
    let BB : Fin n → R := fun i => B i.succ
    let XX : Fin (n+1) → R := fun i => X i.succ
    have H := ih AA BB XX
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ B, Fin.prod_univ_succ A]
    have ht (i : Fin n) : (∏ j : Fin (n+1), if j < i.succ then A j else 1) =
        A 0 * ∏ j : Fin n, if j < i then AA j else 1 := by
      rw [Fin.prod_univ_succ]; simp [AA, Fin.succ_lt_succ_iff]
    have hs (i : Fin n) : (∏ j : Fin (n+1), if i.succ < j then B j else 1) =
        ∏ j : Fin n, if i < j then BB j else 1 := by
      rw [Fin.prod_univ_succ]; simp [BB, Fin.succ_lt_succ_iff]
    simp_rw [ht, hs]
    have hz : (∏ j : Fin (n+1), if 0 < j then B j else 1) = ∏ j, BB j := by
      rw [Fin.prod_univ_succ]; simp [BB]
    rw [hz]
    simp only [Fin.not_lt_zero, ↓reduceIte, Finset.prod_const_one, one_mul, Fin.castSucc_zero]
    have hterm (i : Fin n) : X i.succ.castSucc = XX i.castSucc := rfl
    simp_rw [hterm]
    dsimp only [AA, BB, XX] at H ⊢
    rw [show (∑ i : Fin n, A 0 * (∏ j : Fin n, if j < i then A j.succ else 1) *
              (∏ j : Fin n, if i < j then B j.succ else 1) *
              (X i.castSucc.succ * B i.succ - A i.succ * X i.succ.succ)) =
          A 0 * (∑ i : Fin n, (∏ j : Fin n, if j < i then A j.succ else 1) *
              (∏ j : Fin n, if i < j then B j.succ else 1) *
              (X i.castSucc.succ * B i.succ - A i.succ * X i.succ.succ)) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
    rw [← H]
    change X 0 * (B 0 * _) - X (Fin.last n).succ * (A 0 * _) = _ 
    ring

end PEqualNP.Outside.L_lib_7542

theorem PEqualNP.Outside.L_lib_7542 : ∀ {R : Type} [CommRing R] (k : ℕ) (s : Fin (2 * k + 3) → R),
  Finset.univ.prod (fun i : Fin (2 * k + 3) => s (i + 1) - s i) =
    Finset.univ.sum (fun t : Fin (2 * k + 2) =>
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => j < t)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => t < j)).prod
        (fun j => s (j.succ + 1) - s j.succ) *
      ((s 0 ^ 2 - 1) - (s t.succ ^ 2 - 1))) := by
  intro R _ k s
  let n := 2 * k + 2
  let X : Fin (n+1) → R := fun j => s (j+1) + (-1 : R) ^ (j.val+1) * s 0
  let A : Fin n → R := fun j => s j.succ + (-1 : R) ^ (j.val+1) * s 0
  let B : Fin n → R := fun j => s (j.succ+1) - s j.succ
  have hc (i : Fin n) : i.castSucc + 1 = i.succ := by
    apply Fin.ext
    exact Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)
  have ha (i : Fin n) : X i.castSucc = A i := by simp [X, A, hc]
  have hz : X 0 = s (0 + 1) - s 0 := by simp [X, sub_eq_add_neg]
  have hl : X (Fin.last n) = 0 := by
    have hp : (-1 : R) ^ (n + 1) = -1 := by
      change (-1 : R) ^ (2 * k + 2 + 1) = -1
      rw [pow_succ, pow_add, pow_mul]; norm_num
    simp [X, hp]
  have H := PEqualNP.Outside.L_lib_7542.telescope n A B X
  rw [hz, hl, zero_mul, sub_zero] at H
  have hr (i : Fin n) : X i.castSucc * B i - A i * X i.succ =
      (s 0 ^ 2 - 1) - (s i.succ ^ 2 - 1) := by
    rw [ha]
    have unit : ((-1 : R) ^ (i.val+1)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    dsimp only [A, B, X, Fin.val_succ]
    rw [pow_succ (-1 : R) (i.val+1)]
    linear_combination (s 0)^2 * unit
  change (∏ i : Fin (n+1), (s (i+1) - s i)) = _
  rw [Fin.prod_univ_succ]
  calc
    _ = ∑ t : Fin n, (∏ j, if j < t then A j else 1) *
            (∏ j, if t < j then B j else 1) *
            (X t.castSucc * B t - A t * X t.succ) := H
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hr, Finset.prod_filter, Finset.prod_filter]

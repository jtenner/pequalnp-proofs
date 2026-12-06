import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26099 : ∀ (k : ℕ) (M : Fin k → Fin k → ℤ) (C : Finset (Fin k)),
  let term : (Fin k → Fin k → ℤ) → Equiv.Perm (Fin k) → ℤ := fun N s =>
    ((Equiv.Perm.sign s : ℤˣ) : ℤ) * ∏ i : Fin k, N i (s i)
  let pick : (Fin k → Fin k) → Fin k → Fin k → ℤ := fun r i j =>
    if j ∈ C then (if i = r j then M i j else 0) else M i j
  (((∃ s : Equiv.Perm (Fin k), term M s ≠ 0) ∧
    (∀ s t : Equiv.Perm (Fin k), 0 ≤ term M s * term M t)) ↔
   ((∃ (r : Fin k → Fin k) (s : Equiv.Perm (Fin k)), term (pick r) s ≠ 0) ∧
    (∀ (r r' : Fin k → Fin k) (s t : Equiv.Perm (Fin k)), 0 ≤ term (pick r) s * term (pick r') t))) := by
  classical
  intro k M C
  let term (N : Fin k → Fin k → ℤ) (s : Equiv.Perm (Fin k)) : ℤ :=
    ((Equiv.Perm.sign s : ℤˣ) : ℤ) * ∏ i : Fin k, N i (s i)
  let pick (r : Fin k → Fin k) (i j : Fin k) : ℤ :=
    if j ∈ C then (if i = r j then M i j else 0) else M i j
  change ((∃ s, term M s ≠ 0) ∧ (∀ s t, 0 ≤ term M s * term M t)) ↔
    ((∃ r s, term (pick r) s ≠ 0) ∧ (∀ r r' s t, 0 ≤ term (pick r) s * term (pick r') t))
  have agree (r : Fin k → Fin k) (s : Equiv.Perm (Fin k))
      (h : ∀ i, s i ∈ C → i = r (s i)) : term (pick r) s = term M s := by
    unfold term
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hc : s i ∈ C
    · simp only [pick, if_pos hc, if_pos (h i hc)]
    · simp [pick, hc]
  have realize (s : Equiv.Perm (Fin k)) : term (pick s.symm) s = term M s :=
    agree _ _ (fun i _ => (s.symm_apply_apply i).symm)
  have casesPick (r : Fin k → Fin k) (s : Equiv.Perm (Fin k)) :
      term (pick r) s = term M s ∨ term (pick r) s = 0 := by
    by_cases h : ∀ i, s i ∈ C → i = r (s i)
    · exact Or.inl (agree r s h)
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      right
      have hz : (∏ j : Fin k, pick r j (s j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pick, hi, hne])
      simp [term, hz]
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    refine ⟨⟨s.symm, s, by rwa [realize]⟩, ?_⟩
    intro r r' s t
    rcases casesPick r s with h₁ | h₁ <;> rcases casesPick r' t with h₂ | h₂ <;>
      simp only [h₁, h₂, zero_mul, mul_zero, le_refl] <;> first | exact h s t | trivial
  · rintro ⟨⟨r, s, hs⟩, h⟩
    refine ⟨⟨s, ?_⟩, ?_⟩
    · rcases casesPick r s with he | hz
      · rwa [← he]
      · exact (hs hz).elim
    · intro s t
      simpa only [realize] using h s.symm t.symm s t

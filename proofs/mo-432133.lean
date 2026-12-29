import OMAStatements.S_mo_432133

namespace OMA.P_mo_432133

open OMA.S_mo_432133

private lemma sum2_eq (u x : V) : (∑ i, u i * x i) = u 0 * x 0 + u 1 * x 1 :=
  Fin.sum_univ_two (fun i => u i * x i)

private lemma vec_cases (a b v : V) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    v = 0 ∨ v = a ∨ v = b ∨ v = a + b := by
  have hcheck : ∀ (a0 a1 b0 b1 v0 v1 : ZMod 2),
      (a0 ≠ 0 ∨ a1 ≠ 0) → (b0 ≠ 0 ∨ b1 ≠ 0) → (a0 ≠ b0 ∨ a1 ≠ b1) →
      (v0 = 0 ∧ v1 = 0) ∨ (v0 = a0 ∧ v1 = a1) ∨ (v0 = b0 ∧ v1 = b1) ∨
        (v0 = a0 + b0 ∧ v1 = a1 + b1) := by decide
  have ha' : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra h; push Not at h; exact ha (by ext i; fin_cases i <;> simp [h.1, h.2])
  have hb' : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra h; push Not at h; exact hb (by ext i; fin_cases i <;> simp [h.1, h.2])
  have hab' : a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
    by_contra h; push Not at h; exact hab (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases hcheck (a 0) (a 1) (b 0) (b 1) (v 0) (v 1) ha' hb' hab' with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]

private lemma proof : ∀ A : Finset V,
    (∀ u : V, u ≠ 0 → ∀ b : ZMod 2, ∃ x ∈ A, (∑ i, u i * x i) = b) →
    ∀ v : V, v = 0 ∨ v ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, x + y = v := by
  intro A hA v
  obtain ⟨a, haA, ha1⟩ := hA ![1, 0] (by intro h; have := congrFun h 0; norm_num at this) 1
  have ha0 : a ≠ 0 := by
    intro h
    subst h
    simp [sum2_eq] at ha1
  let u : V := ![a 1, a 0]
  have hu0 : u ≠ 0 := by
    intro h
    apply ha0
    ext i
    fin_cases i
    · simpa [u] using congrFun h 1
    · simpa [u] using congrFun h 0
  obtain ⟨b, hbA, hb1⟩ := hA u hu0 1
  have hb0 : b ≠ 0 := by
    intro h
    subst h
    simp [sum2_eq] at hb1
  have hab : a ≠ b := by
    intro h
    subst h
    have ha_zero : ∑ i, u i * a i = 0 := by
      rw [sum2_eq]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : ∀ x y : ZMod 2, y * x + x * y = 0 := by decide
      exact this (a 0) (a 1)
    rw [ha_zero] at hb1
    norm_num at hb1
  rcases vec_cases a b v ha0 hb0 hab with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl haA)
  · exact Or.inr (Or.inl hbA)
  · exact Or.inr (Or.inr ⟨a, haA, b, hbA, rfl⟩)

end OMA.P_mo_432133

theorem OMA.solution : type_of% @OMA.S_mo_432133.main :=
  OMA.P_mo_432133.proof

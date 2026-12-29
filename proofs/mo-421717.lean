import OMAStatements.S_mo_421717

namespace OMA.P_mo_421717

open Polynomial

private lemma irred_quad (a b : ℚ) (hnr : ∀ x : ℚ, x ^ 2 + a * x + b ≠ 0) :
    Irreducible (X ^ 2 + C a * X + C b : Polynomial ℚ) := by
  set p : Polynomial ℚ := X ^ 2 + C a * X + C b
  have hdeg : p.natDegree = 2 := by
    change (X ^ 2 + C a * X + C b : Polynomial ℚ).natDegree = 2
    compute_degree!
  have hne : p ≠ 0 := by intro h; simp [h] at hdeg
  have hnu : ¬ IsUnit p := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun f g hfg => ?_⟩
  have hf0 : f ≠ 0 := by intro h; subst h; simp at hfg; exact hne hfg
  have hg0 : g ≠ 0 := by intro h; subst h; simp at hfg; exact hne hfg
  have hsum : f.natDegree + g.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
  by_cases hf : f.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf, hc, map_zero]))
  by_cases hg : g.natDegree = 0
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg, hc, map_zero]))
  exfalso
  have hf1 : f.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hf0, hf1]; rfl)
  have hpr : p.eval r = 0 := by rw [hfg, Polynomial.eval_mul, show f.eval r = 0 from hr, zero_mul]
  simp only [p, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hpr
  exact hnr r hpr

private lemma proof : ∀ a b : ℚ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
    (Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℚ) ↔ b = 1) := by
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · constructor
    · intro hi
      have hfac : (X ^ 2 + C (0 : ℚ) * X + C 0 : Polynomial ℚ) = X * X := by simp [sq]
      rcases hi.isUnit_or_isUnit hfac with hu | hu <;>
        exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
    · norm_num
  · constructor
    · intro _; rfl
    · intro _
      exact irred_quad 0 1 (fun x => by nlinarith [sq_nonneg x])
  · constructor
    · intro hi
      have hfac : (X ^ 2 + C (1 : ℚ) * X + C 0 : Polynomial ℚ) = X * (X + 1) := by simp [sq]; ring
      rcases hi.isUnit_or_isUnit hfac with hu | hu
      · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
      · have hd : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
        exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)
    · norm_num
  · constructor
    · intro _; rfl
    · intro _
      exact irred_quad 1 1 (fun x => by nlinarith [sq_nonneg (x + 1 / 2)])

end OMA.P_mo_421717

theorem OMA.solution : type_of% @OMA.S_mo_421717.main :=
  OMA.P_mo_421717.proof

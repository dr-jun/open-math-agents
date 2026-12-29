import OMAStatements.S_wp_simple_continued_fraction

namespace OMA.P_wp_simple_continued_fraction

open OMA.S_wp_simple_continued_fraction

private lemma core (n : ℕ) :
    0 < (pair n).1 ∧ 0 < (pair n).2 ∧
    convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
    (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [pair, convergent]
  | succ n ih =>
    obtain ⟨hp, hq, hconv, hpell⟩ := ih
    set p := (pair n).1
    set q := (pair n).2
    have hqR : (q : ℝ) ≠ 0 := by positivity
    have hpqR : ((p : ℝ) + (q : ℝ)) ≠ 0 := by positivity
    refine ⟨by dsimp [pair]; omega, by dsimp [pair]; omega, ?_, ?_⟩
    · show 1 + 1 / (convergent n + 1) = ((p + 2 * q : ℤ) : ℝ) / ((p + q : ℤ) : ℝ)
      rw [hconv]
      have hden : (p : ℝ) / (q : ℝ) + 1 = ((p : ℝ) + (q : ℝ)) / (q : ℝ) := by
        field_simp [hqR]
      rw [hden, one_div_div]
      push_cast
      field_simp [hpqR]
      ring
    · dsimp [pair]
      calc (p + 2 * q) ^ 2 - 2 * (p + q) ^ 2
          = -(p ^ 2 - 2 * q ^ 2) := by ring
        _ = -((-1 : ℤ) ^ (n + 1)) := by rw [hpell]
        _ = (-1 : ℤ) ^ (n + 1 + 1) := by rw [pow_succ]; ring

private lemma proof : ∀ (n : ℕ),
    let p := (pair n).1
    let q := (pair n).2
    0 < p ∧ 0 < q ∧ convergent n = (p : ℝ) / (q : ℝ) ∧
      p ^ 2 - 2 * q ^ 2 = (-1 : ℤ) ^ (n + 1) ∧
      |convergent n - Real.sqrt 2| < 1 / (q : ℝ) ^ 2 := by
  intro n
  obtain ⟨hp, hq, hconv, hpell⟩ := core n
  set p := (pair n).1
  set q := (pair n).2
  refine ⟨hp, hq, hconv, hpell, ?_⟩
  rw [hconv]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsum_pos : 0 < (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by positivity
  have hdiff_eq : (p : ℝ) / (q : ℝ) - Real.sqrt 2 =
      ((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2) / ((q : ℝ) * ((p : ℝ) + (q : ℝ) * Real.sqrt 2)) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt hqR, ne_of_gt hsum_pos]
    nlinarith [hsq]
  have hnum : |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| = 1 := by
    have hcast : ((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2) = (((-1 : ℤ) ^ (n + 1) : ℤ) : ℝ) := by
      exact_mod_cast hpell
    rw [hcast]
    simp [abs_pow]
  rw [hdiff_eq, abs_div, hnum, abs_of_pos (mul_pos hqR hsum_pos)]
  have hden_gt : (q : ℝ) ^ 2 < (q : ℝ) * ((p : ℝ) + (q : ℝ) * Real.sqrt 2) := by
    nlinarith
  exact one_div_lt_one_div_of_lt (pow_pos hqR 2) hden_gt

end OMA.P_wp_simple_continued_fraction

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main :=
  OMA.P_wp_simple_continued_fraction.proof

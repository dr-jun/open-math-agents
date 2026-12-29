import OMAStatements.S_mo_335960

namespace OMA.P_mo_335960

open OMA.S_mo_335960

private lemma proof : ∀ (n : ℕ) (x : ℝ) (hx : 2 ≤ x),
    fraction n x = partialSum (n + 1) +
      1 / ((n + 1).factorial : ℝ) * (x - 1) / (((n + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 : ℕ) : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [fraction, partialSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    have hx0 : x ≠ 0 := by linarith
    field_simp [hx0]
    ring
  | succ k ih =>
    intro x hx
    let y : ℝ := (k : ℝ) + 4 - ((k : ℝ) + 2) / x
    have hxpos : 0 < x := by linarith
    have hy : 2 ≤ y := by
      have : ((k : ℝ) + 2) / x ≤ ((k : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      change 2 ≤ (k : ℝ) + 4 - ((k : ℝ) + 2) / x
      linarith
    have hstep : fraction (k + 1) x = fraction k y := rfl
    rw [hstep, ih y hy]
    have hps : partialSum (k + 2) = partialSum (k + 1) + 1 / ((k + 2).factorial : ℝ) := by
      simp [partialSum, Finset.sum_range_succ]
    have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hd1 : ((k + 1 : ℕ) : ℝ) * y + 1 - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; nlinarith
    have hd2 : ((k + 2 : ℕ) : ℝ) * x + 1 - ((k + 2 : ℕ) : ℝ) ≠ 0 := by
      push_cast; nlinarith
    have hnum : x * (((k + 1 : ℕ) : ℝ) * y + 1 - ((k + 1 : ℕ) : ℝ)) =
        ((k : ℝ) + 2) * (((k + 2 : ℕ) : ℝ) * x + 1 - ((k + 2 : ℕ) : ℝ)) := by
      change x * (((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 4 - ((k : ℝ) + 2) / x) + 1 - ((k + 1 : ℕ) : ℝ)) = _
      push_cast
      field_simp [hxpos.ne']
      ring
    rw [hps]
    have hdiff :
        1 / ((k + 1).factorial : ℝ) * (y - 1) / (((k + 1 : ℕ) : ℝ) * y + 1 - ((k + 1 : ℕ) : ℝ)) -
        1 / ((k + 2).factorial : ℝ) =
        1 / ((k + 2).factorial : ℝ) * (x - 1) / (((k + 2 : ℕ) : ℝ) * x + 1 - ((k + 2 : ℕ) : ℝ)) := by
      have hxne : x ≠ 0 := hxpos.ne'
      have hDy : ((k + 1 : ℕ) : ℝ) * y + 1 - ((k + 1 : ℕ) : ℝ) =
          ((k : ℝ) + 2) * (((k : ℝ) + 2) * x - ((k : ℝ) + 1)) / x := by
        change ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 4 - ((k : ℝ) + 2) / x) + 1 - ((k + 1 : ℕ) : ℝ) = _
        push_cast; field_simp [hxne]; ring
      have hNy : y - 1 = (((k : ℝ) + 3) * x - ((k : ℝ) + 2)) / x := by
        change (k : ℝ) + 4 - ((k : ℝ) + 2) / x - 1 = _
        field_simp [hxne]; ring
      have hd2' : ((k : ℝ) + 2) * x - ((k : ℝ) + 1) ≠ 0 := by nlinarith
      rw [hDy, hNy, hfac]
      rw [show ((k + 2 : ℕ) : ℝ) * x + 1 - ((k + 2 : ℕ) : ℝ) = ((k : ℝ) + 2) * x - ((k : ℝ) + 1) by push_cast; ring]
      set D : ℝ := ((k : ℝ) + 2) * x - ((k : ℝ) + 1)
      set F : ℝ := ((k + 1).factorial : ℝ)
      set K : ℝ := (k : ℝ) + 2
      have hKF : K * F ≠ 0 := mul_ne_zero hk2 hf1
      have h1 : 1 / F * ((((k : ℝ) + 3) * x - K) / x) / (K * D / x) =
          (((k : ℝ) + 3) * x - K) / (K * F * D) := by
        field_simp [hf1, hk2, hd2', hxne]
      have h2 : 1 / (K * F) = D / (K * F * D) := by
        field_simp [hf1, hk2, hd2']
      have h3 : 1 / (K * F) * (x - 1) / D = (x - 1) / (K * F * D) := by
        field_simp [hf1, hk2, hd2']
      rw [h1, h2]
      field_simp [hf1, hk2, hd2']
      ring
    linarith [hdiff]

end OMA.P_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main :=
  OMA.P_mo_335960.proof

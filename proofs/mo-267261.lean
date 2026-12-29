import OMAStatements.S_mo_267261

namespace OMA.P_mo_267261

private lemma proof (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) ∧
    1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) ∧
    1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2)) := by
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  have hgeom := hasSum_geometric_of_lt_one (le_of_lt hpos) hlt
  have h1 : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) := by
    have heq : (fun n : ℕ => Real.exp (-t) ^ n) = (fun n : ℕ => Real.exp (-((n : ℝ) * t))) := by
      funext n; rw [← Real.exp_nat_mul]; congr 1; ring
    simpa [heq, one_div] using hgeom
  have h2 : 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    have hmul : Real.exp (t / 2) * (1 - Real.exp (-t)) = Real.exp (t / 2) - Real.exp (-(t / 2)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hd1 : 1 - Real.exp (-t) ≠ 0 := by linarith
    have hepos : 0 < Real.exp (t / 2) := Real.exp_pos _
    have hd2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
      rw [← hmul]; exact mul_ne_zero (ne_of_gt hepos) hd1
    rw [div_eq_div_iff hd1 hd2, one_mul, hmul]
  have h3 : 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2)) := by
    rw [h2, Real.sinh_eq]; ring_nf
  exact ⟨h1, h2, h3⟩

end OMA.P_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main :=
  OMA.P_mo_267261.proof

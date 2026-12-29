import OMAStatements.S_mo_279602

namespace OMA.P_mo_279602

open OMA.S_mo_279602

private lemma proof :
    ∀ N : ℕ, (∀ z : ℂ, ‖z‖ = 1 → ‖S N z‖ ≤ N) ∧ ‖S N 1‖ = N := by
  intro N
  constructor
  · intro z hz
    have hzne : z ≠ 0 := by intro h; simp [h] at hz
    have hnorm : ∀ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ = 1 := by
      intro n _
      rw [Complex.cpow_def_of_ne_zero hzne, Complex.norm_exp]
      simp [Complex.mul_re, Complex.log_re, hz]
    calc ‖S N z‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl hnorm
      _ = (Finset.Icc 1 N).card := by simp
      _ = N := by simp
  · simp [S]

end OMA.P_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main :=
  OMA.P_mo_279602.proof

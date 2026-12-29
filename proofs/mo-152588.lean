import OMAStatements.S_mo_152588

namespace OMA.P_mo_152588

open OMA.S_mo_152588

private lemma proof : X0_11.c₄ = 496 ∧ X0_11.Δ = -161051 ∧
    X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 ∧
    ¬ ∃ n : ℤ, X0_11.c₄ ^ 3 / X0_11.Δ = (n : ℚ) := by
  have hc4 : X0_11.c₄ = 496 := by
    simp [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have hD : X0_11.Δ = -161051 := by
    simp [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hj : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [hc4, hD]; norm_num
  refine ⟨hc4, hD, hj, ?_⟩
  rintro ⟨n, hn⟩
  rw [hj] at hn
  have hmul : (-122023936 : ℚ) = 161051 * (n : ℚ) := by linarith
  have hint : (-122023936 : ℤ) = 161051 * n := by exact_mod_cast hmul
  omega

end OMA.P_mo_152588

theorem OMA.solution : type_of% @OMA.S_mo_152588.main :=
  OMA.P_mo_152588.proof

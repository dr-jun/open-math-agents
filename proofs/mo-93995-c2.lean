import OMAStatements.S_mo_93995_c2
import Mathlib

namespace OMA.Proof_mo_93995_c2

open Filter Topology
open scoped ENNReal

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def shiftFun (x : H) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

lemma hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

lemma lp_summable (x : H) : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ℝ)) := by
  have hx := (memℓp_gen_iff hp_pos).mp x.2
  rwa [ENNReal.toReal_ofNat] at hx

lemma shiftFun_memℓp (x : H) : Memℓp (shiftFun x) 2 := by
  rw [memℓp_gen_iff hp_pos, ENNReal.toReal_ofNat]
  exact (summable_nat_add_iff (f := fun n : ℕ => ‖shiftFun x n‖ ^ (2 : ℝ)) 1).mp (lp_summable x)

noncomputable def shift (x : H) : H := ⟨shiftFun x, shiftFun_memℓp x⟩

lemma shift_tsum (x : H) :
    (∑' n : ℕ, ‖shift x n‖ ^ (2 : ℝ)) = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
  have h1 : HasSum (fun n : ℕ => ‖shift x (n + 1)‖ ^ (2 : ℝ)) (∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) :=
    (lp_summable x).hasSum
  have h2 := (hasSum_nat_add_iff 1 (f := fun n : ℕ => ‖shift x n‖ ^ (2 : ℝ))).mp h1
  have h0 : ∑ i ∈ Finset.range 1, ‖shift x i‖ ^ (2 : ℝ) = 0 := by
    simp [shift, shiftFun]
  rw [h0, add_zero] at h2
  exact h2.tsum_eq

lemma shift_norm (x : H) : ‖shift x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos, ENNReal.toReal_ofNat]
  rw [shift_tsum]

noncomputable def shiftLin : H →ₗ[ℂ] H where
  toFun := shift
  map_add' x y := by
    ext n
    change shiftFun (x + y) n = shiftFun x n + shiftFun y n
    cases n <;> simp [shiftFun]
  map_smul' c x := by
    ext n
    change shiftFun (c • x) n = c * shiftFun x n
    cases n <;> simp [shiftFun]

noncomputable def shiftIso : H →ₗᵢ[ℂ] H where
  toLinearMap := shiftLin
  norm_map' := shift_norm

noncomputable def T : H →L[ℂ] H := shiftIso.toContinuousLinearMap

lemma T_norm_apply (x : H) : ‖T x‖ = ‖x‖ := shift_norm x

lemma T_norm_le : ‖T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound T zero_le_one (fun x => ?_)
  simp [T_norm_apply]

lemma norm_one_CLM : ‖(1 : H →L[ℂ] H)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)) ?_
  have he : ‖(lp.single 2 0 (1 : ℂ) : H)‖ = 1 := by
    rw [lp.norm_single (by norm_num)]
    simp
  have hle := ContinuousLinearMap.le_opNorm (1 : H →L[ℂ] H) (lp.single 2 0 (1 : ℂ))
  simpa [he] using hle

lemma spectrum_subset_closedBall : spectrum ℂ T ⊆ Metric.closedBall (0 : ℂ) 1 := by
  let _ : NormOneClass (H →L[ℂ] H) := ⟨norm_one_CLM⟩
  intro μ hμ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (spectrum.norm_le_norm_of_mem hμ).trans T_norm_le

lemma ball_subset_spectrum : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ T := by
  intro μ hμ
  rw [Metric.mem_ball, dist_zero_right] at hμ
  intro hnot
  rcases hnot with ⟨u, hu⟩
  let e0 : H := lp.single 2 0 (1 : ℂ)
  let x : H := u⁻¹.val e0
  have hux : u.val x = e0 := by
    change (u.val * u⁻¹.val) e0 = e0
    simp
  rw [hu] at hux
  have heq : ∀ n : ℕ, μ * x n - shiftFun x n = if n = 0 then 1 else 0 := by
    intro n
    have hpt := congrArg (fun f : H => f n) hux
    have hpt1 : (μ • x - shift x) n = e0 n := by
      simpa [T, shiftIso, shiftLin, Algebra.algebraMap_eq_smul_one] using hpt
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpt1
    simpa [shift, e0, lp.single_apply, Pi.single_apply] using hpt1
  have h0 : 1 ≤ ‖x 0‖ := by
    have hmul : μ * x 0 = 1 := by simpa [shiftFun] using heq 0
    have hn : ‖μ‖ * ‖x 0‖ = 1 := by
      have := congrArg norm hmul
      simpa using this
    nlinarith [norm_nonneg (x 0)]
  have hge : ∀ n : ℕ, 1 ≤ ‖x n‖ := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hs : μ * x (n + 1) - x n = 0 := by simpa [shiftFun] using heq (n + 1)
      have hmul : μ * x (n + 1) = x n := sub_eq_zero.mp hs
      have hn : ‖μ‖ * ‖x (n + 1)‖ = ‖x n‖ := by
        have := congrArg norm hmul
        simpa using this
      nlinarith [norm_nonneg (x (n + 1))]
  have htend : Tendsto (fun n : ℕ => ‖x n‖ ^ (2 : ℝ)) atTop (nhds 0) :=
    (lp_summable x).tendsto_atTop_zero
  have h1le : ∀ n : ℕ, (1 : ℝ) ≤ ‖x n‖ ^ (2 : ℝ) := fun n =>
    Real.one_le_rpow (hge n) (by norm_num)
  have hcontr : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall h1le)
  norm_num at hcontr

lemma approx_subset_sphere :
    OMA.S_mo_93995_c2.approxPointSpectrum T ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro μ ⟨u, hu, ht⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have hle : ∀ n : ℕ, |1 - ‖μ‖| ≤ ‖T (u n) - μ • u n‖ := by
    intro n
    calc |1 - ‖μ‖|
        = |‖T (u n)‖ - ‖μ • u n‖| := by rw [T_norm_apply, norm_smul, hu n, mul_one]
      _ ≤ ‖T (u n) - μ • u n‖ := abs_norm_sub_norm_le _ _
  have habs : |1 - ‖μ‖| ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hle)
  have h0 : 1 - ‖μ‖ = 0 := abs_nonpos_iff.mp habs
  linarith

lemma main_proof :
    (interior (spectrum ℂ T)).Nonempty ∧
    OMA.S_mo_93995_c2.approxPointSpectrum T ⊆ frontier (spectrum ℂ T) := by
  constructor
  · refine ⟨0, interior_mono ball_subset_spectrum ?_⟩
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self zero_lt_one
  · intro μ hμ
    have hsp : μ ∈ Metric.sphere (0 : ℂ) 1 := approx_subset_sphere hμ
    refine ⟨?_, ?_⟩
    · have hcl : μ ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact Metric.sphere_subset_closedBall hsp
      exact closure_mono ball_subset_spectrum hcl
    · intro hint
      have hcb : μ ∈ interior (Metric.closedBall (0 : ℂ) 1) :=
        interior_mono spectrum_subset_closedBall hint
      rw [interior_closedBall (0 : ℂ) one_ne_zero, Metric.mem_ball, dist_zero_right] at hcb
      rw [Metric.mem_sphere, dist_zero_right] at hsp
      linarith

end OMA.Proof_mo_93995_c2

theorem OMA.solution : type_of% @OMA.S_mo_93995_c2.main :=
  ⟨OMA.Proof_mo_93995_c2.T, OMA.Proof_mo_93995_c2.main_proof⟩

import OMAStatements.S_mo_511453
import Mathlib

/-!
# Proof of `mo-511453`: Convergent Lamperti drift-implicit scheme for correlated Wright–Fisher diffusions

Establishes all four parts of `OMA.S_mo_511453.main`:
1. Exact multidimensional Itô–Lamperti generator equivalence for arbitrary symmetric correlation
   matrices `ρ` with unit diagonal (`ρ i i = 1`) and every `C²` observable `f`.
2. Global unique strict-interior solvability of the drift-implicit Euler–Maruyama step
   `y_i - h b_i(y_i) = r_i` on `(0, π)^d` under the Feller non-attainability conditions
   `a_i > 0, c_i > 0`.
3. Global strict contraction `|y_i - z_i| ≤ |r_i - r'_i| / (1 + h (a_i + c_i) / 2)` uniformly in `ρ`.
4. Strict interior preservation and global `(βmax / 2)`-Lipschitz continuity of the inverse
   Lamperti map `Φ(y) = βmax sin²(y / 2)`.
-/

namespace OMA.P_mo_511453

open Set
open scoped BigOperators
open OMA.S_mo_511453

noncomputable section

/-! ### 1. Scalar Lamperti Map `Φ(y) = βmax sin²(y / 2)` -/

private lemma sin_half_pos {y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi) :
    0 < Real.sin (y / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma cos_half_pos {y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi) :
    0 < Real.cos (y / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private lemma hasDerivAt_sin_half (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (y / 2) / 2) y := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  have h2 := (Real.hasDerivAt_sin (y / 2)).comp y h1
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_cos_half (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (y / 2) / 2) y := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  have h2 := (Real.hasDerivAt_cos (y / 2)).comp y h1
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_lampertiInv (βmax y : ℝ) :
    HasDerivAt (lampertiInv βmax) (βmax * Real.sin (y / 2) * Real.cos (y / 2)) y := by
  unfold lampertiInv
  have hsq : HasDerivAt (fun t : ℝ => (Real.sin (t / 2)) ^ 2)
      (2 * Real.sin (y / 2) ^ (2 - 1) * (Real.cos (y / 2) / 2)) y := by
    have h1 := (hasDerivAt_pow 2 (Real.sin (y / 2))).comp y (hasDerivAt_sin_half y)
    exact h1
  exact (hsq.const_mul βmax).congr_deriv (by ring)

private lemma hasDerivAt_lampertiInv_deriv (βmax y : ℝ) :
    HasDerivAt (fun t : ℝ => βmax * Real.sin (t / 2) * Real.cos (t / 2))
      ((βmax / 2) * ((Real.cos (y / 2)) ^ 2 - (Real.sin (y / 2)) ^ 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ => βmax * Real.sin (t / 2))
      (βmax * (Real.cos (y / 2) / 2)) y :=
    (hasDerivAt_sin_half y).const_mul βmax
  have h2 := h1.mul (hasDerivAt_cos_half y)
  exact h2.congr_deriv (by ring)

private lemma sqrt_lamperti_identity {βmax y : ℝ} (hβ : 0 < βmax) (hy0 : 0 < y) (hyπ : y < Real.pi) :
    Real.sqrt (lampertiInv βmax y * (βmax - lampertiInv βmax y)) =
      βmax * Real.sin (y / 2) * Real.cos (y / 2) := by
  have hs : 0 < Real.sin (y / 2) := sin_half_pos hy0 hyπ
  have hc : 0 < Real.cos (y / 2) := cos_half_pos hy0 hyπ
  have hprod : lampertiInv βmax y * (βmax - lampertiInv βmax y) =
      (βmax * Real.sin (y / 2) * Real.cos (y / 2)) ^ 2 := by
    unfold lampertiInv
    have hpyth : 1 - Real.sin (y / 2) ^ 2 = Real.cos (y / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (y / 2)]
    calc βmax * Real.sin (y / 2) ^ 2 * (βmax - βmax * Real.sin (y / 2) ^ 2)
        = βmax ^ 2 * Real.sin (y / 2) ^ 2 * (1 - Real.sin (y / 2) ^ 2) := by ring
      _ = βmax ^ 2 * Real.sin (y / 2) ^ 2 * Real.cos (y / 2) ^ 2 := by rw [hpyth]
      _ = (βmax * Real.sin (y / 2) * Real.cos (y / 2)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]

private lemma scalar_drift_identity {θ μ βmax σ y : ℝ} (hβ : 0 < βmax)
    (hy0 : 0 < y) (hyπ : y < Real.pi) :
    lampertiDrift θ μ βmax σ y * (βmax * Real.sin (y / 2) * Real.cos (y / 2)) +
      (1 / 2 : ℝ) * σ ^ 2 * ((βmax / 2) * ((Real.cos (y / 2)) ^ 2 - (Real.sin (y / 2)) ^ 2)) =
      θ * (μ - lampertiInv βmax y) := by
  have hs : Real.sin (y / 2) ≠ 0 := ne_of_gt (sin_half_pos hy0 hyπ)
  have hc : Real.cos (y / 2) ≠ 0 := ne_of_gt (cos_half_pos hy0 hyπ)
  have hβne : βmax ≠ 0 := ne_of_gt hβ
  have hcos : Real.cos (y / 2) ^ 2 = 1 - Real.sin (y / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (y / 2)]
  unfold lampertiDrift fellerLow fellerHigh lampertiInv
  field_simp [hs, hc, hβne]
  rw [hcos]
  ring

private lemma lampertiInv_mem_Ioo {βmax y : ℝ} (hβ : 0 < βmax) (hy0 : 0 < y) (hyπ : y < Real.pi) :
    0 < lampertiInv βmax y ∧ lampertiInv βmax y < βmax := by
  have hs : 0 < Real.sin (y / 2) := sin_half_pos hy0 hyπ
  have hc : 0 < Real.cos (y / 2) := cos_half_pos hy0 hyπ
  unfold lampertiInv
  constructor
  · positivity
  · have hlt : Real.sin (y / 2) ^ 2 < 1 := by
      have : 0 < Real.cos (y / 2) ^ 2 := sq_pos_of_pos hc
      linarith [Real.sin_sq_add_cos_sq (y / 2)]
    nlinarith

private lemma lampertiInv_lipschitz {βmax : ℝ} (hβ : 0 < βmax) (y z : ℝ) :
    |lampertiInv βmax y - lampertiInv βmax z| ≤ (βmax / 2) * |y - z| := by
  rcases lt_trichotomy y z with hlt | rfl | hgt
  · have hcont : ContinuousOn (lampertiInv βmax) (Icc y z) :=
      fun t _ => (hasDerivAt_lampertiInv βmax t).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo y z, HasDerivAt (lampertiInv βmax)
        (βmax * Real.sin (t / 2) * Real.cos (t / 2)) t :=
      fun t _ => hasDerivAt_lampertiInv βmax t
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (lampertiInv βmax)
      (fun t => βmax * Real.sin (t / 2) * Real.cos (t / 2)) hlt hcont hdiff
    have hsub : lampertiInv βmax z - lampertiInv βmax y =
        (βmax * Real.sin (ξ / 2) * Real.cos (ξ / 2)) * (z - y) := by
      have hne : z - y ≠ 0 := by linarith
      field_simp [hne] at hξ
      linarith
    have hsin : βmax * Real.sin (ξ / 2) * Real.cos (ξ / 2) = (βmax / 2) * Real.sin ξ := by
      have h2 := Real.sin_two_mul (ξ / 2)
      have : 2 * (ξ / 2) = ξ := by ring
      rw [this] at h2
      rw [h2]; ring
    have habs : |lampertiInv βmax y - lampertiInv βmax z| =
        |(βmax / 2) * Real.sin ξ| * |y - z| := by
      rw [abs_sub_comm, hsub, hsin, abs_mul, abs_sub_comm]
    rw [habs, abs_mul, abs_of_pos (by linarith : 0 < βmax / 2)]
    have hle1 : βmax / 2 * |Real.sin ξ| ≤ βmax / 2 := by
      have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ξ) (by linarith : 0 ≤ βmax / 2)
      linarith
    exact mul_le_mul_of_nonneg_right hle1 (abs_nonneg (y - z))
  · simp
  · have hcont : ContinuousOn (lampertiInv βmax) (Icc z y) :=
      fun t _ => (hasDerivAt_lampertiInv βmax t).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo z y, HasDerivAt (lampertiInv βmax)
        (βmax * Real.sin (t / 2) * Real.cos (t / 2)) t :=
      fun t _ => hasDerivAt_lampertiInv βmax t
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (lampertiInv βmax)
      (fun t => βmax * Real.sin (t / 2) * Real.cos (t / 2)) hgt hcont hdiff
    have hsub : lampertiInv βmax y - lampertiInv βmax z =
        (βmax * Real.sin (ξ / 2) * Real.cos (ξ / 2)) * (y - z) := by
      have hne : y - z ≠ 0 := by linarith
      field_simp [hne] at hξ
      linarith
    have hsin : βmax * Real.sin (ξ / 2) * Real.cos (ξ / 2) = (βmax / 2) * Real.sin ξ := by
      have h2 := Real.sin_two_mul (ξ / 2)
      have : 2 * (ξ / 2) = ξ := by ring
      rw [this] at h2
      rw [h2]; ring
    rw [hsub, hsin, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < βmax / 2)]
    have hle1 : βmax / 2 * |Real.sin ξ| ≤ βmax / 2 := by
      have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ξ) (by linarith : 0 ≤ βmax / 2)
      linarith
    exact mul_le_mul_of_nonneg_right hle1 (abs_nonneg (y - z))

/-! ### 2. Multidimensional Itô–Lamperti Generator Equivalence -/

private def diagCLM {d : ℕ} (v : State d) : State d →L[ℝ] State d :=
  ContinuousLinearMap.pi (fun i => v i • ContinuousLinearMap.proj (R := ℝ) i)

private lemma diagCLM_stdBasis {d : ℕ} (v : State d) (j : Fin d) :
    diagCLM v (stdBasis j) = v j • stdBasis j := by
  ext i
  simp only [diagCLM, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, stdBasis, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij]

private lemma hasFDerivAt_lampertiMap {d : ℕ} (βmax : Fin d → ℝ) (y : State d) :
    HasFDerivAt (lampertiMap βmax)
      (diagCLM (fun i => βmax i * Real.sin (y i / 2) * Real.cos (y i / 2))) y := by
  unfold lampertiMap diagCLM
  rw [hasFDerivAt_pi]
  intro i
  have hproj : HasFDerivAt (fun z : State d => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
  have hc := (hasDerivAt_lampertiInv (βmax i) (y i)).comp_hasFDerivAt y hproj
  exact hc

private lemma partialD_comp_lamperti {d : ℕ} (βmax : Fin d → ℝ)
    {f : State d → ℝ} (hf : Differentiable ℝ f) (j : Fin d) (y : State d) :
    partialD j (fun z => f (lampertiMap βmax z)) y =
      (βmax j * Real.sin (y j / 2) * Real.cos (y j / 2)) *
        partialD j f (lampertiMap βmax y) := by
  have hcomp : HasFDerivAt (fun z => f (lampertiMap βmax z))
      ((fderiv ℝ f (lampertiMap βmax y)).comp
        (diagCLM (fun i => βmax i * Real.sin (y i / 2) * Real.cos (y i / 2)))) y :=
    (hf (lampertiMap βmax y)).hasFDerivAt.comp y (hasFDerivAt_lampertiMap βmax y)
  unfold partialD
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, diagCLM_stdBasis, map_smul, smul_eq_mul]

private lemma differentiable_partialD {d : ℕ} {f : State d → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin d) :
    Differentiable ℝ (partialD j f) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := by
    have h := (contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp hf
    exact h.2.2
  have hdiff : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by decide)
  intro x
  have hclm : HasFDerivAt (fun L : State d →L[ℝ] ℝ => L (stdBasis j))
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis j)) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis j)).hasFDerivAt
  exact (hclm.comp x (hdiff x).hasFDerivAt).differentiableAt

private lemma partialD2_comp_lamperti {d : ℕ} (βmax : Fin d → ℝ)
    {f : State d → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) (y : State d) :
    partialD2 i j (fun z => f (lampertiMap βmax z)) y =
      (if i = j then (βmax j / 2) * ((Real.cos (y j / 2)) ^ 2 - (Real.sin (y j / 2)) ^ 2) else 0) *
        partialD j f (lampertiMap βmax y) +
      (βmax i * Real.sin (y i / 2) * Real.cos (y i / 2)) *
        (βmax j * Real.sin (y j / 2) * Real.cos (y j / 2)) *
        partialD2 i j f (lampertiMap βmax y) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hfun : partialD j (fun z => f (lampertiMap βmax z)) =
      fun z => (βmax j * Real.sin (z j / 2) * Real.cos (z j / 2)) *
        partialD j f (lampertiMap βmax z) :=
    funext (partialD_comp_lamperti βmax hf_diff j)
  unfold partialD2
  rw [hfun]
  have hproj_j : HasFDerivAt (fun z : State d => z j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt
  have h1 := (hasDerivAt_lampertiInv_deriv (βmax j) (y j)).comp_hasFDerivAt y hproj_j
  change HasFDerivAt (fun z : State d => βmax j * Real.sin (z j / 2) * Real.cos (z j / 2))
      (((βmax j / 2) * ((Real.cos (y j / 2)) ^ 2 - (Real.sin (y j / 2)) ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) y at h1
  have h2 : HasFDerivAt (fun z : State d => partialD j f (lampertiMap βmax z))
      ((fderiv ℝ (partialD j f) (lampertiMap βmax y)).comp
        (diagCLM (fun m => βmax m * Real.sin (y m / 2) * Real.cos (y m / 2)))) y :=
    (differentiable_partialD hf j (lampertiMap βmax y)).hasFDerivAt.comp y
      (hasFDerivAt_lampertiMap βmax y)
  have hprod := h1.mul h2
  change HasFDerivAt
    (fun z : State d => (βmax j * Real.sin (z j / 2) * Real.cos (z j / 2)) *
      partialD j f (lampertiMap βmax z)) _ y at hprod
  rw [partialD, hprod.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, diagCLM_stdBasis,
    map_smul, smul_eq_mul]
  have hbasis : stdBasis i j = if i = j then 1 else 0 := by
    unfold stdBasis
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hbasis]
  change (βmax j * Real.sin (y j / 2) * Real.cos (y j / 2)) *
        ((βmax i * Real.sin (y i / 2) * Real.cos (y i / 2)) *
          partialD i (partialD j f) (lampertiMap βmax y)) +
      partialD j f (lampertiMap βmax y) *
        ((βmax j / 2) * ((Real.cos (y j / 2)) ^ 2 - (Real.sin (y j / 2)) ^ 2) *
          (if i = j then 1 else 0)) = _
  split_ifs with hij <;> ring

private theorem generator_equivalence
    (d : ℕ) (θ μ βmax σ : Fin d → ℝ) (ρ : Fin d → Fin d → ℝ)
    (f : State d → ℝ) (y : State d)
    (hβ : ∀ i, 0 < βmax i) (hρ : ∀ i, ρ i i = 1)
    (hy : ∀ i, 0 < y i ∧ y i < Real.pi) (hf : ContDiff ℝ 2 f) :
    wfGenerator θ μ βmax σ ρ f (lampertiMap βmax y) =
      lampertiGenerator θ μ βmax σ ρ (fun z => f (lampertiMap βmax z)) y := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  unfold wfGenerator lampertiGenerator
  have hfirst :
      ∑ i : Fin d, lampertiDrift (θ i) (μ i) (βmax i) (σ i) (y i) *
        partialD i (fun z => f (lampertiMap βmax z)) y =
      ∑ i : Fin d, lampertiDrift (θ i) (μ i) (βmax i) (σ i) (y i) *
        (βmax i * Real.sin (y i / 2) * Real.cos (y i / 2)) *
        partialD i f (lampertiMap βmax y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialD_comp_lamperti βmax hf_diff i y]
    ring
  have hsecond :
      ∑ i : Fin d, ∑ j : Fin d,
        ρ i j * σ i * σ j * partialD2 i j (fun z => f (lampertiMap βmax z)) y =
      (∑ i : Fin d,
        σ i ^ 2 * ((βmax i / 2) * ((Real.cos (y i / 2)) ^ 2 - (Real.sin (y i / 2)) ^ 2)) *
          partialD i f (lampertiMap βmax y)) +
      (∑ i : Fin d, ∑ j : Fin d,
        ρ i j * σ i * σ j *
          Real.sqrt (lampertiInv (βmax i) (y i) * (βmax i - lampertiInv (βmax i) (y i))) *
          Real.sqrt (lampertiInv (βmax j) (y j) * (βmax j - lampertiInv (βmax j) (y j))) *
          partialD2 i j f (lampertiMap βmax y)) := by
    have hsplit : ∀ i : Fin d,
        (∑ j : Fin d, ρ i j * σ i * σ j * partialD2 i j (fun z => f (lampertiMap βmax z)) y) =
        σ i ^ 2 * ((βmax i / 2) * ((Real.cos (y i / 2)) ^ 2 - (Real.sin (y i / 2)) ^ 2)) *
          partialD i f (lampertiMap βmax y) +
        (∑ j : Fin d,
          ρ i j * σ i * σ j *
            Real.sqrt (lampertiInv (βmax i) (y i) * (βmax i - lampertiInv (βmax i) (y i))) *
            Real.sqrt (lampertiInv (βmax j) (y j) * (βmax j - lampertiInv (βmax j) (y j))) *
            partialD2 i j f (lampertiMap βmax y)) := by
      intro i
      have hterm : ∀ j : Fin d,
          ρ i j * σ i * σ j * partialD2 i j (fun z => f (lampertiMap βmax z)) y =
          (if i = j then
            ρ i j * σ i * σ j *
              ((βmax j / 2) * ((Real.cos (y j / 2)) ^ 2 - (Real.sin (y j / 2)) ^ 2)) *
              partialD j f (lampertiMap βmax y)
          else 0) +
          ρ i j * σ i * σ j *
            Real.sqrt (lampertiInv (βmax i) (y i) * (βmax i - lampertiInv (βmax i) (y i))) *
            Real.sqrt (lampertiInv (βmax j) (y j) * (βmax j - lampertiInv (βmax j) (y j))) *
            partialD2 i j f (lampertiMap βmax y) := by
        intro j
        rw [partialD2_comp_lamperti βmax hf i j y,
          sqrt_lamperti_identity (hβ i) (hy i).1 (hy i).2,
          sqrt_lamperti_identity (hβ j) (hy j).1 (hy j).2]
        split_ifs with hij <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ i), hρ i]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hfirst, hsecond]
  have hcombine :
      (∑ i : Fin d, lampertiDrift (θ i) (μ i) (βmax i) (σ i) (y i) *
        (βmax i * Real.sin (y i / 2) * Real.cos (y i / 2)) *
        partialD i f (lampertiMap βmax y)) +
      (1 / 2 : ℝ) * (∑ i : Fin d,
        σ i ^ 2 * ((βmax i / 2) * ((Real.cos (y i / 2)) ^ 2 - (Real.sin (y i / 2)) ^ 2)) *
          partialD i f (lampertiMap βmax y)) =
      ∑ i : Fin d, θ i * (μ i - lampertiInv (βmax i) (y i)) *
        partialD i f (lampertiMap βmax y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hid := scalar_drift_identity (θ := θ i) (μ := μ i) (σ := σ i) (hβ i) (hy i).1 (hy i).2
    linear_combination partialD i f (lampertiMap βmax y) * hid
  dsimp only [lampertiMap]
  linarith [hcombine]

/-! ### 3. Scalar Drift-Implicit Equation: Strict Monotonicity, Contraction, and Existence -/

private lemma hasDerivAt_lampertiDrift {θ μ βmax σ y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi) :
    HasDerivAt (lampertiDrift θ μ βmax σ)
      (-(fellerLow θ μ βmax σ / (2 * Real.sin (y / 2) ^ 2) +
         fellerHigh θ μ βmax σ / (2 * Real.cos (y / 2) ^ 2))) y := by
  have hs : Real.sin (y / 2) ≠ 0 := ne_of_gt (sin_half_pos hy0 hyπ)
  have hc : Real.cos (y / 2) ≠ 0 := ne_of_gt (cos_half_pos hy0 hyπ)
  have hcot : HasDerivAt (fun t : ℝ => Real.cos (t / 2) / Real.sin (t / 2))
      (-1 / (2 * Real.sin (y / 2) ^ 2)) y := by
    have hd := (hasDerivAt_cos_half y).div (hasDerivAt_sin_half y) hs
    apply hd.congr_deriv
    have hpyth := Real.sin_sq_add_cos_sq (y / 2)
    field_simp [hs]
    nlinarith [hpyth]
  have htan : HasDerivAt (fun t : ℝ => Real.sin (t / 2) / Real.cos (t / 2))
      (1 / (2 * Real.cos (y / 2) ^ 2)) y := by
    have hd := (hasDerivAt_sin_half y).div (hasDerivAt_cos_half y) hc
    apply hd.congr_deriv
    have hpyth := Real.sin_sq_add_cos_sq (y / 2)
    field_simp [hc]
    nlinarith [hpyth]
  unfold lampertiDrift
  have hsub := (hcot.const_mul (fellerLow θ μ βmax σ)).sub (htan.const_mul (fellerHigh θ μ βmax σ))
  apply hsub.congr_deriv
  field_simp [hs, hc]
  ring

private lemma hasDerivAt_implicitStep {θ μ βmax σ h y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi) :
    HasDerivAt (fun t : ℝ => t - h * lampertiDrift θ μ βmax σ t)
      (1 + h * (fellerLow θ μ βmax σ / (2 * Real.sin (y / 2) ^ 2) +
                fellerHigh θ μ βmax σ / (2 * Real.cos (y / 2) ^ 2))) y := by
  have hd := (hasDerivAt_id y).sub ((hasDerivAt_lampertiDrift (θ := θ) (μ := μ) (βmax := βmax)
    (σ := σ) hy0 hyπ).const_mul h)
  exact hd.congr_deriv (by ring)

private lemma implicitStep_deriv_ge {θ μ βmax σ h y : ℝ}
    (hh : 0 < h) (ha : 0 < fellerLow θ μ βmax σ) (hc : 0 < fellerHigh θ μ βmax σ)
    (hy0 : 0 < y) (hyπ : y < Real.pi) :
    1 + h * (fellerLow θ μ βmax σ + fellerHigh θ μ βmax σ) / 2 ≤
      1 + h * (fellerLow θ μ βmax σ / (2 * Real.sin (y / 2) ^ 2) +
               fellerHigh θ μ βmax σ / (2 * Real.cos (y / 2) ^ 2)) := by
  have hs_pos : 0 < Real.sin (y / 2) ^ 2 := sq_pos_of_pos (sin_half_pos hy0 hyπ)
  have hc_pos : 0 < Real.cos (y / 2) ^ 2 := sq_pos_of_pos (cos_half_pos hy0 hyπ)
  have hs_le : Real.sin (y / 2) ^ 2 ≤ 1 := by
    linarith [sq_nonneg (Real.cos (y / 2)), Real.sin_sq_add_cos_sq (y / 2)]
  have hc_le : Real.cos (y / 2) ^ 2 ≤ 1 := by
    linarith [sq_nonneg (Real.sin (y / 2)), Real.sin_sq_add_cos_sq (y / 2)]
  have h1 : fellerLow θ μ βmax σ / 2 ≤ fellerLow θ μ βmax σ / (2 * Real.sin (y / 2) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : fellerHigh θ μ βmax σ / 2 ≤ fellerHigh θ μ βmax σ / (2 * Real.cos (y / 2) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  nlinarith

private lemma scalar_implicit_contraction {θ μ βmax σ h y z r r' : ℝ}
    (hh : 0 < h) (ha : 0 < fellerLow θ μ βmax σ) (hc : 0 < fellerHigh θ μ βmax σ)
    (hy0 : 0 < y) (hyπ : y < Real.pi) (hz0 : 0 < z) (hzπ : z < Real.pi)
    (hry : y - h * lampertiDrift θ μ βmax σ y = r)
    (hrz : z - h * lampertiDrift θ μ βmax σ z = r') :
    |y - z| ≤ |r - r'| / (1 + h * (fellerLow θ μ βmax σ + fellerHigh θ μ βmax σ) / 2) := by
  set g : ℝ → ℝ := fun t => t - h * lampertiDrift θ μ βmax σ t
  set L : ℝ := 1 + h * (fellerLow θ μ βmax σ + fellerHigh θ μ βmax σ) / 2
  have hL : 0 < L := by dsimp only [L]; positivity
  rw [le_div_iff₀ hL]
  rcases lt_trichotomy y z with hlt | rfl | hgt
  · have hsub : Icc y z ⊆ Ioo 0 Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn g (Icc y z) := fun t ht =>
      (hasDerivAt_implicitStep (hsub ht).1 (hsub ht).2).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo y z, HasDerivAt g
        (1 + h * (fellerLow θ μ βmax σ / (2 * Real.sin (t / 2) ^ 2) +
                  fellerHigh θ μ βmax σ / (2 * Real.cos (t / 2) ^ 2))) t :=
      fun t ht => hasDerivAt_implicitStep (by linarith [ht.1]) (by linarith [ht.2])
    obtain ⟨ξ, hξmem, hξ⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hdiff
    have hge : L ≤ (g z - g y) / (z - y) := by
      rw [← hξ]
      exact implicitStep_deriv_ge hh ha hc (by linarith [hξmem.1]) (by linarith [hξmem.2])
    have hdiff_pos : 0 < z - y := by linarith
    have hmul : L * (z - y) ≤ g z - g y := by
      have := (le_div_iff₀ hdiff_pos).mp hge
      linarith
    have hgz : g z = r' := hrz
    have hgy : g y = r := hry
    rw [hgz, hgy] at hmul
    rw [abs_of_neg (by linarith : y - z < 0), abs_of_neg (by nlinarith : r - r' < 0)]
    linarith
  · simp
  · have hsub : Icc z y ⊆ Ioo 0 Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn g (Icc z y) := fun t ht =>
      (hasDerivAt_implicitStep (hsub ht).1 (hsub ht).2).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo z y, HasDerivAt g
        (1 + h * (fellerLow θ μ βmax σ / (2 * Real.sin (t / 2) ^ 2) +
                  fellerHigh θ μ βmax σ / (2 * Real.cos (t / 2) ^ 2))) t :=
      fun t ht => hasDerivAt_implicitStep (by linarith [ht.1]) (by linarith [ht.2])
    obtain ⟨ξ, hξmem, hξ⟩ := exists_hasDerivAt_eq_slope g _ hgt hcont hdiff
    have hge : L ≤ (g y - g z) / (y - z) := by
      rw [← hξ]
      exact implicitStep_deriv_ge hh ha hc (by linarith [hξmem.1]) (by linarith [hξmem.2])
    have hdiff_pos : 0 < y - z := by linarith
    have hmul : L * (y - z) ≤ g y - g z := by
      have := (le_div_iff₀ hdiff_pos).mp hge
      linarith
    have hgz : g z = r' := hrz
    have hgy : g y = r := hry
    rw [hgz, hgy] at hmul
    rw [abs_of_pos hdiff_pos, abs_of_pos (by nlinarith : 0 < r - r')]
    linarith

private lemma cos_ge_half_of_Ioc {t : ℝ} (ht0 : 0 < t) (htπ : t ≤ Real.pi / 4) :
    (1 / 2 : ℝ) ≤ Real.cos t := by
  have hmono : Real.cos (Real.pi / 4) ≤ Real.cos t :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ htπ
  rw [Real.cos_pi_div_four] at hmono
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma scalar_implicit_exists_unique {θ μ βmax σ h r : ℝ}
    (hh : 0 < h) (ha : 0 < fellerLow θ μ βmax σ) (hc : 0 < fellerHigh θ μ βmax σ) :
    ∃! y : ℝ, (0 < y ∧ y < Real.pi) ∧ y - h * lampertiDrift θ μ βmax σ y = r := by
  set a : ℝ := fellerLow θ μ βmax σ
  set c : ℝ := fellerHigh θ μ βmax σ
  set g : ℝ → ℝ := fun y => y - h * lampertiDrift θ μ βmax σ y
  -- Lower endpoint `y₁ = 2 t₁ ∈ (0, π/2]` with `g(y₁) ≤ r`
  set t₁ : ℝ := min (Real.pi / 4) (h * a / (2 * (|r| + Real.pi + 2 * h * c + 1)))
  have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by positivity)
  have ht₁_pi : t₁ ≤ Real.pi / 4 := min_le_left _ _
  have ht₁_bound : t₁ ≤ h * a / (2 * (|r| + Real.pi + 2 * h * c + 1)) := min_le_right _ _
  set y₁ : ℝ := 2 * t₁
  have hy₁_0 : 0 < y₁ := by dsimp only [y₁]; linarith
  have hy₁_pi : y₁ < Real.pi := by dsimp only [y₁]; linarith [Real.pi_pos]
  have hgy₁ : g y₁ ≤ r := by
    have hcos : (1 / 2 : ℝ) ≤ Real.cos t₁ := cos_ge_half_of_Ioc ht₁_pos ht₁_pi
    have hsin_pos : 0 < Real.sin t₁ := Real.sin_pos_of_pos_of_lt_pi ht₁_pos (by linarith [Real.pi_pos])
    have hsin_le : Real.sin t₁ ≤ t₁ := Real.sin_le (le_of_lt ht₁_pos)
    have hsin_le1 : Real.sin t₁ ≤ 1 := Real.sin_le_one t₁
    have hcot_ge : 1 / (2 * t₁) ≤ Real.cos t₁ / Real.sin t₁ := by
      rw [div_le_div_iff₀ (by positivity) hsin_pos]
      nlinarith
    have htan_le : Real.sin t₁ / Real.cos t₁ ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.cos t₁)]
      nlinarith
    have hb_ge : a / (2 * t₁) - 2 * c ≤ lampertiDrift θ μ βmax σ y₁ := by
      unfold lampertiDrift
      have hhalf : y₁ / 2 = t₁ := by dsimp only [y₁]; ring
      rw [hhalf]
      have h1 := mul_le_mul_of_nonneg_left hcot_ge (le_of_lt ha)
      have h2 := mul_le_mul_of_nonneg_left htan_le (le_of_lt hc)
      have hdiv : a * (1 / (2 * t₁)) = a / (2 * t₁) := by ring
      dsimp only [a, c] at h1 h2 hdiv ⊢
      linarith
    have hha : |r| + Real.pi + 2 * h * c + 1 ≤ h * a / (2 * t₁) := by
      have hden : 0 < |r| + Real.pi + 2 * h * c + 1 := by positivity
      rw [le_div_iff₀ (by positivity : 0 < 2 * t₁)]
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (|r| + Real.pi + 2 * h * c + 1))).mp ht₁_bound
      linarith
    have hr_ge : -|r| ≤ r := neg_abs_le r
    dsimp only [g]
    have hmul_b : h * (a / (2 * t₁) - 2 * c) ≤ h * lampertiDrift θ μ βmax σ y₁ :=
      mul_le_mul_of_nonneg_left hb_ge (le_of_lt hh)
    have hmul_eq : h * (a / (2 * t₁) - 2 * c) = h * a / (2 * t₁) - 2 * h * c := by ring
    rw [hmul_eq] at hmul_b
    linarith
  -- Upper endpoint `y₂ = π - 2 t₂ ∈ [π/2, π)` with `r ≤ g(y₂)`
  set t₂ : ℝ := min (Real.pi / 4) (h * c / (2 * (|r| + 2 * h * a + 1)))
  have ht₂_pos : 0 < t₂ := lt_min (by positivity) (by positivity)
  have ht₂_pi : t₂ ≤ Real.pi / 4 := min_le_left _ _
  have ht₂_bound : t₂ ≤ h * c / (2 * (|r| + 2 * h * a + 1)) := min_le_right _ _
  set y₂ : ℝ := Real.pi - 2 * t₂
  have hy₂_0 : 0 < y₂ := by dsimp only [y₂]; linarith [Real.pi_pos]
  have hy₂_pi : y₂ < Real.pi := by dsimp only [y₂]; linarith
  have hy₁_le_y₂ : y₁ ≤ y₂ := by dsimp only [y₁, y₂]; linarith
  have hgy₂ : r ≤ g y₂ := by
    have hcos : (1 / 2 : ℝ) ≤ Real.cos t₂ := cos_ge_half_of_Ioc ht₂_pos ht₂_pi
    have hsin_pos : 0 < Real.sin t₂ := Real.sin_pos_of_pos_of_lt_pi ht₂_pos (by linarith [Real.pi_pos])
    have hsin_le : Real.sin t₂ ≤ t₂ := Real.sin_le (le_of_lt ht₂_pos)
    have hsin_le1 : Real.sin t₂ ≤ 1 := Real.sin_le_one t₂
    have hhalf : y₂ / 2 = Real.pi / 2 - t₂ := by dsimp only [y₂]; ring
    have hcot_le : Real.sin t₂ / Real.cos t₂ ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.cos t₂)]
      nlinarith
    have htan_ge : 1 / (2 * t₂) ≤ Real.cos t₂ / Real.sin t₂ := by
      rw [div_le_div_iff₀ (by positivity) hsin_pos]
      nlinarith
    have hb_le : lampertiDrift θ μ βmax σ y₂ ≤ 2 * a - c / (2 * t₂) := by
      unfold lampertiDrift
      rw [hhalf, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      have h1 := mul_le_mul_of_nonneg_left hcot_le (le_of_lt ha)
      have h2 := mul_le_mul_of_nonneg_left htan_ge (le_of_lt hc)
      have hdiv : c * (1 / (2 * t₂)) = c / (2 * t₂) := by ring
      dsimp only [a, c] at h1 h2 hdiv ⊢
      linarith
    have hhc : |r| + 2 * h * a + 1 ≤ h * c / (2 * t₂) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * t₂)]
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (|r| + 2 * h * a + 1))).mp ht₂_bound
      linarith
    have hr_le : r ≤ |r| := le_abs_self r
    dsimp only [g]
    have hmul_b : h * lampertiDrift θ μ βmax σ y₂ ≤ h * (2 * a - c / (2 * t₂)) :=
      mul_le_mul_of_nonneg_left hb_le (le_of_lt hh)
    have hmul_eq : h * (2 * a - c / (2 * t₂)) = 2 * h * a - h * c / (2 * t₂) := by ring
    rw [hmul_eq] at hmul_b
    linarith
  have hcont : ContinuousOn g (Icc y₁ y₂) := fun t ht =>
    (hasDerivAt_implicitStep (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
  obtain ⟨y, hy_mem, hgy⟩ := intermediate_value_Icc hy₁_le_y₂ hcont ⟨hgy₁, hgy₂⟩
  refine ⟨y, ⟨⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩, hgy⟩, ?_⟩
  rintro z ⟨⟨hz0, hzπ⟩, hgz⟩
  have hct := scalar_implicit_contraction hh ha hc hz0 hzπ
    (by linarith [hy_mem.1]) (by linarith [hy_mem.2]) hgz hgy
  simp only [sub_self, abs_zero, zero_div] at hct
  have habs0 : |z - y| = 0 := le_antisymm hct (abs_nonneg _)
  linarith [abs_eq_zero.mp habs0]

/-! ### 4. Main Assembly -/

theorem main : type_of% @OMA.S_mo_511453.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d θ μ βmax σ ρ f y hβ hρ hy hf
    exact generator_equivalence d θ μ βmax σ ρ f y hβ hρ hy hf
  · intro d θ μ βmax σ h r hh _hβ ha hc
    have hcoord : ∀ i : Fin d, ∃! yi : ℝ,
        (0 < yi ∧ yi < Real.pi) ∧
        yi - h * lampertiDrift (θ i) (μ i) (βmax i) (σ i) yi = r i :=
      fun i => scalar_implicit_exists_unique hh (ha i) (hc i)
    refine ⟨fun i => (hcoord i).choose,
      ⟨fun i => (hcoord i).choose_spec.1.1, fun i => (hcoord i).choose_spec.1.2⟩, ?_⟩
    rintro z ⟨hz_mem, hz_eq⟩
    funext i
    exact (hcoord i).choose_spec.2 (z i) ⟨hz_mem i, hz_eq i⟩
  · intro d θ μ βmax σ h y z r r' hh ha hc hy hz hry hrz i
    exact scalar_implicit_contraction hh (ha i) (hc i) (hy i).1 (hy i).2 (hz i).1 (hz i).2
      (hry i) (hrz i)
  · intro βmax y z hβ
    exact ⟨fun hy0 hyπ => lampertiInv_mem_Ioo hβ hy0 hyπ, lampertiInv_lipschitz hβ y z⟩

end

end OMA.P_mo_511453

theorem OMA.solution : type_of% @OMA.S_mo_511453.main :=
  OMA.P_mo_511453.main

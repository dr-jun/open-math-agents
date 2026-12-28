import OMAStatements.S_mo_181824_c2

-- Problem: Smooth sphere function with large difference components need not be axially symmetric
-- Source: https://lefttosolve.com/p/mo-181824-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open MeasureTheory
open scoped Manifold ContDiff Pointwise
open OMA.S_mo_181824_c2

namespace OMA.Mo181824C2

private noncomputable def U (x : E3) : ℝ :=
  (x 0) ^ 2 + 2 * (x 1) ^ 2 + 3 * (x 2) ^ 2

private noncomputable def u (x : S2) : ℝ := U x.1

private noncomputable def diagMap : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 fun i =>
    match i with
    | 0 => x 0
    | 1 => 2 * x 1
    | 2 => 3 * x 2
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by
    ext i; fin_cases i <;> simp [mul_left_comm]

private lemma inner_diagMap (x y : E3) :
    inner ℝ (diagMap x) y = x 0 * y 0 + 2 * x 1 * y 1 + 3 * x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, diagMap]
  ring

private lemma inner_diagMap_self (x : E3) : inner ℝ (diagMap x) x = U x := by
  rw [inner_diagMap, U]; ring

private lemma diagMap_isSymmetric : diagMap.IsSymmetric := by
  intro x y
  rw [inner_diagMap, real_inner_comm, inner_diagMap]
  ring

private lemma norm_sq_eq (x : E3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, sq_abs]

private lemma inner_eq (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private lemma u_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u := by
  have hU : ContDiff ℝ ∞ U := by
    have h0 : ContDiff ℝ ∞ (fun x : E3 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have h1 : ContDiff ℝ ∞ (fun x : E3 => x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have h2 : ContDiff ℝ ∞ (fun x : E3 => x 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    exact ((h0.pow 2).add (contDiff_const.mul (h1.pow 2))).add (contDiff_const.mul (h2.pow 2))
  exact (contMDiff_iff_contDiff.mpr hU).comp contMDiff_coe_sphere

private noncomputable def eVec (i : Fin 3) : S2 :=
  ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩

private noncomputable def matToSO3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hOrth : ∀ x : E3,
      ((Matrix.mulVec M x) 0) ^ 2 + ((Matrix.mulVec M x) 1) ^ 2 + ((Matrix.mulVec M x) 2) ^ 2 =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)
    (N : Matrix (Fin 3) (Fin 3) ℝ)
    (hMN : ∀ v, Matrix.mulVec M (Matrix.mulVec N v) = v)
    (hNM : ∀ v, Matrix.mulVec N (Matrix.mulVec M v) = v)
    (hdet : M.det = 1) : SO3 := by
  let f : E3 →ₗ[ℝ] E3 :=
    { toFun := fun x => WithLp.toLp 2 (Matrix.mulVec M x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x => by ext i; simp [Matrix.mulVec_smul] }
  let g : E3 →ₗ[ℝ] E3 :=
    { toFun := fun x => WithLp.toLp 2 (Matrix.mulVec N x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x => by ext i; simp [Matrix.mulVec_smul] }
  let e : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun x => by ext i; exact congrFun (hMN x.ofLp) i)
    (LinearMap.ext fun x => by ext i; exact congrFun (hNM x.ofLp) i)
  let li : E3 ≃ₗᵢ[ℝ] E3 :=
    { toLinearEquiv := e
      norm_map' := fun x => by
        have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_eq, norm_sq_eq]
          exact hOrth x
        nlinarith [norm_nonneg (e x), norm_nonneg x] }
  refine ⟨li, ?_⟩
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (li.toLinearEquiv : E3 →ₗ[ℝ] E3) = M := by
    ext i j
    simp [LinearMap.toMatrix_apply, li, e, f, b, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix b, hmat, hdet]

private noncomputable def piRot (a : E3) (ha : ‖a‖ = 1) : SO3 := by
  have ha2 : (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = 1 := by
    have := norm_sq_eq a; rw [ha] at this; linarith
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => 2 * a i * a j - if i = j then 1 else 0
  refine matToSO3 M ?_ M ?_ ?_ ?_
  · intro x
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      ↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    linear_combination (4 * (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) ^ 2) * ha2
  · intro v
    ext i
    fin_cases i <;>
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;>
    linear_combination (4 * a _ * (a 0 * v 0 + a 1 * v 1 + a 2 * v 2)) * ha2
  · intro v
    ext i
    fin_cases i <;>
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;>
    linear_combination (4 * a _ * (a 0 * v 0 + a 1 * v 1 + a 2 * v 2)) * ha2
  · rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    linear_combination 2 * ha2

private lemma piRot_apply (a : E3) (ha : ‖a‖ = 1) (x : E3) :
    (piRot a ha).1 x = (2 * inner ℝ a x) • a - x := by
  ext i
  rw [inner_eq]
  fin_cases i <;>
  simp [piRot, matToSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
  ring

private lemma not_axiallySymmetric_u : ¬ AxiallySymmetric u := by
  rintro ⟨a, ha⟩
  have han : ‖a.1‖ = 1 := by simp [a.2]
  have ha2 : (a.1 0) ^ 2 + (a.1 1) ^ 2 + (a.1 2) ^ 2 = 1 := by
    have := norm_sq_eq a.1; rw [han] at this; linarith
  let R := piRot a.1 han
  have hfix : rot R a = a := by
    apply Subtype.ext
    change (piRot a.1 han).1 a.1 = a.1
    rw [piRot_apply, real_inner_self_eq_norm_sq, han]
    simp [two_smul]
  have hU_inv : ∀ x : E3, U (R.1 x) = U x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [U]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : S2 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hxn.ne']⟩
      have hy := ha R hfix y
      have hscale : ∀ (r : ℝ) (z : E3), U (r • z) = r ^ 2 * U z := fun r z => by
        simp [U]; ring
      change U (R.1 (‖x‖⁻¹ • x)) = U (‖x‖⁻¹ • x) at hy
      rw [map_smul, hscale, hscale] at hy
      exact mul_left_cancel₀ (by positivity : (‖x‖⁻¹) ^ 2 ≠ 0) hy
  have hperp : ∀ v : E3, inner ℝ a.1 v = 0 →
      a.1 0 * v 0 + 2 * a.1 1 * v 1 + 3 * a.1 2 * v 2 = 0 := by
    intro v hv
    have h := hU_inv (a.1 + v)
    have hfav : R.1 (a.1 + v) = a.1 - v := by
      change (piRot a.1 han).1 (a.1 + v) = a.1 - v
      rw [piRot_apply, inner_add_right, real_inner_self_eq_norm_sq, han, hv]
      simp [two_smul]
    rw [hfav] at h
    simp only [U, PiLp.add_apply, PiLp.sub_apply] at h
    linarith
  have h01 : a.1 0 * a.1 1 = 0 := by
    let v : E3 := WithLp.toLp 2 ![a.1 1, -a.1 0, 0]
    have hv := hperp v (by rw [inner_eq]; simp [v]; ring)
    simp [v] at hv; linarith
  have h02 : a.1 0 * a.1 2 = 0 := by
    let v : E3 := WithLp.toLp 2 ![a.1 2, 0, -a.1 0]
    have hv := hperp v (by rw [inner_eq]; simp [v]; ring)
    simp [v] at hv; linarith
  have h12 : a.1 1 * a.1 2 = 0 := by
    let v : E3 := WithLp.toLp 2 ![0, a.1 2, -a.1 1]
    have hv := hperp v (by rw [inner_eq]; simp [v]; ring)
    simp [v] at hv; linarith
  by_cases ha0 : a.1 0 ≠ 0
  · have ha1 : a.1 1 = 0 := (mul_eq_zero.mp h01).resolve_left ha0
    have ha2' : a.1 2 = 0 := (mul_eq_zero.mp h02).resolve_left ha0
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
    let N : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]]
    let R' := matToSO3 M (fun x => by simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
      N (fun v => by ext i; fin_cases i <;> simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (fun v => by ext i; fin_cases i <;> simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by rw [Matrix.det_fin_three]; simp [M, Fin.isValue])
    have hf : rot R' a = a := by
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [rot, R', matToSO3, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha1, ha2']
    have heq := ha R' hf (eVec 1)
    have hval : U (R'.1 (eVec 1).1) = 3 := by
      simp [U, R', matToSO3, M, eVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hval' : U (eVec 1).1 = 2 := by simp [U, eVec]
    change U (R'.1 (eVec 1).1) = U (eVec 1).1 at heq
    linarith
  · push Not at ha0
    by_cases ha1 : a.1 1 ≠ 0
    · have ha2' : a.1 2 = 0 := (mul_eq_zero.mp h12).resolve_left ha1
      let M : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]]
      let N : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]
      let R' := matToSO3 M (fun x => by simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
        N (fun v => by ext i; fin_cases i <;> simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun v => by ext i; fin_cases i <;> simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (by rw [Matrix.det_fin_three]; simp [M, Fin.isValue])
      have hf : rot R' a = a := by
        apply Subtype.ext; ext i; fin_cases i <;>
          simp [rot, R', matToSO3, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha0, ha2']
      have heq := ha R' hf (eVec 0)
      have hval : U (R'.1 (eVec 0).1) = 3 := by
        simp [U, R', matToSO3, M, eVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hval' : U (eVec 0).1 = 1 := by simp [U, eVec]
      change U (R'.1 (eVec 0).1) = U (eVec 0).1 at heq
      linarith
    · push Not at ha1
      let M : Matrix (Fin 3) (Fin 3) ℝ := ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
      let N : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
      let R' := matToSO3 M (fun x => by simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
        N (fun v => by ext i; fin_cases i <;> simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun v => by ext i; fin_cases i <;> simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (by rw [Matrix.det_fin_three]; simp [M, Fin.isValue])
      have hf : rot R' a = a := by
        apply Subtype.ext; ext i; fin_cases i <;>
          simp [rot, R', matToSO3, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha0, ha1]
      have heq := ha R' hf (eVec 0)
      have hval : U (R'.1 (eVec 0).1) = 2 := by
        simp [U, R', matToSO3, M, eVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hval' : U (eVec 0).1 = 1 := by simp [U, eVec]
      change U (R'.1 (eVec 0).1) = U (eVec 0).1 at heq
      linarith

private noncomputable def cap (w : S2) : Set S2 :=
  {y : S2 | Real.sqrt (2 / 3) < inner ℝ y.1 w.1}

private lemma cap_isOpen (w : S2) : IsOpen (cap w) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

private lemma cap_self_mem (w : S2) : w ∈ cap w := by
  change Real.sqrt (2 / 3) < inner ℝ w.1 w.1
  rw [real_inner_self_eq_norm_sq, show ‖w.1‖ = 1 by simp [w.2], one_pow]
  exact (Real.sqrt_lt' one_pos).mpr (by norm_num)

private lemma cap_isPreconnected (w : S2) : IsPreconnected (cap w) := by
  have hw : ‖w.1‖ = 1 := by simp [w.2]
  have hsqrt_lt : Real.sqrt (2 / 3) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hjoin : ∀ y ∈ cap w, JoinedIn (cap w) y w := by
    intro y hy
    have hyn : ‖y.1‖ = 1 := by simp [y.2]
    let γ₀ : ℝ → E3 := fun t => (1 - t) • y.1 + t • w.1
    have hpos_ip : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (2 / 3) < inner ℝ (γ₀ t) w.1 := by
      intro t ht
      change Real.sqrt (2 / 3) < inner ℝ ((1 - t) • y.1 + t • w.1) w.1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hw, one_pow]
      change Real.sqrt (2 / 3) < inner ℝ y.1 w.1 at hy
      rw [mul_one]
      by_cases ht1 : t = 1
      · subst ht1; linarith
      · have h1 : (1 - t) * Real.sqrt (2 / 3) < (1 - t) * inner ℝ y.1 w.1 :=
          mul_lt_mul_of_pos_left hy (sub_pos.mpr (lt_of_le_of_ne ht.2 ht1))
        nlinarith [ht.1, ht.2, hsqrt_lt]
    have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₀ t‖ ≤ 1 := by
      intro t ht
      calc ‖(1 - t) • y.1 + t • w.1‖
          ≤ ‖(1 - t) • y.1‖ + ‖t • w.1‖ := norm_add_le _ _
        _ = |1 - t| * ‖y.1‖ + |t| * ‖w.1‖ := by simp [norm_smul]
        _ = (1 - t) + t := by
            rw [abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1, hyn, hw]; ring
        _ = 1 := by ring
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₀ t ≠ 0 := by
      intro t ht h0
      have := hpos_ip t ht
      rw [h0, inner_zero_left] at this
      linarith
    have hcont : ContinuousOn (fun t => ‖γ₀ t‖⁻¹ • γ₀ t) (Set.Icc 0 1) := by
      have hγ : Continuous γ₀ := by fun_prop
      exact (hγ.norm.continuousOn.inv₀ fun t ht => norm_ne_zero_iff.mpr (hne t ht)).smul hγ.continuousOn
    refine ⟨{
      toFun := fun t => ⟨‖γ₀ t.1‖⁻¹ • γ₀ t.1, by
        simp [Metric.mem_sphere, norm_smul, norm_ne_zero_iff.mpr (hne t.1 t.2)]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hcont.comp_continuous continuous_subtype_val (fun t => t.2)
      source' := by apply Subtype.ext; simp [γ₀, hyn]
      target' := by apply Subtype.ext; simp [γ₀, hw] }, ?_⟩
    intro t
    change Real.sqrt (2 / 3) < inner ℝ (‖γ₀ t.1‖⁻¹ • γ₀ t.1) w.1
    rw [real_inner_smul_left]
    have h1 := hpos_ip t.1 t.2
    have h2 := hnorm_le t.1 t.2
    have h3 : 0 < ‖γ₀ t.1‖ := norm_pos_iff.mpr (hne t.1 t.2)
    have h4 : 1 ≤ ‖γ₀ t.1‖⁻¹ := by
      rw [one_le_inv₀ h3]; exact h2
    nlinarith
  have hpc : IsPathConnected (cap w) := ⟨w, cap_self_mem w, fun y hy => (hjoin y hy).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma householder (u v : E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ T : E3 ≃ₗᵢ[ℝ] E3, T u = v := by
  by_cases h : v = u
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, h.symm⟩
  · let d : E3 := v - u
    have hd : d ≠ 0 := sub_ne_zero.mpr h
    have hd2 : 0 < ‖d‖ ^ 2 := by positivity
    let f : E3 →ₗ[ℝ] E3 :=
      { toFun := fun x => x - (2 * inner ℝ d x / ‖d‖ ^ 2) • d
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun r x => by
          simp only [real_inner_smul_right, smul_sub, RingHom.id_apply, smul_smul]; congr 2; ring }
    have hinv : ∀ x, f (f x) = x := by
      intro x
      dsimp [f]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have : 2 * (inner ℝ d x - 2 * inner ℝ d x / ‖d‖ ^ 2 * ‖d‖ ^ 2) / ‖d‖ ^ 2 =
          -(2 * inner ℝ d x / ‖d‖ ^ 2) := by
        field_simp [hd2.ne']; ring
      rw [this, neg_smul]; abel
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [f]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm x d]
        field_simp [hd2.ne']; ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let li : E3 ≃ₗᵢ[ℝ] E3 :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
        norm_map' := hnorm }
    refine ⟨li, ?_⟩
    change u - (2 * inner ℝ (v - u) u / ‖v - u‖ ^ 2) • (v - u) = v
    have hnum : 2 * inner ℝ (v - u) u = -‖v - u‖ ^ 2 := by
      rw [norm_sub_sq_real, hu, hv, inner_sub_left, real_inner_self_eq_norm_sq, hu]
      ring
    rw [hnum, neg_div, div_self hd2.ne', neg_one_smul]; abel

private lemma cap_area_eq (w : S2) : area (cap w) = area (cap (eVec 0)) := by
  have he0 : ‖(eVec 0).1‖ = 1 := by simp [(eVec 0).2]
  have hw : ‖w.1‖ = 1 := by simp [w.2]
  obtain ⟨T, hT⟩ := householder (eVec 0).1 w.1 he0 hw
  change (volume : Measure E3).toSphere (cap w) = (volume : Measure E3).toSphere (cap (eVec 0))
  rw [Measure.toSphere_apply' volume (cap_isOpen w).measurableSet,
      Measure.toSphere_apply' volume (cap_isOpen (eVec 0)).measurableSet]
  congr 1
  have himg : T '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap (eVec 0))) =
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap w) := by
    ext x
    constructor
    · rintro ⟨_, ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨r, hr, T y.1, ⟨⟨T y.1, by simp [Metric.mem_sphere, y.2]⟩, ?_, rfl⟩, by simp⟩
      change Real.sqrt (2 / 3) < inner ℝ (T y.1) w.1
      rw [← hT, T.inner_map_map]; exact hy
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨r • T.symm y.1, ⟨r, hr, T.symm y.1,
        ⟨⟨T.symm y.1, by simp [Metric.mem_sphere, y.2]⟩, ?_, rfl⟩, rfl⟩, by simp⟩
      change Real.sqrt (2 / 3) < inner ℝ (T.symm y.1) (eVec 0).1
      rw [← T.inner_map_map, T.apply_symm_apply, hT]; exact hy
  rw [← himg, show T '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap (eVec 0))) =
      T.symm ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap (eVec 0))) from
      Equiv.image_eq_preimage_symm T.toEquiv _]
  exact T.symm.measurePreserving.measure_preimage_emb T.symm.toHomeomorph.measurableEmbedding _

private lemma largeComponents_u : LargeComponents u := by
  have hpos : 0 < area (cap (eVec 0)) :=
    (cap_isOpen (eVec 0)).measure_pos (volume : Measure E3).toSphere ⟨eVec 0, cap_self_mem (eVec 0)⟩
  have hlt : area (cap (eVec 0)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_
    change (volume : Measure E3).toSphere Set.univ < ⊤
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  refine ⟨(area (cap (eVec 0))).toReal, ENNReal.toReal_pos hpos.ne' hlt.ne, ?_⟩
  rw [ENNReal.ofReal_toReal hlt.ne]
  intro R x hx
  let S_R : Set S2 := {y : S2 | u y > u (rot R y)}
  let B : E3 →ₗ[ℝ] E3 := diagMap - R.1.symm.toLinearMap.comp (diagMap.comp R.1.toLinearMap)
  have hB_quad : ∀ y : E3, inner ℝ (B y) y = U y - U (R.1 y) := by
    intro y
    change inner ℝ (diagMap y - R.1.symm (diagMap (R.1 y))) y = U y - U (R.1 y)
    rw [inner_sub_left, inner_diagMap_self, ← R.1.inner_map_map, R.1.apply_symm_apply,
      inner_diagMap_self]
  have hB_sym : B.IsSymmetric := by
    intro y z
    change inner ℝ (diagMap y - R.1.symm (diagMap (R.1 y))) z =
      inner ℝ y (diagMap z - R.1.symm (diagMap (R.1 z)))
    rw [inner_sub_left, inner_sub_right, diagMap_isSymmetric y z]
    congr 1
    calc inner ℝ (R.1.symm (diagMap (R.1 y))) z
        = inner ℝ (diagMap (R.1 y)) (R.1 z) := by
            rw [← R.1.inner_map_map, R.1.apply_symm_apply]
      _ = inner ℝ (R.1 y) (diagMap (R.1 z)) := diagMap_isSymmetric _ _
      _ = inner ℝ y (R.1.symm (diagMap (R.1 z))) := by
            rw [← R.1.symm.inner_map_map, R.1.symm_apply_apply]
  have hn : Module.finrank ℝ E3 = 3 := by simp
  let eb : OrthonormalBasis (Fin 3) ℝ E3 := hB_sym.eigenvectorBasis hn
  let μ : Fin 3 → ℝ := hB_sym.eigenvalues hn
  have htr : μ 0 + μ 1 + μ 2 = 0 := by
    have htrB : LinearMap.trace ℝ E3 B = 0 := by
      change LinearMap.trace ℝ E3 (diagMap - R.1.symm.toLinearMap ∘ₗ diagMap ∘ₗ R.1.toLinearMap) = 0
      rw [map_sub]
      have hconj : LinearMap.trace ℝ E3 (R.1.symm.toLinearMap ∘ₗ diagMap ∘ₗ R.1.toLinearMap) =
          LinearMap.trace ℝ E3 diagMap :=
        LinearMap.trace_conj' diagMap R.1.symm.toLinearEquiv
      rw [hconj, sub_self]
    have htr_ev : LinearMap.trace ℝ E3 B = ∑ i : Fin 3, μ i := by
      rw [LinearMap.trace_eq_matrix_trace ℝ eb.toBasis B, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rw [hB_sym.apply_eigenvectorBasis hn i, real_inner_smul_right,
        real_inner_self_eq_norm_sq, eb.orthonormal.1 i]
      simp [μ]
    rw [htr_ev, Fin.sum_univ_three] at htrB
    exact htrB
  -- Sort indices (i0, i1, i2) so μ i0 ≤ μ i1 ≤ μ i2.
  have hsort : ∃ i0 i1 i2 : Fin 3, i0 ≠ i1 ∧ i1 ≠ i2 ∧ i0 ≠ i2 ∧
      μ i0 ≤ μ i1 ∧ μ i1 ≤ μ i2 ∧ μ i0 + μ i1 + μ i2 = 0 ∧
      (∀ y : E3, inner ℝ (B y) y =
        μ i0 * (inner ℝ y (eb i0)) ^ 2 + μ i1 * (inner ℝ y (eb i1)) ^ 2 +
          μ i2 * (inner ℝ y (eb i2)) ^ 2) ∧
      (∀ y : E3, (inner ℝ y (eb i0)) ^ 2 + (inner ℝ y (eb i1)) ^ 2 +
          (inner ℝ y (eb i2)) ^ 2 = ‖y‖ ^ 2) := by
    have hex : ∀ (a b c : Fin 3), a ≠ b → b ≠ c → a ≠ c →
        (∀ y : E3, inner ℝ (B y) y =
          μ a * (inner ℝ y (eb a)) ^ 2 + μ b * (inner ℝ y (eb b)) ^ 2 +
            μ c * (inner ℝ y (eb c)) ^ 2) ∧
        (∀ y : E3, (inner ℝ y (eb a)) ^ 2 + (inner ℝ y (eb b)) ^ 2 +
            (inner ℝ y (eb c)) ^ 2 = ‖y‖ ^ 2) := by
      intro a b c hab hbc hac
      have hset : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        simp
      constructor
      · intro y
        have hdecomp : y = ∑ i : Fin 3, inner ℝ (eb i) y • eb i := (eb.sum_repr' y).symm
        rw [show inner ℝ (B y) y = inner ℝ (B (∑ i : Fin 3, inner ℝ (eb i) y • eb i)) y by
          congr 2]
        rw [map_sum, sum_inner]
        have hsum : ∑ i : Fin 3, inner ℝ (B (inner ℝ (eb i) y • eb i)) y =
            ∑ i : Fin 3, μ i * (inner ℝ y (eb i)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hB_sym.apply_eigenvectorBasis hn i, real_inner_smul_left,
            real_inner_smul_left]
          change (inner ℝ (eb i) y) * ((μ i) * (inner ℝ (eb i) y)) = μ i * (inner ℝ y (eb i)) ^ 2
          rw [real_inner_comm (eb i) y]; ring
        rw [hsum, ← hset, Finset.sum_insert (by simp [hab, hac]),
            Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        ring
      · intro y
        have hparseval := eb.sum_sq_inner_right y
        rw [← hset, Finset.sum_insert (by simp [hab, hac]),
            Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hparseval
        simpa [real_inner_comm, add_assoc] using hparseval
    by_cases h01 : μ 0 ≤ μ 1
    · by_cases h12 : μ 1 ≤ μ 2
      · obtain ⟨hq, hp⟩ := hex 0 1 2 (by decide) (by decide) (by decide)
        exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12, htr, hq, hp⟩
      · by_cases h02 : μ 0 ≤ μ 2
        · obtain ⟨hq, hp⟩ := hex 0 2 1 (by decide) (by decide) (by decide)
          exact ⟨0, 2, 1, by decide, by decide, by decide, h02, by linarith, by linarith, hq, hp⟩
        · obtain ⟨hq, hp⟩ := hex 2 0 1 (by decide) (by decide) (by decide)
          exact ⟨2, 0, 1, by decide, by decide, by decide, by linarith, h01, by linarith, hq, hp⟩
    · by_cases h02 : μ 0 ≤ μ 2
      · obtain ⟨hq, hp⟩ := hex 1 0 2 (by decide) (by decide) (by decide)
        exact ⟨1, 0, 2, by decide, by decide, by decide, by linarith, h02, by linarith, hq, hp⟩
      · by_cases h12 : μ 1 ≤ μ 2
        · obtain ⟨hq, hp⟩ := hex 1 2 0 (by decide) (by decide) (by decide)
          exact ⟨1, 2, 0, by decide, by decide, by decide, h12, by linarith, by linarith, hq, hp⟩
        · obtain ⟨hq, hp⟩ := hex 2 1 0 (by decide) (by decide) (by decide)
          exact ⟨2, 1, 0, by decide, by decide, by decide, by linarith, by linarith, by linarith, hq, hp⟩
  obtain ⟨i0, i1, i2, h01, h12, h02, hμ01, hμ12, hμsum, hquad, hpars⟩ := hsort
  have hQx : 0 < inner ℝ (B x.1) x.1 := by rw [hB_quad]; exact sub_pos.mpr hx
  have hμ2_pos : 0 < μ i2 := by
    by_contra hle; push Not at hle
    have := hquad x.1
    nlinarith [sq_nonneg (inner ℝ x.1 (eb i0)), sq_nonneg (inner ℝ x.1 (eb i1)),
      sq_nonneg (inner ℝ x.1 (eb i2))]
  let sgn : ℝ := if 0 ≤ inner ℝ x.1 (eb i2) then 1 else -1
  let w : S2 := ⟨sgn • eb i2, by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, eb.orthonormal.1 i2,
      mul_one]
    dsimp [sgn]; split_ifs <;> norm_num⟩
  have hxc_nonneg : 0 ≤ inner ℝ x.1 w.1 := by
    change 0 ≤ inner ℝ x.1 (sgn • eb i2)
    rw [real_inner_smul_right]
    dsimp [sgn]; split_ifs with h <;> linarith
  -- Cap around w is contained in S_R.
  have hcap_sub : cap w ⊆ S_R := by
    intro y hy
    change Real.sqrt (2 / 3) < inner ℝ y.1 w.1 at hy
    have hsq_c2 : 2 / 3 < (inner ℝ y.1 (eb i2)) ^ 2 := by
      have h1 : (Real.sqrt (2 / 3)) ^ 2 < (inner ℝ y.1 w.1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 / 3)]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)] at h1
      have h2 : (inner ℝ y.1 w.1) ^ 2 = (inner ℝ y.1 (eb i2)) ^ 2 := by
        change (inner ℝ y.1 (sgn • eb i2)) ^ 2 = _
        rw [real_inner_smul_right]; dsimp [sgn]; split_ifs <;> ring
      linarith
    have hnorm_y : ‖y.1‖ = 1 := by simpa [Metric.mem_sphere] using y.2
    have hpy := hpars y.1; rw [hnorm_y] at hpy
    have hQy := hquad y.1
    have hQpos : 0 < inner ℝ (B y.1) y.1 := by
      nlinarith [sq_nonneg (inner ℝ y.1 (eb i0)), sq_nonneg (inner ℝ y.1 (eb i1))]
    rw [hB_quad] at hQpos
    show U (R.1 y.1) < U y.1
    linarith
  -- x is joined to w inside S_R by normalized straight segment.
  have hjoined : JoinedIn S_R x w := by
    have hxn : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere] using x.2
    have hwn : ‖w.1‖ = 1 := by simpa [Metric.mem_sphere] using w.2
    let γ₀ : ℝ → E3 := fun t => (1 - t) • x.1 + t • w.1
    have hQ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < inner ℝ (B (γ₀ t)) (γ₀ t) := by
      intro t ht
      have hip_w : ∀ k : Fin 3, inner ℝ w.1 (eb k) = if k = i2 then sgn else 0 := by
        intro k
        change inner ℝ (sgn • eb i2) (eb k) = _
        rw [real_inner_smul_left]
        by_cases h : k = i2
        · subst h; simp [real_inner_self_eq_norm_sq, eb.orthonormal.1]
        · rw [if_neg h, eb.orthonormal.2 (Ne.symm h), mul_zero]
      have hc0 : inner ℝ (γ₀ t) (eb i0) = (1 - t) * inner ℝ x.1 (eb i0) := by
        simp [γ₀, inner_add_left, real_inner_smul_left, hip_w i0, h02]
      have hc1 : inner ℝ (γ₀ t) (eb i1) = (1 - t) * inner ℝ x.1 (eb i1) := by
        simp [γ₀, inner_add_left, real_inner_smul_left, hip_w i1, h12]
      have hc2 : inner ℝ (γ₀ t) (eb i2) = (1 - t) * inner ℝ x.1 (eb i2) + t * sgn := by
        simp [γ₀, inner_add_left, real_inner_smul_left, hip_w i2]
      have hterm : inner ℝ (B (γ₀ t)) (γ₀ t) =
          (1 - t) ^ 2 * inner ℝ (B x.1) x.1 +
            μ i2 * (2 * t * (1 - t) * inner ℝ x.1 w.1 + t ^ 2) := by
        rw [hquad (γ₀ t), hquad x.1, hc0, hc1, hc2]
        have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        have hsgn_ip : inner ℝ x.1 (eb i2) * sgn = inner ℝ x.1 w.1 := by
          change _ = inner ℝ x.1 (sgn • eb i2)
          rw [real_inner_smul_right]; ring
        linear_combination (μ i2 * t ^ 2) * hsgn2 + (2 * μ i2 * t * (1 - t)) * hsgn_ip
      rw [hterm]
      by_cases ht1 : t = 1
      · subst ht1; simp [hμ2_pos]
      · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
        have h1 : 0 < (1 - t) ^ 2 * inner ℝ (B x.1) x.1 := by positivity
        have h2 : 0 ≤ μ i2 * (2 * t * (1 - t) * inner ℝ x.1 w.1 + t ^ 2) := by
          have : 0 ≤ 2 * t * (1 - t) * inner ℝ x.1 w.1 := by
            apply mul_nonneg
            · apply mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
            · exact hxc_nonneg
          nlinarith [sq_nonneg t]
        linarith
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₀ t ≠ 0 := by
      intro t ht h0
      have := hQ_pos t ht
      rw [h0, map_zero, inner_zero_left] at this
      exact lt_irrefl 0 this
    have hcont : ContinuousOn (fun t => ‖γ₀ t‖⁻¹ • γ₀ t) (Set.Icc 0 1) := by
      have hγ : Continuous γ₀ := by fun_prop
      exact (hγ.norm.continuousOn.inv₀ fun t ht => norm_ne_zero_iff.mpr (hne t ht)).smul hγ.continuousOn
    refine ⟨{
      toFun := fun t => ⟨‖γ₀ t.1‖⁻¹ • γ₀ t.1, by
        simp [norm_smul, norm_ne_zero_iff.mpr (hne t.1 t.2)]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hcont.comp_continuous continuous_subtype_val (fun t => t.2)
      source' := by apply Subtype.ext; simp [γ₀, hxn]
      target' := by apply Subtype.ext; simp [γ₀, hwn] }, ?_⟩
    intro t
    have hsc : inner ℝ (B (‖γ₀ t.1‖⁻¹ • γ₀ t.1)) (‖γ₀ t.1‖⁻¹ • γ₀ t.1) =
        (‖γ₀ t.1‖⁻¹) ^ 2 * inner ℝ (B (γ₀ t.1)) (γ₀ t.1) := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hpos_t : 0 < inner ℝ (B (‖γ₀ t.1‖⁻¹ • γ₀ t.1)) (‖γ₀ t.1‖⁻¹ • γ₀ t.1) := by
      rw [hsc]
      have hnr : 0 < ‖γ₀ t.1‖ := norm_pos_iff.mpr (hne t.1 t.2)
      exact mul_pos (by positivity) (hQ_pos t.1 t.2)
    rw [hB_quad] at hpos_t
    show U (R.1 (‖γ₀ t.1‖⁻¹ • γ₀ t.1)) < U (‖γ₀ t.1‖⁻¹ • γ₀ t.1)
    linarith
  have hw_comp : w ∈ connectedComponentIn S_R x := by
    obtain ⟨γ, hγ⟩ := hjoined
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ (by rintro _ ⟨t, rfl⟩; exact hγ t) ⟨1, γ.target⟩
  have hcap_comp : cap w ⊆ connectedComponentIn S_R x := by
    have hsub : cap w ⊆ connectedComponentIn S_R w :=
      (cap_isPreconnected w).subset_connectedComponentIn (cap_self_mem w) hcap_sub
    have heq_comp : connectedComponentIn S_R w = connectedComponentIn S_R x :=
      (connectedComponentIn_eq hw_comp).symm
    rwa [← heq_comp]
  calc area (cap (eVec 0))
      = area (cap w) := (cap_area_eq w).symm
    _ ≤ area (connectedComponentIn S_R x) := measure_mono hcap_comp

end OMA.Mo181824C2

open OMA.S_mo_181824_c2 OMA.Mo181824C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181824_c2.main) := fun h =>
  not_axiallySymmetric_u (h u u_smooth largeComponents_u)

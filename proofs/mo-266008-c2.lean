import OMAStatements.S_mo_266008_c2

namespace OMA.P_mo_266008_c2

open OMA.S_mo_266008_c2
open Filter Topology

lemma mem_primesUpTo {K : ℝ} {p : ℕ} :
    p ∈ primesUpTo K ↔ p.Prime ∧ (p : ℝ) < K + 1 := by
  simp [primesUpTo, Nat.lt_ceil, and_comm]

lemma two_mem_primesUpTo {K : ℝ} (hK : 1 < K) : 2 ∈ primesUpTo K := by
  rw [mem_primesUpTo]
  exact ⟨Nat.prime_two, by norm_num; linarith⟩

lemma primesUpTo_subset {K M : ℝ} (hKM : K ≤ M) : primesUpTo K ⊆ primesUpTo M := by
  intro p hp
  rw [mem_primesUpTo] at hp ⊢
  exact ⟨hp.1, by linarith⟩

lemma primesUpTo_one : primesUpTo 1 = ∅ := by
  ext p
  rw [mem_primesUpTo]
  simp only [Finset.notMem_empty, iff_false, not_and, not_lt]
  intro hp
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  linarith

noncomputable def levelFun (K : ℝ) : ℝ :=
  ∏ p ∈ primesUpTo K, K / ((p : ℝ) - 1)

lemma levelFun_eq_prod_max {K M : ℝ} (hKM : K ≤ M) :
    levelFun K = ∏ p ∈ primesUpTo M, max 1 (K / ((p : ℝ) - 1)) := by
  unfold levelFun
  have h1 : ∏ p ∈ primesUpTo K, K / ((p : ℝ) - 1) =
      ∏ p ∈ primesUpTo K, max 1 (K / ((p : ℝ) - 1)) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [mem_primesUpTo] at hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hge : 1 ≤ K / ((p : ℝ) - 1) := by
      rw [one_le_div hp1]; linarith
    exact (max_eq_right hge).symm
  rw [h1]
  refine Finset.prod_subset (primesUpTo_subset hKM) fun p hp hnp => ?_
  rw [mem_primesUpTo] at hp hnp
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hle : K ≤ (p : ℝ) - 1 := by
    have : ¬ (p : ℝ) < K + 1 := fun h => hnp ⟨hp.1, h⟩
    linarith
  have hdiv : K / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hp1]; exact hle
  exact max_eq_left hdiv

lemma levelFun_one : levelFun 1 = 1 := by
  simp [levelFun, primesUpTo_one]

lemma le_levelFun {Y : ℝ} (hY : 1 < Y) : Y ≤ levelFun Y := by
  unfold levelFun
  have h2mem : (2 : ℕ) ∈ primesUpTo Y := two_mem_primesUpTo hY
  rw [← Finset.prod_erase_mul _ _ h2mem]
  have hval : Y / (((2 : ℕ) : ℝ) - 1) = Y := by norm_num
  rw [hval]
  have hrest : 1 ≤ ∏ p ∈ (primesUpTo Y).erase 2, Y / ((p : ℝ) - 1) := by
    apply Finset.one_le_prod
    intro p hp
    have hpm := Finset.mem_of_mem_erase hp
    rw [mem_primesUpTo] at hpm
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpm.1.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [one_le_div hp1]; linarith
  nlinarith

lemma continuousOn_levelFun (M : ℝ) : ContinuousOn levelFun (Set.Icc 1 M) := by
  have hcont : Continuous (fun K : ℝ => ∏ p ∈ primesUpTo M, max 1 (K / ((p : ℝ) - 1))) :=
    continuous_finsetProd _ fun p _ =>
      continuous_const.max (continuous_id.div_const _)
  exact hcont.continuousOn.congr fun K hK => levelFun_eq_prod_max hK.2

lemma strictMonoOn_levelFun : StrictMonoOn levelFun (Set.Ici 1) := by
  intro a ha b hb hab
  let M : ℝ := max b 2
  have haM : a ≤ M := le_trans hab.le (le_max_left b 2)
  have hbM : b ≤ M := le_max_left b 2
  rw [levelFun_eq_prod_max haM, levelFun_eq_prod_max hbM]
  have h2M : (2 : ℕ) ∈ primesUpTo M :=
    two_mem_primesUpTo (lt_of_lt_of_le (by norm_num) (le_max_right b 2))
  apply Finset.prod_lt_prod
  · intro p _
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · intro p hp
    rw [mem_primesUpTo] at hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact max_le_max_left 1 (div_le_div_of_nonneg_right hab.le hp1.le)
  · refine ⟨2, h2M, ?_⟩
    have ha1 : (1 : ℝ) ≤ a := ha
    have hda : a / (((2 : ℕ) : ℝ) - 1) = a := by norm_num
    have hdb : b / (((2 : ℕ) : ℝ) - 1) = b := by norm_num
    rw [hda, hdb, max_eq_right ha1, max_eq_right (le_trans ha1 hab.le)]
    exact hab

lemma existsUnique_isLevel {Y : ℝ} (hY : 1 < Y) : ∃! K : ℝ, IsLevel Y K := by
  have hivt := intermediate_value_Icc hY.le (continuousOn_levelFun Y)
  have hmem : Y ∈ Set.Icc (levelFun 1) (levelFun Y) := by
    rw [levelFun_one]
    exact ⟨hY.le, le_levelFun hY⟩
  obtain ⟨K, hKIcc, hKY⟩ := hivt hmem
  have hKgt : 1 < K := by
    rcases eq_or_lt_of_le hKIcc.1 with rfl | hlt
    · rw [levelFun_one] at hKY; linarith
    · exact hlt
  refine ⟨K, ⟨hKgt, hKY⟩, ?_⟩
  intro K' hK'
  exact strictMonoOn_levelFun.injOn (le_of_lt hK'.1) (le_of_lt hKgt) (hK'.2.trans hKY.symm)

/-! ## Log-exp bridge for products of terms ≥ 1 -/

lemma hasProd_of_hasSum_log {ι : Type*} {u : ι → ℝ} {s : ℝ}
    (hu : ∀ i, 0 < u i) (hs : HasSum (fun i => Real.log (u i)) s) :
    HasProd u (Real.exp s) := by
  rw [HasProd]
  have h1 : Tendsto (fun t : Finset ι => Real.exp (∑ i ∈ t, Real.log (u i))) atTop (𝓝 (Real.exp s)) :=
    (Real.continuous_exp.tendsto s).comp hs
  refine h1.congr fun t => ?_
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Real.exp_log (hu i)

lemma hasSum_log_of_hasProd {ι : Type*} {u : ι → ℝ} {P : ℝ}
    (hu : ∀ i, 0 < u i) (hP : P ≠ 0) (hp : HasProd u P) :
    HasSum (fun i => Real.log (u i)) (Real.log P) := by
  rw [HasSum]
  have h1 : Tendsto (fun t : Finset ι => Real.log (∏ i ∈ t, u i)) atTop (𝓝 (Real.log P)) :=
    (Real.continuousAt_log hP).tendsto.comp hp
  refine h1.congr fun t => ?_
  exact Real.log_prod fun i _ => (hu i).ne'

lemma one_le_tprod_of_one_le {ι : Type*} {u : ι → ℝ}
    (hu : ∀ i, 1 ≤ u i) (hm : Multipliable u) : 1 ≤ ∏' i, u i := by
  have hp : HasProd u (∏' i, u i) := hm.hasProd
  exact ge_of_tendsto' hp fun t => Finset.one_le_prod fun i _ => hu i

lemma multipliable_iff_summable_log {ι : Type*} {u : ι → ℝ}
    (hu : ∀ i, 1 ≤ u i) :
    Multipliable u ↔ Summable (fun i => Real.log (u i)) := by
  constructor
  · intro hm
    have hP : 1 ≤ ∏' i, u i := one_le_tprod_of_one_le hu hm
    exact ⟨_, hasSum_log_of_hasProd (fun i => lt_of_lt_of_le zero_lt_one (hu i)) (by linarith) hm.hasProd⟩
  · intro hs
    exact ⟨_, hasProd_of_hasSum_log (fun i => lt_of_lt_of_le zero_lt_one (hu i)) hs.hasSum⟩

lemma tprod_eq_exp_tsum_log {ι : Type*} {u : ι → ℝ}
    (hu : ∀ i, 1 ≤ u i) (hs : Summable (fun i => Real.log (u i))) :
    ∏' i, u i = Real.exp (∑' i, Real.log (u i)) :=
  (hasProd_of_hasSum_log (fun i => lt_of_lt_of_le zero_lt_one (hu i)) hs.hasSum).tprod_eq

lemma tsum_log_eq_log_tprod {ι : Type*} {u : ι → ℝ}
    (hu : ∀ i, 1 ≤ u i) (hm : Multipliable u) :
    ∑' i, Real.log (u i) = Real.log (∏' i, u i) := by
  have hP : 1 ≤ ∏' i, u i := one_le_tprod_of_one_le hu hm
  exact (hasSum_log_of_hasProd (fun i => lt_of_lt_of_le zero_lt_one (hu i)) (by linarith) hm.hasProd).tsum_eq

/-! ## Log-variable substitution and 1-variable KKT lemma -/

lemma one_le_inv_one_sub {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) : 1 ≤ (1 - y)⁻¹ := by
  have hpos : 0 < 1 - y := by linarith [hy.2]
  rw [one_le_inv₀ hpos]
  linarith [hy.1]

lemma one_le_factor {f : Nat.Primes → ℝ} (hf : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1) (p : Nat.Primes) :
    1 ≤ factor f p := by
  unfold factor
  have hp : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
  have hpinv : 0 ≤ ((p : ℕ) : ℝ)⁻¹ ∧ ((p : ℕ) : ℝ)⁻¹ ≤ 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ hp⟩
  have hmem : f p * ((p : ℕ) : ℝ)⁻¹ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg (hf p).1 hpinv.1, lt_of_le_of_lt (mul_le_of_le_one_right (hf p).1 hpinv.2) (hf p).2⟩
  exact one_le_inv_one_sub hmem

lemma factor_le_inv_one_sub {f : Nat.Primes → ℝ} (hf : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1)
    (p : Nat.Primes) : factor f p ≤ (1 - f p)⁻¹ := by
  unfold factor
  have hp : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
  have hpinv : ((p : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hpos : 0 < 1 - f p := by linarith [(hf p).2]
  apply inv_anti₀ hpos
  have := mul_le_of_le_one_right (hf p).1 hpinv
  linarith

noncomputable def gFun (p x : ℝ) : ℝ :=
  Real.log p - Real.log (p - 1 + Real.exp (-x))

noncomputable def hFun (K p x : ℝ) : ℝ :=
  gFun p x - x / (K + 1)

lemma log_factor_eq_gFun {f : Nat.Primes → ℝ} (hf : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1)
    (p : Nat.Primes) :
    Real.log (factor f p) = gFun ((p : ℕ) : ℝ) (-Real.log (1 - f p)) := by
  unfold factor gFun
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hp1 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
  have h1f : 0 < 1 - f p := by linarith [(hf p).2]
  have hexp : Real.exp (-(-Real.log (1 - f p))) = 1 - f p := by
    rw [neg_neg, Real.exp_log h1f]
  rw [hexp]
  have hden : 0 < ((p : ℕ) : ℝ) - 1 + (1 - f p) := by linarith
  have hsub : ((p : ℕ) : ℝ) - f p ≠ 0 := by linarith
  have heq : (1 - f p * ((p : ℕ) : ℝ)⁻¹)⁻¹ = ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1 + (1 - f p)) := by
    field_simp [hp0.ne', hden.ne', hsub]
    ring
  rw [heq, Real.log_div hp0.ne' hden.ne']

lemma hasDerivAt_hFun {K p x : ℝ} (hp : 2 ≤ p) :
    HasDerivAt (hFun K p) (1 / ((p - 1) * Real.exp x + 1) - 1 / (K + 1)) x := by
  have hp1 : 0 < p - 1 := by linarith
  have hd_pos : 0 < p - 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
    have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have heq : Real.exp (-x) * -1 = -Real.exp (-x) := by ring
    rwa [heq] at this
  have h2 : HasDerivAt (fun t => p - 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    have := (hasDerivAt_const x (p - 1)).add h1
    change HasDerivAt (fun t => p - 1 + Real.exp (-t)) (0 + -Real.exp (-x)) x at this
    rwa [zero_add] at this
  have h3 : HasDerivAt (fun t => Real.log (p - 1 + Real.exp (-t)))
      ((-Real.exp (-x)) / (p - 1 + Real.exp (-x))) x := h2.log hd_pos.ne'
  have h4 : HasDerivAt (gFun p) (Real.exp (-x) / (p - 1 + Real.exp (-x))) x := by
    have := (hasDerivAt_const x (Real.log p)).sub h3
    change HasDerivAt (gFun p) (0 - (-Real.exp (-x)) / (p - 1 + Real.exp (-x))) x at this
    have heq : 0 - (-Real.exp (-x)) / (p - 1 + Real.exp (-x)) =
        Real.exp (-x) / (p - 1 + Real.exp (-x)) := by ring
    rwa [heq] at this
  have h5 : HasDerivAt (fun t => t / (K + 1)) (1 / (K + 1)) x :=
    (hasDerivAt_id x).div_const (K + 1)
  have h6 : HasDerivAt (hFun K p) (Real.exp (-x) / (p - 1 + Real.exp (-x)) - 1 / (K + 1)) x :=
    h4.sub h5
  have hden1 : 0 < (p - 1) * Real.exp x + 1 := by positivity
  have hfrac : Real.exp (-x) / (p - 1 + Real.exp (-x)) = 1 / ((p - 1) * Real.exp x + 1) := by
    rw [div_eq_div_iff hd_pos.ne' hden1.ne', one_mul]
    have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [hx]
  rwa [hfrac] at h6

lemma kkt_ineq_lt {K p x : ℝ} (hK : 1 < K) (hp : 2 ≤ p) (hlt : p < K + 1) (hx : 0 ≤ x) :
    hFun K p x ≤ hFun K p (Real.log (K / (p - 1))) ∧
    (hFun K p x = hFun K p (Real.log (K / (p - 1))) → x = Real.log (K / (p - 1))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hK1 : 0 < K + 1 := by linarith
  have hratio : 1 < K / (p - 1) := by rw [one_lt_div hp1]; linarith
  let x0 : ℝ := Real.log (K / (p - 1))
  have hx0_pos : 0 < x0 := Real.log_pos hratio
  have hexp0 : Real.exp x0 = K / (p - 1) := Real.exp_log (by linarith)
  have hcont : Continuous (hFun K p) := by
    unfold hFun gFun
    refine (continuous_const.sub ?_).sub (continuous_id.div_const _)
    exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log fun t => by
      change p - 1 + Real.exp (-t) ≠ 0
      linarith [Real.exp_pos (-t)]
  have hmono : StrictMonoOn (hFun K p) (Set.Icc 0 x0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x0) hcont.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_hFun hp).deriv]
    have hd : 0 < (p - 1) * Real.exp t + 1 := by positivity
    rw [sub_pos, one_div_lt_one_div hK1 hd]
    have : Real.exp t < K / (p - 1) := by rw [← hexp0]; exact Real.exp_lt_exp.mpr ht.2
    have := (lt_div_iff₀ hp1).mp this
    linarith
  have hanti : StrictAntiOn (hFun K p) (Set.Ici x0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici x0) hcont.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_hFun hp).deriv]
    have hd : 0 < (p - 1) * Real.exp t + 1 := by positivity
    rw [sub_neg, one_div_lt_one_div hd hK1]
    have : K / (p - 1) < Real.exp t := by rw [← hexp0]; exact Real.exp_lt_exp.mpr ht
    have := (div_lt_iff₀ hp1).mp this
    linarith
  rcases lt_trichotomy x x0 with hlt_x | heq_x | hgt_x
  · have := hmono ⟨hx, hlt_x.le⟩ ⟨hx0_pos.le, le_rfl⟩ hlt_x
    exact ⟨this.le, fun h => (this.ne h).elim⟩
  · subst heq_x
    exact ⟨le_rfl, fun _ => rfl⟩
  · have := hanti (le_refl x0) hgt_x.le hgt_x
    exact ⟨this.le, fun h => (this.ne h).elim⟩

lemma kkt_ineq_ge {K p x : ℝ} (hK : 1 < K) (hp : 2 ≤ p) (hge : K + 1 ≤ p) (hx : 0 ≤ x) :
    hFun K p x ≤ hFun K p 0 ∧ (hFun K p x = hFun K p 0 → x = 0) := by
  have hp1 : 0 < p - 1 := by linarith
  have hK1 : 0 < K + 1 := by linarith
  have hcont : Continuous (hFun K p) := by
    unfold hFun gFun
    refine (continuous_const.sub ?_).sub (continuous_id.div_const _)
    exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log fun t => by
      change p - 1 + Real.exp (-t) ≠ 0
      linarith [Real.exp_pos (-t)]
  have hanti : StrictAntiOn (hFun K p) (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0) hcont.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_hFun hp).deriv]
    have hd : 0 < (p - 1) * Real.exp t + 1 := by positivity
    rw [sub_neg, one_div_lt_one_div hd hK1]
    have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    nlinarith
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact ⟨le_rfl, fun _ => rfl⟩
  · have := hanti (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hpos.le hpos
    exact ⟨this.le, fun h => (this.ne h).elim⟩

/-! ## Properties of `optimal K` -/

lemma optimal_mem_Ico {K : ℝ} (hK : 1 < K) (p : Nat.Primes) :
    optimal K p ∈ Set.Ico (0 : ℝ) 1 := by
  unfold optimal
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hK0 : 0 < K := by linarith
    constructor
    · rw [sub_nonneg, div_le_one hK0]; linarith
    · have : 0 < (((p : ℕ) : ℝ) - 1) / K := div_pos (by linarith) hK0
      linarith
  · simp

lemma optimal_mem_Ioo_of_mem {K : ℝ} (hK : 1 < K) {p : Nat.Primes} (hp : (p : ℕ) ∈ primesUpTo K) :
    optimal K p ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_primesUpTo] at hp
  unfold optimal
  rw [if_pos hp.2]
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have hK0 : 0 < K := by linarith
  constructor
  · rw [sub_pos, div_lt_one hK0]; linarith
  · have : 0 < (((p : ℕ) : ℝ) - 1) / K := div_pos (by linarith) hK0
    linarith

lemma log_inv_one_sub_optimal {K : ℝ} (hK : 1 < K) (p : Nat.Primes) :
    -Real.log (1 - optimal K p) =
      if ((p : ℕ) : ℝ) < K + 1 then Real.log (K / (((p : ℕ) : ℝ) - 1)) else 0 := by
  unfold optimal
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp1 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
    have hK0 : 0 < K := by linarith
    have heq : 1 - (1 - (((p : ℕ) : ℝ) - 1) / K) = (((p : ℕ) : ℝ) - 1) / K := by ring
    rw [heq, ← Real.log_inv, inv_div]
  · simp

lemma inv_one_sub_optimal {K : ℝ} (_hK : 1 < K) (p : Nat.Primes) :
    (1 - optimal K p)⁻¹ =
      if ((p : ℕ) : ℝ) < K + 1 then K / (((p : ℕ) : ℝ) - 1) else 1 := by
  unfold optimal
  split_ifs with hp
  · have hsub : 1 - (1 - (((p : ℕ) : ℝ) - 1) / K) = (((p : ℕ) : ℝ) - 1) / K := by ring
    rw [hsub, inv_div]
  · simp

lemma factor_optimal {K : ℝ} (hK : 1 < K) (p : Nat.Primes) :
    factor (optimal K) p =
      if ((p : ℕ) : ℝ) < K + 1 then (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) * (K / (K + 1)) else 1 := by
  unfold factor optimal
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hp1 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
    have hK0 : 0 < K := by linarith
    have hK1 : 0 < K + 1 := by linarith
    have hden : 1 - (1 - (((p : ℕ) : ℝ) - 1) / K) * ((p : ℕ) : ℝ)⁻¹ =
        ((((p : ℕ) : ℝ) - 1) / ((p : ℕ) : ℝ)) * ((K + 1) / K) := by
      field_simp [hp0.ne', hK0.ne']
      ring
    rw [hden]
    field_simp [hp0.ne', hp1.ne', hK0.ne', hK1.ne']
  · simp

lemma sum_primesUpTo_subtype (K : ℝ) (F : ℕ → ℝ) :
    ∑ p ∈ ((primesUpTo K).subtype Nat.Prime : Finset Nat.Primes), F (p : ℕ) =
      ∑ p ∈ primesUpTo K, F p :=
  Finset.sum_bij (fun p _ => (p : ℕ))
    (fun _ hp => Finset.mem_subtype.mp hp)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun p hp => ⟨⟨p, (mem_primesUpTo.mp hp).1⟩, Finset.mem_subtype.mpr hp, rfl⟩)
    (fun _ _ => rfl)

lemma prod_primesUpTo_subtype (K : ℝ) (F : ℕ → ℝ) :
    ∏ p ∈ ((primesUpTo K).subtype Nat.Prime : Finset Nat.Primes), F (p : ℕ) =
      ∏ p ∈ primesUpTo K, F p :=
  Finset.prod_bij (fun p _ => (p : ℕ))
    (fun _ hp => Finset.mem_subtype.mp hp)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun p hp => ⟨⟨p, (mem_primesUpTo.mp hp).1⟩, Finset.mem_subtype.mpr hp, rfl⟩)
    (fun _ _ => rfl)

lemma hasProd_inv_one_sub_optimal {Y K : ℝ} (hL : IsLevel Y K) :
    HasProd (fun p : Nat.Primes => (1 - optimal K p)⁻¹) Y := by
  let S : Finset Nat.Primes := (primesUpTo K).subtype Nat.Prime
  have hfin : HasProd (fun p : Nat.Primes => (1 - optimal K p)⁻¹)
      (∏ p ∈ S, (1 - optimal K p)⁻¹) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    have hnot : ¬ ((p : ℕ) : ℝ) < K + 1 := fun h =>
      hp (Finset.mem_subtype.mpr (mem_primesUpTo.mpr ⟨p.2, h⟩))
    rw [inv_one_sub_optimal hL.1 p, if_neg hnot]
  have heq : ∏ p ∈ S, (1 - optimal K p)⁻¹ = Y := by
    calc ∏ p ∈ S, (1 - optimal K p)⁻¹
        = ∏ p ∈ S, K / (((p : ℕ) : ℝ) - 1) := by
            apply Finset.prod_congr rfl
            intro p hp
            have hpm : (p : ℕ) ∈ primesUpTo K := Finset.mem_subtype.mp hp
            rw [inv_one_sub_optimal hL.1 p, if_pos (mem_primesUpTo.mp hpm).2]
      _ = ∏ p ∈ primesUpTo K, K / ((p : ℝ) - 1) := prod_primesUpTo_subtype K (fun n => K / ((n : ℝ) - 1))
      _ = Y := hL.2
  rw [heq] at hfin
  exact hfin

lemma hasProd_factor_optimal {Y K : ℝ} (hL : IsLevel Y K) :
    HasProd (factor (optimal K)) (maxValue K) := by
  let S : Finset Nat.Primes := (primesUpTo K).subtype Nat.Prime
  have hfin : HasProd (factor (optimal K))
      (∏ p ∈ S, factor (optimal K) p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    have hnot : ¬ ((p : ℕ) : ℝ) < K + 1 := fun h =>
      hp (Finset.mem_subtype.mpr (mem_primesUpTo.mpr ⟨p.2, h⟩))
    rw [factor_optimal hL.1 p, if_neg hnot]
  have heq : ∏ p ∈ S, factor (optimal K) p = maxValue K := by
    calc ∏ p ∈ S, factor (optimal K) p
        = ∏ p ∈ S, (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) * (K / (K + 1)) := by
            apply Finset.prod_congr rfl
            intro p hp
            have hpm : (p : ℕ) ∈ primesUpTo K := Finset.mem_subtype.mp hp
            rw [factor_optimal hL.1 p, if_pos (mem_primesUpTo.mp hpm).2]
      _ = ∏ p ∈ primesUpTo K, ((p : ℝ) / ((p : ℝ) - 1)) * (K / (K + 1)) :=
            prod_primesUpTo_subtype K (fun n => ((n : ℝ) / ((n : ℝ) - 1)) * (K / (K + 1)))
      _ = maxValue K := rfl
  rw [heq] at hfin
  exact hfin

lemma maxValue_pos {K : ℝ} (hK : 1 < K) : 0 < maxValue K := by
  unfold maxValue
  apply Finset.prod_pos
  intro p hp
  rw [mem_primesUpTo] at hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < K + 1 := by linarith
  positivity

/-! ## Global optimality and uniqueness on `[0, 1)` -/

lemma optimal_global_max {Y K : ℝ} (_hY : 1 < Y) (hL : IsLevel Y K)
    (f : Nat.Primes → ℝ) (hf : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1) (hfeas : Feasible Y f) :
    Multipliable (factor f) ∧ ∏' p, factor f p ≤ maxValue K ∧
    (∏' p, factor f p = maxValue K → f = optimal K) := by
  let x : Nat.Primes → ℝ := fun p => -Real.log (1 - f p)
  let x0 : Nat.Primes → ℝ := fun p => -Real.log (1 - optimal K p)
  let g : Nat.Primes → ℝ := fun p => Real.log (factor f p)
  let g0 : Nat.Primes → ℝ := fun p => Real.log (factor (optimal K) p)
  have hx_nonneg : ∀ p, 0 ≤ x p := fun p => by
    have h1 := one_le_inv_one_sub (hf p)
    have : Real.log (1 - f p)⁻¹ = x p := by simp [x]
    rw [← this]
    exact Real.log_nonneg h1
  have hlog_inv : ∀ p, Real.log (1 - f p)⁻¹ = x p := fun p => by simp [x]
  have hsum_x : Summable x := by
    have := (multipliable_iff_summable_log (fun p => one_le_inv_one_sub (hf p))).mp hfeas.1
    simpa [hlog_inv] using this
  have htsum_x_le : ∑' p, x p ≤ Real.log Y := by
    have h1 := tsum_log_eq_log_tprod (fun p => one_le_inv_one_sub (hf p)) hfeas.1
    have h1' : ∑' p, x p = Real.log (∏' p, (1 - f p)⁻¹) := by simpa [hlog_inv] using h1
    rw [h1']
    have hpos : 0 < ∏' p, (1 - f p)⁻¹ :=
      lt_of_lt_of_le zero_lt_one (one_le_tprod_of_one_le (fun p => one_le_inv_one_sub (hf p)) hfeas.1)
    exact Real.log_le_log hpos hfeas.2
  have hsum_g : Summable g := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsum_x
    · intro p; exact Real.log_nonneg (one_le_factor hf p)
    · intro p
      rw [← hlog_inv p]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_factor hf p)) (factor_le_inv_one_sub hf p)
  have hm_factor : Multipliable (factor f) :=
    (multipliable_iff_summable_log (fun p => one_le_factor hf p)).mpr hsum_g
  have hopt_inv := hasProd_inv_one_sub_optimal hL
  have hopt_fac := hasProd_factor_optimal hL
  have hsum_x0 : Summable x0 := by
    have := (multipliable_iff_summable_log (fun p => one_le_inv_one_sub (optimal_mem_Ico hL.1 p))).mp
      hopt_inv.multipliable
    simpa [x0] using this
  have htsum_x0 : ∑' p, x0 p = Real.log Y := by
    have h1 := tsum_log_eq_log_tprod (fun p => one_le_inv_one_sub (optimal_mem_Ico hL.1 p))
      hopt_inv.multipliable
    rw [hopt_inv.tprod_eq] at h1
    simpa [x0] using h1
  have hsum_g0 : Summable g0 :=
    (multipliable_iff_summable_log (fun p => one_le_factor (optimal_mem_Ico hL.1) p)).mp
      hopt_fac.multipliable
  have htsum_g0 : ∑' p, g0 p = Real.log (maxValue K) := by
    have h1 := tsum_log_eq_log_tprod (fun p => one_le_factor (optimal_mem_Ico hL.1) p)
      hopt_fac.multipliable
    rw [hopt_fac.tprod_eq] at h1
    exact h1
  let d : Nat.Primes → ℝ := fun p => hFun K ((p : ℕ) : ℝ) (x0 p) - hFun K ((p : ℕ) : ℝ) (x p)
  have hd_eq : ∀ p, d p = (g0 p - g p) - (x0 p - x p) / (K + 1) := fun p => by
    simp only [d, hFun, g0, g, log_factor_eq_gFun hf p, log_factor_eq_gFun (optimal_mem_Ico hL.1) p]
    ring
  have hd_nonneg_eq : ∀ p, 0 ≤ d p ∧ (d p = 0 → x p = x0 p) := fun p => by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    simp only [d, x0, log_inv_one_sub_optimal hL.1 p]
    by_cases hp : ((p : ℕ) : ℝ) < K + 1
    · rw [if_pos hp]
      obtain ⟨hle, heq⟩ := kkt_ineq_lt hL.1 hp2 hp (hx_nonneg p)
      exact ⟨sub_nonneg.mpr hle, fun h => heq (sub_eq_zero.mp h).symm⟩
    · rw [if_neg hp]
      obtain ⟨hle, heq⟩ := kkt_ineq_ge hL.1 hp2 (not_lt.mp hp) (hx_nonneg p)
      exact ⟨sub_nonneg.mpr hle, fun h => heq (sub_eq_zero.mp h).symm⟩
  have hsum_d : Summable d := by
    have := (hsum_g0.sub hsum_g).sub ((hsum_x0.sub hsum_x).div_const (K + 1))
    exact this.congr fun p => (hd_eq p).symm
  have htsum_d_eq : ∑' p, d p = (∑' p, g0 p - ∑' p, g p) - (∑' p, x0 p - ∑' p, x p) / (K + 1) := by
    calc ∑' p, d p
        = ∑' p, ((g0 p - g p) - (x0 p - x p) / (K + 1)) := tsum_congr hd_eq
      _ = ∑' p, (g0 p - g p) - ∑' p, (x0 p - x p) / (K + 1) :=
          (hsum_g0.sub hsum_g).tsum_sub ((hsum_x0.sub hsum_x).div_const (K + 1))
      _ = (∑' p, g0 p - ∑' p, g p) - (∑' p, x0 p - ∑' p, x p) / (K + 1) := by
          rw [hsum_g0.tsum_sub hsum_g, tsum_div_const, hsum_x0.tsum_sub hsum_x]
  have htsum_d_nonneg : 0 ≤ ∑' p, d p := tsum_nonneg fun p => (hd_nonneg_eq p).1
  have hK1 : 0 < K + 1 := by linarith [hL.1]
  have hslack_nonneg : 0 ≤ (∑' p, x0 p - ∑' p, x p) / (K + 1) := by
    apply div_nonneg _ hK1.le
    linarith
  have htsum_g_le : ∑' p, g p ≤ Real.log (maxValue K) := by
    linarith [htsum_d_eq, htsum_d_nonneg, hslack_nonneg, htsum_g0]
  have htprod_le : ∏' p, factor f p ≤ maxValue K := by
    rw [tprod_eq_exp_tsum_log (fun p => one_le_factor hf p) hsum_g]
    calc Real.exp (∑' p, g p) ≤ Real.exp (Real.log (maxValue K)) := Real.exp_le_exp.mpr htsum_g_le
      _ = maxValue K := Real.exp_log (maxValue_pos hL.1)
  refine ⟨hm_factor, htprod_le, ?_⟩
  intro htprod_eq
  have htsum_g_eq : ∑' p, g p = ∑' p, g0 p := by
    have h1 := tsum_log_eq_log_tprod (fun p => one_le_factor hf p) hm_factor
    rw [htprod_eq] at h1
    exact h1.trans htsum_g0.symm
  have htsum_d_zero : ∑' p, d p = 0 := by linarith [htsum_d_eq, htsum_g_eq, htsum_d_nonneg, hslack_nonneg]
  have hd_zero : ∀ p, d p = 0 := by
    intro p
    have hle : d p ≤ ∑' q, d q := hsum_d.le_tsum p fun q _ => (hd_nonneg_eq q).1
    linarith [(hd_nonneg_eq p).1]
  funext p
  have hxp : x p = x0 p := (hd_nonneg_eq p).2 (hd_zero p)
  have hlog : Real.log (1 - f p) = Real.log (1 - optimal K p) := by
    simp only [x, x0] at hxp; linarith
  have h1f : 0 < 1 - f p := by linarith [(hf p).2]
  have h1o : 0 < 1 - optimal K p := by linarith [(optimal_mem_Ico hL.1 p).2]
  have := Real.log_injOn_pos h1f h1o hlog
  linarith

/-! ## Open interval `(0, 1)`: supremum and non-attainment -/

lemma sum_telescope_le_one (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    field_simp [h1.ne', h2.ne']
    ring

lemma summable_inv_mul_succ : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  apply summable_of_sum_range_le (c := 1) (fun n => by positivity)
  intro N
  rw [sum_telescope_le_one]
  have : 0 ≤ (1 : ℝ) / ((N : ℝ) + 1) := by positivity
  linarith

lemma tsum_inv_mul_succ_le_one :
    ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 := by
  apply summable_inv_mul_succ.tsum_le_of_sum_range_le
  intro N
  rw [sum_telescope_le_one]
  have : 0 ≤ (1 : ℝ) / ((N : ℝ) + 1) := by positivity
  linarith

lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have h1u : 0 < 1 - u := by linarith
  rw [← Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  calc Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := h
    _ = u / (1 - u) := by field_simp [h1u.ne']; ring
    _ ≤ 2 * u := by
        rw [div_le_iff₀ h1u]
        nlinarith

lemma open_interval_props {Y K : ℝ} (hY : 1 < Y) (hL : IsLevel Y K) :
    IsLUB {v : ℝ | ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
      v = ∏' p, factor f p} (maxValue K) ∧
    ¬ ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
      ∏' p, factor f p = maxValue K := by
  constructor
  · refine ⟨?_, ?_⟩
    · rintro v ⟨f, hf, hfeas, rfl⟩
      exact (optimal_global_max hY hL f (fun p => ⟨(hf p).1.le, (hf p).2⟩) hfeas).2.1
    · intro b hb
      by_contra hlt
      push Not at hlt
      let ε : ℝ := maxValue K - b
      have hε : 0 < ε := by linarith
      let ψ : ℝ → ℝ := fun t =>
        ∏ p ∈ primesUpTo K, (1 - t * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹))⁻¹
      have hψ1 : ψ 1 = maxValue K := by
        unfold maxValue
        apply Finset.prod_congr rfl
        intro p hp
        rw [mem_primesUpTo] at hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hK0 : 0 < K := by linarith [hL.1]
        have hK1 : 0 < K + 1 := by linarith [hL.1]
        have hden : 1 - 1 * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹) =
            (((p : ℝ) - 1) / (p : ℝ)) * ((K + 1) / K) := by
          field_simp [hp0.ne', hK0.ne']
          ring
        rw [hden]
        field_simp [hp0.ne', hp1.ne', hK0.ne', hK1.ne']
      have hψ_cont : ContinuousAt ψ 1 := by
        refine tendsto_finsetProd _ fun p hp => ?_
        rw [mem_primesUpTo] at hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hK0 : 0 < K := by linarith [hL.1]
        have hK1 : 0 < K + 1 := by linarith [hL.1]
        have hden : 1 - 1 * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹) ≠ 0 := by
          have : 1 - 1 * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹) =
              (((p : ℝ) - 1) * (K + 1)) / ((p : ℝ) * K) := by
            field_simp [hp0.ne', hK0.ne']; ring
          rw [this]
          exact div_ne_zero (mul_ne_zero hp1.ne' hK1.ne') (mul_ne_zero hp0.ne' hK0.ne')
        exact (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const)).continuousAt.inv₀ hden
      have hev : ∀ᶠ t in 𝓝 (1 : ℝ), ψ 1 - ε < ψ t :=
        hψ_cont.eventually (lt_mem_nhds (by linarith))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_spec⟩ := hev
      let t : ℝ := max (1 / 2) (1 - δ / 2)
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
      have ht_dist : dist t 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : 1 - δ / 2 ≤ t := le_max_right _ _
        linarith
      have hψt : b < ψ t := by
        have := hδ_spec ht_dist
        linarith [hψ1]
      let φ : ℝ := ∏ p ∈ primesUpTo K, (1 - t * (1 - ((p : ℝ) - 1) / K))⁻¹
      have hφ_pos : 0 < φ := by
        apply Finset.prod_pos
        intro p hp
        rw [mem_primesUpTo] at hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
        have hK0 : 0 < K := by linarith [hL.1]
        have ho_pos : 0 < 1 - ((p : ℝ) - 1) / K := by rw [sub_pos, div_lt_one hK0]; linarith
        have ho_lt : 1 - ((p : ℝ) - 1) / K < 1 := by
          have : 0 < ((p : ℝ) - 1) / K := div_pos (by linarith) hK0
          linarith
        have hden : 0 < 1 - t * (1 - ((p : ℝ) - 1) / K) := by nlinarith
        exact inv_pos.mpr hden
      have hφ_lt : φ < Y := by
        rw [← hL.2]
        apply Finset.prod_lt_prod
        · intro p hp
          rw [mem_primesUpTo] at hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
          have hK0 : 0 < K := by linarith [hL.1]
          have ho_pos : 0 < 1 - ((p : ℝ) - 1) / K := by rw [sub_pos, div_lt_one hK0]; linarith
          have ho_lt : 1 - ((p : ℝ) - 1) / K < 1 := by
            have : 0 < ((p : ℝ) - 1) / K := div_pos (by linarith) hK0
            linarith
          exact inv_pos.mpr (by nlinarith)
        · intro p hp
          rw [mem_primesUpTo] at hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hK0 : 0 < K := by linarith [hL.1]
          have ho_pos : 0 < 1 - ((p : ℝ) - 1) / K := by rw [sub_pos, div_lt_one hK0]; linarith
          have h1 : ((p : ℝ) - 1) / K ≤ 1 - t * (1 - ((p : ℝ) - 1) / K) := by nlinarith
          have h2 : (1 - t * (1 - ((p : ℝ) - 1) / K))⁻¹ ≤ (((p : ℝ) - 1) / K)⁻¹ :=
            inv_anti₀ (div_pos hp1 hK0) h1
          rwa [inv_div] at h2
        · refine ⟨2, two_mem_primesUpTo hL.1, ?_⟩
          have hK0 : 0 < K := by linarith [hL.1]
          have ho_pos : 0 < 1 - (((2 : ℕ) : ℝ) - 1) / K := by
            rw [sub_pos, div_lt_one hK0]; norm_num; linarith [hL.1]
          have h1 : (((2 : ℕ) : ℝ) - 1) / K < 1 - t * (1 - (((2 : ℕ) : ℝ) - 1) / K) := by nlinarith
          have h2 : (1 - t * (1 - (((2 : ℕ) : ℝ) - 1) / K))⁻¹ < ((((2 : ℕ) : ℝ) - 1) / K)⁻¹ :=
            inv_strictAnti₀ (div_pos (by norm_num) hK0) h1
          rwa [inv_div] at h2
      let r : ℝ := Real.log (Y / φ)
      have hr_pos : 0 < r := Real.log_pos (by rwa [one_lt_div hφ_pos])
      let c : ℝ := min (1 / 2) (r / 2)
      have hc_pos : 0 < c := lt_min (by norm_num) (by linarith)
      let tail : ℕ → ℝ := fun n => c / (((n : ℝ) + 1) * ((n : ℝ) + 2))
      have htail_pos : ∀ n, 0 < tail n := fun n => by positivity
      have htail_le : ∀ n, tail n ≤ 1 / 2 := fun n => by
        have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        calc tail n ≤ c / 1 := div_le_div_of_nonneg_left hc_pos.le zero_lt_one hden
          _ = c := div_one c
          _ ≤ 1 / 2 := min_le_left _ _
      let f : Nat.Primes → ℝ := fun p =>
        if (p : ℕ) ∈ primesUpTo K then t * optimal K p else tail (p : ℕ)
      have hf_Ioo : ∀ p, f p ∈ Set.Ioo (0 : ℝ) 1 := fun p => by
        dsimp only [f]
        split_ifs with hp
        · have ho := optimal_mem_Ioo_of_mem hL.1 hp
          exact ⟨mul_pos ht_pos ho.1, lt_of_le_of_lt (mul_le_of_le_one_left ho.1.le ht_lt.le) ho.2⟩
        · exact ⟨htail_pos _, by linarith [htail_le (p : ℕ)]⟩
      have hf_Ico : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1 := fun p => ⟨(hf_Ioo p).1.le, (hf_Ioo p).2⟩
      let S : Finset Nat.Primes := (primesUpTo K).subtype Nat.Prime
      let x : Nat.Primes → ℝ := fun p => Real.log (1 - f p)⁻¹
      have hsum_tail : Summable (fun p : Nat.Primes => 2 * tail (p : ℕ)) := by
        have h1 : Summable (fun n : ℕ => 2 * (c * ((1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))))) :=
          (summable_inv_mul_succ.mul_left c).mul_left 2
        have h2 : Summable (fun n : ℕ => 2 * tail n) := h1.congr fun n => by simp [tail, div_eq_mul_inv]
        exact h2.comp_injective Subtype.val_injective
      have hsum_x_out : Summable (fun p : Nat.Primes => if p ∈ S then 0 else x p) := by
        refine Summable.of_nonneg_of_le ?_ ?_ hsum_tail
        · intro p
          split_ifs
          · exact le_rfl
          · exact Real.log_nonneg (one_le_inv_one_sub (hf_Ico p))
        · intro p
          split_ifs with hp
          · positivity
          · have hnp : (p : ℕ) ∉ primesUpTo K := fun h => hp (Finset.mem_subtype.mpr h)
            simp only [x, f, if_neg hnp, Real.log_inv]
            exact neg_log_one_sub_le_two_mul (htail_pos _).le (htail_le _)
      have hsum_x_in : Summable (fun p : Nat.Primes => if p ∈ S then x p else 0) :=
        summable_of_ne_finset_zero (s := S) fun p hp => if_neg hp
      have hsum_x : Summable x := by
        have := hsum_x_in.add hsum_x_out
        refine this.congr fun p => ?_
        by_cases hp : p ∈ S <;> simp [hp]
      have htsum_x_in : ∑' p, (if p ∈ S then x p else 0) = Real.log φ := by
        rw [tsum_eq_sum (s := S) fun p hp => if_neg hp]
        calc ∑ p ∈ S, (if p ∈ S then x p else 0)
            = ∑ p ∈ S, Real.log (1 - t * (1 - (((p : ℕ) : ℝ) - 1) / K))⁻¹ := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [if_pos hp]
                have hpm : (p : ℕ) ∈ primesUpTo K := Finset.mem_subtype.mp hp
                simp only [x, f, if_pos hpm, optimal, if_pos (mem_primesUpTo.mp hpm).2]
          _ = ∑ p ∈ primesUpTo K, Real.log (1 - t * (1 - ((p : ℝ) - 1) / K))⁻¹ :=
                sum_primesUpTo_subtype K (fun p => Real.log (1 - t * (1 - ((p : ℝ) - 1) / K))⁻¹)
          _ = Real.log φ := by
                symm
                exact Real.log_prod fun p hp => by
                  rw [mem_primesUpTo] at hp
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
                  have hK0 : 0 < K := by linarith [hL.1]
                  have ho_pos : 0 < 1 - ((p : ℝ) - 1) / K := by rw [sub_pos, div_lt_one hK0]; linarith
                  have ho_lt : 1 - ((p : ℝ) - 1) / K < 1 := by
                    have : 0 < ((p : ℝ) - 1) / K := div_pos (by linarith) hK0
                    linarith
                  exact (inv_pos.mpr (by nlinarith)).ne'
      have htsum_x_out : ∑' p, (if p ∈ S then 0 else x p) ≤ r := by
        calc ∑' p, (if p ∈ S then 0 else x p)
            ≤ ∑' p : Nat.Primes, 2 * tail (p : ℕ) := by
                apply hsum_x_out.tsum_le_tsum _ hsum_tail
                intro p
                split_ifs with hp
                · positivity
                · have hnp : (p : ℕ) ∉ primesUpTo K := fun h => hp (Finset.mem_subtype.mpr h)
                  simp only [x, f, if_neg hnp, Real.log_inv]
                  exact neg_log_one_sub_le_two_mul (htail_pos _).le (htail_le _)
          _ ≤ ∑' n : ℕ, 2 * tail n := by
                have h2 : Summable (fun n : ℕ => 2 * tail n) :=
                  ((summable_inv_mul_succ.mul_left c).mul_left 2).congr fun n => by
                    simp [tail, div_eq_mul_inv]
                exact hsum_tail.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
                  (fun n _ => by positivity) (fun p => le_rfl) h2
          _ = 2 * c * ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
                rw [← tsum_mul_left]
                refine tsum_congr fun n => ?_
                simp [tail, div_eq_mul_inv]; ring
          _ ≤ 2 * c * 1 := mul_le_mul_of_nonneg_left tsum_inv_mul_succ_le_one (by linarith)
          _ ≤ r := by have : c ≤ r / 2 := min_le_right _ _; linarith
      have htsum_x_le : ∑' p, x p ≤ Real.log Y := by
        have hsplit : ∑' p, x p =
            ∑' p, (if p ∈ S then x p else 0) + ∑' p, (if p ∈ S then 0 else x p) := by
          rw [← hsum_x_in.tsum_add hsum_x_out]
          exact tsum_congr fun p => by by_cases hp : p ∈ S <;> simp [hp]
        rw [hsplit, htsum_x_in]
        have hlog : Real.log φ + r = Real.log Y := by
          simp only [r]
          rw [Real.log_div (by linarith : Y ≠ 0) hφ_pos.ne']
          ring
        linarith
      have hfeas : Feasible Y f := by
        refine ⟨(multipliable_iff_summable_log (fun p => one_le_inv_one_sub (hf_Ico p))).mpr hsum_x, ?_⟩
        rw [tprod_eq_exp_tsum_log (fun p => one_le_inv_one_sub (hf_Ico p)) hsum_x]
        calc Real.exp (∑' p, x p) ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr htsum_x_le
          _ = Y := Real.exp_log (by linarith)
      have hm_fac : Multipliable (factor f) :=
        (optimal_global_max hY hL f hf_Ico hfeas).1
      have hsum_g : Summable (fun p => Real.log (factor f p)) :=
        (multipliable_iff_summable_log (fun p => one_le_factor hf_Ico p)).mp hm_fac
      have hlog_ψ_le : Real.log (ψ t) ≤ ∑' p, Real.log (factor f p) := by
        calc Real.log (ψ t)
            = ∑ p ∈ primesUpTo K,
                Real.log (1 - t * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹))⁻¹ := by
                exact Real.log_prod fun p hp => by
                  rw [mem_primesUpTo] at hp
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
                  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
                  have hK0 : 0 < K := by linarith [hL.1]
                  have ho_pos : 0 < 1 - ((p : ℝ) - 1) / K := by rw [sub_pos, div_lt_one hK0]; linarith
                  have ho_lt : 1 - ((p : ℝ) - 1) / K < 1 := by
                    have : 0 < ((p : ℝ) - 1) / K := div_pos (by linarith) hK0
                    linarith
                  have hpinv : ((p : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                  have h1 : t * (1 - ((p : ℝ) - 1) / K) < 1 := by nlinarith
                  have hmul : t * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹) < 1 :=
                    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hpinv) h1
                  exact (inv_pos.mpr (by linarith)).ne'
          _ = ∑ p ∈ S, Real.log (factor f p) := by
                symm
                calc ∑ p ∈ S, Real.log (factor f p)
                    = ∑ p ∈ S, Real.log (1 - t * (1 - (((p : ℕ) : ℝ) - 1) / K) * (((p : ℕ) : ℝ)⁻¹))⁻¹ := by
                        apply Finset.sum_congr rfl
                        intro p hp
                        have hpm : (p : ℕ) ∈ primesUpTo K := Finset.mem_subtype.mp hp
                        simp only [factor, f, if_pos hpm, optimal, if_pos (mem_primesUpTo.mp hpm).2]
                  _ = ∑ p ∈ primesUpTo K,
                        Real.log (1 - t * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹))⁻¹ :=
                        sum_primesUpTo_subtype K
                          (fun p => Real.log (1 - t * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹))⁻¹)
          _ ≤ ∑' p, Real.log (factor f p) :=
                hsum_g.sum_le_tsum S fun p _ => Real.log_nonneg (one_le_factor hf_Ico p)
      have hψ_pos : 0 < ψ t := by
        apply Finset.prod_pos
        intro p hp
        rw [mem_primesUpTo] at hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hK0 : 0 < K := by linarith [hL.1]
        have ho_pos : 0 < 1 - ((p : ℝ) - 1) / K := by rw [sub_pos, div_lt_one hK0]; linarith
        have ho_lt : 1 - ((p : ℝ) - 1) / K < 1 := by
          have : 0 < ((p : ℝ) - 1) / K := div_pos (by linarith) hK0
          linarith
        have hpinv : ((p : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have h1 : t * (1 - ((p : ℝ) - 1) / K) < 1 := by nlinarith
        have hmul : t * (1 - ((p : ℝ) - 1) / K) * ((p : ℝ)⁻¹) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hpinv) h1
        exact inv_pos.mpr (by linarith)
      have hψ_le_tprod : ψ t ≤ ∏' p, factor f p := by
        rw [tprod_eq_exp_tsum_log (fun p => one_le_factor hf_Ico p) hsum_g]
        calc ψ t = Real.exp (Real.log (ψ t)) := (Real.exp_log hψ_pos).symm
          _ ≤ Real.exp (∑' p, Real.log (factor f p)) := Real.exp_le_exp.mpr hlog_ψ_le
      have hle_b : ∏' p, factor f p ≤ b := hb ⟨f, hf_Ioo, hfeas, rfl⟩
      linarith
  · rintro ⟨f, hf, hfeas, heq⟩
    have hf_eq : f = optimal K :=
      (optimal_global_max hY hL f (fun p => ⟨(hf p).1.le, (hf p).2⟩) hfeas).2.2 heq
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes ⌈K + 1⌉₊
    have hq_not_lt : ¬ ((q : ℝ) < K + 1) := by
      intro hlt
      exact (Nat.lt_ceil.mpr hlt).not_ge hq_ge
    have hval : f ⟨q, hq_prime⟩ = 0 := by
      rw [hf_eq]
      simp [optimal, hq_not_lt]
    have hpos : 0 < f ⟨q, hq_prime⟩ := (hf ⟨q, hq_prime⟩).1
    linarith

lemma main_proof : ∀ Y : ℝ, 1 < Y →
    (∃! K : ℝ, IsLevel Y K) ∧
    ∀ K : ℝ, IsLevel Y K →
      ((∀ p, optimal K p ∈ Set.Ico (0 : ℝ) 1) ∧ Feasible Y (optimal K) ∧
        ∏' p, factor (optimal K) p = maxValue K) ∧
      (∀ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ico (0 : ℝ) 1) → Feasible Y f →
        Multipliable (factor f) ∧ ∏' p, factor f p ≤ maxValue K ∧
        (∏' p, factor f p = maxValue K → f = optimal K)) ∧
      (IsLUB {v : ℝ | ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
          v = ∏' p, factor f p} (maxValue K) ∧
        ¬ ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
          ∏' p, factor f p = maxValue K) := by
  intro Y hY
  refine ⟨existsUnique_isLevel hY, fun K hL => ?_⟩
  refine ⟨⟨optimal_mem_Ico hL.1, ?_, (hasProd_factor_optimal hL).tprod_eq⟩,
    optimal_global_max hY hL, open_interval_props hY hL⟩
  exact ⟨(hasProd_inv_one_sub_optimal hL).multipliable,
    (hasProd_inv_one_sub_optimal hL).tprod_eq.le⟩

end OMA.P_mo_266008_c2

theorem OMA.solution : type_of% @OMA.S_mo_266008_c2.main :=
  OMA.P_mo_266008_c2.main_proof

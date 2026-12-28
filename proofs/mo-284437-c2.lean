import OMAStatements.S_mo_284437_c2

-- Problem: Counterexample to Sehgal's fixed point theorem on complete Menger spaces without T(x,x) ≥ x
-- Source: https://lefttosolve.com/p/mo-284437-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Filter Topology unitInterval
open OMA.S_mo_284437_c2

namespace OMA.Mo284437C2

private noncomputable def φR (t : ℝ) : ℝ :=
  let a := Real.log (1 + max t 0)
  a / (1 + a)

private lemma φR_nonneg (t : ℝ) : 0 ≤ φR t := by
  dsimp [φR]
  have ha : 0 ≤ Real.log (1 + max t 0) :=
    Real.log_nonneg (by linarith [le_max_right t 0])
  positivity

private lemma φR_le_one (t : ℝ) : φR t ≤ 1 := by
  dsimp [φR]
  have ha : 0 ≤ Real.log (1 + max t 0) :=
    Real.log_nonneg (by linarith [le_max_right t 0])
  rw [div_le_one (by linarith)]
  linarith

private lemma φR_of_nonpos {t : ℝ} (ht : t ≤ 0) : φR t = 0 := by
  simp [φR, max_eq_right ht]

private lemma φR_pos {t : ℝ} (ht : 0 < t) : 0 < φR t := by
  dsimp [φR]
  have ha : 0 < Real.log (1 + max t 0) := by
    rw [max_eq_left ht.le]
    exact Real.log_pos (by linarith)
  positivity

private lemma φR_lt_one (t : ℝ) : φR t < 1 := by
  dsimp [φR]
  have ha : 0 ≤ Real.log (1 + max t 0) :=
    Real.log_nonneg (by linarith [le_max_right t 0])
  rw [div_lt_one (by linarith)]
  linarith

private lemma φR_mono : Monotone φR := by
  intro x y hxy
  dsimp [φR]
  have h1 : 0 ≤ Real.log (1 + max x 0) := Real.log_nonneg (by linarith [le_max_right x 0])
  have h2 : Real.log (1 + max x 0) ≤ Real.log (1 + max y 0) :=
    Real.log_le_log (by linarith [le_max_right x 0]) (by linarith [max_le_max_right 0 hxy])
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma φR_continuous : Continuous φR := by
  unfold φR
  have hlog : Continuous (fun t : ℝ => Real.log (1 + max t 0)) := by
    refine Continuous.log (continuous_const.add (continuous_id.max continuous_const)) ?_
    intro t; linarith [le_max_right t 0]
  exact hlog.div (continuous_const.add hlog) (fun t => by
    have : 0 ≤ Real.log (1 + max t 0) := Real.log_nonneg (by linarith [le_max_right t 0])
    linarith)

private lemma φR_tendsto_atTop : Tendsto φR atTop (𝓝 1) := by
  have hlog : Tendsto (fun t : ℝ => Real.log (1 + max t 0)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_atTop_add_const_left atTop 1 tendsto_id).mono_right le_rfl
      |>.congr' (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; simp [ht]))
  have hinv : Tendsto (fun t : ℝ => 1 / (1 + Real.log (1 + max t 0))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 hlog)
  have heq : φR = fun t : ℝ => 1 - 1 / (1 + Real.log (1 + max t 0)) := by
    ext t; dsimp [φR]
    have ha : 0 ≤ Real.log (1 + max t 0) := Real.log_nonneg (by linarith [le_max_right t 0])
    field_simp; ring
  rw [heq]
  simpa using tendsto_const_nhds.sub hinv

private noncomputable def prodT : I → I → I :=
  fun a b => ⟨(a : ℝ) * (b : ℝ),
    ⟨mul_nonneg a.2.1 b.2.1, mul_le_one₀ a.2.2 b.2.1 b.2.2⟩⟩

private lemma prodT_isTNorm : IsTNorm prodT where
  comm a b := Subtype.ext (mul_comm (a : ℝ) (b : ℝ))
  mono a b c d hab hcd := mul_le_mul hab hcd b.2.1 c.2.1
  assoc a b c := Subtype.ext (by dsimp [prodT]; ring)
  one a := Subtype.ext (mul_one (a : ℝ))

private lemma prodT_continuous : Continuous (fun z : I × I => prodT z.1 z.2) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _

private noncomputable def FR (m n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else ∏ j ∈ Finset.Ico (min m n) (max m n), φR ((2 : ℝ) ^ j * x)

private lemma FR_nonneg (m n : ℕ) (x : ℝ) : 0 ≤ FR m n x := by
  dsimp [FR]; split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun j _ => φR_nonneg _

private lemma FR_le_one (m n : ℕ) (x : ℝ) : FR m n x ≤ 1 := by
  dsimp [FR]; split_ifs
  · norm_num
  · exact Finset.prod_le_one (fun j _ => φR_nonneg _) (fun j _ => φR_le_one _)

private noncomputable def F (m n : ℕ) (x : ℝ) : I :=
  ⟨FR m n x, ⟨FR_nonneg m n x, FR_le_one m n x⟩⟩

private lemma prod_subset_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hst : s ⊆ t) (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  rw [← Finset.prod_sdiff hst]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun x hx => h0 x (hst hx))
    (Finset.prod_le_one (fun x hx => h0 x (Finset.sdiff_subset hx))
      (fun x hx => h1 x (Finset.sdiff_subset hx)))

private lemma F_isDistFun (m n : ℕ) : IsDistFun (F m n) where
  mono := by
    intro x y hxy
    change FR m n x ≤ FR m n y
    dsimp [FR]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Finset.prod_nonneg fun j _ => φR_nonneg _
    · exfalso; linarith
    · refine Finset.prod_le_prod (fun j _ => φR_nonneg _) fun j _ => ?_
      exact φR_mono (mul_le_mul_of_nonneg_left hxy (by positivity))
  left_cont := by
    intro x
    by_cases hx : x ≤ 0
    · have hconst : ∀ y ∈ Set.Iio x, F m n y = (0 : I) := fun y hy => by
        apply Subtype.ext; change FR m n y = 0; simp [FR, show y ≤ 0 by linarith [hy.out]]
      have hx0 : F m n x = (0 : I) := by
        apply Subtype.ext; change FR m n x = 0; simp [FR, hx]
      rw [ContinuousWithinAt, hx0]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy; exact (hconst y hy).symm)
    · push Not at hx
      have hcont : Continuous (fun y : ℝ => ∏ j ∈ Finset.Ico (min m n) (max m n), φR ((2 : ℝ) ^ j * y)) :=
        continuous_finsetProd _ fun j _ => φR_continuous.comp (continuous_const.mul continuous_id)
      have hev : ∀ᶠ y in 𝓝 x, FR m n y = ∏ j ∈ Finset.Ico (min m n) (max m n), φR ((2 : ℝ) ^ j * y) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [FR, not_le.mpr hy.out]
      exact (Continuous.subtype_mk hcont (fun y =>
        ⟨Finset.prod_nonneg fun j _ => φR_nonneg _,
         Finset.prod_le_one (fun j _ => φR_nonneg _) (fun j _ => φR_le_one _)⟩)).continuousAt.congr
        (by filter_upwards [hev] with y hy; apply Subtype.ext; exact hy.symm) |>.continuousWithinAt
  atBot := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
    exact Subtype.ext (show (0 : ℝ) = FR m n x by simp [FR, hx])
  atTop := by
    have hprod : Tendsto (fun x : ℝ => ∏ j ∈ Finset.Ico (min m n) (max m n), φR ((2 : ℝ) ^ j * x))
        atTop (𝓝 (∏ _j ∈ Finset.Ico (min m n) (max m n), (1 : ℝ))) := by
      refine tendsto_finsetProd _ fun j _ => ?_
      exact φR_tendsto_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    simp only [Finset.prod_const_one] at hprod
    have hF : Tendsto (FR m n) atTop (𝓝 1) := hprod.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      simp [FR, not_le.mpr hx])
    exact tendsto_subtype_rng.mpr hF

private lemma F_isMenger : IsMenger F prodT where
  tnorm := prodT_isTNorm
  dist := F_isDistFun
  zero m n := Subtype.ext (show FR m n 0 = 0 by simp [FR])
  eq_iff m n := by
    constructor
    · intro h
      have h1 := congrArg Subtype.val (h 1 one_pos)
      change FR m n 1 = 1 at h1
      simp only [FR, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte] at h1
      by_contra hne
      have hmem : min m n ∈ Finset.Ico (min m n) (max m n) := by
        rw [Finset.mem_Ico]; omega
      have hlt : ∏ j ∈ Finset.Ico (min m n) (max m n), φR ((2 : ℝ) ^ j * 1) < 1 := by
        calc ∏ j ∈ Finset.Ico (min m n) (max m n), φR ((2 : ℝ) ^ j * 1)
            = φR ((2 : ℝ) ^ min m n * 1) *
                ∏ j ∈ (Finset.Ico (min m n) (max m n)).erase (min m n), φR ((2 : ℝ) ^ j * 1) :=
              (Finset.mul_prod_erase _ _ hmem).symm
          _ ≤ φR ((2 : ℝ) ^ min m n * 1) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (φR_nonneg _)
              exact Finset.prod_le_one (fun j _ => φR_nonneg _) (fun j _ => φR_le_one _)
          _ = φR ((2 : ℝ) ^ min m n * 1) := mul_one _
          _ < 1 := φR_lt_one _
      linarith
    · rintro rfl x hx
      apply Subtype.ext
      show FR m m x = 1
      simp [FR, not_le.mpr hx]
  symm m n := by
    ext x
    change FR m n x = FR n m x
    simp [FR, min_comm, max_comm]
  triangle m n p x y hx hy := by
    change FR m n x * FR n p y ≤ FR m p (x + y)
    by_cases hxy : x + y ≤ 0
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      subst hx0; subst hy0; simp [FR]
    · push Not at hxy
      by_cases hxe : x ≤ 0
      · simp [FR, hxe, not_le.mpr hxy]; exact Finset.prod_nonneg fun _ _ => φR_nonneg _
      · by_cases hye : y ≤ 0
        · simp [FR, hye, not_le.mpr hxy]; exact Finset.prod_nonneg fun _ _ => φR_nonneg _
        · push Not at hxe hye
          simp only [FR, not_le.mpr hxe, not_le.mpr hye, not_le.mpr hxy, ↓reduceIte]
          let s1 := Finset.Ico (min m n) (max m n)
          let s2 := Finset.Ico (min n p) (max n p)
          let s3 := Finset.Ico (min m p) (max m p)
          have hsub : s3 ⊆ s1 ∪ s2 := by
            intro j hj
            simp only [s1, s2, s3, Finset.mem_union, Finset.mem_Ico] at hj ⊢
            omega
          have hle1 : ∀ j, φR ((2 : ℝ) ^ j * x) ≤ φR ((2 : ℝ) ^ j * (x + y)) := fun j =>
            φR_mono (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          have hle2 : ∀ j, φR ((2 : ℝ) ^ j * y) ≤ φR ((2 : ℝ) ^ j * (x + y)) := fun j =>
            φR_mono (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          have h1 : ∏ j ∈ s1, φR ((2 : ℝ) ^ j * x) ≤ ∏ j ∈ s1 \ s2, φR ((2 : ℝ) ^ j * (x + y)) := by
            calc ∏ j ∈ s1, φR ((2 : ℝ) ^ j * x)
                ≤ ∏ j ∈ s1, φR ((2 : ℝ) ^ j * (x + y)) :=
                  Finset.prod_le_prod (fun _ _ => φR_nonneg _) (fun j _ => hle1 j)
              _ ≤ ∏ j ∈ s1 \ s2, φR ((2 : ℝ) ^ j * (x + y)) :=
                  prod_subset_le Finset.sdiff_subset (fun _ _ => φR_nonneg _) (fun _ _ => φR_le_one _)
          have h2 : ∏ j ∈ s2, φR ((2 : ℝ) ^ j * y) ≤ ∏ j ∈ s2, φR ((2 : ℝ) ^ j * (x + y)) :=
            Finset.prod_le_prod (fun _ _ => φR_nonneg _) (fun j _ => hle2 j)
          calc (∏ j ∈ s1, φR ((2 : ℝ) ^ j * x)) * (∏ j ∈ s2, φR ((2 : ℝ) ^ j * y))
              ≤ (∏ j ∈ s1 \ s2, φR ((2 : ℝ) ^ j * (x + y))) *
                  (∏ j ∈ s2, φR ((2 : ℝ) ^ j * (x + y))) :=
                mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => φR_nonneg _)
                  (Finset.prod_nonneg fun _ _ => φR_nonneg _)
            _ = ∏ j ∈ s1 ∪ s2, φR ((2 : ℝ) ^ j * (x + y)) := by
                rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_self_eq_union]
            _ ≤ ∏ j ∈ s3, φR ((2 : ℝ) ^ j * (x + y)) :=
                prod_subset_le hsub (fun _ _ => φR_nonneg _) (fun _ _ => φR_le_one _)

private lemma FR_tendsto_zero (m : ℕ) :
    ∃ B : ℕ, m ≤ B ∧ ∀ n ≥ B, FR m n 1 ≤ 1 / 2 := by
  have hlog_bound : ∀ j : ℕ, 1 + Real.log (1 + (2 : ℝ) ^ j) ≤ (j : ℝ) + 2 := by
    intro j
    have hpow : 1 + (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_two_lt_d9]
    calc 1 + Real.log (1 + (2 : ℝ) ^ j)
        ≤ 1 + Real.log ((2 : ℝ) ^ (j + 1)) := by
          linarith [Real.log_le_log (by positivity) hpow]
      _ = 1 + ((j : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 1 + ((j : ℝ) + 1) * 1 := by nlinarith
      _ = (j : ℝ) + 2 := by ring
  have hφ_exp : ∀ j : ℕ, φR ((2 : ℝ) ^ j) ≤ Real.exp (-(1 / ((j : ℝ) + 2))) := by
    intro j
    have hpos : 0 < 1 + Real.log (1 + (2 : ℝ) ^ j) := by
      have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ j := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
      linarith [Real.log_nonneg h1]
    have heq : φR ((2 : ℝ) ^ j) = 1 - 1 / (1 + Real.log (1 + (2 : ℝ) ^ j)) := by
      dsimp [φR]
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)]
      field_simp; ring
    rw [heq]
    calc 1 - 1 / (1 + Real.log (1 + (2 : ℝ) ^ j))
        ≤ 1 - 1 / ((j : ℝ) + 2) := by
          have : 1 / ((j : ℝ) + 2) ≤ 1 / (1 + Real.log (1 + (2 : ℝ) ^ j)) :=
            one_div_le_one_div_of_le hpos (hlog_bound j)
          linarith
      _ ≤ Real.exp (-(1 / ((j : ℝ) + 2))) := by
          linarith [Real.add_one_le_exp (-(1 / ((j : ℝ) + 2)))]
  have hdiv : Tendsto (fun k : ℕ => ∑ j ∈ Finset.Ico m (m + k), (1 / ((j : ℝ) + 2))) atTop atTop := by
    have hfull := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hshift : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (m + k + 1), (1 / ((j : ℝ) + 1)) -
        ∑ j ∈ Finset.range (m + 1), (1 / ((j : ℝ) + 1))) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (m + k + 1), (1 / ((j : ℝ) + 1))) atTop atTop :=
        hfull.comp (tendsto_atTop_mono (fun k : ℕ => show k ≤ m + k + 1 by omega) tendsto_id)
      exact tendsto_atTop_add_const_right atTop _ h1
    refine hshift.congr fun k => ?_
    have hsplit : ∑ j ∈ Finset.range (m + k + 1), (1 / ((j : ℝ) + 1)) =
        ∑ j ∈ Finset.range (m + 1), (1 / ((j : ℝ) + 1)) +
        ∑ j ∈ Finset.Ico (m + 1) (m + k + 1), (1 / ((j : ℝ) + 1)) := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, add_sub_cancel_left]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      have : ((j - 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
      rw [this]
  obtain ⟨k, hk⟩ := (hdiv.eventually_ge_atTop (Real.log 2)).exists
  refine ⟨m + k, Nat.le_add_right m k, fun n hn => ?_⟩
  simp only [FR, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, mul_one,
    min_eq_left (le_trans (Nat.le_add_right m k) hn),
    max_eq_right (le_trans (Nat.le_add_right m k) hn)]
  calc ∏ j ∈ Finset.Ico m n, φR ((2 : ℝ) ^ j)
      ≤ ∏ j ∈ Finset.Ico m (m + k), φR ((2 : ℝ) ^ j) :=
        prod_subset_le (Finset.Ico_subset_Ico_right hn)
          (fun _ _ => φR_nonneg _) (fun _ _ => φR_le_one _)
    _ ≤ ∏ j ∈ Finset.Ico m (m + k), Real.exp (-(1 / ((j : ℝ) + 2))) :=
        Finset.prod_le_prod (fun _ _ => φR_nonneg _) (fun j _ => hφ_exp j)
    _ = Real.exp (-(∑ j ∈ Finset.Ico m (m + k), (1 / ((j : ℝ) + 2)))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

private lemma F_isComplete : IsComplete F := by
  intro u hu
  obtain ⟨M, hM⟩ := hu 1 one_pos (1 / 2) (by norm_num)
  obtain ⟨B, hMB, hB⟩ := FR_tendsto_zero (u M)
  have hbound : ∀ q ≥ M, u q < B := by
    intro q hq
    by_contra hge; push Not at hge
    have h1 := hM M le_rfl q hq
    have h2 := hB (u q) hge
    change FR (u M) (u q) 1 > 1 - 1 / 2 at h1
    linarith
  have hlam : 0 < 1 - φR ((2 : ℝ) ^ B) := sub_pos.mpr (φR_lt_one _)
  obtain ⟨M', hM'⟩ := hu 1 one_pos (1 - φR ((2 : ℝ) ^ B)) hlam
  let K := max M M'
  have hconst : ∀ q ≥ K, u q = u K := by
    intro q hq
    by_contra hne
    have h1 := hM' q (le_trans (le_max_right M M') hq) K (le_max_right M M')
    change FR (u q) (u K) 1 > 1 - (1 - φR ((2 : ℝ) ^ B)) at h1
    simp only [FR, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, mul_one] at h1
    have hmin_lt : min (u q) (u K) < B :=
      lt_of_le_of_lt (min_le_right _ _) (hbound K (le_max_left M M'))
    have hmem : min (u q) (u K) ∈ Finset.Ico (min (u q) (u K)) (max (u q) (u K)) := by
      rw [Finset.mem_Ico]; omega
    have hle : ∏ j ∈ Finset.Ico (min (u q) (u K)) (max (u q) (u K)), φR ((2 : ℝ) ^ j) ≤
        φR ((2 : ℝ) ^ B) := by
      calc ∏ j ∈ Finset.Ico (min (u q) (u K)) (max (u q) (u K)), φR ((2 : ℝ) ^ j)
          = φR ((2 : ℝ) ^ min (u q) (u K)) *
              ∏ j ∈ (Finset.Ico (min (u q) (u K)) (max (u q) (u K))).erase (min (u q) (u K)),
                φR ((2 : ℝ) ^ j) := (Finset.mul_prod_erase _ _ hmem).symm
        _ ≤ φR ((2 : ℝ) ^ min (u q) (u K)) * 1 :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_one (fun _ _ => φR_nonneg _) (fun _ _ => φR_le_one _))
              (φR_nonneg _)
        _ = φR ((2 : ℝ) ^ min (u q) (u K)) := mul_one _
        _ ≤ φR ((2 : ℝ) ^ B) :=
            φR_mono (pow_le_pow_right₀ (by norm_num) hmin_lt.le)
    linarith
  refine ⟨u K, fun ε hε lam hlam => ⟨K, fun n hn => ?_⟩⟩
  rw [hconst n hn]
  have : FR (u K) (u K) ε = 1 := by simp [FR, not_le.mpr hε]
  change FR (u K) (u K) ε > 1 - lam
  linarith

private lemma succ_isContraction : IsContraction F Nat.succ := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun m n x hx => ?_⟩
  change FR m n x ≤ FR (m + 1) (n + 1) (1 / 2 * x)
  have hx' : ¬ (1 / 2 * x ≤ 0) := by linarith
  simp only [FR, not_le.mpr hx, hx', ↓reduceIte,
    show min (m + 1) (n + 1) = min m n + 1 by omega,
    show max (m + 1) (n + 1) = max m n + 1 by omega]
  refine le_of_eq ?_
  refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro a _ b _ hab; omega
  · intro j hj; refine ⟨j - 1, ?_, by simp only [Finset.mem_Ico] at hj; omega⟩
    simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro j _
    congr 1
    rw [pow_succ]; ring

end OMA.Mo284437C2

open OMA.S_mo_284437_c2 OMA.Mo284437C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284437_c2.main) := by
  intro h
  obtain ⟨p, hp, _⟩ := h ℕ ⟨0⟩ prodT F Nat.succ prodT_continuous F_isMenger F_isComplete succ_isContraction
  exact Nat.succ_ne_self p hp

import OMAStatements.S_mo_345785_c2

namespace OMA.P_mo_345785_c2

open MeasureTheory Finset
open scoped BigOperators

private lemma l1Dist_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    OMA.S_mo_345785_c2.l1Dist x z ≤
      OMA.S_mo_345785_c2.l1Dist x y + OMA.S_mo_345785_c2.l1Dist y z := by
  simp only [OMA.S_mo_345785_c2.l1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (x i) (y i) (z i)

private lemma l1Ball_measurableSet {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (OMA.S_mo_345785_c2.l1Ball a r) := by
  refine (isClosed_le ?_ continuous_const).measurableSet
  exact continuous_finsetSum _ fun i _ =>
    continuous_abs.comp ((continuous_apply i).sub continuous_const)

private lemma volume_l1Ball_eq_zero_center {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    volume (OMA.S_mo_345785_c2.l1Ball a r) =
      volume (OMA.S_mo_345785_c2.l1Ball (0 : Fin n → ℝ) r) := by
  have h : OMA.S_mo_345785_c2.l1Ball a r =
      (fun x => x + (-a)) ⁻¹' OMA.S_mo_345785_c2.l1Ball (0 : Fin n → ℝ) r := by
    ext x
    simp [OMA.S_mo_345785_c2.l1Ball, OMA.S_mo_345785_c2.l1Dist, sub_eq_add_neg]
  rw [h]
  exact MeasureTheory.measure_preimage_add_right volume (-a) _

private lemma integral_l1_slice (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in (-r)..r, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) =
      (2 * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hcont : Continuous fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-r) 0) (hcont.intervalIntegrable 0 r)]
  have hleft : ∫ t in (-r)..0, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) =
      ∫ t in (0 : ℝ)..r, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) := by
    have := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ)) (a := 0) (b := r)
    simpa [abs_neg] using this.symm
  rw [hleft, ← two_mul]
  have hpos : ∫ t in (0 : ℝ)..r, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) =
      ∫ t in (0 : ℝ)..r, (2 * (r - t)) ^ n / (n.factorial : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hr] at ht
    rw [abs_of_nonneg ht.1]
  rw [hpos]
  have hsub : ∫ t in (0 : ℝ)..r, (2 * (r - t)) ^ n / (n.factorial : ℝ) =
      ∫ u in (0 : ℝ)..r, (2 * u) ^ n / (n.factorial : ℝ) := by
    have := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ => (2 * u) ^ n / (n.factorial : ℝ)) (a := 0) (b := r) r
    simpa using this
  rw [hsub]
  have hfun : (fun u : ℝ => (2 * u) ^ n / (n.factorial : ℝ)) =
      fun u : ℝ => (2 ^ n / (n.factorial : ℝ)) * u ^ n := by
    ext u; rw [mul_pow]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
  rw [Nat.factorial_succ]
  push_cast
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hn1]
  ring

private lemma volume_l1Ball_zero : ∀ (n : ℕ) {r : ℝ}, 0 ≤ r →
    volume (OMA.S_mo_345785_c2.l1Ball (0 : Fin n → ℝ) r) =
      ENNReal.ofReal ((2 * r) ^ n / (n.factorial : ℝ))
  | 0, r, hr => by
    have h : OMA.S_mo_345785_c2.l1Ball (0 : Fin 0 → ℝ) r = Set.univ := by
      ext x
      simp [OMA.S_mo_345785_c2.l1Ball, OMA.S_mo_345785_c2.l1Dist, hr]
    rw [h]
    change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = _
    rw [Measure.pi_univ]
    simp
  | n + 1, r, hr => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hS : MeasurableSet (OMA.S_mo_345785_c2.l1Ball (0 : Fin (n + 1) → ℝ) r) :=
      l1Ball_measurableSet 0 r
    have hvol : volume (OMA.S_mo_345785_c2.l1Ball (0 : Fin (n + 1) → ℝ) r) =
        ∫⁻ t : ℝ, volume {y : Fin n → ℝ | |t| + OMA.S_mo_345785_c2.l1Dist y 0 ≤ r} := by
      have h1 : volume (OMA.S_mo_345785_c2.l1Ball (0 : Fin (n + 1) → ℝ) r) =
          (volume.prod volume) (e.symm ⁻¹' OMA.S_mo_345785_c2.l1Ball (0 : Fin (n + 1) → ℝ) r) := by
        rw [← hmp.symm.measure_preimage hS.nullMeasurableSet]
      rw [h1, Measure.prod_apply (e.symm.measurable hS)]
      refine lintegral_congr fun t => ?_
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, OMA.S_mo_345785_c2.l1Ball,
        OMA.S_mo_345785_c2.l1Dist, Pi.zero_apply, sub_zero]
      rw [Fin.sum_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [hvol]
    have hslice : (fun t : ℝ => volume {y : Fin n → ℝ | |t| + OMA.S_mo_345785_c2.l1Dist y 0 ≤ r}) =
        Set.indicator (Set.Icc (-r) r)
          (fun t => ENNReal.ofReal ((2 * (r - |t|)) ^ n / (n.factorial : ℝ))) := by
      ext t
      by_cases ht : t ∈ Set.Icc (-r) r
      · rw [Set.indicator_of_mem ht]
        have habs : 0 ≤ r - |t| := sub_nonneg.mpr (abs_le.mpr ht)
        have hset : {y : Fin n → ℝ | |t| + OMA.S_mo_345785_c2.l1Dist y 0 ≤ r} =
            OMA.S_mo_345785_c2.l1Ball (0 : Fin n → ℝ) (r - |t|) := by
          ext y
          simp only [Set.mem_ofPred_eq, OMA.S_mo_345785_c2.l1Ball]
          constructor <;> intro h <;> linarith
        rw [hset, volume_l1Ball_zero n habs]
      · rw [Set.indicator_of_notMem ht]
        have habs : r < |t| := lt_of_not_ge (fun h => ht (abs_le.mp h))
        have hempty : {y : Fin n → ℝ | |t| + OMA.S_mo_345785_c2.l1Dist y 0 ≤ r} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have hnn : 0 ≤ OMA.S_mo_345785_c2.l1Dist y 0 :=
            Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
        rw [hempty, measure_empty]
    rw [hslice, lintegral_indicator measurableSet_Icc]
    have hae : Set.Icc (-r) r =ᵐ[volume] Set.Ioc (-r) r := Ioc_ae_eq_Icc.symm
    rw [setLIntegral_congr hae]
    have hcont : Continuous fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ) := by
      fun_prop
    have hint : IntegrableOn (fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ))
        (Set.Ioc (-r) r) volume :=
      (hcont.intervalIntegrable (-r) r).1
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-r) r)]
        fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsub : 0 ≤ r - |t| := sub_nonneg.mpr (abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩)
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    exact integral_l1_slice n hr

private lemma volume_l1Ball {n : ℕ} (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (OMA.S_mo_345785_c2.l1Ball a r) =
      ENNReal.ofReal ((2 * r) ^ n / (n.factorial : ℝ)) := by
  rw [volume_l1Ball_eq_zero_center, volume_l1Ball_zero n hr]

private lemma midpoint_ball_subset {n : ℕ} (a b : Fin n → ℝ) {R d : ℝ}
    (hd : OMA.S_mo_345785_c2.l1Dist a b = d) :
    OMA.S_mo_345785_c2.l1Ball (fun i => (a i + b i) / 2) (R - d / 2) ⊆
      OMA.S_mo_345785_c2.l1Ball a R ∩ OMA.S_mo_345785_c2.l1Ball b R := by
  intro x hx
  let m : Fin n → ℝ := fun i => (a i + b i) / 2
  have hma : OMA.S_mo_345785_c2.l1Dist m a = d / 2 := by
    rw [← hd]
    simp only [OMA.S_mo_345785_c2.l1Dist, m, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (a i + b i) / 2 - a i = -(a i - b i) / 2 := by ring
    rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmb : OMA.S_mo_345785_c2.l1Dist m b = d / 2 := by
    rw [← hd]
    simp only [OMA.S_mo_345785_c2.l1Dist, m, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (a i + b i) / 2 - b i = (a i - b i) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨?_, ?_⟩
  · change OMA.S_mo_345785_c2.l1Dist x a ≤ R
    have := l1Dist_triangle x m a
    change OMA.S_mo_345785_c2.l1Dist x m ≤ R - d / 2 at hx
    linarith
  · change OMA.S_mo_345785_c2.l1Dist x b ≤ R
    have := l1Dist_triangle x m b
    change OMA.S_mo_345785_c2.l1Dist x m ≤ R - d / 2 at hx
    linarith

end OMA.P_mo_345785_c2

theorem OMA.solution : type_of% @OMA.S_mo_345785_c2.main := by
  intro n hn R d hd hR
  have hr : 0 ≤ R - d / 2 := by linarith
  have htwo : 2 * (R - d / 2) = 2 * R - d := by ring
  constructor
  · let i0 : Fin n := ⟨0, hn⟩
    let a : Fin n → ℝ := 0
    let b : Fin n → ℝ := Pi.single i0 d
    refine ⟨a, b, ?_, ?_⟩
    · simp only [OMA.S_mo_345785_c2.l1Dist, a, b, Pi.zero_apply, zero_sub, abs_neg]
      rw [Finset.sum_eq_single i0]
      · simp [abs_of_nonneg hd]
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro h
        exact absurd (Finset.mem_univ i0) h
    · let m : Fin n → ℝ := fun i => (a i + b i) / 2
      have hdist_ab : OMA.S_mo_345785_c2.l1Dist a b = d := by
        simp only [OMA.S_mo_345785_c2.l1Dist, a, b, Pi.zero_apply, zero_sub, abs_neg]
        rw [Finset.sum_eq_single i0]
        · simp [abs_of_nonneg hd]
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro h
          exact absurd (Finset.mem_univ i0) h
      have heq : OMA.S_mo_345785_c2.l1Ball a R ∩ OMA.S_mo_345785_c2.l1Ball b R =
          OMA.S_mo_345785_c2.l1Ball m (R - d / 2) := by
        apply Set.Subset.antisymm _ (OMA.P_mo_345785_c2.midpoint_ball_subset a b hdist_ab)
        rintro x ⟨hxa, hxb⟩
        change OMA.S_mo_345785_c2.l1Dist x a ≤ R at hxa
        change OMA.S_mo_345785_c2.l1Dist x b ≤ R at hxb
        change OMA.S_mo_345785_c2.l1Dist x m ≤ R - d / 2
        have split_sum : ∀ f : Fin n → ℝ,
            ∑ i, f i = f i0 + ∑ i ∈ Finset.univ.erase i0, f i :=
          fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
        simp only [OMA.S_mo_345785_c2.l1Dist] at hxa hxb ⊢
        rw [split_sum] at hxa hxb ⊢
        have hsum_a : ∑ i ∈ Finset.univ.erase i0, |x i - a i| =
            ∑ i ∈ Finset.univ.erase i0, |x i| := by
          simp [a]
        have hsum_b : ∑ i ∈ Finset.univ.erase i0, |x i - b i| =
            ∑ i ∈ Finset.univ.erase i0, |x i| := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [b, Pi.single_eq_of_ne hne]
        have hsum_m : ∑ i ∈ Finset.univ.erase i0, |x i - m i| =
            ∑ i ∈ Finset.univ.erase i0, |x i| := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [m, a, b, Pi.single_eq_of_ne hne]
        rw [hsum_a] at hxa
        rw [hsum_b] at hxb
        rw [hsum_m]
        have h0a : |x i0 - a i0| = |x i0| := by simp [a]
        have h0b : |x i0 - b i0| = |x i0 - d| := by simp [b]
        have h0m : |x i0 - m i0| = |x i0 - d / 2| := by simp [m, a, b]
        rw [h0a] at hxa
        rw [h0b] at hxb
        rw [h0m]
        have hmax : |x i0 - d / 2| + d / 2 ≤ max |x i0| |x i0 - d| := by
          rcases le_or_gt (x i0) (d / 2) with hle | hgt
          · have : |x i0 - d / 2| = d / 2 - x i0 := by
              rw [abs_of_nonpos (by linarith)]; ring
            have h2 : |x i0 - d| = d - x i0 := by
              rw [abs_of_nonpos (by linarith)]; ring
            rw [this]
            exact le_trans (by linarith) (le_max_right _ _)
          · have : |x i0 - d / 2| = x i0 - d / 2 := abs_of_pos (by linarith)
            have h1 : |x i0| = x i0 := abs_of_pos (by linarith)
            rw [this]
            exact le_trans (by linarith) (le_max_left _ _)
        have hmax_le : max |x i0| |x i0 - d| + ∑ i ∈ Finset.univ.erase i0, |x i| ≤ R := by
          rcases le_total |x i0| |x i0 - d| with h | h
          · rw [max_eq_right h]; exact hxb
          · rw [max_eq_left h]; exact hxa
        linarith
      rw [heq, OMA.P_mo_345785_c2.volume_l1Ball m hr, htwo]
  · rintro v ⟨a, b, hd, rfl⟩
    rw [← htwo, ← OMA.P_mo_345785_c2.volume_l1Ball (fun i => (a i + b i) / 2) hr]
    exact MeasureTheory.measure_mono (OMA.P_mo_345785_c2.midpoint_ball_subset a b hd)

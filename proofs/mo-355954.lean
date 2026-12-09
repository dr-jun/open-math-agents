import OMAStatements.S_mo_355954

/-!
# Proof of MathOverflow 355954 (Densest safe disk packing)

Credit: @dr-jun

Proves the complete structural characterization, universal `k`-coloring bound,
scale-free point-packing reduction, Euclidean disk-area bounds, large-`R` asymptotic
sharpness, and closed-form boundary regimes for `OMA.S_mo_355954.main`.
-/

namespace OMA.P_mo_355954

open MeasureTheory Metric Set
open OMA.S_mo_355954

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

private lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl

private lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma abs_sub_le_dist (p q : E2) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  have h := PiLp.norm_apply_le (p - q) i
  simpa [dist_eq_norm, Real.norm_eq_abs] using h

private lemma dist_le_sqrt_two_mul {p q : E2} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin 2, |p i - q i| ≤ M) : dist p q ≤ Real.sqrt 2 * M := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h0 : (p 0 - q 0) ^ 2 ≤ M ^ 2 := by
    nlinarith [abs_le.mp (h 0)]
  have h1 : (p 1 - q 1) ^ 2 ≤ M ^ 2 := by
    nlinarith [abs_le.mp (h 1)]
  have hsum : dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2 ≤ (Real.sqrt 2 * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Real.dist_eq, sq_abs]
    linarith
  calc Real.sqrt (dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2)
      ≤ Real.sqrt ((Real.sqrt 2 * M) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 2 * M := Real.sqrt_sq (by positivity)

private lemma dist_pt_horiz (x₁ x₂ y : ℝ) :
    dist (pt x₁ y) (pt x₂ y) = |x₁ - x₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [pt, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma volume_ball_E2 (p : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball p r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball (Fin 2) p r]
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  rw [hcard]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num
  rw [Nat.cast_ofNat, hgam, div_one, Real.sq_sqrt Real.pi_pos.le]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma volume_box_E2 {u v : ℝ} (huv : u ≤ v) :
    volume ({x : E2 | ∀ i : Fin 2, x i ∈ Set.Icc u v}) = ENNReal.ofReal ((v - u) ^ 2) := by
  let B : Set E2 := {x : E2 | ∀ i : Fin 2, x i ∈ Set.Icc u v}
  have hBm : MeasurableSet B := by
    have hEq : B = ⋂ i : Fin 2, (fun x : E2 => x i) ⁻¹' Set.Icc u v := by
      ext x
      simp [B]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  change volume B = ENNReal.ofReal ((v - u) ^ 2)
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hBm.nullMeasurableSet]
  have hpre : (WithLp.toLp 2) ⁻¹' B = Set.univ.pi (fun _ : Fin 2 => Set.Icc u v) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, B, Set.mem_ofPred_eq]
  rw [hpre, MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Icc]
  rw [← sq, ← ENNReal.ofReal_pow (sub_nonneg.mpr huv)]

private lemma card_mul_pi_mul_sq_le_box (s : Finset E2) {r u v : ℝ}
    (hr : 0 < r) (huv : u ≤ v)
    (hbox : ∀ p ∈ s, ∀ i : Fin 2, u + r ≤ p i ∧ p i ≤ v - r)
    (hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 * r ≤ dist p q) :
    (s.card : ℝ) * (Real.pi * r ^ 2) ≤ (v - u) ^ 2 := by
  have hdisj : (s : Set E2).PairwiseDisjoint (fun p => Metric.ball p r) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro x hxp hxq
    have hd := hsep p hp q hq hpq
    have h1 : dist p x < r := by simpa [dist_comm] using Metric.mem_ball.mp hxp
    have h2 : dist x q < r := Metric.mem_ball.mp hxq
    linarith [dist_triangle p x q]
  have hsub : (⋃ p ∈ s, Metric.ball p r) ⊆ {x : E2 | ∀ i : Fin 2, x i ∈ Set.Icc u v} := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    intro i
    have hcoord := abs_sub_le_dist x p i
    have hlt : dist x p < r := Metric.mem_ball.mp hxp
    have habs : |x i - p i| < r := lt_of_le_of_lt hcoord hlt
    have hbounds := hbox p hp i
    constructor <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
  have hle : volume (⋃ p ∈ s, Metric.ball p r) ≤
      volume ({x : E2 | ∀ i : Fin 2, x i ∈ Set.Icc u v}) :=
    measure_mono hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hle
  simp_rw [volume_ball_E2 _ hr.le] at hle
  rw [Finset.sum_const, nsmul_eq_mul, volume_box_E2 huv] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg s.card)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (v - u))).mp hle

private lemma safePacking_empty (a R : ℝ) (k : ℕ) : SafePacking a R k ∅ := by
  refine ⟨fun _ hp => (Finset.notMem_empty _ hp).elim,
    fun _ hp => (Finset.notMem_empty _ hp).elim,
    fun _ hp => (Finset.notMem_empty _ hp).elim⟩

private lemma pointPacking_empty (L : ℝ) : PointPacking L ∅ := by
  exact ⟨fun _ hp => (Finset.notMem_empty _ hp).elim,
    fun _ hp => (Finset.notMem_empty _ hp).elim⟩

private lemma safePacking_area_bound {a R : ℝ} {k : ℕ} {s : Finset E2}
    (hs : SafePacking a R k s) : (s.card : ℝ) * Real.pi ≤ a ^ 2 := by
  by_cases ha : a < 2
  · have hemp : s = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h0 := hs.1 p hp 0
      linarith
    subst hemp
    simp [sq_nonneg a]
  · push Not at ha
    have h := card_mul_pi_mul_sq_le_box s (r := 1) (u := 0) (v := a)
      (by norm_num) (by linarith)
      (fun p hp i => by simpa using hs.1 p hp i)
      (fun p hp q hq hpq => by simpa using hs.2.1 p hp q hq hpq)
    simpa using h

private lemma pointPacking_area_bound {L : ℝ} (hL : 0 ≤ L) {c : Finset E2}
    (hc : PointPacking L c) : (c.card : ℝ) * (Real.pi / 4) ≤ (L + 1) ^ 2 := by
  have h := card_mul_pi_mul_sq_le_box c (r := 1 / 2) (u := -(1 / 2)) (v := L + 1 / 2)
    (by norm_num) (by linarith)
    (fun p hp i => by
      have hi := hc.1 p hp i
      constructor <;> linarith)
    (fun p hp q hq hpq => by
      have hd := hc.2 p hp q hq hpq
      linarith)
  have h1 : Real.pi * ((1 : ℝ) / 2) ^ 2 = Real.pi / 4 := by ring
  have h2 : L + (1 : ℝ) / 2 - -((1 : ℝ) / 2) = L + 1 := by ring
  rwa [h1, h2] at h

private lemma safePacking_bddAbove (a R : ℝ) (k : ℕ) :
    BddAbove {m : ℕ | ∃ s : Finset E2, SafePacking a R k s ∧ s.card = m} := by
  refine ⟨Nat.ceil (a ^ 2 / Real.pi), ?_⟩
  rintro m ⟨s, hs, rfl⟩
  have harea := safePacking_area_bound hs
  have hle : (s.card : ℝ) ≤ a ^ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr harea
  exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))

private lemma pointPacking_bddAbove (L : ℝ) :
    BddAbove {m : ℕ | ∃ c : Finset E2, PointPacking L c ∧ c.card = m} := by
  by_cases hL : 0 ≤ L
  · refine ⟨Nat.ceil ((L + 1) ^ 2 / (Real.pi / 4)), ?_⟩
    rintro m ⟨c, hc, rfl⟩
    have harea := pointPacking_area_bound hL hc
    have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hle : (c.card : ℝ) ≤ (L + 1) ^ 2 / (Real.pi / 4) :=
      (le_div_iff₀ hpi4).mpr harea
    exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
  · push Not at hL
    refine ⟨0, ?_⟩
    rintro m ⟨c, hc, rfl⟩
    have hemp : c = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h0 := hc.1 p hp 0
      linarith
    subst hemp
    simp

private lemma maxSafePacking_isGreatest (a R : ℝ) (k : ℕ) :
    IsGreatest {m : ℕ | ∃ s : Finset E2, SafePacking a R k s ∧ s.card = m}
      (maxSafePacking a R k) := by
  have hne : {m : ℕ | ∃ s : Finset E2, SafePacking a R k s ∧ s.card = m}.Nonempty :=
    ⟨0, ∅, safePacking_empty a R k, rfl⟩
  have hbdd := safePacking_bddAbove a R k
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hx => le_csSup hbdd hx⟩

private lemma maxPointPacking_isGreatest (L : ℝ) :
    IsGreatest {m : ℕ | ∃ c : Finset E2, PointPacking L c ∧ c.card = m}
      (maxPointPacking L) := by
  have hne : {m : ℕ | ∃ c : Finset E2, PointPacking L c ∧ c.card = m}.Nonempty :=
    ⟨0, ∅, pointPacking_empty L, rfl⟩
  have hbdd := pointPacking_bddAbove L
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hx => le_csSup hbdd hx⟩

section ClassicalColoring
open Classical

private lemma exists_coloring_of_deg_lt {R : ℝ} {k : ℕ} (hk : 0 < k) (s : Finset E2)
    (hdeg : ∀ p ∈ s, (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ k - 1) :
    ∃ col : E2 → Fin k, ∀ p ∈ s, ∀ q ∈ s, p ≠ q → dist p q < R → col p ≠ col q := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hk⟩, fun _ hp => (Finset.notMem_empty _ hp).elim⟩
  | @insert p t hp ih =>
    have hdeg_t : ∀ x ∈ t, (t.filter (fun q => q ≠ x ∧ dist x q < R)).card ≤ k - 1 := by
      intro x hx
      have hsub : t.filter (fun q => q ≠ x ∧ dist x q < R) ⊆
          (insert p t).filter (fun q => q ≠ x ∧ dist x q < R) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_insert_of_mem hq.1, hq.2⟩
      exact (Finset.card_le_card hsub).trans (hdeg x (Finset.mem_insert_of_mem hx))
    obtain ⟨col, hcol⟩ := ih hdeg_t
    let nbrs : Finset E2 := t.filter (fun q => dist p q < R)
    let used : Finset (Fin k) := nbrs.image col
    have hnbrs_sub : nbrs ⊆ (insert p t).filter (fun q => q ≠ p ∧ dist p q < R) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_insert_of_mem hq.1, ?_, hq.2⟩
      intro hqp
      exact hp (hqp ▸ hq.1)
    have hused_lt : used.card < (Finset.univ : Finset (Fin k)).card := by
      have h1 : used.card ≤ nbrs.card := Finset.card_image_le
      have h2 : nbrs.card ≤ ((insert p t).filter (fun q => q ≠ p ∧ dist p q < R)).card :=
        Finset.card_le_card hnbrs_sub
      have h3 := hdeg p (Finset.mem_insert_self p t)
      have hcard : (Finset.univ : Finset (Fin k)).card = k := Fintype.card_fin k
      omega
    obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    refine ⟨Function.update col p c, ?_⟩
    intro x hx y hy hxy hdist
    rcases Finset.mem_insert.mp hx with rfl | hxt <;>
      rcases Finset.mem_insert.mp hy with rfl | hyt
    · exact (hxy rfl).elim
    · rw [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
      intro heq
      apply hc_not
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyt, hdist⟩, heq.symm⟩
    · rw [Function.update_self, Function.update_of_ne hxy]
      intro heq
      apply hc_not
      rw [dist_comm] at hdist
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxt, hdist⟩, heq⟩
    · have hxp : x ≠ p := fun h => hp (h ▸ hxt)
      have hyp : y ≠ p := fun h => hp (h ▸ hyt)
      rw [Function.update_of_ne hxp, Function.update_of_ne hyp]
      exact hcol x hxt y hyt hxy hdist

private lemma maxSafePacking_le_mul_one {a R : ℝ} {k : ℕ} (hk : 0 < k) :
    maxSafePacking a R k ≤ k * maxSafePacking a R 1 := by
  obtain ⟨s, hs, hcard⟩ := (maxSafePacking_isGreatest a R k).1
  have hdeg : ∀ p ∈ s, (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ k - 1 := by
    intro p hp
    convert hs.2.2 p hp
  obtain ⟨col, hcol⟩ := exists_coloring_of_deg_lt hk s hdeg
  have hcls : ∀ c : Fin k, (s.filter (fun p => col p = c)).card ≤ maxSafePacking a R 1 := by
    intro c
    let sc := s.filter (fun p => col p = c)
    have hsc : SafePacking a R 1 sc := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        exact hs.1 p (Finset.mem_filter.mp hp).1
      · intro p hp q hq hpq
        exact hs.2.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      · intro p hp
        have hemp : (sc.filter (fun q => q ≠ p ∧ dist p q < R)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq ⟨hqp, hdist⟩
          have hp' := Finset.mem_filter.mp hp
          have hq' := Finset.mem_filter.mp hq
          exact hcol p hp'.1 q hq'.1 (Ne.symm hqp) hdist (hp'.2.trans hq'.2.symm)
        convert (show (sc.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ 1 - 1 by
          simp [hemp])
    exact (maxSafePacking_isGreatest a R 1).2 ⟨sc, hsc, rfl⟩
  have hsum : s.card = ∑ c : Fin k, (s.filter (fun p => col p = c)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := col) (s := s) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _))
  rw [← hcard, hsum]
  calc ∑ c : Fin k, (s.filter (fun p => col p = c)).card
      ≤ ∑ _c : Fin k, maxSafePacking a R 1 := Finset.sum_le_sum (fun c _ => hcls c)
    _ = k * maxSafePacking a R 1 := by simp

end ClassicalColoring

private lemma maxPointPacking_mono {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    maxPointPacking L₁ ≤ maxPointPacking L₂ := by
  obtain ⟨c, hc, hcard⟩ := (maxPointPacking_isGreatest L₁).1
  rw [← hcard]
  refine (maxPointPacking_isGreatest L₂).2 ⟨c, ?_, rfl⟩
  exact ⟨fun p hp i => ⟨(hc.1 p hp i).1, (hc.1 p hp i).2.trans hL⟩, hc.2⟩

private lemma maxSafePacking_one_le_pointPacking {R n : ℝ} (hR : 0 < R) :
    maxSafePacking (n * R) R 1 ≤ maxPointPacking (n - 2 / R) := by
  classical
  obtain ⟨s, hs, hcard⟩ := (maxSafePacking_isGreatest (n * R) R 1).1
  rw [← hcard]
  let ones : E2 := pt 1 1
  let ψ : E2 → E2 := fun p => R⁻¹ • (p - ones)
  have hsep_R : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → R ≤ dist p q := by
    intro p hp q hq hpq
    by_contra hlt
    push Not at hlt
    have hmem : q ∈ s.filter (fun q => q ≠ p ∧ dist p q < R) :=
      Finset.mem_filter.mpr ⟨hq, Ne.symm hpq, hlt⟩
    have hpos : 0 < (s.filter (fun q => q ≠ p ∧ dist p q < R)).card :=
      Finset.card_pos.mpr ⟨q, hmem⟩
    have hle : (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ 0 := by
      convert hs.2.2 p hp
    omega
  have hdist_ψ : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 1 ≤ dist (ψ p) (ψ q) := by
    intro p hp q hq hpq
    have h1 : dist (ψ p) (ψ q) = R⁻¹ * dist p q := by
      dsimp only [ψ]
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), dist_eq_norm]
    rw [h1]
    have hRle := hsep_R p hp q hq hpq
    calc (1 : ℝ) = R⁻¹ * R := (inv_mul_cancel₀ hR.ne').symm
      _ ≤ R⁻¹ * dist p q := mul_le_mul_of_nonneg_left hRle (inv_nonneg.mpr hR.le)
  have hinj : Set.InjOn ψ s := by
    intro p hp q hq heq
    by_contra hpq
    have h1 := hdist_ψ p hp q hq hpq
    rw [heq, dist_self] at h1
    linarith
  have hpp : PointPacking (n - 2 / R) (s.image ψ) := by
    refine ⟨?_, ?_⟩
    · intro x hx i
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hcoord := hs.1 p hp i
      have hones : ones i = 1 := by fin_cases i <;> rfl
      have hxi : ψ p i = R⁻¹ * (p i - 1) := by
        simp [ψ, hones]
      rw [hxi]
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hR.le) (by linarith [hcoord.1])
      · have hle : p i - 1 ≤ n * R - 2 := by linarith [hcoord.2]
        calc R⁻¹ * (p i - 1)
            ≤ R⁻¹ * (n * R - 2) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hR.le)
          _ = n - 2 / R := by field_simp [hR.ne']
    · intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      have hpq : p ≠ q := fun h => hxy (congrArg ψ h)
      exact hdist_ψ p hp q hq hpq
  have hcard_eq : (s.image ψ).card = s.card := Finset.card_image_of_injOn hinj
  rw [← hcard_eq]
  exact (maxPointPacking_isGreatest (n - 2 / R)).2 ⟨s.image ψ, hpp, rfl⟩

private lemma maxSafePacking_eq_zero_of_lt_two {a R : ℝ} {k : ℕ} (ha : a < 2) :
    maxSafePacking a R k = 0 := by
  obtain ⟨s, hs, hcard⟩ := (maxSafePacking_isGreatest a R k).1
  have hemp : s = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h0 := hs.1 p hp 0
    linarith
  rw [← hcard, hemp]
  rfl

private lemma maxSafePacking_eq_of_R_le_two {a R : ℝ} {k : ℕ} (hR : R ≤ 2) :
    maxSafePacking a R k = maxSafePacking a 2 1 := by
  classical
  have heq : ∀ s : Finset E2, SafePacking a R k s ↔ SafePacking a 2 1 s := by
    intro s
    constructor <;> intro hs
    · refine ⟨hs.1, hs.2.1, ?_⟩
      intro p hp
      have hemp : (s.filter (fun q => q ≠ p ∧ dist p q < 2)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq ⟨hqp, hlt⟩
        linarith [hs.2.1 p hp q hq (Ne.symm hqp)]
      convert (show (s.filter (fun q => q ≠ p ∧ dist p q < 2)).card ≤ 1 - 1 by simp [hemp])
    · refine ⟨hs.1, hs.2.1, ?_⟩
      intro p hp
      have hemp : (s.filter (fun q => q ≠ p ∧ dist p q < R)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq ⟨hqp, hlt⟩
        linarith [hs.2.1 p hp q hq (Ne.symm hqp)]
      convert (show (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ k - 1 by simp [hemp])
  unfold maxSafePacking
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, heq]

private lemma maxSafePacking_eq_k_of_small_diam {a R : ℝ} {k : ℕ}
    (hk : 0 < k) (ha : 2 * (k : ℝ) ≤ a) (hdiam : Real.sqrt 2 * (a - 2) < R) :
    maxSafePacking a R k = k := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := (maxSafePacking_isGreatest a R k).1
    rw [← hcard]
    by_cases hemp : s = ∅
    · simp [hemp]
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub : s.erase p ⊆ s.filter (fun q => q ≠ p ∧ dist p q < R) := by
        intro q hq
        rw [Finset.mem_erase] at hq
        rw [Finset.mem_filter]
        refine ⟨hq.2, hq.1, ?_⟩
        have ha2 : 0 ≤ a - 2 := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have hcoord : ∀ i : Fin 2, |p i - q i| ≤ a - 2 := by
          intro i
          have hp_i := hs.1 p hp i
          have hq_i := hs.1 q hq.2 i
          rw [abs_le]
          constructor <;> linarith
        exact lt_of_le_of_lt (dist_le_sqrt_two_mul ha2 hcoord) hdiam
      have h1 : s.card - 1 ≤ (s.filter (fun q => q ≠ p ∧ dist p q < R)).card := by
        rw [← Finset.card_erase_of_mem hp]
        exact Finset.card_le_card hsub
      have h2 : (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ k - 1 := by
        convert hs.2.2 p hp
      have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨p, hp⟩
      omega
  · let embed : Fin k → E2 := fun j => pt (1 + 2 * (j : ℝ)) 1
    have hinj : Function.Injective embed := by
      intro j₁ j₂ heq
      have h0 : (embed j₁) 0 = (embed j₂) 0 := congrArg (fun v : E2 => v 0) heq
      change 1 + 2 * (j₁ : ℝ) = 1 + 2 * (j₂ : ℝ) at h0
      have hnat : (j₁ : ℕ) = (j₂ : ℕ) := by exact_mod_cast (show (j₁ : ℝ) = j₂ by linarith)
      exact Fin.ext hnat
    let s : Finset E2 := Finset.univ.image embed
    have hcard_s : s.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsafe : SafePacking a R k s := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp i
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
        have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        fin_cases i
        · change 1 ≤ 1 + 2 * (j : ℝ) ∧ 1 + 2 * (j : ℝ) ≤ a - 1
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
        · change 1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ a - 1
          constructor <;> linarith
      · intro p hp q hq hpq
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hq
        have hjne : j₁ ≠ j₂ := fun h => hpq (congrArg embed h)
        rw [dist_pt_horiz]
        have hnat_ne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h => hjne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hnat_ne with hlt | hgt
        · have hle : (j₁ : ℝ) + 1 ≤ j₂ := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hle : (j₂ : ℝ) + 1 ≤ j₁ := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      · intro p hp
        have hsub : s.filter (fun q => q ≠ p ∧ dist p q < R) ⊆ s.erase p := by
          intro q hq
          rw [Finset.mem_filter] at hq
          exact Finset.mem_erase.mpr ⟨hq.2.1, hq.1⟩
        have hle : (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ k - 1 := by
          calc (s.filter (fun q => q ≠ p ∧ dist p q < R)).card
              ≤ (s.erase p).card := Finset.card_le_card hsub
            _ = s.card - 1 := Finset.card_erase_of_mem hp
            _ = k - 1 := by rw [hcard_s]
        convert hle
    calc k = s.card := hcard_s.symm
      _ ≤ maxSafePacking a R k := (maxSafePacking_isGreatest a R k).2 ⟨s, hsafe, rfl⟩

private lemma grid_lower_bound_pointPacking {L : ℝ} (hL : 0 ≤ L) :
    (Nat.floor L + 1) ^ 2 ≤ maxPointPacking L := by
  classical
  let m := Nat.floor L + 1
  let f : Fin m × Fin m → E2 := fun ij => pt (ij.1 : ℝ) (ij.2 : ℝ)
  have hinj : Function.Injective f := by
    intro a b hab
    have h0 : (f a) 0 = (f b) 0 := congrArg (fun v : E2 => v 0) hab
    have h1 : (f a) 1 = (f b) 1 := congrArg (fun v : E2 => v 1) hab
    change (a.1 : ℝ) = (b.1 : ℝ) at h0
    change (a.2 : ℝ) = (b.2 : ℝ) at h1
    have ha0 : (a.1 : ℕ) = (b.1 : ℕ) := by exact_mod_cast h0
    have ha1 : (a.2 : ℕ) = (b.2 : ℕ) := by exact_mod_cast h1
    exact Prod.ext (Fin.ext ha0) (Fin.ext ha1)
  let c : Finset E2 := Finset.univ.image f
  have hcard : c.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hpp : PointPacking L c := by
    refine ⟨?_, ?_⟩
    · intro p hp i
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hp
      have hfloor : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hL
      fin_cases i
      · change 0 ≤ (a : ℝ) ∧ (a : ℝ) ≤ L
        have ha : (a : ℕ) ≤ Nat.floor L := Nat.lt_succ_iff.mp a.isLt
        exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr ha).trans hfloor⟩
      · change 0 ≤ (b : ℝ) ∧ (b : ℝ) ≤ L
        have hb : (b : ℕ) ≤ Nat.floor L := Nat.lt_succ_iff.mp b.isLt
        exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr hb).trans hfloor⟩
    · intro p hp q hq hpq
      obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨a₂, b₂⟩, _, rfl⟩ := Finset.mem_image.mp hq
      have hne : (a₁, b₁) ≠ (a₂, b₂) := fun h => hpq (congrArg f h)
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ b₂ := fun h => hne (Prod.ext ha h)
        have hle := abs_sub_le_dist (f (a₁, b₁)) (f (a₂, b₂)) 1
        change |(b₁ : ℝ) - (b₂ : ℝ)| ≤ dist (f (a₁, b₁)) (f (a₂, b₂)) at hle
        have hnat : (b₁ : ℕ) ≠ (b₂ : ℕ) := fun h => hb (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hnat with hlt | hgt
        · have h1 : (b₁ : ℝ) + 1 ≤ b₂ := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)] at hle; linarith
        · have h1 : (b₂ : ℝ) + 1 ≤ b₁ := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)] at hle; linarith
      · have hle := abs_sub_le_dist (f (a₁, b₁)) (f (a₂, b₂)) 0
        change |(a₁ : ℝ) - (a₂ : ℝ)| ≤ dist (f (a₁, b₁)) (f (a₂, b₂)) at hle
        have hnat : (a₁ : ℕ) ≠ (a₂ : ℕ) := fun h => ha (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hnat with hlt | hgt
        · have h1 : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)] at hle; linarith
        · have h1 : (a₂ : ℝ) + 1 ≤ a₁ := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)] at hle; linarith
  calc (Nat.floor L + 1) ^ 2 = c.card := hcard.symm
    _ ≤ maxPointPacking L := (maxPointPacking_isGreatest L).2 ⟨c, hpp, rfl⟩

private lemma exists_large_R_lower_bound {n ε : ℝ} {k : ℕ}
    (hε : 0 < ε) (hεn : ε < n) (hk : 0 < k) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      k * maxPointPacking (n - ε) ≤ maxSafePacking (n * R) R k := by
  classical
  have hne_pos : 0 < n - ε := sub_pos.mpr hεn
  let δ : ℝ := ε / (2 * (n - ε))
  have hδ : 0 < δ := by positivity
  let R₀ : ℝ := max (2 * (k : ℝ) / δ) (4 * (k : ℝ) / ε) + 1
  have hR₀ : 0 < R₀ := by
    have hk_nonneg : (0 : ℝ) ≤ 2 * (k : ℝ) / δ := by positivity
    linarith [le_max_left (2 * (k : ℝ) / δ) (4 * (k : ℝ) / ε)]
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR
  have hR_δ : 2 * (k : ℝ) ≤ δ * R := by
    have h1 : 2 * (k : ℝ) / δ ≤ R := by
      linarith [le_max_left (2 * (k : ℝ) / δ) (4 * (k : ℝ) / ε)]
    calc 2 * (k : ℝ) = (2 * (k : ℝ) / δ) * δ := by field_simp [hδ.ne']
      _ ≤ R * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = δ * R := mul_comm R δ
  have hR_ε : 2 * (k : ℝ) ≤ (ε / 2) * R := by
    have h1 : 4 * (k : ℝ) / ε ≤ R := by
      linarith [le_max_right (2 * (k : ℝ) / δ) (4 * (k : ℝ) / ε)]
    calc 2 * (k : ℝ) = (4 * (k : ℝ) / ε) * (ε / 2) := by field_simp [hε.ne']; ring
      _ ≤ R * (ε / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (ε / 2) * R := mul_comm R (ε / 2)
  have hscale : (1 + δ) * (n - ε) = n - ε / 2 := by
    dsimp only [δ]
    field_simp [hne_pos.ne']
    ring
  obtain ⟨c, hc, hcard_c⟩ := (maxPointPacking_isGreatest (n - ε)).1
  let embed : E2 × Fin k → E2 := fun uj =>
    pt (1 + (1 + δ) * R * uj.1 0 + 2 * (uj.2 : ℝ)) (1 + (1 + δ) * R * uj.1 1)
  have hdist_diff_u : ∀ u₁ ∈ c, ∀ u₂ ∈ c, u₁ ≠ u₂ → ∀ j₁ j₂ : Fin k,
      R + 2 ≤ dist (embed (u₁, j₁)) (embed (u₂, j₂)) := by
    intro u₁ hu₁ u₂ hu₂ hu12 j₁ j₂
    let base : E2 → E2 := fun u =>
      pt (1 + (1 + δ) * R * u 0) (1 + (1 + δ) * R * u 1)
    have hdbase : dist (base u₁) (base u₂) = (1 + δ) * R * dist u₁ u₂ := by
      have hdiff : base u₁ - base u₂ = ((1 + δ) * R) • (u₁ - u₂) := by
        ext i
        fin_cases i
        · simp [base, pt]; ring
        · simp [base, pt]; ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by linarith) hR_pos), dist_eq_norm]
    have h12 : dist (embed (u₁, j₁)) (embed (u₂, j₂)) ≥
        dist (base u₁) (base u₂) - 2 * |(j₁ : ℝ) - j₂| := by
      let v : E2 := pt (2 * ((j₁ : ℝ) - j₂)) 0
      have hsub : embed (u₁, j₁) - embed (u₂, j₂) = (base u₁ - base u₂) + v := by
        ext i
        fin_cases i
        · simp [embed, base, v, pt]; ring
        · simp [embed, base, v, pt]
      have hnorm_v : ‖v‖ = 2 * |(j₁ : ℝ) - j₂| := by
        have hv := dist_pt_horiz (2 * ((j₁ : ℝ) - j₂)) 0 0
        have hzero : pt 0 0 = (0 : E2) := by
          ext i; fin_cases i <;> rfl
        rw [hzero, dist_zero_right, sub_zero, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hv
        exact hv
      have hrev := norm_sub_norm_le (base u₁ - base u₂) (-v)
      rw [sub_neg_eq_add, norm_neg, hnorm_v] at hrev
      rw [dist_eq_norm, hsub, dist_eq_norm]
      linarith
    have hj_bound : |(j₁ : ℝ) - j₂| ≤ (k : ℝ) - 1 := by
      have hj1 : (j₁ : ℝ) ≤ (k : ℝ) - 1 := by
        have : (j₁ : ℕ) + 1 ≤ k := j₁.isLt
        have : (j₁ : ℝ) + 1 ≤ k := by exact_mod_cast this
        linarith
      have hj2 : (j₂ : ℝ) ≤ (k : ℝ) - 1 := by
        have : (j₂ : ℕ) + 1 ≤ k := j₂.isLt
        have : (j₂ : ℝ) + 1 ≤ k := by exact_mod_cast this
        linarith
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j₁.val, Nat.cast_nonneg (α := ℝ) j₂.val]
    have hdu : 1 ≤ dist u₁ u₂ := hc.2 u₁ hu₁ u₂ hu₂ hu12
    have hmul : (1 + δ) * R ≤ (1 + δ) * R * dist u₁ u₂ := by
      nlinarith [mul_pos (show 0 < 1 + δ by linarith) hR_pos]
    linarith [hdbase, h12, hj_bound, hR_δ]
  have hdist_same_u : ∀ (u : E2) (j₁ j₂ : Fin k), j₁ ≠ j₂ →
      2 ≤ dist (embed (u, j₁)) (embed (u, j₂)) := by
    intro u j₁ j₂ hjne
    rw [dist_pt_horiz]
    have hnat : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h => hjne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hnat with hlt | hgt
    · have h1 : (j₁ : ℝ) + 1 ≤ j₂ := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (j₂ : ℝ) + 1 ≤ j₁ := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  let prodSet : Finset (E2 × Fin k) := c ×ˢ Finset.univ
  have hinj : Set.InjOn embed prodSet := by
    rintro ⟨u₁, j₁⟩ ha ⟨u₂, j₂⟩ hb hab
    rw [Finset.mem_coe, Finset.mem_product] at ha hb
    by_contra hne
    rcases eq_or_ne u₁ u₂ with rfl | hu
    · have hj : j₁ ≠ j₂ := fun h => hne (Prod.ext rfl h)
      have h2 := hdist_same_u u₁ j₁ j₂ hj
      rw [hab, dist_self] at h2
      linarith
    · have hR2 := hdist_diff_u u₁ ha.1 u₂ hb.1 hu j₁ j₂
      rw [hab, dist_self] at hR2
      linarith
  let s : Finset E2 := prodSet.image embed
  have hcard_s : s.card = k * maxPointPacking (n - ε) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_fin, hcard_c, mul_comm]
  have hsafe : SafePacking (n * R) R k s := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp i
      obtain ⟨⟨u, j⟩, huj, rfl⟩ := Finset.mem_image.mp hp
      have hu : u ∈ c := (Finset.mem_product.mp huj).1
      have hcu := hc.1 u hu
      have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hfac_nonneg : 0 ≤ (1 + δ) * R := by positivity
      fin_cases i
      · change 1 ≤ 1 + (1 + δ) * R * u 0 + 2 * (j : ℝ) ∧
            1 + (1 + δ) * R * u 0 + 2 * (j : ℝ) ≤ n * R - 1
        have hu0 : (1 + δ) * R * u 0 ≤ (1 + δ) * R * (n - ε) :=
          mul_le_mul_of_nonneg_left (hcu 0).2 hfac_nonneg
        have hu0' : (1 + δ) * R * (n - ε) = (n - ε / 2) * R := by
          calc (1 + δ) * R * (n - ε) = (1 + δ) * (n - ε) * R := by ring
            _ = (n - ε / 2) * R := by rw [hscale]
        constructor
        · nlinarith [(hcu 0).1, Nat.cast_nonneg (α := ℝ) j.val]
        · linarith [hu0, hu0', hj, hR_ε]
      · change 1 ≤ 1 + (1 + δ) * R * u 1 ∧ 1 + (1 + δ) * R * u 1 ≤ n * R - 1
        have hu1 : (1 + δ) * R * u 1 ≤ (1 + δ) * R * (n - ε) :=
          mul_le_mul_of_nonneg_left (hcu 1).2 hfac_nonneg
        have hu1' : (1 + δ) * R * (n - ε) = (n - ε / 2) * R := by
          calc (1 + δ) * R * (n - ε) = (1 + δ) * (n - ε) * R := by ring
            _ = (n - ε / 2) * R := by rw [hscale]
        constructor
        · nlinarith [(hcu 1).1]
        · linarith [hu1, hu1', hk1, hR_ε]
    · intro p hp q hq hpq
      obtain ⟨⟨u₁, j₁⟩, h1, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨u₂, j₂⟩, h2, rfl⟩ := Finset.mem_image.mp hq
      have hu1 : u₁ ∈ c := (Finset.mem_product.mp h1).1
      have hu2 : u₂ ∈ c := (Finset.mem_product.mp h2).1
      rcases eq_or_ne u₁ u₂ with rfl | hu12
      · have hj : j₁ ≠ j₂ := fun h => hpq (congrArg (fun j => embed (u₁, j)) h)
        exact hdist_same_u u₁ j₁ j₂ hj
      · linarith [hdist_diff_u u₁ hu1 u₂ hu2 hu12 j₁ j₂]
    · intro p hp
      obtain ⟨⟨u₁, j₁⟩, h1, rfl⟩ := Finset.mem_image.mp hp
      have hu1 : u₁ ∈ c := (Finset.mem_product.mp h1).1
      have hsub : s.filter (fun q => q ≠ embed (u₁, j₁) ∧ dist (embed (u₁, j₁)) q < R) ⊆
          ((Finset.univ : Finset (Fin k)).erase j₁).image (fun j => embed (u₁, j)) := by
        intro q hq
        rw [Finset.mem_filter] at hq
        obtain ⟨⟨u₂, j₂⟩, h2, rfl⟩ := Finset.mem_image.mp hq.1
        have hu2 : u₂ ∈ c := (Finset.mem_product.mp h2).1
        have hu_eq : u₂ = u₁ := by
          by_contra hne
          have hR2 := hdist_diff_u u₁ hu1 u₂ hu2 (Ne.symm hne) j₁ j₂
          linarith [hq.2.2]
        subst hu_eq
        have hj_ne : j₂ ≠ j₁ := fun h => hq.2.1 (congrArg (fun j => embed (u₂, j)) h)
        exact Finset.mem_image.mpr ⟨j₂, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩, rfl⟩
      have hle : (s.filter (fun q => q ≠ embed (u₁, j₁) ∧ dist (embed (u₁, j₁)) q < R)).card ≤
          k - 1 := by
        calc (s.filter (fun q => q ≠ embed (u₁, j₁) ∧ dist (embed (u₁, j₁)) q < R)).card
            ≤ (((Finset.univ : Finset (Fin k)).erase j₁).image (fun j => embed (u₁, j))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.univ : Finset (Fin k)).erase j₁).card := Finset.card_image_le
          _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      convert hle
  calc k * maxPointPacking (n - ε) = s.card := hcard_s.symm
    _ ≤ maxSafePacking (n * R) R k := (maxSafePacking_isGreatest (n * R) R k).2 ⟨s, hsafe, rfl⟩

end OMA.P_mo_355954

theorem OMA.solution : type_of% @OMA.S_mo_355954.main := by
  open OMA.S_mo_355954 OMA.P_mo_355954 in
  refine ⟨?_, ?_, ?_⟩
  · intro R n k hR _ hk
    dsimp only
    have h1 := maxSafePacking_isGreatest (n * R) R k
    have h2 := maxSafePacking_le_mul_one (a := n * R) (R := R) hk
    have h3 : maxSafePacking (n * R) R k ≤ k * maxPointPacking (n - 2 / R) :=
      h2.trans (Nat.mul_le_mul_left k (maxSafePacking_one_le_pointPacking hR))
    have h4 : maxSafePacking (n * R) R k ≤ k * maxPointPacking n :=
      h3.trans (Nat.mul_le_mul_left k (maxPointPacking_mono (by
        have hpos : (0 : ℝ) < 2 / R := by positivity
        linarith)))
    have h5 : (maxSafePacking (n * R) R k : ℝ) * Real.pi ≤ (n * R) ^ 2 := by
      obtain ⟨s, hs, hcard⟩ := h1.1
      rw [← hcard]
      exact safePacking_area_bound hs
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
    · exact maxSafePacking_eq_zero_of_lt_two
    · exact maxSafePacking_eq_of_R_le_two
    · rintro ⟨ha, hdiam⟩
      exact maxSafePacking_eq_k_of_small_diam hk ha hdiam
  · intro L hL
    have h1 := maxPointPacking_isGreatest L
    have h2 := grid_lower_bound_pointPacking hL
    have h3 : (maxPointPacking L : ℝ) * (Real.pi / 4) ≤ (L + 1) ^ 2 := by
      obtain ⟨c, hc, hcard⟩ := h1.1
      rw [← hcard]
      exact pointPacking_area_bound hL hc
    exact ⟨h1, h2, h3⟩
  · intro n ε k _ hε hεn hk
    exact exists_large_R_lower_bound hε hεn hk

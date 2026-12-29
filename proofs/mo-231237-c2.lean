import OMAStatements.S_mo_231237_c2

namespace OMA.P_mo_231237_c2

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- For any locally finite measure `G` on `ℝ`, `G`-a.e. point has strictly positive mass on every
right half-open interval `[x, x + h)` with `h > 0`. -/
lemma ae_pos_Ico (G : Measure ℝ) [IsLocallyFiniteMeasure G] :
    ∀ᵐ x ∂G, ∀ h : ℝ, 0 < h → 0 < G (Ico x (x + h)) := by
  have hsub : {x : ℝ | ¬ ∀ h : ℝ, 0 < h → 0 < G (Ico x (x + h))} ⊆
      ⋃ q : ℚ, {x : ℝ | x < (q : ℝ) ∧ G (Ico x (q : ℝ)) = 0} := by
    intro x hx
    simp only [mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hx
    rcases hx with ⟨h, hh, h0⟩
    rcases exists_rat_btwn (show x < x + h by linarith) with ⟨q, hxq, hqxh⟩
    refine mem_iUnion.2 ⟨q, hxq, le_antisymm ?_ bot_le⟩
    exact (measure_mono (Ico_subset_Ico_right hqxh.le)).trans h0.le
  refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
  set Nq : Set ℝ := {x : ℝ | x < (q : ℝ) ∧ G (Ico x (q : ℝ)) = 0}
  rcases Nq.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · by_cases hbdd : BddBelow Nq
    · set a := sInf Nq
      by_cases ha : a ∈ Nq
      · have hNq_sub : Nq ⊆ Ico a (q : ℝ) := fun x hx => ⟨csInf_le hbdd hx, hx.1⟩
        exact measure_mono_null hNq_sub ha.2
      · obtain ⟨u, _, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
        have hNq_sub : Nq ⊆ ⋃ n : ℕ, Ico (u n) (q : ℝ) := by
          intro x hx
          have hax : a < x := lt_of_le_of_ne (csInf_le hbdd hx) (fun h => ha (h ▸ hx))
          obtain ⟨n, hn⟩ := (hu_lim.eventually (gt_mem_nhds hax)).exists
          exact mem_iUnion.2 ⟨n, hn.le, hx.1⟩
        exact measure_mono_null hNq_sub (measure_iUnion_null fun n => (hu_mem n).2)
    · have hex : ∀ k : ℕ, ∃ x ∈ Nq, x < -(k : ℝ) := by
        intro k
        by_contra h
        push Not at h
        exact hbdd ⟨-(k : ℝ), fun x hx => h x hx⟩
      choose u hu_mem hu_lt using hex
      have hNq_sub : Nq ⊆ ⋃ k : ℕ, Ico (u k) (q : ℝ) := by
        intro x hx
        obtain ⟨k, hk⟩ := exists_nat_gt (-x)
        exact mem_iUnion.2 ⟨k, (hu_lt k).le.trans (by linarith), hx.1⟩
      exact measure_mono_null hNq_sub (measure_iUnion_null fun k => (hu_mem k).2)

/-- On any finite-measure interval `[a, b)`, the set of atoms of `G` is countable. -/
lemma countable_atoms_Ico (G : Measure ℝ) [IsLocallyFiniteMeasure G] (a b : ℝ) :
    {x ∈ Ico a b | G {x} ≠ 0}.Countable := by
  have hfin : G (Ico a b) ≠ ∞ :=
    (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have hsub : {x ∈ Ico a b | G {x} ≠ 0} ⊆
      ⋃ n : ℕ, {x ∈ Ico a b | ((n : ℝ≥0∞) + 1)⁻¹ ≤ G {x}} := by
    intro x hx
    have hpos : 0 < G {x} := pos_iff_ne_zero.2 hx.2
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    refine mem_iUnion.2 ⟨n, hx.1, ?_⟩
    exact (ENNReal.inv_le_inv.2 (le_add_of_nonneg_right zero_le_one)).trans hn.le
  refine (countable_iUnion fun n => Set.Finite.countable ?_).mono hsub
  set A : Set ℝ := {x ∈ Ico a b | ((n : ℝ≥0∞) + 1)⁻¹ ≤ G {x}}
  by_contra hinf
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩) hfin)
  obtain ⟨s, hs_sub, hs_card⟩ := (Set.Infinite.exists_subset_card_eq hinf k)
  have h1 : (k : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ∑ x ∈ s, G {x} := by
    calc (k : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
        = ∑ _x ∈ s, ((n : ℝ≥0∞) + 1)⁻¹ := by simp [hs_card]
      _ ≤ ∑ x ∈ s, G {x} := Finset.sum_le_sum fun x hx => (hs_sub hx).2
  have h2 : ∑ x ∈ s, G {x} ≤ G (Ico a b) := by
    rw [← measure_biUnion_finset (by intro x _ y _ hxy; simp [hxy]) (fun x _ => measurableSet_singleton x)]
    exact measure_mono (by intro y hy; rcases mem_iUnion₂.1 hy with ⟨x, hx, rfl⟩; exact (hs_sub hx).1)
  have h3 : (k : ℝ≥0∞) ≤ ((n : ℝ≥0∞) + 1) * G (Ico a b) := by
    have hpos : ((n : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have htop : ((n : ℝ≥0∞) + 1) ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
    calc (k : ℝ≥0∞)
        = (k : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ * ((n : ℝ≥0∞) + 1) := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hpos htop, mul_one]
      _ ≤ G (Ico a b) * ((n : ℝ≥0∞) + 1) := by gcongr; exact h1.trans h2
      _ = ((n : ℝ≥0∞) + 1) * G (Ico a b) := mul_comm _ _
  exact (not_le_of_gt hk) h3

/-- If a measure `ν` on `ℝ` satisfies `ν (Ioo c d) ≤ volume (Ioo c d)` for all `c d`,
then `ν C ≤ volume C` for every open `OrdConnected` set `C`. -/
lemma measure_le_volume_of_isOpen_ordConnected (ν : Measure ℝ)
    (hIoo : ∀ c d : ℝ, ν (Ioo c d) ≤ volume (Ioo c d))
    {C : Set ℝ} (hCo : IsOpen C) (hCc : C.OrdConnected) :
    ν C ≤ volume C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let S : ℕ → Set ℝ := fun n => C ∩ Icc (x₀ - n) (x₀ + n)
  let a : ℕ → ℝ := fun n => sInf (S n)
  let b : ℕ → ℝ := fun n => sSup (S n)
  have hS_ne : ∀ n : ℕ, (S n).Nonempty := fun n =>
    ⟨x₀, hx₀, by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hS_bb : ∀ n : ℕ, BddBelow (S n) := fun n => ⟨x₀ - n, fun x hx => hx.2.1⟩
  have hS_ba : ∀ n : ℕ, BddAbove (S n) := fun n => ⟨x₀ + n, fun x hx => hx.2.2⟩
  have hS_mono : Monotone S := fun m n hmn x hx =>
    ⟨hx.1, by linarith [hx.2.1, show (m : ℝ) ≤ n by exact_mod_cast hmn],
           by linarith [hx.2.2, show (m : ℝ) ≤ n by exact_mod_cast hmn]⟩
  have hsub : ∀ n : ℕ, Ioo (a n) (b n) ⊆ C := by
    intro n x hx
    obtain ⟨y, hy, hya⟩ := exists_lt_of_csInf_lt (hS_ne n) hx.1
    obtain ⟨z, hz, hbz⟩ := exists_lt_of_lt_csSup (hS_ne n) hx.2
    exact hCc.out hy.1 hz.1 ⟨hya.le, hbz.le⟩
  have hmono : Monotone (fun n => Ioo (a n) (b n)) := fun m n hmn =>
    Ioo_subset_Ioo (csInf_le_csInf (hS_bb n) (hS_ne m) (hS_mono hmn))
                   (csSup_le_csSup (hS_ba n) (hS_ne m) (hS_mono hmn))
  have hEq : C = ⋃ n : ℕ, Ioo (a n) (b n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.1 hCo x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (|x - x₀| + δ)
      refine mem_iUnion.2 ⟨n, ?_, ?_⟩
      · have hmem : x - δ / 2 ∈ S n := by
          refine ⟨hδ ?_, ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδpos)]
            linarith
          · have := neg_abs_le (x - x₀); linarith
          · have := le_abs_self (x - x₀); linarith
        exact (csInf_le (hS_bb n) hmem).trans_lt (by linarith)
      · have hmem : x + δ / 2 ∈ S n := by
          refine ⟨hδ ?_, ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (half_pos hδpos)]
            linarith
          · have := neg_abs_le (x - x₀); linarith
          · have := le_abs_self (x - x₀); linarith
        exact lt_of_lt_of_le (by linarith) (le_csSup (hS_ba n) hmem)
    · rintro hx
      rcases mem_iUnion.1 hx with ⟨n, hn⟩
      exact hsub n hn
  rw [hEq, hmono.measure_iUnion, hmono.measure_iUnion]
  exact iSup_mono fun n => hIoo (a n) (b n)

/-- If a measure `ν` on `ℝ` satisfies `ν (Ioo c d) ≤ volume (Ioo c d)` for all `c d`,
then `ν B = 0` whenever `volume B = 0`. -/
lemma measure_null_of_volume_null (ν : Measure ℝ)
    (hIoo : ∀ c d : ℝ, ν (Ioo c d) ≤ volume (Ioo c d))
    {B : Set ℝ} (hB : volume B = 0) : ν B = 0 := by
  have hopen : ∀ U : Set ℝ, IsOpen U → ν U ≤ volume U := by
    intro U hU
    set 𝒞 : Set (Set ℝ) := (fun x => connectedComponentIn U x) '' U
    have hdisj : 𝒞.PairwiseDisjoint id := by
      rintro C₁ ⟨x₁, hx₁, rfl⟩ C₂ ⟨x₂, hx₂, rfl⟩ hne
      exact Disjoint.symm <| by
        by_contra hnd
        rw [Set.not_disjoint_iff] at hnd
        rcases hnd with ⟨z, hz₂, hz₁⟩
        exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
    have h𝒞_open : ∀ C ∈ 𝒞, IsOpen C := by
      rintro _ ⟨x, _, rfl⟩
      exact hU.connectedComponentIn
    have h𝒞_count : 𝒞.Countable :=
      hdisj.countable_of_nonempty_interior fun C hC => by
        rcases hC with ⟨x, hx, rfl⟩
        dsimp only [id]
        rw [(hU.connectedComponentIn).interior_eq]
        exact ⟨x, mem_connectedComponentIn hx⟩
    have hU_eq : U = ⋃ C ∈ 𝒞, id C := by
      ext z
      constructor
      · intro hz; exact mem_biUnion ⟨z, hz, rfl⟩ (mem_connectedComponentIn hz)
      · rintro hz
        rcases mem_iUnion₂.1 hz with ⟨_, ⟨x, _, rfl⟩, hzx⟩
        exact connectedComponentIn_subset U x hzx
    rw [hU_eq]
    calc ν (⋃ C ∈ 𝒞, id C)
        = ∑' C : 𝒞, ν (id C.1) :=
          measure_biUnion (μ := ν) h𝒞_count hdisj (fun C hC => (h𝒞_open C hC).measurableSet)
      _ ≤ ∑' C : 𝒞, volume (id C.1) := by
          refine ENNReal.tsum_le_tsum fun C => ?_
          rcases C.2 with ⟨x, _, hxC⟩
          exact measure_le_volume_of_isOpen_ordConnected ν hIoo (h𝒞_open C.1 C.2)
            (hxC ▸ isPreconnected_connectedComponentIn.ordConnected)
      _ = volume (⋃ C ∈ 𝒞, id C) :=
          (measure_biUnion (μ := volume) h𝒞_count hdisj (fun C hC => (h𝒞_open C hC).measurableSet)).symm
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  obtain ⟨U, hBU, hUo, hUlt⟩ := B.exists_isOpen_lt_of_lt (ε : ℝ≥0∞) (by rw [hB]; exact ENNReal.coe_pos.2 hε)
  exact (measure_mono hBU).trans ((hopen U hUo).trans hUlt.le)

/-- Main theorem restricted to a bounded half-open interval `[a, b)`. -/
lemma main_on_Ico (F G : Measure ℝ) [IsLocallyFiniteMeasure F] [IsLocallyFiniteMeasure G]
    (hFG : F ≪ G) (a b : ℝ) (hab : a < b) :
    ∀ᵐ x ∂G, x ∈ Ico a b →
      Tendsto (fun h : ℝ => F (Ico x (x + h)) / G (Ico x (x + h)))
        (𝓝[>] 0) (𝓝 (F.rnDeriv G x)) := by
  have hGfin : G (Ico a b) ≠ ∞ :=
    ((measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hFfin : F (Ico a b) ≠ ∞ :=
    ((measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  set M : ℝ := (G (Ico a b)).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_ofReal : ENNReal.ofReal M = G (Ico a b) := ENNReal.ofReal_toReal hGfin
  -- Clamped cumulative distribution function of G on [a, b]
  let g : ℝ → ℝ := fun t =>
    if t ≤ a then 0 else if b ≤ t then M else (G (Ico a t)).toReal
  have hg_eq : ∀ t ∈ Icc a b, g t = (G (Ico a t)).toReal := by
    intro t ht
    by_cases hta : t ≤ a
    · have : t = a := le_antisymm hta ht.1
      simp [g, this]
    · by_cases htb : b ≤ t
      · have : t = b := le_antisymm ht.2 htb
        simp [g, this, not_le.2 hab, M]
      · simp [g, hta, htb]
  have hg_mono : Monotone g := by
    intro s t hst
    dsimp only [g]
    split_ifs with h1 h2 h3 h4 h5 <;>
      first
      | exact le_rfl
      | exact hM_nonneg
      | exact ENNReal.toReal_nonneg
      | linarith
      | exact ENNReal.toReal_mono hGfin (measure_mono (Ico_subset_Ico_right (by linarith)))
      | exact ENNReal.toReal_mono
          ((measure_mono (Ico_subset_Ico_right (by linarith))).trans_lt hGfin.lt_top).ne
          (measure_mono (Ico_subset_Ico_right hst))
  have hg_meas : Measurable g := hg_mono.measurable
  have hg_mem : ∀ t : ℝ, g t ∈ Icc 0 M := by
    intro t
    refine ⟨?_, ?_⟩
    · dsimp only [g]; split_ifs <;> first | exact le_rfl | exact hM_nonneg | exact ENNReal.toReal_nonneg
    · dsimp only [g]; split_ifs with h1 h2
      · exact hM_nonneg
      · exact le_rfl
      · exact ENNReal.toReal_mono hGfin (measure_mono (Ico_subset_Ico_right (by linarith)))
  have hG_Ico_eq : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      G (Ico x y) = ENNReal.ofReal (g y - g x) := by
    intro x y hx hy hxy
    have hsplit : Ico a y = Ico a x ∪ Ico x y := (Ico_union_Ico_eq_Ico hx.1 hxy).symm
    have hdisj : Disjoint (Ico a x) (Ico x y) := Ico_disjoint_Ico_same
    have hadd : G (Ico a y) = G (Ico a x) + G (Ico x y) := by
      rw [hsplit, measure_union hdisj measurableSet_Ico]
    have hfx : G (Ico a x) ≠ ∞ :=
      ((measure_mono (Ico_subset_Ico_right hx.2)).trans_lt hGfin.lt_top).ne
    have hfy : G (Ico a y) ≠ ∞ :=
      ((measure_mono (Ico_subset_Ico_right hy.2)).trans_lt hGfin.lt_top).ne
    have htoReal : (G (Ico x y)).toReal = g y - g x := by
      rw [hg_eq y hy, hg_eq x hx]
      have := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add hfx ((measure_mono (Ico_subset_Ico hx.1 hy.2)).trans_lt hGfin.lt_top).ne] at this
      linarith
    have hfinxy : G (Ico x y) ≠ ∞ :=
      ((measure_mono (Ico_subset_Ico hx.1 hy.2)).trans_lt hGfin.lt_top).ne
    rw [← htoReal, ENNReal.ofReal_toReal hfinxy]
  -- Left-continuity of g on (a, b]
  have hg_left_cont : ∀ t ∈ Ioc a b, ∀ u : ℝ, u < g t → ∃ s ∈ Ico a t, u < g s := by
    intro t ht u hu
    let s : ℕ → ℝ := fun n => max a (t - 1 / ((n : ℝ) + 1))
    have hs_mem : ∀ n, s n ∈ Ico a t := fun n =>
      ⟨le_max_left _ _, max_lt ht.1 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
    have hs_mono : Monotone s := fun m n hmn =>
      max_le_max_left a (by
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
          gcongr
        linarith)
    have hU : Ico a t = ⋃ n : ℕ, Ico a (s n) := by
      ext z
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - z))
        refine mem_iUnion.2 ⟨n, hz.1, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
        have hpos : 0 < t - z := by linarith [hz.2]
        have h1 : 1 / ((n : ℝ) + 1) < t - z := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 < (t - z) * n := (div_lt_iff₀ hpos).1 hn |>.trans_eq (mul_comm _ _)
          linarith
        linarith
      · rintro hz
        rcases mem_iUnion.1 hz with ⟨n, hzn⟩
        exact ⟨hzn.1, hzn.2.trans (hs_mem n).2⟩
    have hImono : Monotone (fun n => Ico a (s n)) := fun m n hmn => Ico_subset_Ico_right (hs_mono hmn)
    have hsup : ⨆ n : ℕ, G (Ico a (s n)) = G (Ico a t) := by
      rw [← hImono.measure_iUnion, ← hU]
    have hft : G (Ico a t) ≠ ∞ :=
      ((measure_mono (Ico_subset_Ico_right ht.2)).trans_lt hGfin.lt_top).ne
    rcases lt_or_ge u 0 with hu0 | hu0
    · exact ⟨a, ⟨le_rfl, ht.1⟩, by rw [hg_eq a ⟨le_rfl, hab.le⟩]; simpa using hu0⟩
    have hlt : ENNReal.ofReal u < G (Ico a t) := by
      rw [hg_eq t ⟨ht.1.le, ht.2⟩] at hu
      exact (ENNReal.ofReal_lt_iff_lt_toReal hu0 hft).2 hu
    rw [← hsup, lt_iSup_iff] at hlt
    rcases hlt with ⟨n, hn⟩
    refine ⟨s n, hs_mem n, ?_⟩
    rw [hg_eq (s n) ⟨(hs_mem n).1, (hs_mem n).2.le.trans ht.2⟩]
    have hfsn : G (Ico a (s n)) ≠ ∞ :=
      ((measure_mono (Ico_subset_Ico_right ((hs_mem n).2.le.trans ht.2))).trans_lt hGfin.lt_top).ne
    exact (ENNReal.ofReal_lt_iff_lt_toReal hu0 hfsn).1 hn
  -- Right-continuity of G and F on [a, b)
  have hmeas_right_tendsto : ∀ μ : Measure ℝ, IsLocallyFiniteMeasure μ → ∀ x : ℝ,
      Tendsto (fun h : ℝ => μ (Ico x (x + h))) (𝓝[>] 0) (𝓝 (μ {x})) := by
    intro μ _ x
    let s : ℕ → Set ℝ := fun n => Ico x (x + 1 / ((n : ℝ) + 1))
    have hanti : Antitone s := fun m n hmn => Ico_subset_Ico_right (by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith)
    have hI : (⋂ n : ℕ, s n) = {x} := by
      ext z
      simp only [mem_iInter, mem_Ico, mem_singleton_iff, s]
      constructor
      · intro hz
        refine le_antisymm ?_ (hz 0).1
        by_contra hgt
        push Not at hgt
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (z - x))
        have hpos : 0 < z - x := by linarith
        have h1 : 1 / ((n : ℝ) + 1) < z - x := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 < (z - x) * n := (div_lt_iff₀ hpos).1 hn |>.trans_eq (mul_comm _ _)
          linarith
        linarith [(hz n).2]
      · rintro rfl n
        exact ⟨le_rfl, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    have htend : Tendsto (fun n : ℕ => μ (s n)) atTop (𝓝 (μ {x})) := by
      rw [← hI]
      exact tendsto_measure_iInter_atTop (fun n => measurableSet_Ico.nullMeasurableSet) hanti
        ⟨0, (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top |>.ne⟩
    refine tendsto_order.2 ⟨fun z hz => ?_, fun z hz => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact hz.trans_le (measure_mono (fun y hy => by subst hy; exact ⟨le_rfl, by linarith [mem_Ioi.1 hh]⟩))
    · obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hz)).exists
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] with h hh
      exact (measure_mono (Ico_subset_Ico_right (by linarith [hh.2]))).trans_lt hn
  have hg_right_tendsto : ∀ x ∈ Ico a b,
      Tendsto (fun h : ℝ => G (Ico x (x + h))) (𝓝[>] 0) (𝓝 (G {x})) :=
    fun x _ => hmeas_right_tendsto G inferInstance x
  have hF_right_tendsto : ∀ x ∈ Ico a b,
      Tendsto (fun h : ℝ => F (Ico x (x + h))) (𝓝[>] 0) (𝓝 (F {x})) :=
    fun x _ => hmeas_right_tendsto F inferInstance x
  -- Define quantile map τ : ℝ → ℝ (clamped to [a, b])
  let τ : ℝ → ℝ := fun u =>
    if u < 0 then a else if M ≤ u then b else sInf {t ∈ Icc a b | u < g t}
  have hτ_set_ne : ∀ u ∈ Ico 0 M, {t ∈ Icc a b | u < g t}.Nonempty := fun u hu =>
    ⟨b, ⟨hab.le, le_rfl⟩, by rw [hg_eq b ⟨hab.le, le_rfl⟩]; exact hu.2⟩
  have hτ_set_bb : ∀ u : ℝ, BddBelow {t ∈ Icc a b | u < g t} := fun _ => ⟨a, fun _ ht => ht.1.1⟩
  have hτ_mem_Icc : ∀ u : ℝ, τ u ∈ Icc a b := by
    intro u
    dsimp only [τ]
    split_ifs with h1 h2
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · have hu : u ∈ Ico 0 M := ⟨le_of_not_gt h1, lt_of_not_ge h2⟩
      exact ⟨le_csInf (hτ_set_ne u hu) (fun _ ht => ht.1.1),
             csInf_le (hτ_set_bb u) ⟨⟨hab.le, le_rfl⟩, by rw [hg_eq b ⟨hab.le, le_rfl⟩]; exact hu.2⟩⟩
  have hτ_mono : Monotone τ := by
    intro u v huv
    dsimp only [τ]
    split_ifs <;>
      first
      | exact le_rfl
      | exact hab.le
      | linarith
      | exact le_csInf (hτ_set_ne v ⟨by linarith, by linarith⟩) (fun _ ht => ht.1.1)
      | exact csInf_le (hτ_set_bb u) ⟨⟨hab.le, le_rfl⟩, by rw [hg_eq b ⟨hab.le, le_rfl⟩]; linarith⟩
      | exact csInf_le_csInf (hτ_set_bb u) (hτ_set_ne v ⟨by linarith, by linarith⟩)
          (fun t ht => ⟨ht.1, lt_of_le_of_lt huv ht.2⟩)
  have hτ_meas : Measurable τ := hτ_mono.measurable
  -- Exact Galois equivalence: τ u < t ↔ u < g t
  have hτ_lt_iff : ∀ u ∈ Ico 0 M, ∀ t ∈ Icc a b, τ u < t ↔ u < g t := by
    intro u hu t ht
    have hτu : τ u = sInf {s ∈ Icc a b | u < g s} := by
      simp [τ, not_lt.2 hu.1, not_le.2 hu.2]
    rw [hτu]
    constructor
    · intro hlt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (hτ_set_ne u hu) hlt
      exact hs.2.trans_le (hg_mono hst.le)
    · intro hlt
      by_cases hta : t = a
      · rw [hta, hg_eq a ⟨le_rfl, hab.le⟩] at hlt; simp at hlt; linarith [hu.1]
      · obtain ⟨s, hs, hus⟩ := hg_left_cont t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩ u hlt
        exact (csInf_le (hτ_set_bb u) ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hus⟩).trans_lt hs.2
  have hτ_preimage_Ico : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      τ ⁻¹' Ico x y ∩ Ico 0 M = Ico (g x) (g y) := by
    intro x y hx hy hxy
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hu⟩
      exact ⟨not_lt.1 ((hτ_lt_iff u hu x hx).not.1 (not_lt.2 h1)),
             (hτ_lt_iff u hu y hy).1 h2⟩
    · rintro ⟨h1, h2⟩
      have hu : u ∈ Ico 0 M :=
        ⟨(hg_mem x).1.trans h1, h2.trans_le (hg_mem y).2⟩
      exact ⟨⟨not_lt.1 ((hτ_lt_iff u hu x hx).not.2 (not_lt.2 h1)),
              (hτ_lt_iff u hu y hy).2 h2⟩, hu⟩
  -- Pushforward of Lebesgue measure on [0, M) along τ equals G restricted to [a, b)
  have hmap : Measure.map τ (volume.restrict (Ico 0 M)) = G.restrict (Ico a b) := by
    haveI : IsFiniteMeasure (Measure.map τ (volume.restrict (Ico 0 M))) := by
      constructor
      rw [Measure.map_apply hτ_meas MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
          Real.volume_Ico, sub_zero]
      exact ENNReal.ofReal_lt_top
    refine Measure.ext_of_Ico_finite _ _ ?_ (fun x y hxy => ?_)
    · rw [Measure.map_apply hτ_meas MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
          Real.volume_Ico, sub_zero, hM_ofReal, Measure.restrict_apply_univ]
    · rw [Measure.map_apply hτ_meas measurableSet_Ico, Measure.restrict_apply (hτ_meas measurableSet_Ico),
          Measure.restrict_apply measurableSet_Ico]
      have hR : Ico x y ∩ Ico a b = Ico (max x a) (min y b) := Ico_inter_Ico
      rcases le_or_gt (min y b) (max x a) with hempty | hne_I
      · have hR_emp : Ico x y ∩ Ico a b = ∅ := by rw [hR, Ico_eq_empty_of_le hempty]
        have hL_emp : τ ⁻¹' Ico x y ∩ Ico 0 M = ∅ := by
          ext u
          simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro h1 hu
          have hτu_mem : τ u ∈ Ico a b :=
            ⟨(hτ_mem_Icc u).1,
             (hτ_lt_iff u hu b ⟨hab.le, le_rfl⟩).2 (by rw [hg_eq b ⟨hab.le, le_rfl⟩]; exact hu.2)⟩
          have : τ u ∈ Ico x y ∩ Ico a b := ⟨h1, hτu_mem⟩
          rw [hR_emp] at this; exact this
        rw [hL_emp, hR_emp]; simp
      · set x' := max x a
        set y' := min y b
        have hx'_mem : x' ∈ Icc a b := ⟨le_max_right _ _, hne_I.le.trans (min_le_right _ _)⟩
        have hy'_mem : y' ∈ Icc a b := ⟨(le_max_right _ _).trans hne_I.le, min_le_right _ _⟩
        have hL : τ ⁻¹' Ico x y ∩ Ico 0 M = τ ⁻¹' Ico x' y' ∩ Ico 0 M := by
          ext u
          simp only [mem_inter_iff, mem_preimage]
          constructor
          · rintro ⟨h1, hu⟩
            have hτu_mem : τ u ∈ Ico a b :=
              ⟨(hτ_mem_Icc u).1,
               (hτ_lt_iff u hu b ⟨hab.le, le_rfl⟩).2 (by rw [hg_eq b ⟨hab.le, le_rfl⟩]; exact hu.2)⟩
            exact ⟨hR ▸ ⟨h1, hτu_mem⟩, hu⟩
          · rintro ⟨h1, hu⟩
            exact ⟨(hR.symm ▸ h1).1, hu⟩
        rw [hL, hR, hτ_preimage_Ico x' y' hx'_mem hy'_mem hne_I.le, Real.volume_Ico,
            hG_Ico_eq x' y' hx'_mem hy'_mem hne_I.le]
  -- Radon-Nikodym derivative φ = F.rnDeriv G and pulled-back L¹ function ψ
  let φ : ℝ → ℝ≥0∞ := F.rnDeriv G
  have hφ_meas : Measurable φ := Measure.measurable_rnDeriv F G
  have hF_eq : ∀ s : Set ℝ, MeasurableSet s → F s = ∫⁻ t in s, φ t ∂G := by
    intro s hs
    have hwd : G.withDensity φ = F := Measure.withDensity_rnDeriv_eq F G hFG
    rw [← hwd, withDensity_apply _ hs]
  have hF_Ico_eq : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      F (Ico x y) = ∫⁻ u in Ico (g x) (g y), φ (τ u) ∂volume := by
    intro x y hx hy hxy
    rw [hF_eq _ measurableSet_Ico]
    have hres : ∫⁻ t in Ico x y, φ t ∂G = ∫⁻ t in Ico x y, φ t ∂(G.restrict (Ico a b)) := by
      rw [Measure.restrict_restrict measurableSet_Ico,
          inter_eq_self_of_subset_left (Ico_subset_Ico hx.1 hy.2)]
    rw [hres, ← hmap, setLIntegral_map measurableSet_Ico hφ_meas hτ_meas,
        Measure.restrict_restrict (hτ_meas measurableSet_Ico),
        hτ_preimage_Ico x y hx hy hxy]
  have hφ_int_G : ∫⁻ t in Ico a b, φ t ∂G ≠ ∞ := by
    rw [← hF_eq _ measurableSet_Ico]; exact hFfin
  have hφ_ne_top_G : ∀ᵐ t ∂G, t ∈ Ico a b → φ t ≠ ∞ := by
    have h := ae_lt_top hφ_meas hφ_int_G
    rw [ae_restrict_iff' measurableSet_Ico] at h
    exact h.mono fun t ht hmem => (ht hmem).ne
  have hφτ_int : ∫⁻ u in Ico 0 M, φ (τ u) ∂volume ≠ ∞ := by
    have := hF_Ico_eq a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    rw [hg_eq a ⟨le_rfl, hab.le⟩, hg_eq b ⟨hab.le, le_rfl⟩] at this
    simp only [Ico_self, measure_empty, ENNReal.toReal_zero] at this
    rw [← this]; exact hFfin
  have hφτ_ne_top : ∀ᵐ u ∂(volume.restrict (Ico 0 M)), φ (τ u) ≠ ∞ :=
    (ae_lt_top (hφ_meas.comp hτ_meas) hφτ_int).mono fun _ hu => hu.ne
  let ψ : ℝ → ℝ := fun u => if u ∈ Ico 0 M then (φ (τ u)).toReal else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite measurableSet_Ico (ENNReal.measurable_toReal.comp (hφ_meas.comp hτ_meas)) measurable_const
  have hψ_int : Integrable ψ volume := by
    refine ⟨hψ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u => by dsimp [ψ]; split_ifs <;> positivity)]
    have hle : (∫⁻ u, ENNReal.ofReal (ψ u) ∂volume) ≤ ∫⁻ u in Ico 0 M, φ (τ u) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_mono fun u => ?_
      dsimp only [ψ, indicator]
      split_ifs with hu
      · exact ENNReal.ofReal_toReal_le
      · simp
    exact hle.trans_lt hφτ_int.lt_top
  have hψ_integral_Ico : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      ∫ u in Ico (g x) (g y), ψ u ∂volume = (F (Ico x y)).toReal := by
    intro x y hx hy hxy
    have hsub : Ico (g x) (g y) ⊆ Ico 0 M := by
      intro u hu
      exact ⟨(hg_mem x).1.trans hu.1, hu.2.trans_le (hg_mem y).2⟩
    have hF_Ico_eq' : F (Ico x y) = ∫⁻ u in Ico (g x) (g y), φ (τ u) ∂volume :=
      hF_Ico_eq x y hx hy hxy
    have hne : ∀ᵐ u ∂(volume.restrict (Ico (g x) (g y))), (φ ∘ τ) u < ∞ :=
      (ae_restrict_of_ae_restrict_of_subset hsub hφτ_ne_top).mono fun _ hu => hu.lt_top
    have h1 : ∫ u in Ico (g x) (g y), ψ u ∂volume =
        ∫ u in Ico (g x) (g y), ((φ ∘ τ) u).toReal ∂volume :=
      setIntegral_congr_fun measurableSet_Ico fun u hu => by dsimp only [ψ, Function.comp_apply]; rw [if_pos (hsub hu)]
    rw [h1, integral_toReal (hφ_meas.comp hτ_meas).aemeasurable hne]
    simp only [Function.comp_apply, ← hF_Ico_eq']
  -- Bad set B ⊆ [0, M) of non-Lebesgue points of ψ has volume 0
  have hLDT : ∀ᵐ u ∂volume, HasDerivAt (fun v => ∫ w in (0 : ℝ)..v, ψ w) (ψ u) u :=
    (LocallyIntegrable.ae_hasDerivAt_integral hψ_int.locallyIntegrable).mono fun u hu => hu 0
  set B : Set ℝ := {u ∈ Ico 0 M | ¬ HasDerivAt (fun v => ∫ w in (0 : ℝ)..v, ψ w) (ψ u) u}
  have hB_null : volume B = 0 := by
    have h := hLDT
    rw [ae_iff] at h
    exact measure_mono_null (fun u hu => hu.2) h
  -- Non-atoms set S₀ and pushforward ν = g_* (G|_{S₀}) ≤ volume
  set S₀ : Set ℝ := {x ∈ Ico a b | G {x} = 0}
  have hS₀_meas : MeasurableSet S₀ := by
    have hEq : S₀ = Ico a b \ {x ∈ Ico a b | G {x} ≠ 0} := by
      ext x; simp only [S₀, Set.mem_sdiff, mem_ofPred_eq]; tauto
    rw [hEq]
    exact measurableSet_Ico.diff (countable_atoms_Ico G a b).measurableSet
  let ν : Measure ℝ := Measure.map g (G.restrict S₀)
  have hν_Ioo : ∀ c d : ℝ, ν (Ioo c d) ≤ volume (Ioo c d) := by
    intro c d
    rw [Measure.map_apply hg_meas measurableSet_Ioo, Measure.restrict_apply (hg_meas measurableSet_Ioo)]
    set S : Set ℝ := g ⁻¹' Ioo c d ∩ S₀
    rcases S.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · have hS_bb : BddBelow S := ⟨a, fun x hx => hx.2.1.1⟩
      have hS_ba : BddAbove S := ⟨b, fun x hx => hx.2.1.2.le⟩
      set p := sInf S
      set q := sSup S
      have hS_sub : S ⊆ Ioo p q ∪ (S ∩ {p}) ∪ (S ∩ {q}) := by
        intro x hx
        have hp : p ≤ x := csInf_le hS_bb hx
        have hq : x ≤ q := le_csSup hS_ba hx
        rcases eq_or_lt_of_le hp with rfl | hpx
        · exact Or.inl (Or.inr ⟨hx, rfl⟩)
        · rcases eq_or_lt_of_le hq with rfl | hxq
          · exact Or.inr ⟨hx, rfl⟩
          · exact Or.inl (Or.inl ⟨hpx, hxq⟩)
      have hp_null : G (S ∩ {p}) = 0 := by
        by_cases h : p ∈ S
        · exact measure_mono_null inter_subset_right h.2.2
        · have : S ∩ {p} = ∅ := by ext x; simp; rintro hx rfl; exact h hx
          simp [this]
      have hq_null : G (S ∩ {q}) = 0 := by
        by_cases h : q ∈ S
        · exact measure_mono_null inter_subset_right h.2.2
        · have : S ∩ {q} = ∅ := by ext x; simp; rintro hx rfl; exact h hx
          simp [this]
      have hGS_le : G S ≤ G (Ioo p q) := by
        calc G S ≤ G (Ioo p q ∪ (S ∩ {p}) ∪ (S ∩ {q})) := measure_mono hS_sub
          _ ≤ G (Ioo p q ∪ (S ∩ {p})) + G (S ∩ {q}) := measure_union_le _ _
          _ ≤ G (Ioo p q) + G (S ∩ {p}) + G (S ∩ {q}) := by gcongr; exact measure_union_le _ _
          _ = G (Ioo p q) := by rw [hp_null, hq_null, add_zero, add_zero]
      have hcd : c < d := by
        rcases hne with ⟨x, hx⟩
        exact hx.1.1.trans hx.1.2
      rw [Real.volume_Ioo]
      refine hGS_le.trans ?_
      rcases le_or_gt q p with hqp | hpq
      · simp [Ioo_eq_empty_of_le hqp]
      · obtain ⟨u, hu_anti, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hne hS_bb
        obtain ⟨v, hv_mono, hv_lim, hv_mem⟩ := exists_seq_tendsto_sSup hne hS_ba
        have hIoo_sub : Ioo p q ⊆ ⋃ n : ℕ, Ico (u n) (v n) := by
          intro z hz
          obtain ⟨n₁, hn₁⟩ := (hu_lim.eventually (gt_mem_nhds hz.1)).exists
          obtain ⟨n₂, hn₂⟩ := (hv_lim.eventually (lt_mem_nhds hz.2)).exists
          refine mem_iUnion.2 ⟨max n₁ n₂, ?_, ?_⟩
          · exact (hu_anti (le_max_left _ _)).trans hn₁.le
          · exact hn₂.trans_le (hv_mono (le_max_right _ _))
        have hImono : Monotone (fun n => Ico (u n) (v n)) := fun m n hmn =>
          Ico_subset_Ico (hu_anti hmn) (hv_mono hmn)
        calc G (Ioo p q)
            ≤ G (⋃ n : ℕ, Ico (u n) (v n)) := measure_mono hIoo_sub
          _ = ⨆ n : ℕ, G (Ico (u n) (v n)) := hImono.measure_iUnion
          _ ≤ ENNReal.ofReal (d - c) := by
              refine iSup_le fun n => ?_
              rcases le_or_gt (u n) (v n) with huv | hvu
              · have hum : u n ∈ Icc a b := ⟨(hu_mem n).2.1.1, (hu_mem n).2.1.2.le⟩
                have hvm : v n ∈ Icc a b := ⟨(hv_mem n).2.1.1, (hv_mem n).2.1.2.le⟩
                rw [hG_Ico_eq (u n) (v n) hum hvm huv]
                exact ENNReal.ofReal_le_ofReal (by linarith [(hu_mem n).1.1, (hv_mem n).1.2])
              · simp [Ico_eq_empty_of_le hvu.le]
  set B' : Set ℝ := toMeasurable volume B
  have hB'_null : volume B' = 0 := by rw [measure_toMeasurable, hB_null]
  have hbad_null : G (g ⁻¹' B ∩ S₀) = 0 := by
    refine measure_mono_null (inter_subset_inter_left S₀ (preimage_mono (subset_toMeasurable volume B))) ?_
    have hνB' : ν B' = 0 := measure_null_of_volume_null ν hν_Ioo hB'_null
    rwa [Measure.map_apply hg_meas (measurableSet_toMeasurable volume B),
         Measure.restrict_apply (hg_meas (measurableSet_toMeasurable volume B))] at hνB'
  have hae_not_bad : ∀ᵐ x ∂G, x ∉ g ⁻¹' B ∩ S₀ := by
    rw [ae_iff]
    convert hbad_null using 2
    ext x; simp
  -- Assemble all a.e. conditions
  filter_upwards [ae_pos_Ico G, hφ_ne_top_G, hae_not_bad] with x hpos hφne hnbad hx
  have hφx_ne : φ x ≠ ∞ := hφne hx
  by_cases hatom : G {x} = 0
  · -- Non-atom case: use Lebesgue differentiation of ψ at g x
    have hxS₀ : x ∈ S₀ := ⟨hx, hatom⟩
    have hgB : g x ∉ B := fun h => hnbad ⟨h, hxS₀⟩
    have hgx_mem : g x ∈ Ico 0 M := by
      refine ⟨(hg_mem x).1, ?_⟩
      have hmid : x + (b - x) / 2 ∈ Icc a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
      have hpos' : 0 < G (Ico x (x + (b - x) / 2)) := hpos _ (by linarith [hx.2])
      rw [hG_Ico_eq x (x + (b - x) / 2) ⟨hx.1, hx.2.le⟩ hmid (by linarith [hx.2])] at hpos'
      have hlt : g x < g (x + (b - x) / 2) := by
        have := ENNReal.ofReal_pos.1 hpos'; linarith
      exact hlt.trans_le (hg_mem _).2
    have hderiv : HasDerivAt (fun v => ∫ w in (0 : ℝ)..v, ψ w) (ψ (g x)) (g x) := by
      by_contra h
      exact hgB ⟨hgx_mem, h⟩
    -- Since g (x + h) > g x for all small h > 0, τ (g x) = x
    have hτ_gx : τ (g x) = x := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        push Not at hgt
        set δ := min (b - x) (τ (g x) - x) / 2
        have hδ : 0 < δ := half_pos (lt_min (by linarith [hx.2]) (by linarith))
        have hδ_le1 : δ ≤ (b - x) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hδ_le2 : δ ≤ (τ (g x) - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hxδ_mem : x + δ ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2, hδ_le1]⟩
        have hpos' : 0 < G (Ico x (x + δ)) := hpos δ hδ
        rw [hG_Ico_eq x (x + δ) ⟨hx.1, hx.2.le⟩ hxδ_mem (by linarith)] at hpos'
        have hlt : g x < g (x + δ) := by
          have := ENNReal.ofReal_pos.1 hpos'; linarith
        have := (hτ_lt_iff (g x) hgx_mem (x + δ) hxδ_mem).2 hlt
        linarith [hδ_le2, hgt]
      · by_contra hlt
        push Not at hlt
        have := (hτ_lt_iff (g x) hgx_mem x ⟨hx.1, hx.2.le⟩).1 hlt
        exact lt_irrefl _ this
    have hψ_gx : ψ (g x) = (φ x).toReal := by simp only [ψ, if_pos hgx_mem, hτ_gx]
    -- Show g (x + h) → g x from the right as h → 0+
    have hg_tendsto : Tendsto (fun h : ℝ => g (x + h)) (𝓝[>] 0) (𝓝[>] (g x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hsub_tend : Tendsto (fun h : ℝ => (G (Ico x (x + h))).toReal) (𝓝[>] 0) (𝓝 0) := by
          have h1 := (ENNReal.continuousAt_toReal (by simp [hatom])).tendsto.comp (hg_right_tendsto x hx)
          change Tendsto (fun h : ℝ => (G (Ico x (x + h))).toReal) (𝓝[>] 0) (𝓝 (G {x}).toReal) at h1
          simpa [hatom] using h1
        have hadd_tend : Tendsto (fun h : ℝ => g x + (G (Ico x (x + h))).toReal) (𝓝[>] 0) (𝓝 (g x)) := by
          simpa using tendsto_const_nhds.add hsub_tend
        refine hadd_tend.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show 0 < b - x by linarith [hx.2])] with h hh
        have hxh_mem : x + h ∈ Icc a b := ⟨by linarith [hx.1, hh.1], by linarith [hh.2]⟩
        rw [hG_Ico_eq x (x + h) ⟨hx.1, hx.2.le⟩ hxh_mem (by linarith [hh.1]),
            ENNReal.toReal_ofReal (sub_nonneg.2 (hg_mono (by linarith [hh.1])))]
        ring
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < b - x by linarith [hx.2])] with h hh
        have hxh_mem : x + h ∈ Icc a b := ⟨by linarith [hx.1, hh.1], by linarith [hh.2]⟩
        have hpos' : 0 < G (Ico x (x + h)) := hpos h hh.1
        rw [hG_Ico_eq x (x + h) ⟨hx.1, hx.2.le⟩ hxh_mem (by linarith [hh.1])] at hpos'
        have := ENNReal.ofReal_pos.1 hpos'
        change g x < g (x + h)
        linarith
    -- Compose with slope of primitive of ψ at g x
    have hslope : Tendsto (fun h : ℝ =>
        (g (x + h) - g x)⁻¹ * ((∫ w in (0 : ℝ)..g (x + h), ψ w) - ∫ w in (0 : ℝ)..g x, ψ w))
        (𝓝[>] 0) (𝓝 (φ x).toReal) := by
      rw [← hψ_gx]
      have hd := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsWithin_mono (g x) (fun y hy => ne_of_gt hy))
      refine (hd.comp hg_tendsto).congr fun h => ?_
      simp [slope_def_field, div_eq_inv_mul]
    have hreal_tend : Tendsto (fun h : ℝ => (F (Ico x (x + h)) / G (Ico x (x + h))).toReal)
        (𝓝[>] 0) (𝓝 (φ x).toReal) := by
      refine hslope.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < b - x by linarith [hx.2])] with h hh
      have hxh_mem : x + h ∈ Icc a b := ⟨by linarith [hx.1, hh.1], by linarith [hh.2]⟩
      have hInt_diff : (∫ w in (0 : ℝ)..g (x + h), ψ w) - ∫ w in (0 : ℝ)..g x, ψ w =
          ∫ w in g x..g (x + h), ψ w :=
        intervalIntegral.integral_interval_sub_left
          (hψ_int.intervalIntegrable) (hψ_int.intervalIntegrable)
      have hIco_eq : ∫ w in g x..g (x + h), ψ w = (F (Ico x (x + h))).toReal := by
        rw [intervalIntegral.integral_of_le (hg_mono (by linarith [hh.1])),
            ← integral_Ico_eq_integral_Ioc,
            hψ_integral_Ico x (x + h) ⟨hx.1, hx.2.le⟩ hxh_mem (by linarith [hh.1])]
      have hGeq : g (x + h) - g x = (G (Ico x (x + h))).toReal := by
        rw [hG_Ico_eq x (x + h) ⟨hx.1, hx.2.le⟩ hxh_mem (by linarith [hh.1]),
            ENNReal.toReal_ofReal (sub_nonneg.2 (hg_mono (by linarith [hh.1])))]
      rw [hInt_diff, hIco_eq, hGeq, ENNReal.toReal_div, div_eq_inv_mul]
    have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_tend
    rw [ENNReal.ofReal_toReal hφx_ne] at hofReal
    refine hofReal.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < b - x by linarith [hx.2])] with h hh
    have hFne : F (Ico x (x + h)) ≠ ∞ :=
      ((measure_mono (Ico_subset_Ico hx.1 (by linarith [hh.2]))).trans_lt hFfin.lt_top).ne
    have hGpos' : G (Ico x (x + h)) ≠ 0 := (hpos h hh.1).ne'
    exact ENNReal.ofReal_toReal (ENNReal.div_ne_top hFne hGpos')
  · -- Atom case: F [x, x+h) / G [x, x+h) → F {x} / G {x} = φ x
    have hGsing_ne : G {x} ≠ ∞ :=
      ((measure_mono (singleton_subset_iff.2 hx)).trans_lt hGfin.lt_top).ne
    have hFsing_ne : F {x} ≠ ∞ :=
      ((measure_mono (singleton_subset_iff.2 hx)).trans_lt hFfin.lt_top).ne
    have hFsing_eq : F {x} = φ x * G {x} := by
      rw [hF_eq {x} (measurableSet_singleton x), Measure.restrict_singleton,
          lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
    have hdiv_eq : F {x} / G {x} = φ x := by
      rw [hFsing_eq, ENNReal.mul_div_cancel_right hatom hGsing_ne]
    change Tendsto (fun h : ℝ => F (Ico x (x + h)) / G (Ico x (x + h))) (𝓝[>] 0) (𝓝 (φ x))
    rw [← hdiv_eq]
    exact ENNReal.Tendsto.div (hF_right_tendsto x hx) (Or.inr hatom) (hg_right_tendsto x hx) (Or.inr hFsing_ne)

end OMA.P_mo_231237_c2

theorem OMA.solution : type_of% @OMA.S_mo_231237_c2.main := by
  intro F G hF hG hFG
  letI : MeasureTheory.IsLocallyFiniteMeasure F := hF
  letI : MeasureTheory.IsLocallyFiniteMeasure G := hG
  have hall : ∀ᵐ x ∂G, ∀ n : ℤ, x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) →
      Filter.Tendsto (fun h : ℝ => F (Set.Ico x (x + h)) / G (Set.Ico x (x + h)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (F.rnDeriv G x)) :=
    MeasureTheory.ae_all_iff.2 fun n =>
      OMA.P_mo_231237_c2.main_on_Ico F G hFG (n : ℝ) ((n : ℝ) + 1) (by linarith)
  filter_upwards [OMA.P_mo_231237_c2.ae_pos_Ico G, hall] with x hpos hlim
  exact ⟨hpos, hlim ⌊x⌋ ⟨Int.floor_le x, Int.lt_floor_add_one x⟩⟩

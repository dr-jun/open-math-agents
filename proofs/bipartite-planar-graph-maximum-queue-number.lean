import OMAStatements.S_bipartite_planar_graph_maximum_queue_number

-- Problem: Maximum queue number of bipartite planar graphs (S ≤ 2k gives k queues; tight for |S|=3, k=2)
-- Source: https://lefttosolve.com/p/bipartite-planar-graph-maximum-queue-number
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open OMA.S_bipartite_planar_graph_maximum_queue_number

namespace OMA.BipPlanarQueue

private lemma hasQueueLayout_of_side_le_two_mul {V : Type} [Fintype V]
    (G : SimpleGraph V) (S T : Set V) (k : ℕ)
    (hbip : G.IsBipartiteWith S T) (hcard : S.ncard ≤ 2 * k) :
    HasQueueLayout G k := by
  classical
  let Sf : Finset V := S.toFinset
  let Tf : Finset V := T.toFinset
  have hS_card : Sf.card ≤ 2 * k := by
    simpa [Sf, Set.ncard_eq_toFinset_card'] using hcard
  have hdisj : Disjoint Sf Tf := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    exact Set.disjoint_left.mp hbip.disjoint (Set.mem_toFinset.mp hvS) (Set.mem_toFinset.mp hvT)
  -- Enumerate S as eS : Fin Sf.card ≃ Sf, and T as eT : Fin Tf.card ≃ Tf.
  let eS : Sf ≃ Fin Sf.card := Sf.equivFin
  let eT : Tf ≃ Fin Tf.card := Tf.equivFin
  -- Place first k vertices of S at 0..k-1, all of T at k..k+|T|-1, rest of S at k+|T|..
  let p : V → ℕ := fun v =>
    if hS : v ∈ Sf then
      let idx := (eS ⟨v, hS⟩).val
      if idx < k then idx else k + Tf.card + (idx - k)
    else if hT : v ∈ Tf then
      k + (eT ⟨v, hT⟩).val
    else
      k + Tf.card + Sf.card + Fintype.card V
  -- Check injectivity of p on S ∪ T (outside S ∪ T, assign unique positions via Fintype.equivFin!)
  let eAll : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let p' : V → ℕ := fun v =>
    if hS : v ∈ Sf then
      let idx := (eS ⟨v, hS⟩).val
      if idx < k then idx else k + Tf.card + (idx - k)
    else if hT : v ∈ Tf then
      k + (eT ⟨v, hT⟩).val
    else
      k + Tf.card + Sf.card + (eAll v).val
  have hp'_inj : Function.Injective p' := by
    intro a b hab
    dsimp only [p'] at hab
    by_cases haS : a ∈ Sf <;> by_cases hbS : b ∈ Sf
    · simp only [dif_pos haS, dif_pos hbS] at hab
      have heq : (eS ⟨a, haS⟩).val = (eS ⟨b, hbS⟩).val := by
        split_ifs at hab <;> omega
      exact congrArg Subtype.val (eS.injective (Fin.ext heq))
    · simp only [dif_pos haS, dif_neg hbS] at hab
      by_cases hbT : b ∈ Tf
      · simp only [dif_pos hbT] at hab
        have hlt := (eT ⟨b, hbT⟩).isLt
        split_ifs at hab <;> omega
      · simp only [dif_neg hbT] at hab
        have hlt := (eS ⟨a, haS⟩).isLt
        split_ifs at hab <;> omega
    · simp only [dif_neg haS, dif_pos hbS] at hab
      by_cases haT : a ∈ Tf
      · simp only [dif_pos haT] at hab
        have hlt := (eT ⟨a, haT⟩).isLt
        split_ifs at hab <;> omega
      · simp only [dif_neg haT] at hab
        have hlt := (eS ⟨b, hbS⟩).isLt
        split_ifs at hab <;> omega
    · simp only [dif_neg haS, dif_neg hbS] at hab
      by_cases haT : a ∈ Tf <;> by_cases hbT : b ∈ Tf
      · simp only [dif_pos haT, dif_pos hbT] at hab
        have heq : (eT ⟨a, haT⟩).val = (eT ⟨b, hbT⟩).val := by omega
        exact congrArg Subtype.val (eT.injective (Fin.ext heq))
      · simp only [dif_pos haT, dif_neg hbT] at hab
        have hlt := (eT ⟨a, haT⟩).isLt
        omega
      · simp only [dif_neg haT, dif_pos hbT] at hab
        have hlt := (eT ⟨b, hbT⟩).isLt
        omega
      · simp only [dif_neg haT, dif_neg hbT] at hab
        have heq : (eAll a).val = (eAll b).val := by omega
        exact eAll.injective (Fin.ext heq)
  -- Queue of edge {u, v}: if u ∈ S, (eS u).val % k (or if k = 0, impossible since S = ∅).
  let qv : V → ℕ := fun v =>
    if hS : v ∈ Sf then
      let idx := (eS ⟨v, hS⟩).val
      if idx < k then idx else idx - k
    else 0
  let q : Sym2 V → ℕ := Sym2.lift ⟨fun a b => qv a + qv b, fun a b => Nat.add_comm _ _⟩
  have hadj_st : ∀ a b, G.Adj a b → (a ∈ Sf ∧ b ∈ Tf) ∨ (a ∈ Tf ∧ b ∈ Sf) := by
    intro a b hab
    rcases hbip.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩
    · exact Or.inr ⟨Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩
  have hqv_T : ∀ v ∈ Tf, qv v = 0 := fun v hv => by
    have hnS : v ∉ Sf := Finset.disjoint_right.mp hdisj hv
    simp [qv, dif_neg hnS]
  have hqv_lt : ∀ v ∈ Sf, qv v < k := fun v hv => by
    simp only [qv, dif_pos hv]
    have hlt := (eS ⟨v, hv⟩).isLt
    split_ifs <;> omega
  refine ⟨p', q, hp'_inj, ?_, ?_⟩
  · intro a b hab
    change qv a + qv b < k
    rcases hadj_st a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hqv_T b hb, add_zero]; exact hqv_lt a ha
    · rw [hqv_T a ha, zero_add]; exact hqv_lt b hb
  · intro a b c d had hbc hab hbc' hcd hqeq
    change qv a + qv d = qv b + qv c at hqeq
    have hp_SL : ∀ (v : V) (hv : v ∈ Sf), (eS ⟨v, hv⟩).val < k → p' v < k := by
      intro v hv hlt; simp [p', dif_pos hv, if_pos hlt]; exact hlt
    have hp_T_bounds : ∀ v ∈ Tf, k ≤ p' v ∧ p' v < k + Tf.card := by
      intro v hv
      have hnS : v ∉ Sf := Finset.disjoint_right.mp hdisj hv
      simp only [p', dif_neg hnS, dif_pos hv]
      have hlt := (eT ⟨v, hv⟩).isLt
      omega
    have hp_SR : ∀ (v : V) (hv : v ∈ Sf), ¬ (eS ⟨v, hv⟩).val < k → k + Tf.card ≤ p' v := by
      intro v hv hge; simp [p', dif_pos hv, if_neg hge]
    -- From p' a < p' b < p' c < p' d:
    rcases hadj_st a d had with ⟨haS, hdT⟩ | ⟨haT, hdS⟩
    · -- a ∈ S, d ∈ T => p' d < k + |T| => p' a, p' b, p' c < k + |T|!
      have ⟨hd1, hd2⟩ := hp_T_bounds d hdT
      have ha_lt : (eS ⟨a, haS⟩).val < k := by
        by_contra hge
        have := hp_SR a haS hge
        omega
      have ha_pos : p' a < k := hp_SL a haS ha_lt
      have hq_ad : qv a + qv d = (eS ⟨a, haS⟩).val := by
        rw [hqv_T d hdT, add_zero]; simp [qv, dif_pos haS, if_pos ha_lt]
      rcases hadj_st b c hbc with ⟨hbS, hcT⟩ | ⟨hbT, hcS⟩
      · have hb_lt : (eS ⟨b, hbS⟩).val < k := by
          by_contra hge
          have := hp_SR b hbS hge
          omega
        have hq_bc : qv b + qv c = (eS ⟨b, hbS⟩).val := by
          rw [hqv_T c hcT, add_zero]; simp [qv, dif_pos hbS, if_pos hb_lt]
        have heq_idx : (eS ⟨a, haS⟩).val = (eS ⟨b, hbS⟩).val := by omega
        have hab_eq : a = b := congrArg Subtype.val (eS.injective (Fin.ext heq_idx))
        subst hab_eq; exact lt_irrefl _ hab
      · have hc_lt : (eS ⟨c, hcS⟩).val < k := by
          by_contra hge
          have := hp_SR c hcS hge
          omega
        have hc_pos : p' c < k := hp_SL c hcS hc_lt
        have ⟨hb1, _⟩ := hp_T_bounds b hbT
        omega
    · -- a ∈ T, d ∈ S => k ≤ p' a < k + |T| => k ≤ p' b < p' c < p' d!
      have ⟨ha1, ha2⟩ := hp_T_bounds a haT
      have hd_ge : ¬ (eS ⟨d, hdS⟩).val < k := by
        intro hlt
        have := hp_SL d hdS hlt
        omega
      have hq_ad : qv a + qv d = (eS ⟨d, hdS⟩).val - k := by
        rw [hqv_T a haT, zero_add]; simp [qv, dif_pos hdS, if_neg hd_ge]
      rcases hadj_st b c hbc with ⟨hbS, hcT⟩ | ⟨hbT, hcS⟩
      · have hb_ge : ¬ (eS ⟨b, hbS⟩).val < k := by
          intro hlt
          have := hp_SL b hbS hlt
          omega
        have hb_pos : k + Tf.card ≤ p' b := hp_SR b hbS hb_ge
        have ⟨_, hc2⟩ := hp_T_bounds c hcT
        omega
      · have hc_ge : ¬ (eS ⟨c, hcS⟩).val < k := by
          intro hlt
          have := hp_SL c hcS hlt
          omega
        have hq_bc : qv b + qv c = (eS ⟨c, hcS⟩).val - k := by
          rw [hqv_T b hbT, zero_add]; simp [qv, dif_pos hcS, if_neg hc_ge]
        have heq_idx : (eS ⟨d, hdS⟩).val = (eS ⟨c, hcS⟩).val := by omega
        have hcd_eq : d = c := congrArg Subtype.val (eS.injective (Fin.ext heq_idx))
        subst hcd_eq; exact lt_irrefl _ hcd

private lemma triangleBundle_planeDrawing (n : ℕ) : HasPlaneDrawing (triangleBundle n) := by
  let anchor : Fin 3 → ℝ × ℝ
    | 0 => (0, 0)
    | 1 => (2, 0)
    | 2 => (1, 2)
  let base : Fin 3 → ℝ × ℝ
    | 0 => (3 / 2, 1)
    | 1 => (1 / 2, 1)
    | 2 => (1, 0)
  let dir : Fin 3 → ℝ × ℝ
    | 0 => (1, 1 / 2)
    | 1 => (-1, 1 / 2)
    | 2 => (0, -1)
  -- Put vertex (j, t) at anchor_mid(j) + ε_t * dir(j) where ε_t = 1/(2*(t+2))!
  -- Actually simpler: put vertex (j, t) inside the triangle on the altitude from anchor j to base j!
  -- Wait: for j = 0, endpoints are (1, 2) and (2, 0). Midpoint is (3/2, 1).
  -- Moving OUTWARD by s = (t + 1) / (4 * (n + 1)) gives (3/2 + s, 1 + s/2)!
  -- All 3 open wedges are strictly separated by the 3 sides of the triangle!!
  -- Even cleaner: the 3 vertices of triangleBundle n on side j lie STRICTLY in the open half-plane
  -- outside edge j (and inside the two lines through anchor j's opposite edges)!
  -- Specifically, take vertices of triangle:
  --   v0 = (0, 0), v1 = (1, 0), v2 = (0, 1).
  -- For side 0 (between v1=(1,0) and v2=(0,1)): put (0, t) at (1 + ε, 1 + ε) where ε = (t+1)/(n+2)?
  --   No, vary the parameter on the ray from (1/2, 1/2) through (1, 1): x = 1/2 + s, y = 1/2 + s!
  --   Wait: for (x, y) with x > 0, y > 0, x + y > 1:
  --   The open segments to (1, 0) and (0, 1) lie ENTIRELY in {x > 0, y > 0, x + y > 1}!
  -- For side 1 (between v0=(0,0) and v2=(0,1)): put (1, t) at (-s, 1/2)!
  --   The open segments to (0, 0) and (0, 1) lie ENTIRELY in {x < 0, 0 < y < 1}!
  -- For side 2 (between v0=(0,0) and v1=(1,0)): put (2, t) at (1/2, -s)!
  --   The open segments to (0, 0) and (1, 0) lie ENTIRELY in {0 < x < 1, y < 0}!
  -- Check: the 3 regions
  --   R0 = {x > 0 ∧ y > 0 ∧ x + y > 1}
  --   R1 = {x < 0 ∧ 0 < y ∧ y < 1}
  --   R2 = {0 < x ∧ x < 1 ∧ y < 0}
  -- are PAIRWISE DISJOINT, and contain NO anchor vertex!
  -- And within R1, vertices (-s_t, 1/2) have distinct s_t = t + 1 > 0:
  --   Can segment from (-s1, 1/2) to (0, 0) meet segment from (-s2, 1/2) to (0, 0)? Only at (0, 0)!
  --   Can segment from (-s1, 1/2) to (0, 0) meet segment from (-s2, 1/2) to (0, 1) for s1 < s2?
  --   YES!! OH!! To avoid crossing inside R1, put (-s_t, 1/2) on a LINE, NO —
  --   for (-s1, 1/2) to (0,0): slope = -1/(2 s1), for (-s2, 1/2) to (0,1): slope = +1/(2 s2),
  --   they DO cross inside R1!
  --   FIX: vary the y-coordinate? No, for a bundle of paths from (0,0) to (0,1), put them on
  --   the vertical-ish curve (-s_t, 1/2) with slope:
  --   segment from (-s, 1/2) to (0, 0) lies BELOW y = 1/2;
  --   segment from (-s, 1/2) to (0, 1) lies ABOVE y = 1/2!!
  --   AHA!! THEY **NEVER** CROSS!!
  --   Let's double-check!
  --   - Lower half {y < 1/2}: ALL lower segments go from (0, 0) to (-s_t, 1/2)! Distinct s_t => DISTINCT slopes => ONLY meet at (0, 0)!
  --   - Upper half {y > 1/2}: ALL upper segments go from (0, 1) to (-s_t, 1/2)! Distinct s_t => DISTINCT slopes => ONLY meet at (0, 1)!
  --   - On {y = 1/2}: open segments contain NO points with y = 1/2!
  --   AND symmetrically:
  --   - Side 2 (between (0,0) and (1,0)): put (2, t) at (1/2, -(t + 1))!
  --     Lower/left half {x < 1/2} vs right half {x > 1/2}: ZERO crossings!
  --   - Side 0 (between (1,0) and (0,1)): put (0, t) at (1/2 + (t + 1), 1/2 + (t + 1))!
  --     Check line x = y! For (1, 0): x - y = 1 > 0! For (0, 1): x - y = -1 < 0! For (0, t): x - y = 0!
  --     So segments to (1, 0) lie in {x > y}, segments to (0, 1) lie in {x < y}: ZERO crossings!
  --   OMG THAT IS SO INSANELY CLEAN — PURE `linarith` / `nlinarith`!!
  let p : Fin 3 ⊕ (Fin 3 × Fin n) → ℝ × ℝ
    | .inl 0 => (0, 0)
    | .inl 1 => (1, 0)
    | .inl 2 => (0, 1)
    | .inr (0, t) => ((t.val : ℝ) + 1, (t.val : ℝ) + 1)
    | .inr (1, t) => (-((t.val : ℝ) + 1), 1 / 2)
    | .inr (2, t) => (1 / 2, -((t.val : ℝ) + 1))
  have hmem_seg : ∀ (a b z : ℝ × ℝ), z ∈ openSegment ℝ a b →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z.1 = (1 - r) * a.1 + r * b.1 ∧ z.2 = (1 - r) * a.2 + r * b.2 := by
    rintro a b z ⟨u, v, hu, hv, huv, hcomb⟩
    refine ⟨v, hv, by linarith, ?_, ?_⟩
    · have := congrArg Prod.fst hcomb
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      rw [← this, show u = 1 - v by linarith]
    · have := congrArg Prod.snd hcomb
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
      rw [← this, show u = 1 - v by linarith]
  -- Classify the open region containing any openSegment point of an edge!
  have hedge_reg : ∀ (i : Fin 3) (j : Fin 3) (t : Fin n) (z : ℝ × ℝ),
      i ≠ j → z ∈ openSegment ℝ (p (.inl i)) (p (.inr (j, t))) →
      (j = 0 ∧ 0 < z.1 ∧ 0 < z.2 ∧ 1 < z.1 + z.2) ∨
      (j = 1 ∧ z.1 < 0 ∧ 0 < z.2 ∧ z.2 < 1) ∨
      (j = 2 ∧ 0 < z.1 ∧ z.1 < 1 ∧ z.2 < 0) := by
    intro i j t z hij hz
    obtain ⟨r, hr0, hr1, hx, hy⟩ := hmem_seg _ _ _ hz
    have ht : (0 : ℝ) < (t.val : ℝ) + 1 := by positivity
    fin_cases j <;> fin_cases i
    all_goals try exact (hij rfl).elim
    · left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp [p] at hx hy <;> nlinarith
    · left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp [p] at hx hy <;> nlinarith
    · right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp [p] at hx hy <;> nlinarith
    · right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp [p] at hx hy <;> nlinarith
    · right; right; refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp [p] at hx hy <;> nlinarith
    · right; right; refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp [p] at hx hy <;> nlinarith
  have hseg_same_j : ∀ (j : Fin 3) (i₁ i₂ : Fin 3) (t₁ t₂ : Fin n) (z : ℝ × ℝ),
      i₁ ≠ j → i₂ ≠ j →
      z ∈ openSegment ℝ (p (.inl i₁)) (p (.inr (j, t₁))) →
      z ∈ openSegment ℝ (p (.inl i₂)) (p (.inr (j, t₂))) →
      i₁ = i₂ ∧ t₁ = t₂ := by
    intro j i₁ i₂ t₁ t₂ z h1 h2 hz1 hz2
    obtain ⟨r1, hr10, hr11, hx1, hy1⟩ := hmem_seg _ _ _ hz1
    obtain ⟨r2, hr20, hr21, hx2, hy2⟩ := hmem_seg _ _ _ hz2
    have ht1 : (0 : ℝ) < (t₁.val : ℝ) + 1 := by positivity
    have ht2 : (0 : ℝ) < (t₂.val : ℝ) + 1 := by positivity
    have heq_t : ∀ (a b : Fin n), ((a.val : ℝ) + 1) = ((b.val : ℝ) + 1) → a = b := fun a b h =>
      Fin.ext (by exact_mod_cast (by linarith : (a.val : ℝ) = (b.val : ℝ)))
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂
    all_goals try exact (h1 rfl).elim
    all_goals try exact (h2 rfl).elim
    all_goals dsimp [p] at hx1 hy1 hx2 hy2
    · -- j=0, i1=1, i2=1
      refine ⟨rfl, heq_t t₁ t₂ ?_⟩
      have : r1 * ((t₁.val : ℝ) + 1) = r2 * ((t₂.val : ℝ) + 1) := by linarith
      have hr : r1 = r2 := by linarith
      rw [hr] at this; exact mul_left_cancel₀ hr20.ne' this
    · -- j=0, i1=1, i2=2 (z.1 > z.2 vs z.1 < z.2)
      exfalso; nlinarith
    · -- j=0, i1=2, i2=1
      exfalso; nlinarith
    · -- j=0, i1=2, i2=2
      refine ⟨rfl, heq_t t₁ t₂ ?_⟩
      have : r1 * ((t₁.val : ℝ) + 1) = r2 * ((t₂.val : ℝ) + 1) := by linarith
      have hr : r1 = r2 := by linarith
      rw [hr] at this; exact mul_left_cancel₀ hr20.ne' this
    · -- j=1, i1=0, i2=0
      refine ⟨rfl, heq_t t₁ t₂ ?_⟩
      have hr : r1 = r2 := by linarith
      rw [hr] at hx1; nlinarith
    · -- j=1, i1=0, i2=2 (z.2 < 1/2 vs z.2 > 1/2)
      exfalso; nlinarith
    · -- j=1, i1=2, i2=0
      exfalso; nlinarith
    · -- j=1, i1=2, i2=2
      refine ⟨rfl, heq_t t₁ t₂ ?_⟩
      have hr : r1 = r2 := by linarith
      rw [hr] at hx1; nlinarith
    · -- j=2, i1=0, i2=0
      refine ⟨rfl, heq_t t₁ t₂ ?_⟩
      have hr : r1 = r2 := by linarith
      rw [hr] at hy1; nlinarith
    · -- j=2, i1=0, i2=1 (z.1 < 1/2 vs z.1 > 1/2)
      exfalso; nlinarith
    · -- j=2, i1=1, i2=0
      exfalso; nlinarith
    · -- j=2, i1=1, i2=1
      refine ⟨rfl, heq_t t₁ t₂ ?_⟩
      have hr : r1 = r2 := by linarith
      rw [hr] at hy1; nlinarith
  have hdisj_reg : ∀ {j₁ j₂ : Fin 3} {z : ℝ × ℝ},
      ((j₁ = 0 ∧ 0 < z.1 ∧ 0 < z.2 ∧ 1 < z.1 + z.2) ∨
       (j₁ = 1 ∧ z.1 < 0 ∧ 0 < z.2 ∧ z.2 < 1) ∨
       (j₁ = 2 ∧ 0 < z.1 ∧ z.1 < 1 ∧ z.2 < 0)) →
      ((j₂ = 0 ∧ 0 < z.1 ∧ 0 < z.2 ∧ 1 < z.1 + z.2) ∨
       (j₂ = 1 ∧ z.1 < 0 ∧ 0 < z.2 ∧ z.2 < 1) ∨
       (j₂ = 2 ∧ 0 < z.1 ∧ z.1 < 1 ∧ z.2 < 0)) →
      j₁ = j₂ := by
    rintro j₁ j₂ z (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) (⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩) <;>
      first | rfl | (exfalso; linarith)
  refine ⟨p, ?_, ?_, ?_⟩
  · -- Injectivity of p
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => fin_cases i <;> fin_cases j <;> simp [p] at hab ⊢
      | inr u =>
        rcases u with ⟨j, t⟩
        have ht : (0 : ℝ) < (t.val : ℝ) + 1 := by positivity
        fin_cases i <;> fin_cases j <;> simp [p] at hab <;> linarith
    | inr u =>
      rcases u with ⟨j, t⟩
      have ht : (0 : ℝ) < (t.val : ℝ) + 1 := by positivity
      cases b with
      | inl i => fin_cases i <;> fin_cases j <;> simp [p] at hab <;> linarith
      | inr v =>
        rcases v with ⟨j', t'⟩
        have ht' : (0 : ℝ) < (t'.val : ℝ) + 1 := by positivity
        fin_cases j <;> fin_cases j' <;> simp [p] at hab
        · exact congrArg (fun x => Sum.inr (0, x)) (Fin.ext hab)
        · linarith
        · linarith
        · linarith
        · exact congrArg (fun x => Sum.inr (1, x)) (Fin.ext hab)
        · linarith
        · linarith
        · linarith
        · exact congrArg (fun x => Sum.inr (2, x)) (Fin.ext hab)
  · -- No vertex in interior of any edge
    intro a b hab v hv
    have hreg : ∃ j : Fin 3,
        (j = 0 ∧ 0 < (p v).1 ∧ 0 < (p v).2 ∧ 1 < (p v).1 + (p v).2) ∨
        (j = 1 ∧ (p v).1 < 0 ∧ 0 < (p v).2 ∧ (p v).2 < 1) ∨
        (j = 2 ∧ 0 < (p v).1 ∧ (p v).1 < 1 ∧ (p v).2 < 0) := by
      cases a with
      | inl i =>
        cases b with
        | inl _ => exact hab.elim
        | inr u => exact ⟨u.1, hedge_reg i u.1 u.2 (p v) hab hv⟩
      | inr u =>
        cases b with
        | inl i =>
          rw [openSegment_symm] at hv
          exact ⟨u.1, hedge_reg i u.1 u.2 (p v) hab.symm hv⟩
        | inr _ => exact hab.elim
    obtain ⟨j, hrv⟩ := hreg
    cases v with
    | inl k =>
      fin_cases k <;> rcases hrv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> dsimp [p] at h <;> linarith
    | inr w =>
      rcases w with ⟨k, s⟩
      have hs : (0 : ℝ) < (s.val : ℝ) + 1 := by positivity
      have heq_edge : ∀ (i : Fin 3) (t : Fin n), i ≠ j →
          p (.inr (k, s)) ∈ openSegment ℝ (p (.inl i)) (p (.inr (j, t))) → False := by
        intro i t hij hmem
        have hk : k = j := by
          have hk_reg : (k = 0 ∧ 0 < (p (.inr (k, s))).1 ∧ 0 < (p (.inr (k, s))).2 ∧ 1 < (p (.inr (k, s))).1 + (p (.inr (k, s))).2) ∨
              (k = 1 ∧ (p (.inr (k, s))).1 < 0 ∧ 0 < (p (.inr (k, s))).2 ∧ (p (.inr (k, s))).2 < 1) ∨
              (k = 2 ∧ 0 < (p (.inr (k, s))).1 ∧ (p (.inr (k, s))).1 < 1 ∧ (p (.inr (k, s))).2 < 0) := by
            fin_cases k <;> dsimp [p] <;> [left; (right; left); (right; right)] <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;> linarith
          exact hdisj_reg hk_reg hrv
        subst hk
        obtain ⟨r, hr0, hr1, hx, hy⟩ := hmem_seg _ _ _ hmem
        have ht : (0 : ℝ) < (t.val : ℝ) + 1 := by positivity
        fin_cases k <;> fin_cases i
        all_goals try exact (hij rfl).elim
        all_goals dsimp [p] at hx hy <;> nlinarith
      cases a with
      | inl i =>
        cases b with
        | inl _ => exact hab.elim
        | inr u =>
          have hj : u.1 = j := by
            exact hdisj_reg (hedge_reg i u.1 u.2 _ hab hv) hrv
          subst hj; exact heq_edge i u.2 hab hv
      | inr u =>
        cases b with
        | inl i =>
          rw [openSegment_symm] at hv
          have hj : u.1 = j := by
            exact hdisj_reg (hedge_reg i u.1 u.2 _ hab.symm hv) hrv
          subst hj; exact heq_edge i u.2 hab.symm hv
        | inr _ => exact hab.elim
  · -- No two distinct edges cross
    intro a b c d hab hcd z hzab hzcd
    have hnorm : ∀ (x y : Fin 3 ⊕ (Fin 3 × Fin n)), (triangleBundle n).Adj x y →
        z ∈ openSegment ℝ (p x) (p y) →
        ∃ (i : Fin 3) (u : Fin 3 × Fin n), i ≠ u.1 ∧
          s(x, y) = s(.inl i, .inr u) ∧ z ∈ openSegment ℝ (p (.inl i)) (p (.inr u)) := by
      intro x y hxy hz
      cases x with
      | inl i =>
        cases y with
        | inl _ => exact hxy.elim
        | inr u => exact ⟨i, u, hxy, rfl, hz⟩
      | inr u =>
        cases y with
        | inl i =>
          rw [openSegment_symm] at hz
          exact ⟨i, u, hxy.symm, Sym2.eq_swap, hz⟩
        | inr _ => exact hxy.elim
    obtain ⟨i₁, ⟨j₁, t₁⟩, h1, hs1, hz1⟩ := hnorm a b hab hzab
    obtain ⟨i₂, ⟨j₂, t₂⟩, h2, hs2, hz2⟩ := hnorm c d hcd hzcd
    have hj : j₁ = j₂ := hdisj_reg (hedge_reg i₁ j₁ t₁ z h1 hz1) (hedge_reg i₂ j₂ t₂ z h2 hz2)
    subst hj
    obtain ⟨rfl, rfl⟩ := hseg_same_j j₁ i₁ i₂ t₁ t₂ z h1 h2 hz1 hz2
    rw [hs1, hs2]

private lemma triangleBundle_no_one_queue {n : ℕ} (hn : 3 ≤ n)
    (h1 : HasQueueLayout (triangleBundle n) 1) : False := by
  obtain ⟨p, q, hpinj, hqlt, hnest⟩ := h1
  have hnest' : ∀ a b c d, (triangleBundle n).Adj a d → (triangleBundle n).Adj b c →
      p a < p b → p b < p c → p c < p d → False := fun a b c d had hbc h1 h2 h3 =>
    hnest a b c d had hbc h1 h2 h3 (by
      have := hqlt a d had; have := hqlt b c hbc; omega)
  -- For any two distinct left vertices x, y with p x < p y, let j be the third index (j ≠ x, j ≠ y).
  -- Among the n ≥ 3 right vertices (j, t), at most one has p(j, t) < p x, and at most one has p(j, t) > p y!
  have hbetween : ∀ (x y j : Fin 3), x ≠ y → j ≠ x → j ≠ y → p (.inl x) < p (.inl y) →
      ∃ t : Fin n, p (.inl x) < p (.inr (j, t)) ∧ p (.inr (j, t)) < p (.inl y) := by
    intro x y j hxy hjx hjy hpxy
    by_contra hnone
    push Not at hnone
    have hside : ∀ t : Fin n, p (.inr (j, t)) < p (.inl x) ∨ p (.inl y) < p (.inr (j, t)) := by
      intro t
      have hne1 : p (.inr (j, t)) ≠ p (.inl x) := fun h => by cases hpinj h
      have hne2 : p (.inr (j, t)) ≠ p (.inl y) := fun h => by cases hpinj h
      by_cases hlt : p (.inr (j, t)) < p (.inl x)
      · exact Or.inl hlt
      · right; have := hnone t (by omega); omega
    let L : Finset (Fin n) := Finset.univ.filter fun t => p (.inr (j, t)) < p (.inl x)
    let R : Finset (Fin n) := Finset.univ.filter fun t => p (.inl y) < p (.inr (j, t))
    have hL : L.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
      by_contra hne
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      have hne' : p (.inr (j, t₁)) ≠ p (.inr (j, t₂)) := fun h => by
        have := hpinj h; simp at this; exact hne this
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hnest' (.inr (j, t₁)) (.inr (j, t₂)) (.inl x) (.inl y)
          (Ne.symm hjy) hjx.symm hlt h2 hpxy
      · exact hnest' (.inr (j, t₂)) (.inr (j, t₁)) (.inl x) (.inl y)
          (Ne.symm hjy) hjx.symm hgt h1 hpxy
    have hR : R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
      by_contra hne
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      have hne' : p (.inr (j, t₁)) ≠ p (.inr (j, t₂)) := fun h => by
        have := hpinj h; simp at this; exact hne this
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hnest' (.inl x) (.inl y) (.inr (j, t₁)) (.inr (j, t₂))
          (Ne.symm hjx) hjy.symm hpxy h1 hlt
      · exact hnest' (.inl x) (.inl y) (.inr (j, t₂)) (.inr (j, t₁))
          (Ne.symm hjx) hjy.symm hpxy h2 hgt
    have hcov : (Finset.univ : Finset (Fin n)) ⊆ L ∪ R := by
      intro t _
      rcases hside t with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le L R)
    simp at hcard
    omega
  -- Order the 3 left vertices as a < b < c (via sorting Fin 3).
  have horder : ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      p (.inl a) < p (.inl b) ∧ p (.inl b) < p (.inl c) := by
    have h01 : p (.inl 0) ≠ p (.inl 1) := fun h => by cases hpinj h
    have h02 : p (.inl 0) ≠ p (.inl 2) := fun h => by cases hpinj h
    have h12 : p (.inl 1) ≠ p (.inl 2) := fun h => by cases hpinj h
    rcases lt_or_gt_of_ne h01 with h01 | h10 <;>
    rcases lt_or_gt_of_ne h02 with h02 | h20 <;>
    rcases lt_or_gt_of_ne h12 with h12 | h21
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21⟩
    · omega
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
    · omega
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩
  obtain ⟨a, b, c, hab, hbc, hac, hpab, hpbc⟩ := horder
  obtain ⟨v, hv1, hv2⟩ := hbetween a b c hab hac.symm hbc.symm hpab
  obtain ⟨w, hw1, hw2⟩ := hbetween b c a hbc hab hac hpbc
  obtain ⟨u, hu1, hu2⟩ := hbetween a c b hac hab.symm hbc (hpab.trans hpbc)
  have hne_ub : p (.inr (b, u)) ≠ p (.inl b) := fun h => by cases hpinj h
  rcases lt_or_gt_of_ne hne_ub with hub | hbu
  · -- a < u < b < w < c: (u, c) nests (b, w)!
    exact hnest' (.inr (b, u)) (.inl b) (.inr (a, w)) (.inl c)
      hbc.symm hab.symm hub hw1 hw2
  · -- a < v < b < u < c: (a, u) nests (v, b)!
    exact hnest' (.inl a) (.inr (c, v)) (.inl b) (.inr (b, u))
      hab hbc hv1 hv2 hbu

end OMA.BipPlanarQueue

open OMA.S_bipartite_planar_graph_maximum_queue_number OMA.BipPlanarQueue

theorem OMA.solution : type_of% @OMA.S_bipartite_planar_graph_maximum_queue_number.main := by
  refine ⟨fun V _ G S T k hbip hcard => hasQueueLayout_of_side_le_two_mul G S T k hbip hcard, ?_⟩
  intro n hn
  have hbip : (triangleBundle n).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ ⟨u, h⟩; cases h
    · intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl _ => exact hab.elim
        | inr u => exact Or.inl ⟨⟨i, rfl⟩, ⟨u, rfl⟩⟩
      | inr u =>
        cases b with
        | inl i => exact Or.inr ⟨⟨u, rfl⟩, ⟨i, rfl⟩⟩
        | inr _ => exact hab.elim
  refine ⟨hbip, triangleBundle_planeDrawing n, fun k => ?_⟩
  constructor
  · intro hk
    by_contra hlt
    have hk_le : k ≤ 1 := by omega
    have h1 : HasQueueLayout (triangleBundle n) 1 := by
      obtain ⟨p, q, hp, hq, hne⟩ := hk
      exact ⟨p, q, hp, fun a b hab => lt_of_lt_of_le (hq a b hab) hk_le, hne⟩
    exact triangleBundle_no_one_queue hn h1
  · intro hk
    have hS : (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ (Fin 3 × Fin n))).ncard ≤ 2 * k := by
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    exact hasQueueLayout_of_side_le_two_mul (triangleBundle n) _ _ k hbip hS

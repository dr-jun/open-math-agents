import OMAStatements.S_mo_402670_c2

-- Problem: Weighted enumeration of binary (s,s+1)-cores by a finite matrix product
-- Source: https://lefttosolve.com/p/mo-402670-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open OMA.S_mo_402670_c2

namespace OMA.Mo402670C2

private def validAt (s : ℕ) (Q : Multiset ℕ) (p r : ℕ) : Prop :=
  ∀ c : ℕ, 1 ≤ c → c ≤ p →
    let h := p - c + 1 + (Q.filter (fun q => c ≤ q)).card + r
    h ≠ s ∧ h ≠ s + 1

private instance decValidAt (s : ℕ) (Q : Multiset ℕ) (p r : ℕ) :
    Decidable (validAt s Q p r) := by
  unfold validAt
  exact decidable_of_iff
    (∀ k ∈ Finset.range p,
      p - (k + 1) + 1 + (Q.filter (fun q => k + 1 ≤ q)).card + r ≠ s ∧
      p - (k + 1) + 1 + (Q.filter (fun q => k + 1 ≤ q)).card + r ≠ s + 1)
    ⟨fun h c h1 h2 => by
       simpa [show c - 1 + 1 = c by omega] using h (c - 1) (Finset.mem_range.mpr (by omega)),
     fun h k hk => h (k + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))⟩

private def maskOf (s : ℕ) (Q : Multiset ℕ) (p : ℕ) : Mask s :=
  fun r => decide (validAt s Q p r.val)

private lemma validAt_iff_testBit {s : ℕ} (hs : 1 ≤ s) (Q : Multiset ℕ) {p : ℕ} (hp : 1 ≤ p)
    (hQ : ∀ q ∈ Q, q < p) (r : ℕ) :
    validAt s Q p r ↔ testBit s (maskOf s Q p) r = true := by
  unfold testBit maskOf
  split_ifs with hr
  · simp [decide_eq_true_eq]
  · by_cases hgt : s < r
    · simp only [decide_eq_true hgt, iff_true]
      intro c h1 h2
      have hge : s + 1 < p - c + 1 + (Q.filter (fun q => c ≤ q)).card + r := by omega
      exact ⟨by omega, by omega⟩
    · simp only [decide_eq_false hgt, Bool.false_eq_true, iff_false]
      intro hv
      have hfilt : Q.filter (fun q => p ≤ q) = 0 :=
        Multiset.filter_eq_nil.mpr fun q hq => by have := hQ q hq; omega
      have hbad := hv p hp le_rfl
      rw [hfilt, Multiset.card_zero] at hbad
      omega

private lemma maskOf_zero (s : ℕ) : maskOf s 0 1 = fun _ => true := by
  funext r
  simp only [maskOf, decide_eq_true_eq]
  intro c h1 h2
  have hc : c = 1 := by omega
  subst hc
  simp only [Nat.sub_self, Multiset.filter_zero, Multiset.card_zero, add_zero]
  have := r.isLt
  omega

private lemma advance_maskOf {s p : ℕ} (hs : 1 ≤ s) (Q : Multiset ℕ) (hQ : ∀ q ∈ Q, q < p)
    (hp : 1 ≤ p) (m : ℕ) :
    advance s p m (maskOf s Q p) = maskOf s (Q + Multiset.replicate m p) (2 * p) := by
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [advance, Bool.and_eq_true, decide_eq_true_eq, ← validAt_iff_testBit hs Q hp hQ,
    maskOf, decide_eq_true_eq]
  constructor
  · rintro ⟨hpr, hv⟩ c h1 h2
    by_cases hcp : c ≤ p
    · have hrep : (Multiset.replicate m p).filter (fun q => c ≤ q) = Multiset.replicate m p :=
        Multiset.filter_eq_self.mpr fun q hq => by
          rw [Multiset.eq_of_mem_replicate hq]; exact hcp
      have hfilt : (Q + Multiset.replicate m p).filter (fun q => c ≤ q) =
          Q.filter (fun q => c ≤ q) + Multiset.replicate m p := by
        rw [Multiset.filter_add, hrep]
      rw [hfilt, Multiset.card_add, Multiset.card_replicate]
      have := hv c h1 hcp
      have heq : 2 * p - c + 1 + ((Q.filter (fun q => c ≤ q)).card + m) + r.val =
          p - c + 1 + (Q.filter (fun q => c ≤ q)).card + (p + m + r.val) := by omega
      rw [heq]
      exact this
    · have hfilt : (Q + Multiset.replicate m p).filter (fun q => c ≤ q) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro q hq
        rcases Multiset.mem_add.mp hq with hq | hq
        · have := hQ q hq; omega
        · rw [Multiset.eq_of_mem_replicate hq]; omega
      rw [hfilt, Multiset.card_zero]
      have hr := r.isLt
      omega
  · intro hv
    constructor
    · by_contra hge
      have hge' : s ≤ p + r.val := Nat.le_of_not_lt hge
      have hr := r.isLt
      let c := 2 * p + 1 + r.val - s
      have hc1 : 1 ≤ c := by omega
      have hc2 : c ≤ 2 * p := by omega
      have hfilt : (Q + Multiset.replicate m p).filter (fun q => c ≤ q) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro q hq
        rcases Multiset.mem_add.mp hq with hq | hq
        · have := hQ q hq; omega
        · rw [Multiset.eq_of_mem_replicate hq]; omega
      have hbad := hv c hc1 hc2
      rw [hfilt, Multiset.card_zero] at hbad
      exact hbad.1 (by omega)
    · intro c h1 h2
      have hrep : (Multiset.replicate m p).filter (fun q => c ≤ q) = Multiset.replicate m p :=
        Multiset.filter_eq_self.mpr fun q hq => by
          rw [Multiset.eq_of_mem_replicate hq]; exact h2
      have hfilt : (Q + Multiset.replicate m p).filter (fun q => c ≤ q) =
          Q.filter (fun q => c ≤ q) + Multiset.replicate m p := by
        rw [Multiset.filter_add, hrep]
      have := hv c h1 (by omega)
      rw [hfilt, Multiset.card_add, Multiset.card_replicate] at this
      have heq : 2 * p - c + 1 + ((Q.filter (fun q => c ≤ q)).card + m) + r.val =
          p - c + 1 + (Q.filter (fun q => c ≤ q)).card + (p + m + r.val) := by omega
      rwa [heq] at this

private lemma mem_choices_iff {s : ℕ} (hs : 1 ≤ s) (Q : Multiset ℕ) {p : ℕ} (hp : 1 ≤ p)
    (hQ : ∀ q ∈ Q, q < p) (m : ℕ) :
    m ∈ choices s (maskOf s Q p) ↔ ∀ r < m, validAt s Q p r := by
  rw [choices, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩ r hr
    exact (validAt_iff_testBit hs Q hp hQ r).mpr (h r (Finset.mem_range.mpr hr))
  · intro h
    refine ⟨?_, fun r hr => (validAt_iff_testBit hs Q hp hQ r).mp (h r (Finset.mem_range.mp hr))⟩
    by_contra hge
    have hge' : s ≤ m := Nat.le_of_not_lt hge
    have hfilt : Q.filter (fun q => p ≤ q) = 0 :=
      Multiset.filter_eq_nil.mpr fun q hq => by have := hQ q hq; omega
    have hbad := h (s - 1) (by omega) p hp le_rfl
    rw [hfilt, Multiset.card_zero] at hbad
    exact hbad.1 (by omega)

private def isBinaryBelow (j : ℕ) (P : Multiset ℕ) : Prop :=
  ∀ q ∈ P, ∃ i < j, q = 2 ^ i

private def isBinaryIn (i d : ℕ) (T : Multiset ℕ) : Prop :=
  ∀ q ∈ T, ∃ t, i ≤ t ∧ t < i + d ∧ q = 2 ^ t

private def isTailCore (s : ℕ) (Q T : Multiset ℕ) : Prop :=
  ∀ p ∈ T, ∀ c, 1 ≤ c → c ≤ p → ∀ r, r < T.count p →
    hookBase (Q + T) p c + r ≠ s ∧ hookBase (Q + T) p c + r ≠ s + 1

private def validTails (s : ℕ) : ℕ → ℕ → Mask s → Finset (Multiset ℕ)
  | 0, _, _ => {0}
  | d + 1, i, a =>
      (choices s a).biUnion fun m =>
        (validTails s d (i + 1) (advance s (2 ^ i) m a)).image
          (fun T => Multiset.replicate m (2 ^ i) + T)

private lemma mem_validTails_range {s : ℕ} :
    ∀ (d i : ℕ) (a : Mask s) (T : Multiset ℕ), T ∈ validTails s d i a → isBinaryIn i d T
  | 0, i, _, T, hT => by
    simp only [validTails, Finset.mem_singleton] at hT
    subst hT
    intro q hq; exact (Multiset.notMem_zero q hq).elim
  | d + 1, i, a, T, hT => by
    simp only [validTails, Finset.mem_biUnion, Finset.mem_image] at hT
    obtain ⟨m, _, T', hT', rfl⟩ := hT
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · rw [Multiset.eq_of_mem_replicate hq]
      exact ⟨i, le_rfl, by omega, rfl⟩
    · obtain ⟨t, h1, h2, rfl⟩ := mem_validTails_range d (i + 1) _ T' hT' q hq
      exact ⟨t, by omega, by omega, rfl⟩

private lemma sum_validTails {s : ℕ} {R : Type} [CommSemiring R] (w : ℕ → R) :
    ∀ (d i : ℕ) (a : Mask s),
      (((List.range' i d).map (fun t => transfer s (2 ^ t) w)).prod).mulVec (fun _ => 1) a =
        ∑ T ∈ validTails s d i a, (T.map w).prod
  | 0, i, a => by
    simp [validTails]
  | d + 1, i, a => by
    rw [List.range'_succ, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    set M_tail := ((List.range' (i + 1) d).map (fun t => transfer s (2 ^ t) w)).prod
    have hih : ∀ b : Mask s, M_tail.mulVec (fun _ => 1) b =
        ∑ T ∈ validTails s d (i + 1) b, (T.map w).prod := fun b =>
      sum_validTails w d (i + 1) b
    have hexpand : (transfer s (2 ^ i) w).mulVec (M_tail.mulVec (fun _ => 1)) a =
        ∑ m ∈ choices s a, ∑ b : Mask s,
          (if advance s (2 ^ i) m a = b then w (2 ^ i) ^ m else 0) * M_tail.mulVec (fun _ => 1) b := by
      unfold Matrix.mulVec dotProduct transfer
      simp only [Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hexpand]
    have hdisj : Set.PairwiseDisjoint (↑(choices s a) : Set ℕ) fun m =>
        (validTails s d (i + 1) (advance s (2 ^ i) m a)).image
          (fun T => Multiset.replicate m (2 ^ i) + T) := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro X hX₁ hX₂
      simp only [Finset.mem_image] at hX₁ hX₂
      obtain ⟨T₁, hT₁, rfl⟩ := hX₁
      obtain ⟨T₂, hT₂, heq⟩ := hX₂
      have hcnt : ∀ (T : Multiset ℕ), isBinaryIn (i + 1) d T → T.count (2 ^ i) = 0 := fun T hT =>
        Multiset.count_eq_zero.mpr fun hm => by
          obtain ⟨t, ht1, _, ht⟩ := hT _ hm
          have : 2 ^ i < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
      have hc := congrArg (fun S : Multiset ℕ => S.count (2 ^ i)) heq
      simp only [Multiset.count_add, Multiset.count_replicate_self,
        hcnt T₁ (mem_validTails_range d (i + 1) _ T₁ hT₁),
        hcnt T₂ (mem_validTails_range d (i + 1) _ T₂ hT₂), add_zero] at hc
      exact hne hc.symm
    rw [validTails, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hinj : Set.InjOn (fun T : Multiset ℕ => Multiset.replicate m (2 ^ i) + T)
        (validTails s d (i + 1) (advance s (2 ^ i) m a)) :=
      fun _ _ _ _ h => add_left_cancel h
    rw [Finset.sum_image hinj]
    have hstep : ∑ b : Mask s, (if advance s (2 ^ i) m a = b then w (2 ^ i) ^ m else 0) *
          M_tail.mulVec (fun _ => 1) b =
        w (2 ^ i) ^ m * M_tail.mulVec (fun _ => 1) (advance s (2 ^ i) m a) := by
      simp [ite_mul, zero_mul]
    rw [hstep, hih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]

private lemma mem_validTails_iff {s : ℕ} (hs : 1 ≤ s) :
    ∀ (d i : ℕ) (Q : Multiset ℕ) (_ : isBinaryBelow i Q) (T : Multiset ℕ),
      T ∈ validTails s d i (maskOf s Q (2 ^ i)) ↔ isBinaryIn i d T ∧ isTailCore s Q T
  | 0, i, Q, _, T => by
    simp only [validTails, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun q hq => (Multiset.notMem_zero q hq).elim,
             fun p hp => (Multiset.notMem_zero p hp).elim⟩
    · rintro ⟨hbin, _⟩
      exact Multiset.eq_zero_of_forall_notMem fun q hq => by
        obtain ⟨t, h1, h2, _⟩ := hbin q hq; omega
  | d + 1, i, Q, hQ, T => by
    have hp : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hQlt : ∀ q ∈ Q, q < 2 ^ i := fun q hq => by
      obtain ⟨t, ht, rfl⟩ := hQ q hq
      exact Nat.pow_lt_pow_right (by norm_num) ht
    have hQle : ∀ q ∈ Q, q ≤ 2 ^ i := fun q hq => (hQlt q hq).le
    have hstep_adv : ∀ m, advance s (2 ^ i) m (maskOf s Q (2 ^ i)) =
        maskOf s (Q + Multiset.replicate m (2 ^ i)) (2 ^ (i + 1)) := fun m => by
      rw [advance_maskOf hs Q hQlt hp m, pow_succ']
    have hQ'bin : ∀ m, isBinaryBelow (i + 1) (Q + Multiset.replicate m (2 ^ i)) := fun m q hq => by
      rcases Multiset.mem_add.mp hq with hq | hq
      · obtain ⟨t, ht, rfl⟩ := hQ q hq; exact ⟨t, by omega, rfl⟩
      · rw [Multiset.eq_of_mem_replicate hq]; exact ⟨i, by omega, rfl⟩
    have htail_iff : ∀ m T', isBinaryIn (i + 1) d T' →
        (isTailCore s Q (Multiset.replicate m (2 ^ i) + T') ↔
          (∀ r < m, validAt s Q (2 ^ i) r) ∧
          isTailCore s (Q + Multiset.replicate m (2 ^ i)) T') := by
      intro m T' hT'
      have hT'gt : ∀ q ∈ T', 2 ^ i < q := fun q hq => by
        obtain ⟨t, ht1, _, rfl⟩ := hT' q hq
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hassoc : Q + (Multiset.replicate m (2 ^ i) + T') =
          (Q + Multiset.replicate m (2 ^ i)) + T' := (add_assoc _ _ _).symm
      have hcnt_p : (Multiset.replicate m (2 ^ i) + T').count (2 ^ i) = m := by
        rw [Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_eq_zero.mpr (fun h => lt_irrefl _ (hT'gt _ h)), add_zero]
      have hcnt_T' : ∀ q ∈ T',
          (Multiset.replicate m (2 ^ i) + T').count q = T'.count q := fun q hq => by
        rw [Multiset.count_add, Multiset.count_replicate,
          if_neg (ne_of_lt (hT'gt q hq)), zero_add]
      have hfilt_p : ∀ c,
          (Q + (Multiset.replicate m (2 ^ i) + T')).filter (fun q => c ≤ q ∧ q < 2 ^ i) =
            Q.filter (fun q => c ≤ q) := fun c => by
        rw [Multiset.filter_add, Multiset.filter_add]
        have hf1 : (Multiset.replicate m (2 ^ i)).filter (fun q => c ≤ q ∧ q < 2 ^ i) = 0 :=
          Multiset.filter_eq_nil.mpr fun q hq => by
            rw [Multiset.eq_of_mem_replicate hq]; omega
        have hf2 : T'.filter (fun q => c ≤ q ∧ q < 2 ^ i) = 0 :=
          Multiset.filter_eq_nil.mpr fun q hq => by
            have := hT'gt q hq; omega
        rw [hf1, hf2, add_zero, add_zero]
        exact Multiset.filter_congr fun q hq => ⟨fun h => h.1, fun h => ⟨h, hQlt q hq⟩⟩
      constructor
      · intro htc
        refine ⟨fun r hr c hc1 hc2 => ?_, fun q hq c hc1 hc2 r hr => ?_⟩
        · have hmem : 2 ^ i ∈ Multiset.replicate m (2 ^ i) + T' :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
          have := htc (2 ^ i) hmem c hc1 hc2 r (by rwa [hcnt_p])
          simpa [hookBase, hfilt_p c] using this
        · have hmem : q ∈ Multiset.replicate m (2 ^ i) + T' :=
            Multiset.mem_add.mpr (Or.inr hq)
          have := htc q hmem c hc1 hc2 r (by rwa [hcnt_T' q hq])
          simpa [hassoc] using this
      · rintro ⟨hv, htc⟩ q hq c hc1 hc2 r hr
        rcases Multiset.mem_add.mp hq with hq | hq
        · rw [Multiset.eq_of_mem_replicate hq] at hc2 hr ⊢
          rw [hcnt_p] at hr
          have := hv r hr c hc1 hc2
          simpa [hookBase, hfilt_p c] using this
        · rw [hcnt_T' q hq] at hr
          have := htc q hq c hc1 hc2 r hr
          simpa [hassoc] using this
    simp only [validTails, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, T', hT', rfl⟩
      rw [hstep_adv m] at hT'
      obtain ⟨hT'bin, hT'core⟩ := (mem_validTails_iff hs d (i + 1) _ (hQ'bin m) T').mp hT'
      have hbin : isBinaryIn i (d + 1) (Multiset.replicate m (2 ^ i) + T') := by
        intro q hq
        rcases Multiset.mem_add.mp hq with hq | hq
        · rw [Multiset.eq_of_mem_replicate hq]; exact ⟨i, le_rfl, by omega, rfl⟩
        · obtain ⟨t, h1, h2, rfl⟩ := hT'bin q hq; exact ⟨t, by omega, by omega, rfl⟩
      exact ⟨hbin, (htail_iff m T' hT'bin).mpr ⟨(mem_choices_iff hs Q hp hQlt m).mp hm, hT'core⟩⟩
    · rintro ⟨hbin, hcore⟩
      let m := T.count (2 ^ i)
      let T' := T.filter (· ≠ 2 ^ i)
      have hTeq : T = Multiset.replicate m (2 ^ i) + T' := by
        refine Multiset.ext.mpr fun a => ?_
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases h : a = 2 ^ i
        · subst h; simp [m]
        · simp [h, Ne.symm h]
      have hT'bin : isBinaryIn (i + 1) d T' := by
        intro q hq
        rw [Multiset.mem_filter] at hq
        obtain ⟨t, h1, h2, rfl⟩ := hbin q hq.1
        refine ⟨t, ?_, by omega, rfl⟩
        by_contra hlt
        have : t = i := by omega
        subst this
        exact hq.2 rfl
      rw [hTeq] at hcore
      obtain ⟨hm_v, hT'core⟩ := (htail_iff m T' hT'bin).mp hcore
      refine ⟨m, (mem_choices_iff hs Q hp hQlt m).mpr hm_v, T', ?_, hTeq.symm⟩
      rw [hstep_adv m]
      exact (mem_validTails_iff hs d (i + 1) _ (hQ'bin m) T').mpr ⟨hT'bin, hT'core⟩

private lemma isBinaryCore_lt_pow {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ} (hP : IsBinaryCore s P) :
    isBinaryIn 0 (Nat.log 2 (2 * s - 1) + 1) P := by
  intro p hp
  obtain ⟨j, rfl⟩ := hP.1 p hp
  refine ⟨j, Nat.zero_le j, ?_, rfl⟩
  by_contra hge
  have hge' : Nat.log 2 (2 * s - 1) + 1 ≤ j := by omega
  have h2s : 2 * s ≤ 2 ^ j := by
    have hk := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * s - 1)
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hge'
    omega
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this; omega
  let c := 2 ^ j - s + 1
  have hc1 : 1 ≤ c := by omega
  have hc2 : c ≤ 2 ^ j := by omega
  have hcnt : 0 < P.count (2 ^ j) := Multiset.count_pos.mpr hp
  have hbad := hP.2 (2 ^ j) hp c hc1 hc2 0 hcnt
  have hfilt : P.filter (fun q => c ≤ q ∧ q < 2 ^ j) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro q hq
    obtain ⟨i, rfl⟩ := hP.1 q hq
    rintro ⟨h1, h2⟩
    have hi : i < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hle : 2 ^ i ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hhalf : 2 * 2 ^ (j - 1) = 2 ^ j := by
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    omega
  simp only [hookBase, hfilt, Multiset.card_zero, add_zero] at hbad
  exact hbad.1 (by omega)

end OMA.Mo402670C2

open OMA.S_mo_402670_c2 OMA.Mo402670C2

theorem OMA.solution : type_of% @OMA.S_mo_402670_c2.main := by
  intro s hs
  let k := Nat.log 2 (2 * s - 1) + 1
  let F := validTails s k 0 (fun _ => true)
  have hmem : ∀ P : Multiset ℕ, P ∈ F ↔ IsBinaryCore s P := by
    intro P
    have h0 : (fun _ : Fin (s - 1) => true) = maskOf s 0 (2 ^ 0) := by
      simp [maskOf_zero]
    rw [show F = validTails s k 0 (maskOf s 0 (2 ^ 0)) by simp [F, h0],
      mem_validTails_iff hs k 0 0 (fun q hq => (Multiset.notMem_zero q hq).elim) P]
    constructor
    · rintro ⟨hbin, htc⟩
      exact ⟨fun p hp => let ⟨t, _, _, ht⟩ := hbin p hp; ⟨t, ht⟩,
             fun p hp c hc1 hc2 r hr => by simpa [isTailCore] using htc p hp c hc1 hc2 r hr⟩
    · intro hcore
      exact ⟨isBinaryCore_lt_pow hs hcore,
             fun p hp c hc1 hc2 r hr => by simpa using hcore.2 p hp c hc1 hc2 r hr⟩
  have hsum : ∀ (R : Type) [CommSemiring R] (w : ℕ → R),
      (∑ P ∈ F, (P.map w).prod) = formula s w := fun R _ w => by
    unfold formula
    exact (sum_validTails w k 0 (fun _ => true)).symm
  refine ⟨?_, F, hmem, hsum⟩
  have hset : {P : Multiset ℕ | IsBinaryCore s P} = (F : Set (Multiset ℕ)) := by
    ext P; simp [hmem]
  rw [hset, Set.ncard_coe_finset]
  have h1 := hsum ℕ (fun _ => (1 : ℕ))
  simpa using h1

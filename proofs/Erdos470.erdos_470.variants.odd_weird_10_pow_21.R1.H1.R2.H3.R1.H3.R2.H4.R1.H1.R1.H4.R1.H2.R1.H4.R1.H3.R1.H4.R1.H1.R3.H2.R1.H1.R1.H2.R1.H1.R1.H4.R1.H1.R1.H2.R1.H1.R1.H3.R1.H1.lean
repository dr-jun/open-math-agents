import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21` branch `C2.H1`.
-/

open scoped BigOperators

namespace Erdos470C2H1

abbrev M0 : ℕ := 27225
abbrev sigM0 : ℕ := 53599
abbrev NB : ℕ := 1000000000000000000000
abbrev W7 : ℕ := 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47
abbrev W : ℕ := 3 * 5 * W7

private lemma nb_eq : (10 ^ 21 : ℕ) = NB := by decide

private def sigmaPE (p e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (e + 1), p ^ i

private lemma sigmaPE_succ (p e : ℕ) :
    sigmaPE p (e + 1) = sigmaPE p e * p + 1 := by
  unfold sigmaPE
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Finset.sum_mul]
  ring

private lemma sigmaPE_one (p : ℕ) :
    sigmaPE p 1 = 1 + p := by
  unfold sigmaPE
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma cross_le {a b : ℕ} (h : a + 2 ≤ b) :
    (a + 1) * b ≤ (a + 2) * (b - 1) := by
  have hb : b = (b - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hle : a + 1 ≤ b - 1 := by omega
  rw [hb]
  calc
    (a + 1) * ((b - 1) + 1) = (a + 1) * (b - 1) + (a + 1) := by ring
    _ ≤ (a + 1) * (b - 1) + (b - 1) := Nat.add_le_add_left hle _
    _ = (a + 2) * (b - 1) := by ring

private lemma sum_divisors_prime_pow_eq (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p ^ e).divisors, d) = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigmaPE_mul_sub_lt (p e : ℕ) (hp : 2 ≤ p) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    have hpm : p - 1 < p := by omega
    have h1 : sigmaPE p (e + 1) * (p - 1) = (sigmaPE p e * (p - 1)) * p + (p - 1) := by
      rw [sigmaPE_succ]; ring
    have h2 : (sigmaPE p e * (p - 1) + 1) * p ≤ (p * p ^ e) * p := Nat.mul_le_mul_right p ih
    have h3 : (sigmaPE p e * (p - 1)) * p + p = (sigmaPE p e * (p - 1) + 1) * p := by ring
    have h4 : p * p ^ (e + 1) = (p * p ^ e) * p := by rw [pow_succ]; ring
    omega

private lemma sigmaPE_mul_const_lt {p e c : ℕ} (hc : 0 < c) (hp : c + 1 ≤ p) :
    sigmaPE p e * c < (c + 1) * p ^ e := by
  have hm := sigmaPE_mul_sub_lt p e (by omega)
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hpc1 : p * c = (p - 1) * c + c := by conv_lhs => rw [hp_eq]; ring
  have hpc2 : (c + 1) * (p - 1) = (p - 1) * c + (p - 1) := by ring
  have hpc : p * c ≤ (c + 1) * (p - 1) := by omega
  have ha : sigmaPE p e * c * (p - 1) < (c + 1) * p ^ e * (p - 1) := by
    calc
      sigmaPE p e * c * (p - 1) = (sigmaPE p e * (p - 1)) * c := by ring
      _ < (p * p ^ e) * c := Nat.mul_lt_mul_of_pos_right hm hc
      _ = (p * c) * p ^ e := by ring
      _ ≤ ((c + 1) * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ hpc
      _ = (c + 1) * p ^ e * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right ha

private lemma two_pow_le_sigmaPE (p e : ℕ) (he : 1 ≤ e) :
    p ^ (e - 1) + p ^ e ≤ sigmaPE p e := by
  have he' : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
  rw [he']
  unfold sigmaPE
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel]
  omega

private lemma one_add_two_pow_le_sigmaPE (p e : ℕ) (he : 2 ≤ e) :
    1 + (p ^ (e - 1) + p ^ e) ≤ sigmaPE p e := by
  have he' : e = (e - 2) + 2 := (Nat.sub_add_cancel he).symm
  rw [he']
  unfold sigmaPE
  rw [show (e - 2) + 2 + 1 = ((e - 2) + 1) + 2 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : 1 ≤ ∑ x ∈ Finset.range ((e - 2) + 1), p ^ x := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    omega
  rw [show (e - 2) + 2 - 1 = (e - 2) + 1 by omega]
  omega

private lemma sigmaPE_ge_self (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  unfold sigmaPE
  rw [Finset.sum_range_succ]
  omega

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  unfold sigmaPE
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  omega

private lemma sigmaPE_mod_two {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    sigmaPE p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE_succ, Nat.add_mod, Nat.mul_mod, ih, hp]
    omega

private lemma coprime_of_prime_gt {p : ℕ} (hp : p.Prime) (hgt : 47 < p) :
    Nat.Coprime p W ∧ Nat.Coprime p W7 := by
  have hcp : ∀ q : ℕ, q.Prime → q ≤ 47 → Nat.Coprime p q := fun q hq _ =>
    (Nat.coprime_primes hp hq).mpr (by omega)
  have hw7 : Nat.Coprime p W7 := by
    unfold W7
    repeat apply Nat.Coprime.mul_right
    all_goals exact hcp _ (by decide) (by decide)
  have hw : Nat.Coprime p W := by
    unfold W
    exact (hcp 3 (by decide) (by decide)).mul_right
      ((hcp 5 (by decide) (by decide)).mul_right hw7)
  exact ⟨hw, hw7⟩

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hs : s ⊆ n.properDivisors)
    (hsum : ∑ i ∈ s, i + 2 * n = ∑ i ∈ n.divisors, i) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have h1 : ∑ i ∈ n.properDivisors \ s, i + ∑ i ∈ s, i = ∑ i ∈ n.properDivisors, i := Finset.sum_sdiff hs
  have h2 : ∑ i ∈ n.divisors, i = ∑ i ∈ n.properDivisors, i + n := Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

private def Covers (A : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ m, lo ≤ m → m ≤ hi → ∃ s ⊆ A, ∑ i ∈ s, i = m

private def stepMask (m d : ℕ) : ℕ :=
  m ||| (m <<< d)

private def maskOk (mask lo hi : ℕ) : Bool :=
  (List.range (hi - lo + 1)).all fun i => mask.testBit (lo + i)

private lemma mem_stepMask {m d x : ℕ} :
    (stepMask m d).testBit x = (m.testBit x || (d ≤ x && m.testBit (x - d))) := by
  simp only [stepMask, Nat.testBit_or, Nat.testBit_shiftLeft]

private lemma covers_of_mask {xs : List ℕ} {A : Finset ℕ}
    (hsub : ∀ x ∈ xs, x ∈ A) (hnodup : xs.Nodup) (lo hi : ℕ)
    (hok : maskOk (xs.foldl stepMask 1) lo hi = true) :
    Covers A lo hi := by
  have hsound : ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ x ∈ l, x ∈ A) →
      (∀ k, m.testBit k = true → ∃ s ⊆ A, (∀ y ∈ s, y ∉ l) ∧ ∑ i ∈ s, i = k) →
      ∀ k, (l.foldl stepMask m).testBit k = true → ∃ s ⊆ A, ∑ i ∈ s, i = k := by
    intro l
    induction l with
    | nil =>
      intro m _ _ hm k hk
      rcases hm k hk with ⟨s, hs, _, rfl⟩
      exact ⟨s, hs, rfl⟩
    | cons a l ih =>
      intro m hnd ha hm k hk
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_nin, hl_nd⟩
      rw [List.foldl_cons] at hk
      refine ih (stepMask m a) hl_nd (fun x hx => ha x (by simp [hx])) ?_ k hk
      intro j hj
      rw [mem_stepMask, Bool.or_eq_true] at hj
      rcases hj with hj1 | hj2
      · rcases hm j hj1 with ⟨s, hs, hdisj, rfl⟩
        exact ⟨s, hs, fun y hy hmem => hdisj y hy (by simp [hmem]), rfl⟩
      · rw [Bool.and_eq_true, decide_eq_true_eq] at hj2
        rcases hj2 with ⟨haj, hj2⟩
        rcases hm (j - a) hj2 with ⟨s, hs, hdisj, hsum⟩
        have ha_mem : a ∈ A := ha a (by simp)
        have ha_notin_s : a ∉ s := fun has => hdisj a has (by simp)
        refine ⟨insert a s, Finset.insert_subset_iff.mpr ⟨ha_mem, hs⟩, ?_, ?_⟩
        · intro y hy hyl
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact ha_nin hyl
          · exact hdisj y hy (by simp [hyl])
        · rw [Finset.sum_insert ha_notin_s, hsum, Nat.add_sub_cancel' haj]
  intro m hm_lo hm_hi
  have hbit : (xs.foldl stepMask 1).testBit m = true := by
    have hidx : m - lo ∈ List.range (hi - lo + 1) := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp hok (m - lo) hidx
    simpa [Nat.add_sub_cancel' hm_lo] using h1
  refine hsound xs 1 hnodup hsub ?_ m hbit
  intro k hk
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ k' => simp [Nat.testBit_succ, Nat.zero_testBit] at hk
  subst hk0
  exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩

private def extendOk (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ hi - lo + 1) && extendOk lo (hi + d) ds

private lemma covers_with_used {A : Finset ℕ} :
    ∀ (tail used : List ℕ) (lo hi : ℕ), lo ≤ hi →
    (∀ d ∈ tail, d ∈ A) → (∀ u ∈ used, u ∈ A) →
    (used ++ tail).Nodup →
    (∀ m, lo ≤ m → m ≤ hi → ∃ s ⊆ used.toFinset, ∑ i ∈ s, i = m) →
    extendOk lo hi tail = true →
    Covers A lo (hi + tail.sum) := by
  intro tail
  induction tail with
  | nil =>
    intro used lo hi _ _ hu _ hcov _ m h1 h2
    simp only [List.sum_nil, add_zero] at h2
    rcases hcov m h1 h2 with ⟨s, hs, rfl⟩
    exact ⟨s, Finset.Subset.trans hs (by intro x hx; rw [List.mem_toFinset] at hx; exact hu x hx), rfl⟩
  | cons d ds ih =>
    intro used lo hi hlo_hi hts hu hnd hcov hext
    rw [extendOk, Bool.and_eq_true, decide_eq_true_eq] at hext
    rcases hext with ⟨hd_le, hext'⟩
    have hdA : d ∈ A := hts d (by simp)
    have hd_notin_used : d ∉ used := by
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      exact fun hu_d => hnd'.2.2 d hu_d d (by simp) rfl
    have hcov' : ∀ m, lo ≤ m → m ≤ hi + d → ∃ s ⊆ (d :: used).toFinset, ∑ i ∈ s, i = m := by
      intro m h1 h2
      by_cases hm : m ≤ hi
      · rcases hcov m h1 hm with ⟨s, hs, rfl⟩
        exact ⟨s, Finset.Subset.trans hs (by intro x hx; simp at hx ⊢; exact Or.inr hx), rfl⟩
      · have hsub_lo : lo ≤ m - d := by omega
        have hsub_hi : m - d ≤ hi := by omega
        rcases hcov (m - d) hsub_lo hsub_hi with ⟨s, hs, hsum⟩
        have hd_ns : d ∉ s := fun hds => hd_notin_used (List.mem_toFinset.mp (hs hds))
        refine ⟨insert d s, Finset.insert_subset_iff.mpr ⟨by simp,
          Finset.Subset.trans hs (by intro x hx; simp at hx ⊢; exact Or.inr hx)⟩, ?_⟩
        rw [Finset.sum_insert hd_ns, hsum]
        omega
    have hnd_next : ((d :: used) ++ ds).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      rcases hnd with ⟨h1, h2, h3⟩
      rw [List.nodup_cons] at h2
      refine ⟨List.nodup_cons.mpr ⟨hd_notin_used, h1⟩, h2.2, ?_⟩
      intro a ha b hb hab
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact h2.1 (hab ▸ hb)
      · exact h3 a ha b (by simp [hb]) hab
    have ih_res := ih (d :: used) lo (hi + d) (by omega) (fun x hx => hts x (by simp [hx]))
      (fun u hu' => by simp only [List.mem_cons] at hu'; rcases hu' with rfl | hu'; exact hdA; exact hu u hu')
      hnd_next hcov' hext'
    simpa [List.sum_cons, add_assoc] using ih_res

private lemma covers_of_mask_and_extend {A : Finset ℕ} {base tail : List ℕ} {lo hi : ℕ}
    (hlo_hi : lo ≤ hi)
    (hbase : ∀ x ∈ base, x ∈ A) (htail : ∀ x ∈ tail, x ∈ A)
    (hnd : (base ++ tail).Nodup)
    (hmask : maskOk (base.foldl stepMask 1) lo hi = true)
    (hext : extendOk lo hi tail = true) :
    Covers A lo (hi + tail.sum) := by
  have hcov0 : ∀ m, lo ≤ m → m ≤ hi → ∃ s ⊆ base.toFinset, ∑ i ∈ s, i = m := by
    have hsub0 : ∀ x ∈ base, x ∈ base.toFinset := fun x hx => List.mem_toFinset.mpr hx
    have hnd0 : base.Nodup := (List.nodup_append.mp hnd).1
    exact covers_of_mask hsub0 hnd0 lo hi hmask
  exact covers_with_used tail base lo hi hlo_hi htail hbase hnd hcov0 hext

private def m0Base : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]
private def m0Tail : List ℕ := [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075]

private lemma m0_proper_cover_range : Covers M0.properDivisors 23 26351 := by
  have hsub1 : ∀ x ∈ m0Base, x ∈ M0.properDivisors := by
    intro x hx; simp only [m0Base, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  have hsub2 : ∀ x ∈ m0Tail, x ∈ M0.properDivisors := by
    intro x hx; simp only [m0Tail, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  have h := covers_of_mask_and_extend (lo := 23) (hi := 79) (by decide) hsub1 hsub2 (by decide) (by decide) (by decide)
  simpa [m0Tail] using h

private lemma m0_small_evens_cover :
    ∀ m, Even m → 4 ≤ m → m ≤ 20 → ∃ s ⊆ M0.properDivisors, ∑ i ∈ s, i = m := by
  intro m hm hlo hhi
  obtain ⟨r, hr⟩ := hm
  have hcov821 : Covers M0.properDivisors 8 21 := by
    have hsub1 : ∀ x ∈ ([1, 3, 5, 9, 11] : List ℕ), x ∈ M0.properDivisors := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
    exact covers_of_mask hsub1 (by decide) 8 21 (by decide)
  by_cases h8 : 8 ≤ m
  · exact hcov821 m h8 (by omega)
  · have hm46 : m = 4 ∨ m = 6 := by omega
    rcases hm46 with rfl | rfl
    · refine ⟨{1, 3}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;>
        exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{1, 5}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;>
        exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩

private def liftFinset (A : Finset ℕ) (p e : ℕ) : Finset ℕ :=
  (A ×ˢ Finset.range (e + 1)).image (fun x => x.1 * p ^ x.2)

private lemma liftFinset_subset_proper {d p e : ℕ} (A : Finset ℕ)
    (hA : A ⊆ d.properDivisors) (hp : p.Prime) :
    liftFinset A p e ⊆ (d * p ^ e).properDivisors := by
  intro x hx
  simp only [liftFinset, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx
  rcases hx with ⟨⟨a, k⟩, ⟨ha, hk⟩, rfl⟩
  have had := Nat.mem_properDivisors.mp (hA ha)
  rw [Nat.mem_properDivisors]
  refine ⟨mul_dvd_mul had.1 (Nat.pow_dvd_pow p (by omega)), ?_⟩
  have hk_le : p ^ k ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
  exact Nat.mul_lt_mul_of_lt_of_le' had.2 hk_le (pow_pos hp.pos k)

private lemma covers_liftFinset {A : Finset ℕ} {d p e lo hi : ℕ}
    (hA : A ⊆ d.properDivisors) (hp : p.Prime)
    (hcop : Nat.Coprime d p) (hlo_pos : 0 < lo) (hstep : lo * (p + 1) ≤ hi)
    (hc : Covers A lo hi) :
    Covers (liftFinset A p e) lo (hi * sigmaPE p e) := by
  induction e with
  | zero =>
    intro m h1 h2
    simp only [sigmaPE, zero_add, Finset.sum_range_one, pow_zero, mul_one] at h2
    rcases hc m h1 h2 with ⟨s, hs, rfl⟩
    refine ⟨s.image (· * 1), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image] at hx
      rcases hx with ⟨a, ha, rfl⟩
      simp only [liftFinset, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨a, 0⟩, ⟨hs ha, Nat.zero_lt_succ 0⟩, by simp⟩
    · rw [Finset.sum_image] <;> simp
  | succ e ih =>
    have hp_pos : 0 < p := hp.pos
    have hmul_inj : ∀ x y : ℕ, x * p = y * p → x = y := fun x y h => Nat.eq_of_mul_eq_mul_right hp_pos h
    have hsub_A : A ⊆ liftFinset A p (e + 1) := by
      intro a ha
      simp only [liftFinset, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨a, 0⟩, ⟨ha, by omega⟩, by simp⟩
    have hsub_pC : (liftFinset A p e).image (· * p) ⊆ liftFinset A p (e + 1) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      simp only [liftFinset, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy ⊢
      rcases hy with ⟨⟨a, k⟩, ⟨ha, hk⟩, rfl⟩
      exact ⟨⟨a, k + 1⟩, ⟨ha, by omega⟩, by rw [pow_succ, mul_assoc]⟩
    have hdisj : Disjoint A ((liftFinset A p e).image (· * p)) := by
      rw [Finset.disjoint_left]
      intro a ha ha2
      simp only [Finset.mem_image] at ha2
      rcases ha2 with ⟨y, _, hyp⟩
      have had := Nat.mem_properDivisors.mp (hA ha)
      have hpa : p ∣ d := dvd_trans ⟨y, by simpa [mul_comm] using hyp.symm⟩ had.1
      have hg : p ∣ Nat.gcd d p := Nat.dvd_gcd hpa dvd_rfl
      rw [hcop.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    intro m h1 h2
    rw [sigmaPE_succ, mul_add, mul_one] at h2
    by_cases hm : m ≤ hi
    · rcases hc m h1 hm with ⟨s, hs, hsum⟩
      exact ⟨s, Finset.Subset.trans hs hsub_A, hsum⟩
    · have hm_gt : hi < m := Nat.lt_of_not_le hm
      let H := hi * sigmaPE p e
      have hlo_hi : lo ≤ hi := le_trans (Nat.le_mul_of_pos_right lo (by omega)) hstep
      have hhi_pos : 0 < hi := lt_of_lt_of_le hlo_pos hlo_hi
      have hH_pos : 0 < H := Nat.mul_pos hhi_pos (sigmaPE_pos p e)
      have hlo_le_H : lo ≤ H := le_trans hlo_hi (Nat.le_mul_of_pos_right hi (sigmaPE_pos p e))
      have hlp_le : lo * p + lo ≤ hi := by rw [← Nat.mul_add_one]; exact hstep
      let q := min H ((m - lo) / p)
      have hq_le_H : q ≤ H := min_le_left _ _
      have hq_ge_lo : lo ≤ q := by
        apply le_min hlo_le_H
        exact (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      have hrem_lo : lo ≤ m - q * p := by
        by_cases hq : (m - lo) / p ≤ H
        · dsimp only [q]; rw [min_eq_right hq]
          have hdm := Nat.div_mul_le_self (m - lo) p
          omega
        · dsimp only [q]; rw [min_eq_left (le_of_not_ge hq)]
          have hlt : H < (m - lo) / p := lt_of_not_ge hq
          have hmul_le := (Nat.le_div_iff_mul_le hp_pos).mp (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at hmul_le
          omega
      have hrem_hi : m - q * p ≤ hi := by
        by_cases hq : (m - lo) / p ≤ H
        · dsimp only [q]; rw [min_eq_right hq]
          have hdm : m - lo < (m - lo) / p * p + p := by
            have := Nat.lt_mul_div_succ (m - lo) hp_pos
            rw [mul_add, mul_one, mul_comm p] at this
            exact this
          have hp_le_lo_p : p ≤ lo * p := Nat.le_mul_of_pos_left p hlo_pos
          omega
        · dsimp only [q]; rw [min_eq_left (le_of_not_ge hq)]
          have hHmul : H * p = hi * (sigmaPE p e * p) := by dsimp [H]; ring
          have hlt : H < (m - lo) / p := lt_of_not_ge hq
          have hmul_le := (Nat.le_div_iff_mul_le hp_pos).mp (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at hmul_le
          omega
      rcases hc (m - q * p) hrem_lo hrem_hi with ⟨s1, hs1, hsum1⟩
      rcases ih q hq_ge_lo hq_le_H with ⟨s2, hs2, hsum2⟩
      have hs2' : s2.image (· * p) ⊆ (liftFinset A p e).image (· * p) := Finset.image_subset_image hs2
      have hdisj_s : Disjoint s1 (s2.image (· * p)) :=
        Disjoint.mono hs1 hs2' hdisj
      refine ⟨s1 ∪ s2.image (· * p), Finset.union_subset (Finset.Subset.trans hs1 hsub_A) (Finset.Subset.trans hs2' hsub_pC), ?_⟩
      rw [Finset.sum_union hdisj_s, hsum1, Finset.sum_image (fun x _ y _ h => hmul_inj x y h), ← Finset.sum_mul, hsum2]
      have hqp_le_m : q * p ≤ m := by
        have hq_le_div : q ≤ (m - lo) / p := min_le_right _ _
        have h1' : q * p ≤ ((m - lo) / p) * p := Nat.mul_le_mul_right p hq_le_div
        have h2' : ((m - lo) / p) * p ≤ m - lo := Nat.div_mul_le_self _ _
        omega
      omega

private def off30 : ℕ → ℕ
  | 0 => 1 | 1 => 7 | 2 => 11 | 3 => 13 | 4 => 17 | 5 => 19 | 6 => 23 | _ => 29

private def pos30 (r : ℕ) : ℕ :=
  if r ≤ 1 then 0
  else if r ≤ 7 then 1
  else if r ≤ 11 then 2
  else if r ≤ 13 then 3
  else if r ≤ 17 then 4
  else if r ≤ 19 then 5
  else if r ≤ 23 then 6
  else 7

private lemma pos30_mono {a b : ℕ} (ha : a < 30) (hb : b < 30) (hab : a ≤ b) :
    pos30 a ≤ pos30 b := by
  dsimp [pos30]
  split_ifs <;> omega

private lemma idx30_mono {a b : ℕ} (hab : a ≤ b) :
    (a / 30) * 8 + pos30 (a % 30) ≤ (b / 30) * 8 + pos30 (b % 30) := by
  by_cases hq : a / 30 = b / 30
  · have hm : a % 30 ≤ b % 30 := by omega
    have hpm := pos30_mono (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)) hm
    omega
  · have hlt : a / 30 < b / 30 := Nat.lt_of_le_of_ne (Nat.div_le_div_right hab) hq
    have hp : pos30 (a % 30) < 8 := by dsimp [pos30]; split_ifs <;> omega
    omega

private def snap30 (lo : ℕ) : ℕ × ℕ :=
  let b := (lo / 30) * 30
  let r := lo % 30
  if r ≤ 1 then (b, 0)
  else if r ≤ 7 then (b, 1)
  else if r ≤ 11 then (b, 2)
  else if r ≤ 13 then (b, 3)
  else if r ≤ 17 then (b, 4)
  else if r ≤ 19 then (b, 5)
  else if r ≤ 23 then (b, 6)
  else if r ≤ 29 then (b, 7)
  else (b + 30, 0)

private def loop30 (f : ℕ → Bool) (base st : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    f (base + off30 st) &&
      (if st == 7 then loop30 f (base + 30) 0 k else loop30 f base (st + 1) k)

private lemma snap30_spec (lo : ℕ) :
    (snap30 lo).1 % 30 = 0 ∧ (snap30 lo).2 < 8 ∧ lo ≤ (snap30 lo).1 + off30 (snap30 lo).2 ∧
    ((snap30 lo).1 / 30) * 8 + (snap30 lo).2 = (lo / 30) * 8 + pos30 (lo % 30) := by
  have hr : lo % 30 < 30 := Nat.mod_lt lo (by decide)
  have hdiv : ((lo / 30) * 30) / 30 = lo / 30 := Nat.mul_div_cancel (lo / 30) (by decide)
  have hmod : ((lo / 30) * 30) % 30 = 0 := Nat.mul_mod_left (lo / 30) 30
  unfold snap30 pos30
  by_cases h1 : lo % 30 ≤ 1
  · simp [h1, off30, hdiv, hmod]; omega
  · by_cases h2 : lo % 30 ≤ 7
    · simp [h1, h2, off30, hdiv, hmod]; omega
    · by_cases h3 : lo % 30 ≤ 11
      · simp [h1, h2, h3, off30, hdiv, hmod]; omega
      · by_cases h4 : lo % 30 ≤ 13
        · simp [h1, h2, h3, h4, off30, hdiv, hmod]; omega
        · by_cases h5 : lo % 30 ≤ 17
          · simp [h1, h2, h3, h4, h5, off30, hdiv, hmod]; omega
          · by_cases h6 : lo % 30 ≤ 19
            · simp [h1, h2, h3, h4, h5, h6, off30, hdiv, hmod]; omega
            · by_cases h7 : lo % 30 ≤ 23
              · simp [h1, h2, h3, h4, h5, h6, h7, off30, hdiv, hmod]; omega
              · have h8 : lo % 30 ≤ 29 := by omega
                simp [h1, h2, h3, h4, h5, h6, h7, h8, off30, hdiv, hmod]; omega

private lemma mod30_of_coprime {p : ℕ} (hp2 : p % 2 = 1) (hp3 : ¬ 3 ∣ p) (hp5 : ¬ 5 ∣ p) :
    off30 (pos30 (p % 30)) = p % 30 := by
  have h1 : p % 30 < 30 := Nat.mod_lt p (by decide)
  have hm2 : p % 30 % 2 = 1 := by omega
  have hm3 : ¬ 3 ∣ p % 30 := fun h => hp3 (Nat.dvd_trans h (by omega))
  have hm5 : ¬ 5 ∣ p % 30 := fun h => hp5 (Nat.dvd_trans h (by omega))
  set r := p % 30
  interval_cases r <;> simp_all [off30, pos30]

private lemma loop30_sound {f : ℕ → Bool} :
    ∀ k base st p, base % 30 = 0 → st < 8 →
    p % 2 = 1 → ¬ 3 ∣ p → ¬ 5 ∣ p →
    (base / 30) * 8 + st ≤ (p / 30) * 8 + pos30 (p % 30) →
    (p / 30) * 8 + pos30 (p % 30) < (base / 30) * 8 + st + k →
    loop30 f base st k = true → f p = true := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ h1 h2; omega
  | succ k ih =>
    intro base st p hb hst hp2 hp3 hp5 hle hlt hloop
    rw [loop30, Bool.and_eq_true] at hloop
    rcases hloop with ⟨hf, htail⟩
    by_cases heq : (base / 30) * 8 + st = (p / 30) * 8 + pos30 (p % 30)
    · have hpos_lt : pos30 (p % 30) < 8 := by
        dsimp [pos30]; split_ifs <;> omega
      have hdiv : base / 30 = p / 30 := by omega
      have hst_eq : st = pos30 (p % 30) := by omega
      have hbase_eq : base = (p / 30) * 30 := by omega
      have hoff : off30 st = p % 30 := hst_eq ▸ mod30_of_coprime hp2 hp3 hp5
      have hp_eq : base + off30 st = p := by omega
      rwa [hp_eq] at hf
    · have hle' : (base / 30) * 8 + st + 1 ≤ (p / 30) * 8 + pos30 (p % 30) := by omega
      by_cases h7 : st = 7
      · subst h7
        simp only [beq_self_eq_true, ↓reduceIte] at htail
        have hb' : (base + 30) % 30 = 0 := by omega
        have hd' : (base + 30) / 30 = base / 30 + 1 := by omega
        exact ih (base + 30) 0 p hb' (by decide) hp2 hp3 hp5 (by omega) (by omega) htail
      · simp only [beq_iff_eq, h7, ↓reduceIte] at htail
        exact ih base (st + 1) p hb (by omega) hp2 hp3 hp5 (by omega) (by omega) htail

private def checkPowE8 (d7 sd7 p8 pe spe : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    if !(d7 * pe < NB) then true
    else
      (sd7 * spe != 2 * d7 * pe + 2) &&
      (sd7 * spe != 2 * d7 * pe + 22) &&
      checkPowE8 d7 sd7 p8 (pe * p8) (spe * p8 + 1) rem

private lemma checkPowE8_sound {d7 sd7 p8 : ℕ} :
    ∀ rem k pe spe,
    pe = p8 ^ (k + 2) → spe = sigmaPE p8 (k + 2) →
    checkPowE8 d7 sd7 p8 pe spe rem = true →
    ∀ e, k + 2 ≤ e → e < k + 2 + rem → d7 * p8 ^ e < NB →
    sd7 * sigmaPE p8 e ≠ 2 * d7 * p8 ^ e + 2 ∧
    sd7 * sigmaPE p8 e ≠ 2 * d7 * p8 ^ e + 22 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ e h1 h2; omega
  | succ rem ih =>
    intro k pe spe hpe hspe hchk e hlo hhi hlt
    rw [checkPowE8] at hchk
    by_cases hk : e = k + 2
    · subst hk; subst hpe; subst hspe
      have hd : d7 * p8 ^ (k + 2) < NB := hlt
      rw [if_neg (by simp [hd]), Bool.and_eq_true, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨h2, h22⟩, _⟩
      exact ⟨by simpa using h2, by simpa using h22⟩
    · have hk2 : k + 3 ≤ e := by omega
      have hlt_cur : d7 * pe < NB := by
        have hpow_le : pe ≤ p8 ^ e := by
          rw [hpe]
          by_cases hp0 : p8 = 0
          · subst hp0; rw [zero_pow (by omega), zero_pow (by omega)]
          · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp0) (by omega)
        have hmul : d7 * pe ≤ d7 * p8 ^ e := Nat.mul_le_mul_left d7 hpow_le
        omega
      rw [if_neg (by simp [hlt_cur]), Bool.and_eq_true, Bool.and_eq_true] at hchk
      exact ih (k + 1) (pe * p8) (spe * p8 + 1) (by rw [hpe, ← pow_succ])
        (by rw [hspe]; exact (sigmaPE_succ p8 (k + 2)).symm)
        hchk.2 e (by omega) (by omega) hlt

private def checkD7 (d7 sd7 p7 : ℕ) : Bool :=
  if !(sd7 < 2 * d7) then true
  else
    let diff7 := 2 * d7 - sd7
    let c22 :=
      if (sd7 - 22) % diff7 != 0 then true
      else
        let q := (sd7 - 22) / diff7
        !(p7 + 2 ≤ q && d7 * q < NB && q % 2 == 1 && Nat.gcd q W == 1)
    let c2 :=
      let r := (sd7 - 22) % diff7
      if 20 < diff7 then
        if r + 20 != diff7 then true
        else
          let q := (sd7 - 2) / diff7
          !(p7 + 2 ≤ q && d7 * q < NB && q % 2 == 1 && Nat.gcd q W == 1)
      else
        if (sd7 - 2) % diff7 != 0 then true
        else
          let q := (sd7 - 2) / diff7
          !(p7 + 2 ≤ q && d7 * q < NB && q % 2 == 1 && Nat.gcd q W == 1)
    let ok2 :=
      let q := sd7 / diff7 + 1
      if !(p7 + 2 ≤ q && d7 * q * q < NB && q % 2 == 1 && Nat.gcd q W == 1) then true
      else checkPowE8 d7 sd7 q (q * q) (1 + q + q * q) 15
    c22 && c2 && ok2

private lemma checkD7_sound {d7 sd7 p7 p8 e8 delta : ℕ}
    (hd7 : 100 ≤ d7) (hsd7_ge : 100 ≤ sd7)
    (hp8_gt : p7 + 2 ≤ p8) (hp8_prime : p8.Prime)
    (hp8_odd : p8 % 2 = 1) (hp8_47 : 47 < p8) (he8_pos : 0 < e8)
    (hn : d7 * p8 ^ e8 < NB)
    (hdelta : delta = 2 ∨ delta = 22)
    (heq : sd7 * sigmaPE p8 e8 = 2 * d7 * p8 ^ e8 + delta)
    (hchk : checkD7 d7 sd7 p7 = true) :
    False := by
  by_cases hsd7 : sd7 < 2 * d7
  · rw [checkD7, if_neg (by simp [hsd7]), Bool.and_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hc22, hc2⟩, hok2⟩
    set diff7 := 2 * d7 - sd7
    have hdiff7_pos : 0 < diff7 := by omega
    have hdiff7_eq : diff7 + sd7 = 2 * d7 := by omega
    have hgw8 : Nat.gcd p8 W = 1 := (coprime_of_prime_gt hp8_prime hp8_47).1
    have hp8_nb : d7 * p8 < NB := by
      have hge : p8 ≤ p8 ^ e8 := Nat.le_self_pow (by omega) p8
      exact lt_of_le_of_lt (Nat.mul_le_mul_left d7 hge) hn
    have hcond_p8 : (p7 + 2 ≤ p8 && d7 * p8 < NB && p8 % 2 == 1 && Nat.gcd p8 W == 1) = true := by
      simp [hp8_gt, hp8_nb, hp8_odd, hgw8]
    by_cases he8_1 : e8 = 1
    · subst he8_1
      rw [pow_one, sigmaPE_one] at heq
      rw [pow_one] at hn
      have hadd : diff7 * p8 + sd7 * p8 = 2 * d7 * p8 := by rw [← add_mul, hdiff7_eq]
      have heq' : sd7 + sd7 * p8 = 2 * d7 * p8 + delta := by rw [mul_add, mul_one] at heq; exact heq
      rcases hdelta with rfl | rfl
      · have hq2 : diff7 * p8 = sd7 - 2 := by omega
        have hp8_eq2 : (sd7 - 2) / diff7 = p8 := by
          rw [← hq2, Nat.mul_div_cancel_left p8 hdiff7_pos]
        have hmod2 : (sd7 - 2) % diff7 = 0 := by
          rw [← hq2, Nat.mul_mod_right]
        dsimp only at hc2
        by_cases h20 : 20 < diff7
        · rw [if_pos h20] at hc2
          have hr20 : (sd7 - 22) % diff7 + 20 = diff7 := by
            have hadd2 : sd7 - 2 = (sd7 - 22) + 20 := by omega
            rw [hadd2, Nat.add_mod] at hmod2
            have hr_lt : (sd7 - 22) % diff7 < diff7 := Nat.mod_lt _ hdiff7_pos
            have h20_lt : 20 % diff7 = 20 := Nat.mod_eq_of_lt h20
            rw [h20_lt] at hmod2
            by_cases hsum : (sd7 - 22) % diff7 + 20 < diff7
            · rw [Nat.mod_eq_of_lt hsum] at hmod2; omega
            · have hle : diff7 ≤ (sd7 - 22) % diff7 + 20 := Nat.le_of_not_lt hsum
              have hsub_lt : (sd7 - 22) % diff7 + 20 - diff7 < diff7 := by omega
              have hm : ((sd7 - 22) % diff7 + 20) % diff7 = (sd7 - 22) % diff7 + 20 - diff7 := by
                rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub_lt]
              rw [hm] at hmod2; omega
          rw [if_neg (by simp [hr20]), hp8_eq2, hcond_p8] at hc2
          cases hc2
        · rw [if_neg h20, if_neg (by simp [hmod2]), hp8_eq2, hcond_p8] at hc2
          cases hc2
      · have hq22 : diff7 * p8 = sd7 - 22 := by omega
        have hp8_eq22 : (sd7 - 22) / diff7 = p8 := by
          rw [← hq22, Nat.mul_div_cancel_left p8 hdiff7_pos]
        have hmod22 : (sd7 - 22) % diff7 = 0 := by
          rw [← hq22, Nat.mul_mod_right]
        dsimp only at hc22
        rw [if_neg (by simp [hmod22]), hp8_eq22, hcond_p8] at hc22
        cases hc22
    · have he8_2 : 2 ≤ e8 := by omega
      have hgeom : sigmaPE p8 e8 * (p8 - 1) < p8 * p8 ^ e8 :=
        sigmaPE_mul_sub_lt p8 e8 hp8_prime.two_le
      have hlt_mul : 2 * d7 * p8 ^ e8 * (p8 - 1) < sd7 * p8 * p8 ^ e8 := by
        have h2d : 2 * d7 * p8 ^ e8 < sd7 * sigmaPE p8 e8 := by
          rcases hdelta with rfl | rfl <;> omega
        calc
          2 * d7 * p8 ^ e8 * (p8 - 1) < sd7 * sigmaPE p8 e8 * (p8 - 1) :=
            Nat.mul_lt_mul_of_pos_right h2d (by have := hp8_prime.two_le; omega)
          _ = sd7 * (sigmaPE p8 e8 * (p8 - 1)) := by ring
          _ < sd7 * (p8 * p8 ^ e8) := Nat.mul_lt_mul_of_pos_left hgeom (by omega)
          _ = sd7 * p8 * p8 ^ e8 := by ring
      have hlt_cancel : 2 * d7 * (p8 - 1) < sd7 * p8 :=
        Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc, mul_comm, mul_left_comm] using hlt_mul)
      have hlt_ratio : diff7 * p8 < 2 * d7 := by
        have hp8_eq1 : p8 = (p8 - 1) + 1 := (Nat.sub_add_cancel hp8_prime.pos).symm
        have h1 : 2 * d7 * p8 = 2 * d7 * (p8 - 1) + 2 * d7 := by
          conv_lhs => rw [hp8_eq1]
          ring
        have hadd : diff7 * p8 + sd7 * p8 = 2 * d7 * p8 := by rw [← add_mul, hdiff7_eq]
        omega
      have hlow_sig : 1 + (p8 ^ (e8 - 1) + p8 ^ e8) ≤ sigmaPE p8 e8 :=
        one_add_two_pow_le_sigmaPE p8 e8 he8_2
      have hlow_mul : sd7 < diff7 * p8 := by
        have hpe1_pos : 0 < p8 ^ (e8 - 1) := pow_pos hp8_prime.pos _
        have hmul1 : sd7 + sd7 * p8 ^ (e8 - 1) + sd7 * p8 ^ e8 ≤ sd7 * sigmaPE p8 e8 := by
          have hm := Nat.mul_le_mul_left sd7 hlow_sig
          rw [mul_add, mul_add, mul_one, ← add_assoc] at hm
          exact hm
        have hle2 : sd7 * sigmaPE p8 e8 ≤ 2 * d7 * p8 ^ e8 + 22 := by
          rcases hdelta with rfl | rfl <;> omega
        have hadd2 : diff7 * p8 ^ e8 + sd7 * p8 ^ e8 = 2 * d7 * p8 ^ e8 := by
          rw [← add_mul, hdiff7_eq]
        have h1 : sd7 * p8 ^ (e8 - 1) < diff7 * p8 ^ e8 := by omega
        have hpow : p8 ^ e8 = p8 * p8 ^ (e8 - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel he8_pos]
        have h2 : sd7 * p8 ^ (e8 - 1) < (diff7 * p8) * p8 ^ (e8 - 1) := by
          simpa [hpow, mul_assoc] using h1
        exact Nat.lt_of_mul_lt_mul_right h2
      have hp8_eq : p8 = sd7 / diff7 + 1 := by
        have hl := Nat.lt_mul_div_succ sd7 hdiff7_pos
        rw [mul_add, mul_one] at hl
        have hd_le : diff7 * (sd7 / diff7) ≤ sd7 := Nat.mul_div_le sd7 diff7
        by_contra hne
        have hlt_or_gt : p8 ≤ sd7 / diff7 ∨ sd7 / diff7 + 2 ≤ p8 := by omega
        rcases hlt_or_gt with hle | hge
        · have : diff7 * p8 ≤ diff7 * (sd7 / diff7) := Nat.mul_le_mul_left diff7 hle
          omega
        · have : diff7 * (sd7 / diff7 + 2) ≤ diff7 * p8 := Nat.mul_le_mul_left diff7 hge
          rw [mul_add, mul_two] at this
          omega
      have hp8_sq_lt : d7 * p8 * p8 < NB := by
        have hsq : p8 * p8 ≤ p8 ^ e8 := by
          simpa [pow_two] using Nat.pow_le_pow_right hp8_prime.pos he8_2
        rw [mul_assoc]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left d7 hsq) hn
      have he8_lt15 : e8 < 15 := by
        by_contra h15
        have hge15 : 15 ≤ e8 := Nat.le_of_not_lt h15
        have hpow15 : p8 ^ 15 ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8_prime.pos hge15
        have h165_15 : (49 : ℕ) ^ 15 ≤ p8 ^ 15 := Nat.pow_le_pow_left (by omega) 15
        have hbig : NB ≤ 100 * (49 : ℕ) ^ 15 := by decide
        have hge_nb : NB ≤ d7 * p8 ^ e8 := calc
          NB ≤ 100 * (49 : ℕ) ^ 15 := hbig
          _ ≤ d7 * p8 ^ 15 := Nat.mul_le_mul hd7 h165_15
          _ ≤ d7 * p8 ^ e8 := Nat.mul_le_mul_left d7 hpow15
        omega
      have hcond_q : (p7 + 2 ≤ sd7 / diff7 + 1 && d7 * (sd7 / diff7 + 1) * (sd7 / diff7 + 1) < NB &&
          (sd7 / diff7 + 1) % 2 == 1 && Nat.gcd (sd7 / diff7 + 1) W == 1) = true := by
        rw [← hp8_eq]
        simp [hp8_gt, hp8_sq_lt, hp8_odd, hgw8]
      dsimp only at hok2
      rw [if_neg (by rw [hcond_q]; decide)] at hok2
      have hpow_res := checkPowE8_sound 15 0 (p8 * p8) (1 + p8 + p8 * p8)
        (by rw [pow_two])
        (by unfold sigmaPE; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_two]; try ring)
        (by simpa [← hp8_eq] using hok2) e8 he8_2 (by omega) hn
      rcases hdelta with rfl | rfl
      · exact hpow_res.1 heq
      · exact hpow_res.2 heq
  · have h2d_le : 2 * d7 ≤ sd7 := Nat.le_of_not_lt hsd7
    have hsig_ge : p8 ^ e8 + 1 ≤ sigmaPE p8 e8 := by
      have := two_pow_le_sigmaPE p8 e8 he8_pos
      have : 1 ≤ p8 ^ (e8 - 1) := Nat.one_le_pow _ _ hp8_prime.pos
      omega
    have hmul : 2 * d7 * p8 ^ e8 + 2 * d7 ≤ sd7 * sigmaPE p8 e8 := by
      have hm := Nat.mul_le_mul h2d_le hsig_ge
      rw [mul_add, mul_one] at hm
      exact hm
    rcases hdelta with rfl | rfl <;> omega

private def checkPowD6 (d6 sd6 p7 pe spe : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    if !(d6 * pe * (p7 + 2) < NB) then true
    else
      checkD7 (d6 * pe) (sd6 * spe) p7 &&
        checkPowD6 d6 sd6 p7 (pe * p7) (spe * p7 + 1) rem

private lemma checkPowD6_sound {d6 sd6 p7 : ℕ} :
    ∀ rem k pe spe,
    pe = p7 ^ (k + 2) → spe = sigmaPE p7 (k + 2) →
    checkPowD6 d6 sd6 p7 pe spe rem = true →
    ∀ e7 p8 e8 delta, k + 2 ≤ e7 → e7 < k + 2 + rem →
    100 ≤ d6 → 100 ≤ sd6 → 47 < p7 →
    p7 + 2 ≤ p8 → p8.Prime → p8 % 2 = 1 → 47 < p8 → 0 < e8 →
    d6 * p7 ^ e7 * p8 ^ e8 < NB → (delta = 2 ∨ delta = 22) →
    sd6 * sigmaPE p7 e7 * sigmaPE p8 e8 = 2 * (d6 * p7 ^ e7) * p8 ^ e8 + delta → False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ e7 _ _ _ h1 h2; omega
  | succ rem ih =>
    intro k pe spe hpe hspe hchk e7 p8 e8 delta hlo hhi hd6 hsd6 hp7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
    rw [checkPowD6] at hchk
    have hlt_e7 : d6 * p7 ^ (k + 2) * (p7 + 2) < NB := by
      have hpow : p7 ^ (k + 2) ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) hlo
      have hp8_ge : p7 + 2 ≤ p8 ^ e8 := le_trans hp8_gt (Nat.le_self_pow (by omega) p8)
      calc
        d6 * p7 ^ (k + 2) * (p7 + 2) ≤ d6 * p7 ^ e7 * p8 ^ e8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left d6 hpow) hp8_ge
        _ < NB := hn
    rw [hpe] at hchk
    rw [if_neg (by simp [hlt_e7]), Bool.and_eq_true] at hchk
    by_cases hk : e7 = k + 2
    · subst hk; subst hspe
      exact checkD7_sound
        (le_trans hd6 (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))
        (le_trans hsd6 (Nat.le_mul_of_pos_right _ (sigmaPE_pos _ _)))
        hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq hchk.1
    · exact ih (k + 1) (p7 ^ (k + 2) * p7) (spe * p7 + 1) (by rw [← pow_succ])
        (by rw [hspe]; exact (sigmaPE_succ p7 (k + 2)).symm)
        hchk.2 e7 p8 e8 delta (by omega) (by omega) hd6 hsd6 hp7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq

private def checkD6 (d6 sd6 p6 : ℕ) : Bool :=
  if !(sd6 < 2 * d6) then true
  else
    let diff6 := 2 * d6 - sd6
    let lo7 := max (p6 + 2) (sd6 / diff6 + 1)
    let hi7 := min (NB / d6).sqrt ((155 * sd6 - 1) / (77 * diff6))
    if hi7 < lo7 then true
    else
      let spLo := snap30 lo7
      let spHi := snap30 hi7
      let idxLo := (spLo.1 / 30) * 8 + spLo.2
      let idxHi := (spHi.1 / 30) * 8 + spHi.2
      loop30 (fun p7 =>
        if Nat.gcd p7 W7 != 1 then true
        else
          checkD7 (d6 * p7) (sd6 * (1 + p7)) p7 &&
            (if !(d6 * p7 * p7 * (p7 + 2) < NB) then true
             else checkPowD6 d6 sd6 p7 (p7 * p7) (1 + p7 + p7 * p7) 15)
      ) spLo.1 spLo.2 (idxHi - idxLo + 1)

private lemma checkD6_sound {d6 sd6 p6 p7 e7 p8 e8 delta : ℕ}
    (hd6 : 100 ≤ d6) (hsd6_ge : d6 ≤ sd6) (hp6_153 : 153 ≤ p6)
    (hp7_gt : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : p7 % 2 = 1) (hp7_47 : 47 < p7) (he7_pos : 0 < e7)
    (hp8_gt : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : p8 % 2 = 1) (hp8_47 : 47 < p8) (he8_pos : 0 < e8)
    (hn : d6 * p7 ^ e7 * p8 ^ e8 < NB) (hdelta : delta = 2 ∨ delta = 22)
    (heq : sd6 * sigmaPE p7 e7 * sigmaPE p8 e8 = 2 * (d6 * p7 ^ e7) * p8 ^ e8 + delta)
    (hchk : checkD6 d6 sd6 p6 = true) :
    False := by
  have hp7_155 : 155 ≤ p7 := by omega
  by_cases hsd6 : sd6 < 2 * d6
  · rw [checkD6, if_neg (by simp [hsd6])] at hchk
    set diff6 := 2 * d6 - sd6
    have hdiff6_pos : 0 < diff6 := by omega
    have hdiff6_eq : diff6 + sd6 = 2 * d6 := by omega
    set lo7 := max (p6 + 2) (sd6 / diff6 + 1)
    set hi7 := min (NB / d6).sqrt ((155 * sd6 - 1) / (77 * diff6))
    have h2n_lt : 2 * (d6 * p7 ^ e7) * p8 ^ e8 < sd6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
      rcases hdelta with rfl | rfl <;> omega
    have hp7_ge_div : sd6 / diff6 + 1 ≤ p7 := by
      by_contra hlt
      have hle : p7 ≤ sd6 / diff6 := by omega
      have hmul : diff6 * p7 ≤ sd6 := le_trans (Nat.mul_le_mul_left diff6 hle) (Nat.mul_div_le sd6 diff6)
      have h2d_le : 2 * d6 * p7 ≤ sd6 * (1 + p7) := by
        have hadd : diff6 * p7 + sd6 * p7 = 2 * d6 * p7 := by rw [← add_mul, hdiff6_eq]
        rw [mul_add, mul_one]
        omega
      have hpow_le : 2 * (d6 * p7 ^ e7) ≤ sd6 * sigmaPE p7 e7 := by
        have h1 : 2 * (d6 * p7 ^ e7) = (2 * d6 * p7) * p7 ^ (e7 - 1) := by
          rw [mul_assoc, mul_assoc]; congr 2; rw [← pow_succ', Nat.sub_add_cancel he7_pos]
        have h2 : (1 + p7) * p7 ^ (e7 - 1) ≤ sigmaPE p7 e7 := by
          have hs := two_pow_le_sigmaPE p7 e7 he7_pos
          have hpow : p7 * p7 ^ (e7 - 1) = p7 ^ e7 := by rw [← pow_succ', Nat.sub_add_cancel he7_pos]
          rw [add_mul, one_mul, hpow]
          exact hs
        calc
          2 * (d6 * p7 ^ e7) = (2 * d6 * p7) * p7 ^ (e7 - 1) := h1
          _ ≤ (sd6 * (1 + p7)) * p7 ^ (e7 - 1) := Nat.mul_le_mul_right _ h2d_le
          _ = sd6 * ((1 + p7) * p7 ^ (e7 - 1)) := by ring
          _ ≤ sd6 * sigmaPE p7 e7 := Nat.mul_le_mul_left _ h2
      have hsig8_ge : p8 ^ e8 + 1 ≤ sigmaPE p8 e8 := by
        have := two_pow_le_sigmaPE p8 e8 he8_pos
        have : 1 ≤ p8 ^ (e8 - 1) := Nat.one_le_pow _ _ hp8_pr.pos
        omega
      have hmul_sub : 2 * (d6 * p7 ^ e7) * p8 ^ e8 + 2 * (d6 * p7 ^ e7) ≤ sd6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
        have hm := Nat.mul_le_mul hpow_le hsig8_ge
        rw [mul_add, mul_one] at hm
        exact hm
      have hbig : 100 ≤ d6 * p7 ^ e7 := le_trans hd6 (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
      rcases hdelta with rfl | rfl <;> omega
    have hlo7_le : lo7 ≤ p7 := max_le hp7_gt hp7_ge_div
    have hp7_sqrt : p7 ≤ (NB / d6).sqrt := by
      rw [Nat.le_sqrt]
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      have hp7_pow : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
      have hp8_pow : p7 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hmul : d6 * p7 * p7 ≤ d6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d6 hp7_pow) hp8_pow
      have hord : p7 * p7 * d6 = d6 * p7 * p7 := by ring
      omega
    have hp7_ratio : p7 ≤ (155 * sd6 - 1) / (77 * diff6) := by
      have hsig8 : sigmaPE p8 e8 * (p8 - 1) < p8 * p8 ^ e8 := sigmaPE_mul_sub_lt p8 e8 hp8_pr.two_le
      have hlt8 : 2 * d6 * p7 ^ e7 * (p7 + 1) < sd6 * sigmaPE p7 e7 * (p7 + 2) := by
        have hmul_p8 : 2 * d6 * p7 ^ e7 * (p8 - 1) * p8 ^ e8 < sd6 * sigmaPE p7 e7 * p8 * p8 ^ e8 := by
          calc
            2 * d6 * p7 ^ e7 * (p8 - 1) * p8 ^ e8
                = (2 * (d6 * p7 ^ e7) * p8 ^ e8) * (p8 - 1) := by ring
            _ < (sd6 * sigmaPE p7 e7 * sigmaPE p8 e8) * (p8 - 1) :=
              Nat.mul_lt_mul_of_pos_right h2n_lt (by have := hp8_pr.two_le; omega)
            _ = sd6 * sigmaPE p7 e7 * (sigmaPE p8 e8 * (p8 - 1)) := by ring
            _ < sd6 * sigmaPE p7 e7 * (p8 * p8 ^ e8) :=
              Nat.mul_lt_mul_of_pos_left hsig8 (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
            _ = sd6 * sigmaPE p7 e7 * p8 * p8 ^ e8 := by ring
        have hc8 : 2 * d6 * p7 ^ e7 * (p8 - 1) < sd6 * sigmaPE p7 e7 * p8 :=
          Nat.lt_of_mul_lt_mul_right hmul_p8
        have hcross : (p7 + 1) * p8 ≤ (p7 + 2) * (p8 - 1) := cross_le hp8_gt
        have h1 : 2 * d6 * p7 ^ e7 * (p7 + 1) * p8 ≤ 2 * d6 * p7 ^ e7 * (p8 - 1) * (p7 + 2) := by
          calc
            2 * d6 * p7 ^ e7 * (p7 + 1) * p8 = 2 * d6 * p7 ^ e7 * ((p7 + 1) * p8) := by ring
            _ ≤ 2 * d6 * p7 ^ e7 * ((p7 + 2) * (p8 - 1)) := Nat.mul_le_mul_left _ hcross
            _ = 2 * d6 * p7 ^ e7 * (p8 - 1) * (p7 + 2) := by ring
        have h2 : 2 * d6 * p7 ^ e7 * (p8 - 1) * (p7 + 2) < sd6 * sigmaPE p7 e7 * p8 * (p7 + 2) :=
          Nat.mul_lt_mul_of_pos_right hc8 (by omega)
        exact Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc, mul_comm, mul_left_comm] using h1.trans_lt h2)
      have h77_lt : 77 * diff6 * p7 < 155 * sd6 := by
        by_cases he7_1 : e7 = 1
        · subst he7_1
          rw [pow_one, sigmaPE_one] at hlt8
          have h2c : 2 * d6 * p7 * (p7 + 1) < sd6 * (p7 + 2) * (p7 + 1) := by
            calc
              2 * d6 * p7 * (p7 + 1) < sd6 * (1 + p7) * (p7 + 2) := hlt8
              _ = sd6 * (p7 + 2) * (p7 + 1) := by ring
          have hcancel : 2 * d6 * p7 < sd6 * (p7 + 2) := Nat.lt_of_mul_lt_mul_right h2c
          have hadd : diff6 * p7 + sd6 * p7 = 2 * d6 * p7 := by rw [← add_mul, hdiff6_eq]
          have hmul_sd : sd6 * (p7 + 2) = sd6 * p7 + 2 * sd6 := by ring
          have hdp : diff6 * p7 < 2 * sd6 := by omega
          have h77' : 77 * (diff6 * p7) < 77 * (2 * sd6) := Nat.mul_lt_mul_of_pos_left hdp (by decide)
          have h77_eq : 77 * diff6 * p7 = 77 * (diff6 * p7) := by ring
          omega
        · have hsig7 : sigmaPE p7 e7 * (p7 - 1) < p7 * p7 ^ e7 := sigmaPE_mul_sub_lt p7 e7 hp7_pr.two_le
          have hmul7 : 2 * d6 * (p7 - 1) * (p7 + 1) * p7 ^ e7 < sd6 * (p7 + 2) * p7 * p7 ^ e7 := by
            have hsd_p72 : 0 < sd6 * (p7 + 2) := Nat.mul_pos (by omega) (by omega)
            calc
              2 * d6 * (p7 - 1) * (p7 + 1) * p7 ^ e7
                  = (2 * d6 * p7 ^ e7 * (p7 + 1)) * (p7 - 1) := by ring
              _ < (sd6 * sigmaPE p7 e7 * (p7 + 2)) * (p7 - 1) :=
                Nat.mul_lt_mul_of_pos_right hlt8 (by omega)
              _ = (sd6 * (p7 + 2)) * (sigmaPE p7 e7 * (p7 - 1)) := by ring
              _ < (sd6 * (p7 + 2)) * (p7 * p7 ^ e7) :=
                Nat.mul_lt_mul_of_pos_left hsig7 hsd_p72
              _ = sd6 * (p7 + 2) * p7 * p7 ^ e7 := by ring
          have hcancel7 : 2 * d6 * (p7 - 1) * (p7 + 1) < sd6 * (p7 + 2) * p7 :=
            Nat.lt_of_mul_lt_mul_right hmul7
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (by omega : 154 ≤ p7 - 1)
          have hp7_val : p7 = u + 155 := by omega
          rw [hu, hp7_val] at hcancel7
          have hL1 : 2 * d6 * (u + 154) * (u + 155 + 1) =
              diff6 * (u ^ 2 + 310 * u + 24024) + sd6 * (u ^ 2 + 310 * u + 24024) := by
            rw [← hdiff6_eq]; ring
          have hR1 : sd6 * (u + 155 + 2) * (u + 155) =
              sd6 * (u ^ 2 + 310 * u + 24024) + sd6 * (2 * u + 311) := by ring
          rw [hL1, hR1, add_comm (sd6 * _)] at hcancel7
          have hdiff_lt : diff6 * (u ^ 2 + 310 * u + 24024) < sd6 * (2 * u + 311) :=
            Nat.lt_of_add_lt_add_right hcancel7
          have hpoly : 77 * (2 * u + 311) * (u + 155) ≤ 155 * (u ^ 2 + 310 * u + 24024) := by
            have hA : 77 * (2 * u + 311) * (u + 155) = 154 * u ^ 2 + 47817 * u + 3711785 := by ring
            have hB : 155 * (u ^ 2 + 310 * u + 24024) = 155 * u ^ 2 + 48050 * u + 3723720 := by ring
            have h2 : 154 * u ^ 2 ≤ 155 * u ^ 2 := Nat.mul_le_mul_right _ (by decide)
            have h1 : 47817 * u ≤ 48050 * u := Nat.mul_le_mul_right _ (by decide)
            have h0 : (3711785 : ℕ) ≤ 3723720 := by decide
            rw [hA, hB]
            exact Nat.add_le_add (Nat.add_le_add h2 h1) h0
          have h77_prod : (77 * diff6 * p7) * (u ^ 2 + 310 * u + 24024) <
              (155 * sd6) * (u ^ 2 + 310 * u + 24024) := by
            calc
              (77 * diff6 * p7) * (u ^ 2 + 310 * u + 24024)
                  = (diff6 * (u ^ 2 + 310 * u + 24024)) * (77 * (u + 155)) := by rw [hp7_val]; ring
              _ < (sd6 * (2 * u + 311)) * (77 * (u + 155)) :=
                Nat.mul_lt_mul_of_pos_right hdiff_lt (by omega)
              _ = sd6 * (77 * (2 * u + 311) * (u + 155)) := by ring
              _ ≤ sd6 * (155 * (u ^ 2 + 310 * u + 24024)) := Nat.mul_le_mul_left sd6 hpoly
              _ = (155 * sd6) * (u ^ 2 + 310 * u + 24024) := by ring
          exact Nat.lt_of_mul_lt_mul_right h77_prod
      have hmul_le : p7 * (77 * diff6) ≤ 155 * sd6 - 1 := by
        have : p7 * (77 * diff6) = 77 * diff6 * p7 := by ring
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
    have hhi7_ge : p7 ≤ hi7 := le_min hp7_sqrt hp7_ratio
    have hnot_hi_lt : ¬ hi7 < lo7 := by omega
    rw [if_neg hnot_hi_lt] at hchk
    have hcop7 := coprime_of_prime_gt hp7_pr hp7_47
    have hgw7 : Nat.gcd p7 W7 = 1 := hcop7.2
    have hp7_cop3 : ¬ 3 ∣ p7 := by
      intro h
      have hg : 3 ∣ Nat.gcd p7 W := Nat.dvd_gcd h (by decide : 3 ∣ W)
      rw [hcop7.1.gcd_eq_one] at hg
      exact absurd hg (by decide)
    have hp7_cop5 : ¬ 5 ∣ p7 := by
      intro h
      have hg : 5 ∣ Nat.gcd p7 W := Nat.dvd_gcd h (by decide : 5 ∣ W)
      rw [hcop7.1.gcd_eq_one] at hg
      exact absurd hg (by decide)
    have hspLo := snap30_spec lo7
    have hspHi := snap30_spec hi7
    have hidx1 : (snap30 lo7).1 / 30 * 8 + (snap30 lo7).2 ≤ (p7 / 30) * 8 + pos30 (p7 % 30) := by
      rw [hspLo.2.2.2]
      exact idx30_mono hlo7_le
    have hidx2 : (p7 / 30) * 8 + pos30 (p7 % 30) < (snap30 lo7).1 / 30 * 8 + (snap30 lo7).2 +
        (((snap30 hi7).1 / 30 * 8 + (snap30 hi7).2) - ((snap30 lo7).1 / 30 * 8 + (snap30 lo7).2) + 1) := by
      have hm := idx30_mono hhi7_ge
      rw [← hspHi.2.2.2] at hm
      omega
    have hbody := loop30_sound _ (snap30 lo7).1 (snap30 lo7).2 p7
      hspLo.1 hspLo.2.1 hp7_odd hp7_cop3 hp7_cop5 hidx1 hidx2 hchk
    rw [if_neg (by simp [hgw7]), Bool.and_eq_true] at hbody
    by_cases he7_1 : e7 = 1
    · subst he7_1
      rw [pow_one, sigmaPE_one] at heq
      rw [pow_one] at hn
      exact checkD7_sound
        (le_trans hd6 (Nat.le_mul_of_pos_right _ (by omega)))
        (le_trans hd6 (le_trans hsd6_ge (Nat.le_mul_of_pos_right _ (by omega))))
        hp8_gt hp8_pr hp8_odd hp8_47 he8_pos hn hdelta heq hbody.1
    · have he7_2 : 2 ≤ e7 := by omega
      have hsq_lt : d6 * p7 * p7 * (p7 + 2) < NB := by
        have hp7_sq : p7 * p7 ≤ p7 ^ e7 := by
          simpa [pow_two] using Nat.pow_le_pow_right hp7_pr.pos he7_2
        have hp8_ge : p7 + 2 ≤ p8 ^ e8 := le_trans hp8_gt (Nat.le_self_pow (by omega) p8)
        calc
          d6 * p7 * p7 * (p7 + 2) = d6 * (p7 * p7) * (p7 + 2) := by ring
          _ ≤ d6 * p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul (Nat.mul_le_mul_left d6 hp7_sq) hp8_ge
          _ < NB := hn
      have hbody2 := hbody.2
      rw [if_neg (by simp [hsq_lt])] at hbody2
      have he7_lt15 : e7 < 17 := by
        by_contra h17
        have hge17 : 17 ≤ e7 := Nat.le_of_not_lt h17
        have hpow17 : p7 ^ 17 ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7_pr.pos hge17
        have h163_17 : (49 : ℕ) ^ 17 ≤ p7 ^ 17 := Nat.pow_le_pow_left (by omega) 17
        have hbig : NB ≤ 100 * (49 : ℕ) ^ 17 := by decide
        have hpe8 : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8_pr.pos
        have hge_nb : NB ≤ d6 * p7 ^ e7 * p8 ^ e8 := calc
          NB ≤ 100 * (49 : ℕ) ^ 17 := hbig
          _ ≤ d6 * p7 ^ 17 := Nat.mul_le_mul hd6 h163_17
          _ ≤ d6 * p7 ^ e7 := Nat.mul_le_mul_left d6 hpow17
          _ ≤ d6 * p7 ^ e7 * p8 ^ e8 := Nat.le_mul_of_pos_right _ hpe8
        omega
      exact checkPowD6_sound 15 0 (p7 * p7) (1 + p7 + p7 * p7)
        (by rw [pow_two])
        (by unfold sigmaPE; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_two]; try ring)
        hbody2 e7 p8 e8 delta he7_2 (by omega) hd6 (by omega) hp7_47 hp8_gt hp8_pr hp8_odd hp8_47 he8_pos
        hn hdelta heq
  · have h2d_le : 2 * d6 ≤ sd6 := Nat.le_of_not_lt hsd6
    have hsig7 : p7 ^ e7 ≤ sigmaPE p7 e7 := sigmaPE_ge_self _ _
    have hsig8 : p8 ^ e8 + 1 ≤ sigmaPE p8 e8 := by
      have := two_pow_le_sigmaPE p8 e8 he8_pos
      have : 1 ≤ p8 ^ (e8 - 1) := Nat.one_le_pow _ _ hp8_pr.pos
      omega
    have h1 : 2 * (d6 * p7 ^ e7) * p8 ^ e8 + 2 * (d6 * p7 ^ e7) ≤ sd6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
      have hpow_le : 2 * (d6 * p7 ^ e7) ≤ sd6 * sigmaPE p7 e7 := by
        calc
          2 * (d6 * p7 ^ e7) = (2 * d6) * p7 ^ e7 := by ring
          _ ≤ sd6 * sigmaPE p7 e7 := Nat.mul_le_mul h2d_le hsig7
      have hm := Nat.mul_le_mul hpow_le hsig8
      rw [mul_add, mul_one] at hm
      exact hm
    have hbig : 100 ≤ d6 * p7 ^ e7 := le_trans hd6 (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    rcases hdelta with rfl | rfl <;> omega
private def primes1847 : List ℕ := [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847]

private def primes481 : List ℕ := [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479]

private def isCand1847 (p : ℕ) : Bool :=
  p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
  p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0 &&
  p % 31 != 0 && p % 37 != 0 && p % 41 != 0

private lemma isCand1847_of_prime {p : ℕ} (hp : p.Prime) (hlo : 151 ≤ p) :
    isCand1847 p = true := by
  have hmod : ∀ q : ℕ, q.Prime → q ≤ 41 → p % q ≠ 0 := by
    intro q hq hqle hdiv
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hdiv
    rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
    · exact Nat.Prime.ne_one hq rfl
    · omega
  simp only [isCand1847, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact hmod _ (by decide) (by decide)

private lemma mem_primes1847 {p : ℕ} (hp : p.Prime) (hlo : 151 ≤ p) (hhi : p < 1848) :
    p ∈ primes1847 := by
  have hall : ∀ x : Fin 1848, 151 ≤ x.val → isCand1847 x.val = true → x.val ∈ primes1847 := by decide +kernel
  exact hall ⟨p, hhi⟩ hlo (isCand1847_of_prime hp hlo)

private lemma mem_primes481 {p : ℕ} (hp : p.Prime) (hlo : 151 ≤ p) (hhi : p < 482) :
    p ∈ primes481 := by
  have hall : ∀ x : Fin 482, 151 ≤ x.val → isCand1847 x.val = true → x.val ∈ primes481 := by decide +kernel
  exact hall ⟨p, hhi⟩ hlo (isCand1847_of_prime hp hlo)

private def checkPowD5 (d5 sd5 p6 pe spe : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    if !(d5 * pe * (p6 + 2) * (p6 + 2) < NB) then true
    else
      checkD6 (d5 * pe) (sd5 * spe) p6 &&
        checkPowD5 d5 sd5 p6 (pe * p6) (spe * p6 + 1) rem

private lemma checkPowD5_sound {d5 sd5 p6 : ℕ} :
    ∀ rem k pe spe,
    pe = p6 ^ (k + 1) → spe = sigmaPE p6 (k + 1) →
    checkPowD5 d5 sd5 p6 pe spe rem = true →
    ∀ e6 p7 e7 p8 e8 delta, k + 1 ≤ e6 → e6 < k + 1 + rem →
    100 ≤ d5 → d5 ≤ sd5 → 153 ≤ p6 →
    p6 + 2 ≤ p7 → p7.Prime → p7 % 2 = 1 → 47 < p7 → 0 < e7 →
    p7 + 2 ≤ p8 → p8.Prime → p8 % 2 = 1 → 47 < p8 → 0 < e8 →
    d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < NB → (delta = 2 ∨ delta = 22) →
    sd5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 = 2 * (d5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 + delta → False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ e6 _ _ _ _ h1 h2; omega
  | succ rem ih =>
    intro k pe spe hpe hspe hchk e6 p7 e7 p8 e8 delta hlo hhi hd5 hsd5 hp6
      hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
    rw [checkPowD5] at hchk
    have hlt_cur : d5 * p6 ^ (k + 1) * (p6 + 2) * (p6 + 2) < NB := by
      have hpow : p6 ^ (k + 1) ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) hlo
      have hp7_ge : p6 + 2 ≤ p7 ^ e7 := le_trans hp7_gt (Nat.le_self_pow (by omega) p7)
      have hp8_ge : p6 + 2 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      calc
        d5 * p6 ^ (k + 1) * (p6 + 2) * (p6 + 2)
            ≤ d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d5 hpow) hp7_ge) hp8_ge
        _ < NB := hn
    rw [hpe] at hchk
    rw [if_neg (by simp [hlt_cur]), Bool.and_eq_true] at hchk
    by_cases hk : e6 = k + 1
    · subst hk; subst hspe
      exact checkD6_sound
        (le_trans hd5 (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))
        (Nat.mul_le_mul hsd5 (sigmaPE_ge_self p6 (k + 1)))
        hp6 hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8
        (by simpa [mul_assoc] using hn) hdel (by simpa [mul_assoc] using heq) hchk.1
    · exact ih (k + 1) (p6 ^ (k + 1) * p6) (spe * p6 + 1) (by rw [← pow_succ])
        (by rw [hspe]; exact (sigmaPE_succ p6 (k + 1)).symm)
        hchk.2 e6 p7 e7 p8 e8 delta (by omega) (by omega) hd5 hsd5 hp6
        hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq

private def checkD5 (d5 sd5 p5 : ℕ) : Bool :=
  primes1847.all fun p6 =>
    if !(p5 + 2 ≤ p6 && d5 * p6 * (p6 + 2) * (p6 + 2) < NB &&
        2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < sd5 * p6 * (p6 + 2) * (p6 + 4)) then true
    else checkPowD5 d5 sd5 p6 p6 (1 + p6) 15

private lemma checkD5_sound {d5 sd5 p5 p6 e6 p7 e7 p8 e8 delta : ℕ}
    (hd5 : 100 ≤ d5) (hsd5_ge : d5 ≤ sd5)
    (hratio5 : sd5 * (9 * 25 * 10 * 148 * 150) < d5 * (13 * 31 * 11 * 149 * 151))
    (hp5_151 : 151 ≤ p5)
    (hp6_gt : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (he6_pos : 0 < e6)
    (hp7_gt : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : p7 % 2 = 1) (hp7_47 : 47 < p7) (he7_pos : 0 < e7)
    (hp8_gt : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : p8 % 2 = 1) (hp8_47 : 47 < p8) (he8_pos : 0 < e8)
    (hn : d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < NB) (hdelta : delta = 2 ∨ delta = 22)
    (heq : sd5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 = 2 * (d5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 + delta)
    (hchk : checkD5 d5 sd5 p5 = true) :
    False := by
  have h2n_lt : 2 * d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < sd5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
    have h2eq : 2 * (d5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 = 2 * d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by ring
    rw [h2eq] at heq
    rcases hdelta with rfl | rfl <;> omega
  have hgeom_p6 : 2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < sd5 * p6 * (p6 + 2) * (p6 + 4) := by
    have hs6 := sigmaPE_mul_sub_lt p6 e6 hp6_pr.two_le
    have hs7 := sigmaPE_mul_sub_lt p7 e7 hp7_pr.two_le
    have hs8 := sigmaPE_mul_sub_lt p8 e8 hp8_pr.two_le
    have hp6m : 0 < p6 - 1 := by have := hp6_pr.two_le; omega
    have hp7m : 0 < p7 - 1 := by have := hp7_pr.two_le; omega
    have hp8m : 0 < p8 - 1 := by have := hp8_pr.two_le; omega
    have hp1 : 0 < (p6 - 1) * (p7 - 1) * (p8 - 1) := by positivity
    have hsig3 : (sigmaPE p6 e6 * (p6 - 1)) * (sigmaPE p7 e7 * (p7 - 1)) * (sigmaPE p8 e8 * (p8 - 1)) <
        (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by
      have h12 : (sigmaPE p6 e6 * (p6 - 1)) * (sigmaPE p7 e7 * (p7 - 1)) <
          (p6 * p6 ^ e6) * (p7 * p7 ^ e7) := Nat.mul_lt_mul'' hs6 hs7
      exact Nat.mul_lt_mul'' h12 hs8
    have hmul : 2 * d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p6 - 1) * (p7 - 1) * (p8 - 1)) <
        sd5 * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by
      calc
        2 * d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p6 - 1) * (p7 - 1) * (p8 - 1))
            < (sd5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8) * ((p6 - 1) * (p7 - 1) * (p8 - 1)) :=
          Nat.mul_lt_mul_of_pos_right h2n_lt hp1
        _ = sd5 * ((sigmaPE p6 e6 * (p6 - 1)) * (sigmaPE p7 e7 * (p7 - 1)) * (sigmaPE p8 e8 * (p8 - 1))) := by ring
        _ < sd5 * ((p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8)) :=
          Nat.mul_lt_mul_of_pos_left hsig3 (by omega)
        _ = sd5 * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by ring
    have hcancel : 2 * d5 * (p6 - 1) * (p7 - 1) * (p8 - 1) < sd5 * p6 * p7 * p8 := by
      have hm : (2 * d5 * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
          (sd5 * p6 * p7 * p8) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
        calc
          (2 * d5 * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
              = 2 * d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p6 - 1) * (p7 - 1) * (p8 - 1)) := by ring
          _ < sd5 * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := hmul
          _ = (sd5 * p6 * p7 * p8) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
      exact Nat.lt_of_mul_lt_mul_right hm
    have hcross7 : (p6 + 1) * p7 ≤ (p6 + 2) * (p7 - 1) := cross_le hp7_gt
    have hcross8 : (p6 + 3) * p8 ≤ (p6 + 4) * (p8 - 1) := cross_le (by omega)
    have h1 : 2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p7 * p8) ≤
        2 * d5 * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p6 + 2) * (p6 + 4)) := by
      have hm78 : ((p6 + 1) * p7) * ((p6 + 3) * p8) ≤ ((p6 + 2) * (p7 - 1)) * ((p6 + 4) * (p8 - 1)) :=
        Nat.mul_le_mul hcross7 hcross8
      calc
        2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p7 * p8)
            = (2 * d5 * (p6 - 1)) * (((p6 + 1) * p7) * ((p6 + 3) * p8)) := by ring
        _ ≤ (2 * d5 * (p6 - 1)) * (((p6 + 2) * (p7 - 1)) * ((p6 + 4) * (p8 - 1))) :=
          Nat.mul_le_mul_left _ hm78
        _ = 2 * d5 * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p6 + 2) * (p6 + 4)) := by ring
    have h2 : 2 * d5 * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p6 + 2) * (p6 + 4)) <
        sd5 * p6 * p7 * p8 * ((p6 + 2) * (p6 + 4)) :=
      Nat.mul_lt_mul_of_pos_right hcancel (by positivity)
    have hfin := h1.trans_lt h2
    have hfin' : (2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) * (p7 * p8) <
        (sd5 * p6 * (p6 + 2) * (p6 + 4)) * (p7 * p8) := by
      calc
        (2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) * (p7 * p8)
            = 2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p7 * p8) := by ring
        _ < sd5 * p6 * p7 * p8 * ((p6 + 2) * (p6 + 4)) := hfin
        _ = (sd5 * p6 * (p6 + 2) * (p6 + 4)) * (p7 * p8) := by ring
    exact Nat.lt_of_mul_lt_mul_right hfin'
  have hp6_lt1848 : p6 < 1848 := by
    by_contra h1525
    have hm : 1848 ≤ p6 := Nat.le_of_not_lt h1525
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have ht : t + 1848 - 1 = t + 1847 := by omega
    rw [ht] at hgeom_p6
    have hpoly : (13 * 31 * 11 * 149 * 151) * (t + 1848) * (t + 1848 + 2) * (t + 1848 + 4) ≤
        2 * (9 * 25 * 10 * 148 * 150) * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3) := by
      have hL : (13 * 31 * 11 * 149 * 151) * (t + 1848) * (t + 1848 + 2) * (t + 1848 + 4) =
          99738067 * t ^ 3 + 553546271850 * t ^ 2 + 1024060203970232 * t + 631503300407179200 := by ring
      have hR : 2 * (9 * 25 * 10 * 148 * 150) * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3) =
          99900000 * t ^ 3 + 554145300000 * t ^ 2 + 1024614260100000 * t + 631503429734700000 := by ring
      rw [hL, hR]
      have c3 : 99738067 * t ^ 3 ≤ 99900000 * t ^ 3 := Nat.mul_le_mul_right _ (by decide)
      have c2 : 553546271850 * t ^ 2 ≤ 554145300000 * t ^ 2 := Nat.mul_le_mul_right _ (by decide)
      have c1 : 1024060203970232 * t ≤ 1024614260100000 * t := Nat.mul_le_mul_right _ (by decide)
      have c0 : (631503300407179200 : ℕ) ≤ 631503429734700000 := by decide
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c3 c2) c1) c0
    have hmul1 : 2 * d5 * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3) * (13 * 31 * 11 * 149 * 151) <
        sd5 * (t + 1848) * (t + 1848 + 2) * (t + 1848 + 4) * (13 * 31 * 11 * 149 * 151) :=
      Nat.mul_lt_mul_of_pos_right hgeom_p6 (by decide)
    have hmul2 : sd5 * (t + 1848) * (t + 1848 + 2) * (t + 1848 + 4) * (13 * 31 * 11 * 149 * 151) =
        ((13 * 31 * 11 * 149 * 151) * (t + 1848) * (t + 1848 + 2) * (t + 1848 + 4)) * sd5 := by ring
    have hmul3 : ((13 * 31 * 11 * 149 * 151) * (t + 1848) * (t + 1848 + 2) * (t + 1848 + 4)) * sd5 ≤
        (2 * (9 * 25 * 10 * 148 * 150) * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3)) * sd5 :=
      Nat.mul_le_mul_right sd5 hpoly
    have hmul4 : (2 * (9 * 25 * 10 * 148 * 150) * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3)) * sd5 <
        2 * d5 * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3) * (13 * 31 * 11 * 149 * 151) := by
      have hpos : 0 < 2 * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
      calc
        (2 * (9 * 25 * 10 * 148 * 150) * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3)) * sd5
            = (2 * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3)) * (sd5 * (9 * 25 * 10 * 148 * 150)) := by ring
        _ < (2 * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3)) * (d5 * (13 * 31 * 11 * 149 * 151)) :=
          Nat.mul_lt_mul_of_pos_left hratio5 hpos
        _ = 2 * d5 * (t + 1847) * (t + 1848 + 1) * (t + 1848 + 3) * (13 * 31 * 11 * 149 * 151) := by ring
    omega
  have hmem6 : p6 ∈ primes1847 := mem_primes1847 hp6_pr (by omega) hp6_lt1848
  have hbody := List.all_eq_true.mp hchk p6 hmem6
  have hlt_bnd : d5 * p6 * (p6 + 2) * (p6 + 2) < NB := by
    have h1 : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
    have h2 : p6 + 2 ≤ p7 ^ e7 := le_trans hp7_gt (Nat.le_self_pow (by omega) p7)
    have h3 : p6 + 2 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
    calc
      d5 * p6 * (p6 + 2) * (p6 + 2)
          ≤ d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d5 h1) h2) h3
      _ < NB := hn
  have hcond6 : (p5 + 2 ≤ p6 && d5 * p6 * (p6 + 2) * (p6 + 2) < NB &&
      2 * d5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < sd5 * p6 * (p6 + 2) * (p6 + 4)) = true := by
    simp [hp6_gt, hlt_bnd, hgeom_p6]
  rw [if_neg (by simp [hcond6])] at hbody
  have he6_lt16 : e6 < 16 := by
    by_contra h16
    have hge16 : 16 ≤ e6 := Nat.le_of_not_lt h16
    have hpow16 : p6 ^ 16 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6_pr.pos hge16
    have h153_16 : (153 : ℕ) ^ 16 ≤ p6 ^ 16 := Nat.pow_le_pow_left (by omega) 16
    have hbig : NB ≤ 100 * (153 : ℕ) ^ 16 := by decide
    have hp7_1 : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ hp7_pr.pos
    have hp8_1 : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8_pr.pos
    have hge_nb : NB ≤ d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := calc
      NB ≤ 100 * (153 : ℕ) ^ 16 := hbig
      _ ≤ d5 * p6 ^ 16 := Nat.mul_le_mul hd5 h153_16
      _ ≤ d5 * p6 ^ e6 := Nat.mul_le_mul_left d5 hpow16
      _ ≤ d5 * p6 ^ e6 * p7 ^ e7 := Nat.le_mul_of_pos_right _ hp7_1
      _ ≤ d5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.le_mul_of_pos_right _ hp8_1
    omega
  exact checkPowD5_sound 15 0 p6 (1 + p6) (by simp) (sigmaPE_one p6).symm
    hbody e6 p7 e7 p8 e8 delta he6_pos (by omega) hd5 hsd5_ge (by omega)
    hp7_gt hp7_pr hp7_odd hp7_47 he7_pos hp8_gt hp8_pr hp8_odd hp8_47 he8_pos hn hdelta heq

private def checkPowE5 (d4 sd4 p5 pe spe : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    if !(d4 * pe * (p5 + 2) * (p5 + 4) * (p5 + 6) < NB) then true
    else
      checkD5 (d4 * pe) (sd4 * spe) p5 &&
        checkPowE5 d4 sd4 p5 (pe * p5) (spe * p5 + 1) rem

private lemma checkPowE5_sound {d4 sd4 p5 : ℕ} :
    ∀ rem k pe spe,
    pe = p5 ^ (k + 1) → spe = sigmaPE p5 (k + 1) →
    checkPowE5 d4 sd4 p5 pe spe rem = true →
    ∀ e5 p6 e6 p7 e7 p8 e8 delta, k + 1 ≤ e5 → e5 < k + 1 + rem →
    100 ≤ d4 → d4 ≤ sd4 → sd4 * (9 * 25 * 10 * 148) < d4 * (13 * 31 * 11 * 149) →
    151 ≤ p5 →
    p5 + 2 ≤ p6 → p6.Prime → 0 < e6 →
    p6 + 2 ≤ p7 → p7.Prime → p7 % 2 = 1 → 47 < p7 → 0 < e7 →
    p7 + 2 ≤ p8 → p8.Prime → p8 % 2 = 1 → 47 < p8 → 0 < e8 →
    d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < NB → (delta = 2 ∨ delta = 22) →
    sd4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 =
      2 * (d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 + delta → False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ e5 _ _ _ _ _ _ h1 h2; omega
  | succ rem ih =>
    intro k pe spe hpe hspe hchk e5 p6 e6 p7 e7 p8 e8 delta hlo hhi hd4 hsd4 hrat4 hp5
      hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
    rw [checkPowE5] at hchk
    have hlt_cur : d4 * p5 ^ (k + 1) * (p5 + 2) * (p5 + 4) * (p5 + 6) < NB := by
      have h1 : p5 ^ (k + 1) ≤ p5 ^ e5 := Nat.pow_le_pow_right (by omega) hlo
      have h2 : p5 + 2 ≤ p6 ^ e6 := le_trans hp6_gt (Nat.le_self_pow (by omega) p6)
      have h3 : p5 + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h4 : p5 + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      calc
        d4 * p5 ^ (k + 1) * (p5 + 2) * (p5 + 4) * (p5 + 6)
            ≤ d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d4 h1) h2) h3) h4
        _ < NB := hn
    rw [hpe] at hchk
    rw [if_neg (by simp [hlt_cur]), Bool.and_eq_true] at hchk
    by_cases hk : e5 = k + 1
    · subst hk; subst hspe
      have hrat5 : sd4 * sigmaPE p5 (k + 1) * (9 * 25 * 10 * 148 * 150) <
          (d4 * p5 ^ (k + 1)) * (13 * 31 * 11 * 149 * 151) := by
        have hsig5' : sigmaPE p5 (k + 1) * 150 < 151 * p5 ^ (k + 1) :=
          sigmaPE_mul_const_lt (by decide) (by omega)
        calc
          sd4 * sigmaPE p5 (k + 1) * (9 * 25 * 10 * 148 * 150)
              = (sd4 * (9 * 25 * 10 * 148)) * (sigmaPE p5 (k + 1) * 150) := by ring
          _ < (d4 * (13 * 31 * 11 * 149)) * (151 * p5 ^ (k + 1)) := Nat.mul_lt_mul'' hrat4 hsig5'
          _ = (d4 * p5 ^ (k + 1)) * (13 * 31 * 11 * 149 * 151) := by ring
      exact checkD5_sound
        (le_trans hd4 (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))
        (Nat.mul_le_mul hsd4 (sigmaPE_ge_self p5 (k + 1))) hrat5 hp5
        hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8
        (by simpa [mul_assoc] using hn) hdel (by simpa [mul_assoc] using heq) hchk.1
    · exact ih (k + 1) (p5 ^ (k + 1) * p5) (spe * p5 + 1) (by rw [← pow_succ])
        (by rw [hspe]; exact (sigmaPE_succ p5 (k + 1)).symm)
        hchk.2 e5 p6 e6 p7 e7 p8 e8 delta (by omega) (by omega) hd4 hsd4 hrat4 hp5
        hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq

private def checkE4 (d3 sd3 p5 pe4 spe4 : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let d4 := d3 * pe4
    if !(d4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) < NB) then true
    else
      let sd4 := sd3 * spe4
      (if !(2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) < sd4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6)) then true
       else checkPowE5 d4 sd4 p5 p5 (1 + p5) 15) &&
        checkE4 d3 sd3 p5 (pe4 * 149) (spe4 * 149 + 1) rem

private def checkE3 (p5 pe3 spe3 : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let d3 := 225 * pe3
    if !(d3 * 149 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) < NB) then true
    else
      checkE4 d3 (403 * spe3) p5 149 150 15 &&
        checkE3 p5 (pe3 * 11) (spe3 * 11 + 1) rem

private def checkP5 (p5 : ℕ) : Bool :=
  checkE3 p5 121 133 15

private lemma checkE4_sound {d3 sd3 p5 : ℕ} :
    ∀ rem k pe4 spe4,
    pe4 = 149 ^ (k + 1) → spe4 = sigmaPE 149 (k + 1) →
    checkE4 d3 sd3 p5 pe4 spe4 rem = true →
    ∀ e4 e5 p6 e6 p7 e7 p8 e8 delta, k + 1 ≤ e4 → e4 < k + 1 + rem →
    100 ≤ d3 → d3 ≤ sd3 → sd3 * (9 * 25 * 10) < d3 * (13 * 31 * 11) →
    151 ≤ p5 → 0 < e5 →
    p5 + 2 ≤ p6 → p6.Prime → 0 < e6 →
    p6 + 2 ≤ p7 → p7.Prime → p7 % 2 = 1 → 47 < p7 → 0 < e7 →
    p7 + 2 ≤ p8 → p8.Prime → p8 % 2 = 1 → 47 < p8 → 0 < e8 →
    d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < NB → (delta = 2 ∨ delta = 22) →
    sd3 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 =
      2 * (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 + delta → False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ e4 _ _ _ _ _ _ _ h1 h2; omega
  | succ rem ih =>
    intro k pe4 spe4 hpe hspe hchk e4 e5 p6 e6 p7 e7 p8 e8 delta hlo hhi hd3 hsd3 hrat3 hp5 he5
      hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
    rw [checkE4] at hchk
    have hlt_cur : d3 * 149 ^ (k + 1) * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) < NB := by
      have h1 : 149 ^ (k + 1) ≤ 149 ^ e4 := Nat.pow_le_pow_right (by decide) hlo
      have h2 : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
      have h3 : p5 + 2 ≤ p6 ^ e6 := le_trans hp6_gt (Nat.le_self_pow (by omega) p6)
      have h4 : p5 + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h5 : p5 + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      calc
        d3 * 149 ^ (k + 1) * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6)
            ≤ d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d3 h1) h2) h3) h4) h5
        _ < NB := hn
    rw [hpe] at hchk
    rw [if_neg (by simp [hlt_cur]), Bool.and_eq_true] at hchk
    by_cases hk : e4 = k + 1
    · subst hk; subst hspe
      set d4 := d3 * 149 ^ (k + 1)
      set sd4 := sd3 * sigmaPE 149 (k + 1)
      have h2n_lt : 2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 <
          sd4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
        have h2eq : 2 * (d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 =
            2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by ring
        rw [h2eq] at heq
        rcases hdel with rfl | rfl <;> omega
      have hp5_pr_ge2 : 2 ≤ p5 := by omega
      have hgeom_p5 : 2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) <
          sd4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) := by
        have hs5 : sigmaPE p5 e5 * (p5 - 1) < p5 * p5 ^ e5 := sigmaPE_mul_sub_lt p5 e5 hp5_pr_ge2
        have hs6 := sigmaPE_mul_sub_lt p6 e6 hp6_pr.two_le
        have hs7 := sigmaPE_mul_sub_lt p7 e7 hp7_pr.two_le
        have hs8 := sigmaPE_mul_sub_lt p8 e8 hp8_pr.two_le
        have hp5m : 0 < p5 - 1 := by omega
        have hp6m : 0 < p6 - 1 := by have := hp6_pr.two_le; omega
        have hp7m : 0 < p7 - 1 := by have := hp7_pr.two_le; omega
        have hp8m : 0 < p8 - 1 := by have := hp8_pr.two_le; omega
        have hpos_d : 0 < (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) := by positivity
        have hsig4 : (sigmaPE p5 e5 * (p5 - 1)) * (sigmaPE p6 e6 * (p6 - 1)) *
            (sigmaPE p7 e7 * (p7 - 1)) * (sigmaPE p8 e8 * (p8 - 1)) <
            (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by
          have h12 := Nat.mul_lt_mul'' hs5 hs6
          have h123 := Nat.mul_lt_mul'' h12 hs7
          exact Nat.mul_lt_mul'' h123 hs8
        have hsd4_pos : 0 < sd4 := Nat.mul_pos (by omega) (sigmaPE_pos _ _)
        have hmul : 2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) <
            sd4 * (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by
          calc
            2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1))
                < (sd4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8) *
                    ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) := Nat.mul_lt_mul_of_pos_right h2n_lt hpos_d
            _ = sd4 * ((sigmaPE p5 e5 * (p5 - 1)) * (sigmaPE p6 e6 * (p6 - 1)) *
                  (sigmaPE p7 e7 * (p7 - 1)) * (sigmaPE p8 e8 * (p8 - 1))) := by ring
            _ < sd4 * ((p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8)) :=
              Nat.mul_lt_mul_of_pos_left hsig4 hsd4_pos
            _ = sd4 * (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by ring
        have hcancel : 2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) < sd4 * p5 * p6 * p7 * p8 := by
          have hm : (2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
              (sd4 * p5 * p6 * p7 * p8) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
            calc
              (2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
                  = 2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) := by ring
              _ < sd4 * (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := hmul
              _ = (sd4 * p5 * p6 * p7 * p8) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
          exact Nat.lt_of_mul_lt_mul_right hm
        have hc6 : (p5 + 1) * p6 ≤ (p5 + 2) * (p6 - 1) := cross_le hp6_gt
        have hc7 : (p5 + 3) * p7 ≤ (p5 + 4) * (p7 - 1) := cross_le (by omega)
        have hc8 : (p5 + 5) * p8 ≤ (p5 + 6) * (p8 - 1) := cross_le (by omega)
        have h1 : 2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p6 * p7 * p8) ≤
            2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p5 + 2) * (p5 + 4) * (p5 + 6)) := by
          have hm678 : ((p5 + 1) * p6) * ((p5 + 3) * p7) * ((p5 + 5) * p8) ≤
              ((p5 + 2) * (p6 - 1)) * ((p5 + 4) * (p7 - 1)) * ((p5 + 6) * (p8 - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hc6 hc7) hc8
          calc
            2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p6 * p7 * p8)
                = (2 * d4 * (p5 - 1)) * (((p5 + 1) * p6) * ((p5 + 3) * p7) * ((p5 + 5) * p8)) := by ring
            _ ≤ (2 * d4 * (p5 - 1)) * (((p5 + 2) * (p6 - 1)) * ((p5 + 4) * (p7 - 1)) * ((p5 + 6) * (p8 - 1))) :=
              Nat.mul_le_mul_left _ hm678
            _ = 2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p5 + 2) * (p5 + 4) * (p5 + 6)) := by ring
        have h2 : 2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p5 + 2) * (p5 + 4) * (p5 + 6)) <
            sd4 * p5 * p6 * p7 * p8 * ((p5 + 2) * (p5 + 4) * (p5 + 6)) :=
          Nat.mul_lt_mul_of_pos_right hcancel (by positivity)
        have hfin := h1.trans_lt h2
        have hfin' : (2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5)) * (p6 * p7 * p8) <
            (sd4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6)) * (p6 * p7 * p8) := by
          calc
            (2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5)) * (p6 * p7 * p8)
                = 2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p6 * p7 * p8) := by ring
            _ < sd4 * p5 * p6 * p7 * p8 * ((p5 + 2) * (p5 + 4) * (p5 + 6)) := hfin
            _ = (sd4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6)) * (p6 * p7 * p8) := by ring
        exact Nat.lt_of_mul_lt_mul_right hfin'
      have hbody := hchk.1
      rw [if_neg (by simp [hgeom_p5])] at hbody
      have hrat4 : sd4 * (9 * 25 * 10 * 148) < d4 * (13 * 31 * 11 * 149) := by
        have hs149 : sigmaPE 149 (k + 1) * 148 < 149 * 149 ^ (k + 1) := sigmaPE_mul_sub_lt 149 (k + 1) (by decide)
        calc
          sd4 * (9 * 25 * 10 * 148) = (sd3 * (9 * 25 * 10)) * (sigmaPE 149 (k + 1) * 148) := by ring
          _ < (d3 * (13 * 31 * 11)) * (149 * 149 ^ (k + 1)) := Nat.mul_lt_mul'' hrat3 hs149
          _ = d4 * (13 * 31 * 11 * 149) := by ring
      have hd4_ge : 100 ≤ d4 := le_trans hd3 (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
      have he5_lt16 : e5 < 16 := by
        by_contra h16
        have hge16 : 16 ≤ e5 := Nat.le_of_not_lt h16
        have hpow16 : p5 ^ 16 ≤ p5 ^ e5 := Nat.pow_le_pow_right (by omega) hge16
        have h151_16 : (151 : ℕ) ^ 16 ≤ p5 ^ 16 := Nat.pow_le_pow_left hp5 16
        have hbig : NB ≤ 100 * (151 : ℕ) ^ 16 := by decide
        have hp6_1 : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6_pr.pos
        have hp7_1 : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ hp7_pr.pos
        have hp8_1 : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8_pr.pos
        have hge_nb : NB ≤ d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := calc
          NB ≤ 100 * (151 : ℕ) ^ 16 := hbig
          _ ≤ d4 * p5 ^ 16 := Nat.mul_le_mul hd4_ge h151_16
          _ ≤ d4 * p5 ^ e5 := Nat.mul_le_mul_left d4 hpow16
          _ ≤ d4 * p5 ^ e5 * p6 ^ e6 := Nat.le_mul_of_pos_right _ hp6_1
          _ ≤ d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := Nat.le_mul_of_pos_right _ hp7_1
          _ ≤ d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.le_mul_of_pos_right _ hp8_1
        omega
      exact checkPowE5_sound 15 0 p5 (1 + p5) (by simp) (sigmaPE_one p5).symm
        hbody e5 p6 e6 p7 e7 p8 e8 delta he5 (by omega) hd4_ge
        (Nat.mul_le_mul hsd3 (sigmaPE_ge_self 149 (k + 1))) hrat4 hp5
        hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8
        (by simpa [mul_assoc] using hn) hdel (by simpa [mul_assoc] using heq)
    · exact ih (k + 1) (149 ^ (k + 1) * 149) (spe4 * 149 + 1) (by rw [← pow_succ])
        (by rw [hspe]; exact (sigmaPE_succ 149 (k + 1)).symm)
        hchk.2 e4 e5 p6 e6 p7 e7 p8 e8 delta (by omega) (by omega) hd3 hsd3 hrat3 hp5 he5
        hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq

private lemma checkP5_sound {p5 : ℕ} (hp5_151 : 151 ≤ p5) (hchk : checkP5 p5 = true) :
    ∀ e3 e4 e5 p6 e6 p7 e7 p8 e8 delta,
    2 ≤ e3 → 1 ≤ e4 → 0 < e5 →
    p5 + 2 ≤ p6 → p6.Prime → 0 < e6 →
    p6 + 2 ≤ p7 → p7.Prime → p7 % 2 = 1 → 47 < p7 → 0 < e7 →
    p7 + 2 ≤ p8 → p8.Prime → p8 % 2 = 1 → 47 < p8 → 0 < e8 →
    225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < NB →
    (delta = 2 ∨ delta = 22) →
    403 * sigmaPE 11 e3 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 =
      2 * (225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 + delta →
    False := by
  have hmain : ∀ rem k pe3 spe3, pe3 = 11 ^ (k + 2) → spe3 = sigmaPE 11 (k + 2) →
      checkE3 p5 pe3 spe3 rem = true →
      ∀ e3 e4 e5 p6 e6 p7 e7 p8 e8 delta, k + 2 ≤ e3 → e3 < k + 2 + rem →
      1 ≤ e4 → 0 < e5 →
      p5 + 2 ≤ p6 → p6.Prime → 0 < e6 →
      p6 + 2 ≤ p7 → p7.Prime → p7 % 2 = 1 → 47 < p7 → 0 < e7 →
      p7 + 2 ≤ p8 → p8.Prime → p8 % 2 = 1 → 47 < p8 → 0 < e8 →
      225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < NB →
      (delta = 2 ∨ delta = 22) →
      403 * sigmaPE 11 e3 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 =
        2 * (225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 + delta →
      False := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ e3 _ _ _ _ _ _ _ _ _ _ h1 h2; omega
    | succ rem ih =>
      intro k pe3 spe3 hpe hspe hce3 e3 e4 e5 p6 e6 p7 e7 p8 e8 delta
        hlo hhi he4 he5 hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7
        hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
      rw [checkE3] at hce3
      have hlt_cur : 225 * 11 ^ (k + 2) * 149 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) < NB := by
        have h1 : 11 ^ (k + 2) ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) hlo
        have h149 : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149
        have hp5_p : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
        have hp6_p : p5 + 2 ≤ p6 ^ e6 := le_trans hp6_gt (Nat.le_self_pow (by omega) p6)
        have hp7_p : p5 + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
        have hp8_p : p5 + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
        calc
          225 * 11 ^ (k + 2) * 149 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6)
              ≤ 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 225 h1) h149) hp5_p) hp6_p) hp7_p) hp8_p
          _ < NB := hn
      rw [hpe] at hce3
      rw [if_neg (by simp [hlt_cur]), Bool.and_eq_true] at hce3
      by_cases hk : e3 = k + 2
      · subst hk; subst hspe
        have hrat3 : 403 * sigmaPE 11 (k + 2) * (9 * 25 * 10) < (225 * 11 ^ (k + 2)) * (13 * 31 * 11) := by
          have hs11 := sigmaPE_mul_sub_lt 11 (k + 2) (by decide)
          calc
            403 * sigmaPE 11 (k + 2) * (9 * 25 * 10)
                = (13 * 31 * 225) * (sigmaPE 11 (k + 2) * 10) := by ring
            _ < (13 * 31 * 225) * (11 * 11 ^ (k + 2)) := Nat.mul_lt_mul_of_pos_left hs11 (by decide)
            _ = (225 * 11 ^ (k + 2)) * (13 * 31 * 11) := by ring
        have he4_lt16 : e4 < 16 := by
          by_contra h16
          have hge16 : 16 ≤ e4 := Nat.le_of_not_lt h16
          have hpow16 : (149 : ℕ) ^ 16 ≤ 149 ^ e4 := Nat.pow_le_pow_right (by decide) hge16
          have hbig : NB ≤ (149 : ℕ) ^ 16 := by decide
          have h11_1 : 1 ≤ 225 * 11 ^ (k + 2) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
          have hp5_1 : 1 ≤ p5 ^ e5 := Nat.one_le_pow _ _ (by omega)
          have hp6_1 : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6_pr.pos
          have hp7_1 : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ hp7_pr.pos
          have hp8_1 : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8_pr.pos
          have hge_nb : NB ≤ 225 * 11 ^ (k + 2) * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := calc
            NB ≤ (149 : ℕ) ^ 16 := hbig
            _ ≤ 149 ^ e4 := hpow16
            _ ≤ (225 * 11 ^ (k + 2)) * 149 ^ e4 := Nat.le_mul_of_pos_left _ h11_1
            _ ≤ 225 * 11 ^ (k + 2) * 149 ^ e4 * p5 ^ e5 := Nat.le_mul_of_pos_right _ hp5_1
            _ ≤ 225 * 11 ^ (k + 2) * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 := Nat.le_mul_of_pos_right _ hp6_1
            _ ≤ 225 * 11 ^ (k + 2) * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := Nat.le_mul_of_pos_right _ hp7_1
            _ ≤ 225 * 11 ^ (k + 2) * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.le_mul_of_pos_right _ hp8_1
          omega
        exact checkE4_sound 15 0 149 150 (by simp) (sigmaPE_one 149).symm
          hce3.1 e4 e5 p6 e6 p7 e7 p8 e8 delta he4 (by omega)
          (le_trans (by decide) (Nat.le_mul_of_pos_right 225 (pow_pos (by decide) _)))
          (Nat.mul_le_mul (by decide) (sigmaPE_ge_self 11 (k + 2)))
          hrat3 hp5_151 he5 hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7
          hp8_gt hp8_pr hp8_odd hp8_47 he8
          (by simpa [mul_assoc] using hn) hdel (by simpa [mul_assoc] using heq)
      · exact ih (k + 1) (11 ^ (k + 2) * 11) (spe3 * 11 + 1) (by rw [← pow_succ])
          (by rw [hspe]; exact (sigmaPE_succ 11 (k + 2)).symm)
          hce3.2 e3 e4 e5 p6 e6 p7 e7 p8 e8 delta (by omega) (by omega)
          he4 he5 hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7
          hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
  intro e3 e4 e5 p6 e6 p7 e7 p8 e8 delta he3 he4 he5 hp6_gt hp6_pr he6
    hp7_gt hp7_pr hp7_odd hp7_47 he7 hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
  have he3_lt17 : e3 < 17 := by
    by_contra h17
    have hge17 : 17 ≤ e3 := Nat.le_of_not_lt h17
    have hpow17 : (11 : ℕ) ^ 17 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) hge17
    have hbig : NB ≤ 225 * (11 : ℕ) ^ 17 * 149 := by decide
    have h149_ge : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149
    have hp5_1 : 1 ≤ p5 ^ e5 := Nat.one_le_pow _ _ (by omega)
    have hp6_1 : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6_pr.pos
    have hp7_1 : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ hp7_pr.pos
    have hp8_1 : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8_pr.pos
    have hge_nb : NB ≤ 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := calc
      NB ≤ 225 * (11 : ℕ) ^ 17 * 149 := hbig
      _ ≤ (225 * 11 ^ e3) * 149 ^ e4 := Nat.mul_le_mul (Nat.mul_le_mul_left 225 hpow17) h149_ge
      _ ≤ 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 := Nat.le_mul_of_pos_right _ hp5_1
      _ ≤ 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 := Nat.le_mul_of_pos_right _ hp6_1
      _ ≤ 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := Nat.le_mul_of_pos_right _ hp7_1
      _ ≤ 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.le_mul_of_pos_right _ hp8_1
    omega
  exact hmain 15 0 121 133 (by simp)
    (by unfold sigmaPE; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring)
    hchk e3 e4 e5 p6 e6 p7 e7 p8 e8 delta he3 (by omega)
    he4 he5 hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd hp7_47 he7
    hp8_gt hp8_pr hp8_odd hp8_47 he8 hn hdel heq
private def p5Slice1 : List ℕ := [151]
private lemma delta2_slice1 : p5Slice1.all checkP5 = true := by decide +kernel
private def p5Slice2 : List ℕ := [157]
private lemma delta2_slice2 : p5Slice2.all checkP5 = true := by decide +kernel
private def p5Slice3 : List ℕ := [163]
private lemma delta2_slice3 : p5Slice3.all checkP5 = true := by decide +kernel
private def p5Slice4 : List ℕ := [167]
private lemma delta2_slice4 : p5Slice4.all checkP5 = true := by decide +kernel
private def p5Slice5 : List ℕ := [173]
private lemma delta2_slice5 : p5Slice5.all checkP5 = true := by decide +kernel
private def p5Slice6 : List ℕ := [179]
private lemma delta2_slice6 : p5Slice6.all checkP5 = true := by decide +kernel
private def p5Slice7 : List ℕ := [181]
private lemma delta2_slice7 : p5Slice7.all checkP5 = true := by decide +kernel
private def p5Slice8 : List ℕ := [191]
private lemma delta2_slice8 : p5Slice8.all checkP5 = true := by decide +kernel
private def p5Slice9 : List ℕ := [193]
private lemma delta2_slice9 : p5Slice9.all checkP5 = true := by decide +kernel
private def p5Slice10 : List ℕ := [197]
private lemma delta2_slice10 : p5Slice10.all checkP5 = true := by decide +kernel
private def p5Slice11 : List ℕ := [199]
private lemma delta2_slice11 : p5Slice11.all checkP5 = true := by decide +kernel
private def p5Slice12 : List ℕ := [211]
private lemma delta2_slice12 : p5Slice12.all checkP5 = true := by decide +kernel
private def p5Slice13 : List ℕ := [223]
private lemma delta2_slice13 : p5Slice13.all checkP5 = true := by decide +kernel
private def p5Slice14 : List ℕ := [227]
private lemma delta2_slice14 : p5Slice14.all checkP5 = true := by decide +kernel
private def p5Slice15 : List ℕ := [229]
private lemma delta2_slice15 : p5Slice15.all checkP5 = true := by decide +kernel
private def p5Slice16 : List ℕ := [233]
private lemma delta2_slice16 : p5Slice16.all checkP5 = true := by decide +kernel
private def p5Slice17 : List ℕ := [239]
private lemma delta2_slice17 : p5Slice17.all checkP5 = true := by decide +kernel
private def p5Slice18 : List ℕ := [241]
private lemma delta2_slice18 : p5Slice18.all checkP5 = true := by decide +kernel
private def p5Slice19 : List ℕ := [251, 257]
private lemma delta2_slice19 : p5Slice19.all checkP5 = true := by decide +kernel
private def p5Slice20 : List ℕ := [263, 269]
private lemma delta2_slice20 : p5Slice20.all checkP5 = true := by decide +kernel
private def p5Slice21 : List ℕ := [271, 277]
private lemma delta2_slice21 : p5Slice21.all checkP5 = true := by decide +kernel
private def p5Slice22 : List ℕ := [281, 283]
private lemma delta2_slice22 : p5Slice22.all checkP5 = true := by decide +kernel
private def p5Slice23 : List ℕ := [293, 307]
private lemma delta2_slice23 : p5Slice23.all checkP5 = true := by decide +kernel
private def p5Slice24 : List ℕ := [311, 313]
private lemma delta2_slice24 : p5Slice24.all checkP5 = true := by decide +kernel
private def p5Slice25 : List ℕ := [317, 331]
private lemma delta2_slice25 : p5Slice25.all checkP5 = true := by decide +kernel
private def p5Slice26 : List ℕ := [337, 347]
private lemma delta2_slice26 : p5Slice26.all checkP5 = true := by decide +kernel
private def p5Slice27 : List ℕ := [349]
private lemma delta2_slice27 : p5Slice27.all checkP5 = true := by decide +kernel
private def p5Slice28 : List ℕ := [353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479]
private lemma delta2_slice28 : p5Slice28.all checkP5 = true := by decide +kernel

private lemma primes481_eq_slices : primes481 = p5Slice1 ++ p5Slice2 ++ p5Slice3 ++ p5Slice4 ++ p5Slice5 ++ p5Slice6 ++ p5Slice7 ++ p5Slice8 ++ p5Slice9 ++ p5Slice10 ++ p5Slice11 ++ p5Slice12 ++ p5Slice13 ++ p5Slice14 ++ p5Slice15 ++ p5Slice16 ++ p5Slice17 ++ p5Slice18 ++ p5Slice19 ++ p5Slice20 ++ p5Slice21 ++ p5Slice22 ++ p5Slice23 ++ p5Slice24 ++ p5Slice25 ++ p5Slice26 ++ p5Slice27 ++ p5Slice28 := by decide

private lemma delta2_all_ok : primes481.all checkP5 = true := by
  rw [primes481_eq_slices]
  simp only [List.all_append, Bool.and_eq_true, delta2_slice1, delta2_slice2, delta2_slice3, delta2_slice4, delta2_slice5, delta2_slice6, delta2_slice7, delta2_slice8, delta2_slice9, delta2_slice10, delta2_slice11, delta2_slice12, delta2_slice13, delta2_slice14, delta2_slice15, delta2_slice16, delta2_slice17, delta2_slice18, delta2_slice19, delta2_slice20, delta2_slice21, delta2_slice22, delta2_slice23, delta2_slice24, delta2_slice25, delta2_slice26, delta2_slice27, delta2_slice28, and_self]

private lemma covers_insert {A : Finset ℕ} {lo hi d : ℕ}
    (hc : Covers A lo hi) (hd_not : d ∉ A) (hlo_hi : lo ≤ hi) (hd_le : d ≤ hi - lo + 1) :
    Covers (insert d A) lo (hi + d) := by
  intro m h1 h2
  by_cases hm : m ≤ hi
  · rcases hc m h1 hm with ⟨s, hs, hsum⟩
    exact ⟨s, Finset.Subset.trans hs (Finset.subset_insert d A), hsum⟩
  · have hsub_lo : lo ≤ m - d := by omega
    have hsub_hi : m - d ≤ hi := by omega
    rcases hc (m - d) hsub_lo hsub_hi with ⟨s, hs, hsum⟩
    have hd_ns : d ∉ s := fun h => hd_not (hs h)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hd_ns, hsum]
    omega

private lemma covers_extend_subset {B : Finset ℕ} :
    ∀ (l : List ℕ) (A : Finset ℕ) (lo hi : ℕ),
    lo ≤ hi → A ⊆ B → (∀ d ∈ l, d ∈ B ∧ d ∉ A) → l.Nodup →
    extendOk lo hi l = true → Covers A lo hi →
    Covers B lo (hi + l.sum) := by
  intro l
  induction l with
  | nil =>
    intro A lo hi _ hAB _ _ _ hc m h1 h2
    simp only [List.sum_nil, add_zero] at h2
    rcases hc m h1 h2 with ⟨s, hs, rfl⟩
    exact ⟨s, Finset.Subset.trans hs hAB, rfl⟩
  | cons d ds ih =>
    intro A lo hi hlo_hi hAB hmem hnd hext hc
    rw [extendOk, Bool.and_eq_true, decide_eq_true_eq] at hext
    rcases hext with ⟨hd_le, hext'⟩
    rw [List.nodup_cons] at hnd
    rcases hmem d (by simp) with ⟨hdB, hd_notA⟩
    have hc' := covers_insert hc hd_notA hlo_hi hd_le
    have hAB' : insert d A ⊆ B := Finset.insert_subset_iff.mpr ⟨hdB, hAB⟩
    have hmem' : ∀ x ∈ ds, x ∈ B ∧ x ∉ insert d A := by
      intro x hx
      rcases hmem x (by simp [hx]) with ⟨hxB, hxA⟩
      refine ⟨hxB, ?_⟩
      rw [Finset.mem_insert]
      rintro (rfl | hxA')
      · exact hnd.1 hx
      · exact hxA hxA'
    have ih_res := ih (insert d A) lo (hi + d) (by omega) hAB' hmem' hnd.2 hext' hc'
    simpa [List.sum_cons, add_assoc] using ih_res

private lemma sigmaPE_11_mul (e : ℕ) : 10 * sigmaPE 11 e + 1 = 11 ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE_succ]
    have h1 : 10 * (sigmaPE 11 e * 11 + 1) + 1 = (10 * sigmaPE 11 e + 1) * 11 := by ring
    rw [h1, ih]
    ring

private lemma hi_pre_ge (k : ℕ) :
    217 * 11 ^ (k + 2) ≤ 403 * sigmaPE 11 (k + 2) - 225 * 11 ^ (k + 2) - 23 ∧
    23 ≤ 403 * sigmaPE 11 (k + 2) - 225 * 11 ^ (k + 2) - 23 := by
  have h10 := sigmaPE_11_mul (k + 2)
  have h121 : 121 ≤ 11 ^ (k + 2) := by
    have : 2 ≤ k + 2 := by omega
    calc (121 : ℕ) = 11 ^ 2 := by decide
      _ ≤ 11 ^ (k + 2) := Nat.pow_le_pow_right (by decide) this
  have hmul : 10 * (403 * sigmaPE 11 (k + 2)) + 403 = 4433 * 11 ^ (k + 2) := by
    have hpow : 11 ^ (k + 2 + 1) = 11 * 11 ^ (k + 2) := by rw [pow_succ']
    calc
      10 * (403 * sigmaPE 11 (k + 2)) + 403 = 403 * (10 * sigmaPE 11 (k + 2) + 1) := by ring
      _ = 403 * 11 ^ (k + 2 + 1) := by rw [h10]
      _ = 4433 * 11 ^ (k + 2) := by rw [hpow]; ring
  omega

private lemma covers_pre_11 : ∀ k,
    Covers (225 * 11 ^ (k + 2)).properDivisors 23 (403 * sigmaPE 11 (k + 2) - 225 * 11 ^ (k + 2) - 23) := by
  intro k
  induction k with
  | zero =>
    have h1 : 225 * 11 ^ (0 + 2) = M0 := by decide
    have h2 : 403 * sigmaPE 11 (0 + 2) - 225 * 11 ^ (0 + 2) - 23 = 26351 := by
      unfold sigmaPE
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [h2, h1]
    exact m0_proper_cover_range
  | succ k ih =>
    set q := 11 ^ (k + 2)
    have hq_pos : 0 < q := pow_pos (by decide) _
    have h121 : 121 ≤ q := by
      calc (121 : ℕ) = 11 ^ 2 := by decide
        _ ≤ 11 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hge := hi_pre_ge k
    set hi := 403 * sigmaPE 11 (k + 2) - 225 * q - 23
    have hlo_hi : 23 ≤ hi := hge.2
    have hhi_q : 217 * q ≤ hi := hge.1
    have hq_eq : 11 ^ (k + 1 + 2) = 11 * q := by rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    let ds : List ℕ := [11 * q, 33 * q, 55 * q, 99 * q, 165 * q, 225 * q, 275 * q, 495 * q, 825 * q]
    have hAB : (225 * q).properDivisors ⊆ (225 * (11 * q)).properDivisors := by
      intro d hd
      rw [Nat.mem_properDivisors] at hd ⊢
      refine ⟨dvd_trans hd.1 ⟨11, by ring⟩, ?_⟩
      omega
    have hmem : ∀ d ∈ ds, d ∈ (225 * (11 * q)).properDivisors ∧ d ∉ (225 * q).properDivisors := by
      have h_mul11 : ∀ c : ℕ, c ∣ 225 → c < 225 →
          (c * 11 * q) ∈ (225 * (11 * q)).properDivisors ∧ (c * 11 * q) ∉ (225 * q).properDivisors := by
        intro c hc hclt
        rw [Nat.mem_properDivisors, Nat.mem_properDivisors]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rcases hc with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          calc 225 * (11 * q) = (c * m) * (11 * q) := by rw [hm]
            _ = c * 11 * q * m := by ring
        · calc c * 11 * q < 225 * 11 * q := by nlinarith
            _ = 225 * (11 * q) := by ring
        · rintro ⟨hdvd, _⟩
          have hdvd' : q * (c * 11) ∣ q * 225 := by
            simpa [mul_comm, mul_assoc, mul_left_comm] using hdvd
          have h1 : c * 11 ∣ 225 := (Nat.mul_dvd_mul_iff_left hq_pos).mp hdvd'
          have h11 : 11 ∣ 225 := dvd_trans ⟨c, by ring⟩ h1
          exact absurd h11 (by decide)
      have h225 : (225 * q) ∈ (225 * (11 * q)).properDivisors ∧ (225 * q) ∉ (225 * q).properDivisors := by
        rw [Nat.mem_properDivisors, Nat.mem_properDivisors]
        exact ⟨⟨⟨11, by ring⟩, by omega⟩, fun h => by omega⟩
      intro d hd
      simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [mul_assoc] using h_mul11 1 (by decide) (by decide)
      · simpa [mul_assoc] using h_mul11 3 (by decide) (by decide)
      · simpa [mul_assoc] using h_mul11 5 (by decide) (by decide)
      · simpa [mul_assoc] using h_mul11 9 (by decide) (by decide)
      · simpa [mul_assoc] using h_mul11 15 (by decide) (by decide)
      · exact h225
      · simpa [mul_assoc] using h_mul11 25 (by decide) (by decide)
      · simpa [mul_assoc] using h_mul11 45 (by decide) (by decide)
      · simpa [mul_assoc] using h_mul11 75 (by decide) (by decide)
    have hnd : ds.Nodup := by
      have hconst_nd : ([11, 33, 55, 99, 165, 225, 275, 495, 825] : List ℕ).Nodup := by decide
      have hds_eq : ds = ([11, 33, 55, 99, 165, 225, 275, 495, 825] : List ℕ).map (· * q) := by
        dsimp [ds]; rfl
      rw [hds_eq]
      exact hconst_nd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_right hq_pos h)
    have hext : extendOk 23 hi ds = true := by
      simp only [ds, extendOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat apply And.intro
      all_goals omega
    have hres := covers_extend_subset ds (225 * q).properDivisors 23 hi hlo_hi hAB hmem hnd hext ih
    have hsum : hi + ds.sum = 403 * sigmaPE 11 (k + 1 + 2) - 225 * 11 ^ (k + 1 + 2) - 23 := by
      have hds : ds.sum = 2183 * q := by dsimp [ds]; ring
      have hsig : sigmaPE 11 (k + 1 + 2) = sigmaPE 11 (k + 2) * 11 + 1 := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, sigmaPE_succ]
      have h10 := sigmaPE_11_mul (k + 2)
      have h11 : 11 * q = 11 ^ (k + 2 + 1) := by rw [pow_succ']
      have hstep10 : 403 * (10 * sigmaPE 11 (k + 2) + 1) = 4433 * q := by
        rw [h10, ← h11]; ring
      have hadd403 : 403 * (sigmaPE 11 (k + 2) * 11 + 1) =
          403 * sigmaPE 11 (k + 2) + 4433 * q := by
        rw [← hstep10]; ring
      have hle_pre : 225 * q + 23 ≤ 403 * sigmaPE 11 (k + 2) := by
        have := hge.2; omega
      have h403 : 403 * (sigmaPE 11 (k + 2) * 11 + 1) - 225 * (11 * q) - 23 =
          403 * sigmaPE 11 (k + 2) - 225 * q - 23 + 2183 * q := by
        rw [hadd403]
        omega
      rw [hds, hq_eq, hsig, h403]
    rw [← hq_eq, hsum] at hres
    exact hres

end Erdos470C2H1

open scoped BigOperators
open Erdos470C2H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs ys ⟨h_xs, h_ys, h_len⟩ ⟨h_pr, h_pw⟩
  dsimp only
  intro hn h_weird _h_def
  cases h_xs with | cons h1 h_xs =>
  cases h_xs with | cons h2 h_xs =>
  cases h_xs with | cons h3 h_xs =>
  cases h_xs with | cons h4 h_xs =>
  cases h_xs
  rcases ys with _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | ⟨y8, _ | y9⟩⟩⟩⟩ <;> simp at h_len
  rcases y5 with ⟨p5, e5⟩
  rcases y6 with ⟨p6, e6⟩
  rcases y7 with ⟨p7, e7⟩
  rcases y8 with ⟨p8, e8⟩
  rename_i x1 x2 x3 x4
  rcases x1 with ⟨q1, e1⟩
  rcases x2 with ⟨q2, e2⟩
  rcases x3 with ⟨q3, e3⟩
  rcases x4 with ⟨q4, e4⟩
  dsimp only at h1 h2 h3 h4 h_ys
  rcases h1 with ⟨_, rfl, _, he1⟩
  rcases h2 with ⟨_, rfl, _, he2⟩
  rcases h3 with ⟨_, rfl, he3, _⟩
  rcases h4 with ⟨_, rfl, he4, _⟩
  have he1_eq : e1 = 2 := (he1 rfl).symm
  have he2_eq : e2 = 2 := (he2 rfl).symm
  subst he1_eq; subst he2_eq
  rcases h_ys with ⟨hp5_151, _, hp5_pr, hp5_odd, he5,
    hp6_gt, _, hp6_pr, hp6_odd, he6,
    hp7_gt, _, hp7_pr, hp7_odd, he7,
    hp8_gt, _, hp8_pr, hp8_odd, he8, _⟩
  dsimp only at *
  have hp5_odd' : p5 % 2 = 1 := Nat.odd_iff.mp hp5_odd
  have hp6_odd' : p6 % 2 = 1 := Nat.odd_iff.mp hp6_odd
  have hp7_odd' : p7 % 2 = 1 := Nat.odd_iff.mp hp7_odd
  have hp8_odd' : p8 % 2 = 1 := Nat.odd_iff.mp hp8_odd
  have hp6_47 : 47 < p6 := by omega
  have hp7_47 : 47 < p7 := by omega
  have hp8_47 : 47 < p8 := by omega
  set d3 := 225 * 11 ^ e3
  set R' := 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  have hn_val : ((([(3, 2), (5, 2), (11, e3), (149, e4)] ++ [(p5, e5), (p6, e6), (p7, e7), (p8, e8)]).map
      fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) = d3 * R' := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change 3 ^ 2 * (5 ^ 2 * (11 ^ e3 * (149 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)))))) =
      225 * 11 ^ e3 * (149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    ring
  rw [hn_val, nb_eq] at hn
  have h149_pr : Nat.Prime 149 := by decide +kernel
  have h11_pr : Nat.Prime 11 := by decide
  have h3_pr : Nat.Prime 3 := by decide
  have h5_pr : Nat.Prime 5 := by decide
  have hc_225_11 : Nat.Coprime 225 (11 ^ e3) := (by decide : Nat.Coprime 225 11).pow_right e3
  have hcop_225 : ∀ {q : ℕ}, q.Prime → 12 ≤ q → Nat.Coprime d3 q := by
    intro q hq h12
    have h3q : Nat.Coprime 3 q := (Nat.coprime_primes h3_pr hq).mpr (by omega)
    have h5q : Nat.Coprime 5 q := (Nat.coprime_primes h5_pr hq).mpr (by omega)
    have h11q : Nat.Coprime 11 q := (Nat.coprime_primes h11_pr hq).mpr (by omega)
    have h225q : Nat.Coprime 225 q := by
      rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by decide]
      exact (h3q.pow_left 2).mul_left (h5q.pow_left 2)
    exact h225q.mul_left (h11q.pow_left e3)
  have hc_p5 : ∀ q, q.Prime → q < p5 → Nat.Coprime q p5 := fun q hq hlt =>
    (Nat.coprime_primes hq hp5_pr).mpr (by omega)
  have hc_p6 : ∀ q, q.Prime → q < p6 → Nat.Coprime q p6 := fun q hq hlt =>
    (Nat.coprime_primes hq hp6_pr).mpr (by omega)
  have hc_p7 : ∀ q, q.Prime → q < p7 → Nat.Coprime q p7 := fun q hq hlt =>
    (Nat.coprime_primes hq hp7_pr).mpr (by omega)
  have hc_p8 : ∀ q, q.Prime → q < p8 → Nat.Coprime q p8 := fun q hq hlt =>
    (Nat.coprime_primes hq hp8_pr).mpr (by omega)
  have hcop_149 : Nat.Coprime d3 (149 ^ e4) := (hcop_225 h149_pr (by decide)).pow_right e4
  have hcop_p5 : Nat.Coprime (d3 * 149 ^ e4) (p5 ^ e5) :=
    ((hcop_225 hp5_pr (by omega)).mul_left ((hc_p5 149 h149_pr (by omega)).pow_left e4)).pow_right e5
  have hcop_p6 : Nat.Coprime (d3 * 149 ^ e4 * p5 ^ e5) (p6 ^ e6) :=
    (((hcop_225 hp6_pr (by omega)).mul_left ((hc_p6 149 h149_pr (by omega)).pow_left e4)).mul_left
      ((hc_p6 p5 hp5_pr (by omega)).pow_left e5)).pow_right e6
  have hcop_p7 : Nat.Coprime (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6) (p7 ^ e7) :=
    ((((hcop_225 hp7_pr (by omega)).mul_left ((hc_p7 149 h149_pr (by omega)).pow_left e4)).mul_left
      ((hc_p7 p5 hp5_pr (by omega)).pow_left e5)).mul_left ((hc_p7 p6 hp6_pr (by omega)).pow_left e6)).pow_right e7
  have hcop_p8 : Nat.Coprime (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
    (((((hcop_225 hp8_pr (by omega)).mul_left ((hc_p8 149 h149_pr (by omega)).pow_left e4)).mul_left
      ((hc_p8 p5 hp5_pr (by omega)).pow_left e5)).mul_left ((hc_p8 p6 hp6_pr (by omega)).pow_left e6)).mul_left
      ((hc_p8 p7 hp7_pr (by omega)).pow_left e7)).pow_right e8
  have hsig_225 : (∑ d ∈ (225 : ℕ).divisors, d) = 403 := by
    have hc35 : Nat.Coprime (3 ^ 2) (5 ^ 2) := (by decide : Nat.Coprime 3 5).pow 2 2
    rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by decide, hc35.sum_divisors_mul,
      sum_divisors_prime_pow_eq 3 2 h3_pr, sum_divisors_prime_pow_eq 5 2 h5_pr]
    unfold sigmaPE
    decide
  have hsig_d3 : (∑ d ∈ d3.divisors, d) = 403 * sigmaPE 11 e3 := by
    change (∑ d ∈ (225 * 11 ^ e3).divisors, d) = _
    rw [hc_225_11.sum_divisors_mul, hsig_225, sum_divisors_prime_pow_eq _ _ h11_pr]
  have hsig_n : (∑ d ∈ (d3 * R').divisors, d) =
      403 * sigmaPE 11 e3 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
    have hmul_eq : d3 * R' = d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by dsimp [R']; ring
    rw [hmul_eq, hcop_p8.sum_divisors_mul, hcop_p7.sum_divisors_mul, hcop_p6.sum_divisors_mul,
        hcop_p5.sum_divisors_mul, hcop_149.sum_divisors_mul, hsig_d3,
        sum_divisors_prime_pow_eq _ _ h149_pr, sum_divisors_prime_pow_eq _ _ hp5_pr,
        sum_divisors_prime_pow_eq _ _ hp6_pr, sum_divisors_prime_pow_eq _ _ hp7_pr,
        sum_divisors_prime_pow_eq _ _ hp8_pr]
  have hn_ab : 2 * (d3 * R') < ∑ d ∈ (d3 * R').divisors, d := by
    have := Nat.abundant_iff_sum_divisors.mp h_weird.1
    rwa [hn_val] at this
  have hn_npp : ¬ (d3 * R').Pseudoperfect := by
    have := h_weird.2; rwa [hn_val] at this
  have hn_pos : 0 < d3 * R' := by
    have := hp5_pr.pos; have := hp6_pr.pos; have := hp7_pr.pos; have := hp8_pr.pos
    dsimp [d3, R']
    positivity
  have hsig_even : Even (∑ d ∈ (d3 * R').divisors, d) := by
    rw [Nat.even_iff]
    by_contra hodd
    have hmod2_lt : (∑ d ∈ (d3 * R').divisors, d) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm1 : (403 * sigmaPE 11 e3 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8) % 2 = 1 := by
      rw [← hsig_n]; omega
    have hmod_prod : ∀ a b : ℕ, (a * b) % 2 = 1 → a % 2 = 1 ∧ b % 2 = 1 := fun a b h => by
      rw [Nat.mul_mod] at h
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] at h ⊢
    obtain ⟨h403_p8, hp8_m⟩ := hmod_prod _ _ hm1
    obtain ⟨h403_p7, hp7_m⟩ := hmod_prod _ _ h403_p8
    obtain ⟨h403_p6, hp6_m⟩ := hmod_prod _ _ h403_p7
    obtain ⟨h403_p5, hp5_m⟩ := hmod_prod _ _ h403_p6
    obtain ⟨h403_e4, he4_m⟩ := hmod_prod _ _ h403_p5
    have h_e4_2 : 2 ≤ e4 := by
      have := sigmaPE_mod_two (by decide : 149 % 2 = 1) e4; omega
    have h_e5_2 : 2 ≤ e5 := by
      have := sigmaPE_mod_two hp5_odd' e5; omega
    have h_e6_2 : 2 ≤ e6 := by
      have := sigmaPE_mod_two hp6_odd' e6; omega
    have h_e7_2 : 2 ≤ e7 := by
      have := sigmaPE_mod_two hp7_odd' e7; omega
    have h_e8_2 : 2 ≤ e8 := by
      have := sigmaPE_mod_two hp8_odd' e8; omega
    have hsq_le : (3 * 5 * 11 * 149 * 151 * 153 * 155 * 157 : ℕ) ^ 2 ≤ d3 * R' := by
      have h149_s : 149 ^ 2 ≤ 149 ^ e4 := Nat.pow_le_pow_right (by decide) h_e4_2
      have hp5_s : 151 ^ 2 ≤ p5 ^ e5 := le_trans (Nat.pow_le_pow_left hp5_151 2) (Nat.pow_le_pow_right hp5_pr.pos h_e5_2)
      have hp6_s : 153 ^ 2 ≤ p6 ^ e6 := le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp6_pr.pos h_e6_2)
      have hp7_s : 155 ^ 2 ≤ p7 ^ e7 := le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp7_pr.pos h_e7_2)
      have hp8_s : 157 ^ 2 ≤ p8 ^ e8 := le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp8_pr.pos h_e8_2)
      have hd3_ge : 27225 ≤ d3 := by
        have : 121 ≤ 11 ^ e3 := calc (121 : ℕ) = 11 ^ 2 := by decide
          _ ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) he3
        dsimp [d3]; omega
      have hprod : 149 ^ 2 * 151 ^ 2 * 153 ^ 2 * 155 ^ 2 * 157 ^ 2 ≤ R' := by
        dsimp [R']
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h149_s hp5_s) hp6_s) hp7_s) hp8_s
      have hsq_eq : (3 * 5 * 11 * 149 * 151 * 153 * 155 * 157 : ℕ) ^ 2 =
          27225 * (149 ^ 2 * 151 ^ 2 * 153 ^ 2 * 155 ^ 2 * 157 ^ 2) := by norm_num
      rw [hsq_eq]
      exact Nat.mul_le_mul hd3_ge hprod
    have hbig : NB ≤ (3 * 5 * 11 * 149 * 151 * 153 * 155 * 157 : ℕ) ^ 2 := by decide
    omega
  set delta := (∑ d ∈ (d3 * R').divisors, d) - 2 * (d3 * R')
  have hdelta_eq : (∑ d ∈ (d3 * R').divisors, d) = 2 * (d3 * R') + delta := by omega
  have hdelta_even : Even delta := by
    rw [Nat.even_iff] at hsig_even ⊢; omega
  have hdelta_pos : 0 < delta := by omega
  have hdelta_ge2 : 2 ≤ delta := by
    obtain ⟨k, hk⟩ := hdelta_even; omega
  have hM0_sub_n : M0.properDivisors ⊆ (d3 * R').properDivisors := by
    intro d hd
    have hdm := Nat.mem_properDivisors.mp hd
    rw [Nat.mem_properDivisors]
    have h11 : 11 ^ e3 = 11 ^ 2 * 11 ^ (e3 - 2) := by rw [← pow_add, Nat.add_sub_cancel' he3]
    have hd3R : d3 * R' = M0 * (11 ^ (e3 - 2) * R') := by dsimp [d3, M0]; rw [h11]; ring
    have hR1 : 1 ≤ 11 ^ (e3 - 2) * R' := by
      have hp5p := hp5_pr.pos; have hp6p := hp6_pr.pos; have hp7p := hp7_pr.pos; have hp8p := hp8_pr.pos
      dsimp [R']
      exact Nat.mul_pos (pow_pos (by decide) _)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
          (pow_pos hp5p _)) (pow_pos hp6p _)) (pow_pos hp7p _)) (pow_pos hp8p _))
    rw [hd3R]
    exact ⟨dvd_mul_of_dvd_left hdm.1 _, by
      have : M0 * 1 ≤ M0 * (11 ^ (e3 - 2) * R') := Nat.mul_le_mul_left M0 hR1
      omega⟩
  by_cases h_big : 23 ≤ delta
  · have hd3_val : d3 = 225 * 11 ^ (e3 - 2 + 2) := by
      dsimp [d3]; rw [Nat.sub_add_cancel he3]
    have hcov0_pre : Covers d3.properDivisors 23 (403 * sigmaPE 11 e3 - d3 - 23) := by
      rw [hd3_val, show 403 * sigmaPE 11 e3 - 225 * 11 ^ (e3 - 2 + 2) - 23 =
        403 * sigmaPE 11 (e3 - 2 + 2) - 225 * 11 ^ (e3 - 2 + 2) - 23 by rw [Nat.sub_add_cancel he3]]
      exact covers_pre_11 (e3 - 2)
    have hge_pre := hi_pre_ge (e3 - 2)
    rw [Nat.sub_add_cancel he3] at hge_pre
    have hd3_ge27225 : 27225 ≤ d3 := by
      have : 121 ≤ 11 ^ e3 := calc (121 : ℕ) = 11 ^ 2 := by decide
        _ ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) he3
      dsimp [d3]; omega
    let hi0 := 403 * sigmaPE 11 e3 - d3 - 23
    have hhi0_ge : 26257 ≤ hi0 := by
      have : 27225 ≤ 225 * 11 ^ e3 := hd3_ge27225
      have h121 : 121 ≤ 11 ^ e3 := calc (121 : ℕ) = 11 ^ 2 := by decide
        _ ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) he3
      have h1 : 217 * 121 ≤ 217 * 11 ^ e3 := Nat.mul_le_mul_left 217 h121
      have h2 := hge_pre.1
      dsimp [hi0, d3] at h2 ⊢
      omega
    let A1 := liftFinset d3.properDivisors 149 e4
    have hA1_sub : A1 ⊆ (d3 * 149 ^ e4).properDivisors :=
      liftFinset_subset_proper _ Finset.Subset.rfl h149_pr
    have hcov1 : Covers A1 23 (hi0 * sigmaPE 149 e4) :=
      covers_liftFinset Finset.Subset.rfl h149_pr (hcop_225 h149_pr (by decide)) (by decide) (by omega) hcov0_pre
    let A2 := liftFinset A1 p5 e5
    have hA2_sub : A2 ⊆ (d3 * 149 ^ e4 * p5 ^ e5).properDivisors :=
      liftFinset_subset_proper _ hA1_sub hp5_pr
    have hp5_lt4000 : p5 < 4000 := by
      by_contra hle
      have hge : 4000 ≤ p5 := Nat.le_of_not_lt hle
      have hp5_4 : (4000 : ℕ) ^ 4 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
        have h1 : 4000 ≤ p5 ^ e5 := le_trans hge (Nat.le_self_pow (by omega) p5)
        have h2 : 4000 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
        have h3 : 4000 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
        have h4 : 4000 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
        calc
          4000 ^ 4 = 4000 * 4000 * 4000 * 4000 := by ring
          _ ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by gcongr
      have hpre : M0 * 149 ≤ d3 * 149 ^ e4 := by
        have h2 : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149
        calc
          M0 * 149 ≤ d3 * 149 := Nat.mul_le_mul_right 149 hd3_ge27225
          _ ≤ d3 * 149 ^ e4 := Nat.mul_le_mul_left _ h2
      have hbig : NB ≤ M0 * 149 * 4000 ^ 4 := by decide
      have : M0 * 149 * 4000 ^ 4 ≤ d3 * R' := by
        have hR : d3 * R' = (d3 * 149 ^ e4) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by dsimp [R']; ring
        rw [hR]; exact Nat.mul_le_mul hpre hp5_4
      omega
    have hcov2 : Covers A2 23 (hi0 * sigmaPE 149 e4 * sigmaPE p5 e5) := by
      have hcop : Nat.Coprime (d3 * 149 ^ e4) p5 :=
        (hcop_225 hp5_pr (by omega)).mul_left ((hc_p5 149 h149_pr (by omega)).pow_left e4)
      have hst : 23 * (p5 + 1) ≤ hi0 * sigmaPE 149 e4 := by
        have h150 : 150 ≤ sigmaPE 149 e4 := by
          have := two_pow_le_sigmaPE 149 e4 he4
          have hpow : 1 ≤ 149 ^ (e4 - 1) := Nat.one_le_pow _ _ (by decide)
          have hpow2 : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149
          omega
        have hle1 : 23 * (p5 + 1) ≤ 26257 * 150 := by omega
        exact le_trans hle1 (Nat.mul_le_mul hhi0_ge h150)
      simpa [mul_assoc] using covers_liftFinset hA1_sub hp5_pr hcop (by decide) hst hcov1
    let A3 := liftFinset A2 p6 e6
    have hA3_sub : A3 ⊆ (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6).properDivisors :=
      liftFinset_subset_proper _ hA2_sub hp6_pr
    have hp6_lt20000 : p6 < 20000 := by
      by_contra hle
      have hge : 20000 ≤ p6 := Nat.le_of_not_lt hle
      have hp6_3 : (20000 : ℕ) ^ 3 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
        have h2 : 20000 ≤ p6 ^ e6 := le_trans hge (Nat.le_self_pow (by omega) p6)
        have h3 : 20000 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
        have h4 : 20000 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
        calc
          20000 ^ 3 = 20000 * 20000 * 20000 := by ring
          _ ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by gcongr
      have hpre : M0 * 149 * 151 ≤ d3 * 149 ^ e4 * p5 ^ e5 := by
        have h2 : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149
        have h3 : 151 ≤ p5 ^ e5 := le_trans hp5_151 (Nat.le_self_pow (by omega) p5)
        calc
          M0 * 149 * 151 ≤ d3 * 149 * 151 := Nat.mul_le_mul_right 151 (Nat.mul_le_mul_right 149 hd3_ge27225)
          _ ≤ d3 * 149 ^ e4 * p5 ^ e5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
      have hbig : NB ≤ M0 * 149 * 151 * 20000 ^ 3 := by decide
      have : M0 * 149 * 151 * 20000 ^ 3 ≤ d3 * R' := by
        have hR : d3 * R' = (d3 * 149 ^ e4 * p5 ^ e5) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by dsimp [R']; ring
        rw [hR]; exact Nat.mul_le_mul hpre hp6_3
      omega
    have hcov3 : Covers A3 23 (hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6) := by
      have hcop : Nat.Coprime (d3 * 149 ^ e4 * p5 ^ e5) p6 :=
        ((hcop_225 hp6_pr (by omega)).mul_left ((hc_p6 149 h149_pr (by omega)).pow_left e4)).mul_left
          ((hc_p6 p5 hp5_pr (by omega)).pow_left e5)
      have hst : 23 * (p6 + 1) ≤ hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 := by
        have h150 : 150 ≤ sigmaPE 149 e4 := by
          have := two_pow_le_sigmaPE 149 e4 he4
          have : 1 ≤ 149 ^ (e4 - 1) := Nat.one_le_pow _ _ (by decide)
          have : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149; omega
        have hp5_s : 152 ≤ sigmaPE p5 e5 := by
          have := two_pow_le_sigmaPE p5 e5 he5
          have : 1 ≤ p5 ^ (e5 - 1) := Nat.one_le_pow _ _ hp5_pr.pos
          have : 151 ≤ p5 ^ e5 := le_trans hp5_151 (Nat.le_self_pow (by omega) p5); omega
        have hle1 : 23 * (p6 + 1) ≤ 26257 * 150 * 152 := by omega
        exact le_trans hle1 (Nat.mul_le_mul (Nat.mul_le_mul hhi0_ge h150) hp5_s)
      simpa [mul_assoc] using covers_liftFinset hA2_sub hp6_pr hcop (by decide) hst hcov2
    let A4 := liftFinset A3 p7 e7
    have hA4_sub : A4 ⊆ (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).properDivisors :=
      liftFinset_subset_proper _ hA3_sub hp7_pr
    have hp7_lt120000 : p7 < 120000 := by
      by_contra hle
      have hge : 120000 ≤ p7 := Nat.le_of_not_lt hle
      have hp7_2 : (120000 : ℕ) ^ 2 ≤ p7 ^ e7 * p8 ^ e8 := by
        have h3 : 120000 ≤ p7 ^ e7 := le_trans hge (Nat.le_self_pow (by omega) p7)
        have h4 : 120000 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
        calc
          120000 ^ 2 = 120000 * 120000 := by ring
          _ ≤ p7 ^ e7 * p8 ^ e8 := by gcongr
      have hpre : M0 * 149 * 151 * 153 ≤ d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
        have h2 : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149
        have h3 : 151 ≤ p5 ^ e5 := le_trans hp5_151 (Nat.le_self_pow (by omega) p5)
        have h4 : 153 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
        calc
          M0 * 149 * 151 * 153 ≤ d3 * 149 * 151 * 153 :=
            Nat.mul_le_mul_right 153 (Nat.mul_le_mul_right 151 (Nat.mul_le_mul_right 149 hd3_ge27225))
          _ ≤ d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h4
      have hbig : NB ≤ M0 * 149 * 151 * 153 * 120000 ^ 2 := by decide
      have : M0 * 149 * 151 * 153 * 120000 ^ 2 ≤ d3 * R' := by
        have hR : d3 * R' = (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6) * (p7 ^ e7 * p8 ^ e8) := by dsimp [R']; ring
        rw [hR]; exact Nat.mul_le_mul hpre hp7_2
      omega
    have hcov4 : Covers A4 23 (hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7) := by
      have hcop : Nat.Coprime (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6) p7 :=
        (((hcop_225 hp7_pr (by omega)).mul_left ((hc_p7 149 h149_pr (by omega)).pow_left e4)).mul_left
          ((hc_p7 p5 hp5_pr (by omega)).pow_left e5)).mul_left ((hc_p7 p6 hp6_pr (by omega)).pow_left e6)
      have hst : 23 * (p7 + 1) ≤ hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 := by
        have h150 : 150 ≤ sigmaPE 149 e4 := by
          have := two_pow_le_sigmaPE 149 e4 he4
          have : 1 ≤ 149 ^ (e4 - 1) := Nat.one_le_pow _ _ (by decide)
          have : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149; omega
        have hp5_s : 152 ≤ sigmaPE p5 e5 := by
          have := two_pow_le_sigmaPE p5 e5 he5
          have : 1 ≤ p5 ^ (e5 - 1) := Nat.one_le_pow _ _ hp5_pr.pos
          have : 151 ≤ p5 ^ e5 := le_trans hp5_151 (Nat.le_self_pow (by omega) p5); omega
        have hp6_s : 154 ≤ sigmaPE p6 e6 := by
          have := two_pow_le_sigmaPE p6 e6 he6
          have : 1 ≤ p6 ^ (e6 - 1) := Nat.one_le_pow _ _ hp6_pr.pos
          have : 153 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6); omega
        have hle1 : 23 * (p7 + 1) ≤ 26257 * 150 * 152 * 154 := by omega
        exact le_trans hle1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hhi0_ge h150) hp5_s) hp6_s)
      simpa [mul_assoc] using covers_liftFinset hA3_sub hp7_pr hcop (by decide) hst hcov3
    let A5 := liftFinset A4 p8 e8
    have hA5_sub : A5 ⊆ (d3 * R').properDivisors := by
      have h := liftFinset_subset_proper (e := e8) _ hA4_sub hp8_pr
      simpa [R', mul_assoc] using h
    have hp8_lt : p8 < 10 ^ 9 := by
      by_contra hle
      have hge : 10 ^ 9 ≤ p8 := Nat.le_of_not_lt hle
      have hpre : M0 * 149 * 151 * 153 * 155 ≤ d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
        have h2 : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149
        have h3 : 151 ≤ p5 ^ e5 := le_trans hp5_151 (Nat.le_self_pow (by omega) p5)
        have h4 : 153 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
        have h5 : 155 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
        calc
          M0 * 149 * 151 * 153 * 155 ≤ d3 * 149 * 151 * 153 * 155 :=
            Nat.mul_le_mul_right 155 (Nat.mul_le_mul_right 153 (Nat.mul_le_mul_right 151
              (Nat.mul_le_mul_right 149 hd3_ge27225)))
          _ ≤ d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h4) h5
      have hp8_p : 10 ^ 9 ≤ p8 ^ e8 := le_trans hge (Nat.le_self_pow (by omega) p8)
      have hbig : NB ≤ M0 * 149 * 151 * 153 * 155 * 10 ^ 9 := by decide
      have : M0 * 149 * 151 * 153 * 155 * 10 ^ 9 ≤ d3 * R' := by
        have hR : d3 * R' = (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 := by dsimp [R']; ring
        rw [hR]; exact Nat.mul_le_mul hpre hp8_p
      omega
    have hcov5 : Covers A5 23 (hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8) := by
      have hcop : Nat.Coprime (d3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) p8 :=
        ((((hcop_225 hp8_pr (by omega)).mul_left ((hc_p8 149 h149_pr (by omega)).pow_left e4)).mul_left
          ((hc_p8 p5 hp5_pr (by omega)).pow_left e5)).mul_left ((hc_p8 p6 hp6_pr (by omega)).pow_left e6)).mul_left
          ((hc_p8 p7 hp7_pr (by omega)).pow_left e7)
      have hst : 23 * (p8 + 1) ≤ hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 := by
        have h150 : 150 ≤ sigmaPE 149 e4 := by
          have := two_pow_le_sigmaPE 149 e4 he4
          have : 1 ≤ 149 ^ (e4 - 1) := Nat.one_le_pow _ _ (by decide)
          have : 149 ≤ 149 ^ e4 := Nat.le_self_pow (by omega) 149; omega
        have hp5_s : 152 ≤ sigmaPE p5 e5 := by
          have := two_pow_le_sigmaPE p5 e5 he5
          have : 1 ≤ p5 ^ (e5 - 1) := Nat.one_le_pow _ _ hp5_pr.pos
          have : 151 ≤ p5 ^ e5 := le_trans hp5_151 (Nat.le_self_pow (by omega) p5); omega
        have hp6_s : 154 ≤ sigmaPE p6 e6 := by
          have := two_pow_le_sigmaPE p6 e6 he6
          have : 1 ≤ p6 ^ (e6 - 1) := Nat.one_le_pow _ _ hp6_pr.pos
          have : 153 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6); omega
        have hp7_s : 156 ≤ sigmaPE p7 e7 := by
          have := two_pow_le_sigmaPE p7 e7 he7
          have : 1 ≤ p7 ^ (e7 - 1) := Nat.one_le_pow _ _ hp7_pr.pos
          have : 155 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7); omega
        have hmul : 23 * 10 ^ 9 + 23 ≤ 26257 * 150 * 152 * 154 * 156 := by norm_num
        have hprod : 26257 * 150 * 152 * 154 * 156 ≤
            hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hhi0_ge h150) hp5_s) hp6_s) hp7_s
        omega
      simpa [mul_assoc] using covers_liftFinset hA4_sub hp8_pr hcop (by decide) hst hcov4
    have hdelta_hi : delta ≤ hi0 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
      set sigR' := sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8
      have h149 : sigmaPE 149 e4 * 148 < 149 * 149 ^ e4 := sigmaPE_mul_sub_lt 149 e4 (by decide)
      have hp5_m : sigmaPE p5 e5 * 150 < 151 * p5 ^ e5 := sigmaPE_mul_const_lt (by decide) (by omega)
      have hp6_m : sigmaPE p6 e6 * 152 < 153 * p6 ^ e6 := sigmaPE_mul_const_lt (by decide) (by omega)
      have hp7_m : sigmaPE p7 e7 * 154 < 155 * p7 ^ e7 := sigmaPE_mul_const_lt (by decide) (by omega)
      have hp8_m : sigmaPE p8 e8 * 156 < 157 * p8 ^ e8 := sigmaPE_mul_const_lt (by decide) (by omega)
      have hrat_R' : sigR' * (148 * 150 * 152 * 154 * 156) < R' * (149 * 151 * 153 * 155 * 157) := by
        have hp5_prod : (sigmaPE 149 e4 * 148) * (sigmaPE p5 e5 * 150) < (149 * 149 ^ e4) * (151 * p5 ^ e5) :=
          Nat.mul_lt_mul'' h149 hp5_m
        have hp6_prod := Nat.mul_lt_mul'' hp5_prod hp6_m
        have hp7_prod := Nat.mul_lt_mul'' hp6_prod hp7_m
        have hp8_prod := Nat.mul_lt_mul'' hp7_prod hp8_m
        calc
          sigR' * (148 * 150 * 152 * 154 * 156)
              = (sigmaPE 149 e4 * 148) * (sigmaPE p5 e5 * 150) *
                  (sigmaPE p6 e6 * 152) * (sigmaPE p7 e7 * 154) * (sigmaPE p8 e8 * 156) := by ring
          _ < (149 * 149 ^ e4) * (151 * p5 ^ e5) *
                (153 * p6 ^ e6) * (155 * p7 ^ e7) * (157 * p8 ^ e8) := hp8_prod
          _ = R' * (149 * 151 * 153 * 155 * 157) := by dsimp [R']; ring
      have hconst : (149 * 151 * 153 * 155 * 157 : ℕ) * 27248 ≤
          (148 * 150 * 152 * 154 * 156 : ℕ) * 54450 := by norm_num
      have hd3_bound : 27225 * (d3 + 23) ≤ 27248 * d3 := by omega
      have hbd1 : (27225 * ((d3 + 23) * sigR')) * (148 * 150 * 152 * 154 * 156) <
          (27225 * (2 * d3 * R')) * (148 * 150 * 152 * 154 * 156) := by
        have hd3_pos : 0 < d3 := by omega
        calc
          (27225 * ((d3 + 23) * sigR')) * (148 * 150 * 152 * 154 * 156)
              = (27225 * (d3 + 23)) * (sigR' * (148 * 150 * 152 * 154 * 156)) := by ring
          _ ≤ (27248 * d3) * (sigR' * (148 * 150 * 152 * 154 * 156)) :=
            Nat.mul_le_mul_right _ hd3_bound
          _ < (27248 * d3) * (R' * (149 * 151 * 153 * 155 * 157)) :=
            Nat.mul_lt_mul_of_pos_left hrat_R' (by omega)
          _ = (d3 * R') * ((149 * 151 * 153 * 155 * 157) * 27248) := by ring
          _ ≤ (d3 * R') * ((148 * 150 * 152 * 154 * 156) * 54450) := Nat.mul_le_mul_left _ hconst
          _ = (27225 * (2 * d3 * R')) * (148 * 150 * 152 * 154 * 156) := by ring
      have hbd2 : (d3 + 23) * sigR' < 2 * d3 * R' :=
        Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hbd1)
      have hsub : d3 + 23 ≤ 403 * sigmaPE 11 e3 := by
        have : 23 ≤ hi0 := hhi0_ge.trans' (by decide)
        dsimp [hi0] at this; omega
      have hsub2 : (d3 + 23) * sigR' ≤ 403 * sigmaPE 11 e3 * sigR' :=
        Nat.mul_le_mul_right sigR' hsub
      have h2_assoc : 2 * d3 * R' = 2 * (d3 * R') := by ring
      have hhi0_eq : hi0 * sigR' = 403 * sigmaPE 11 e3 * sigR' - (d3 + 23) * sigR' := by
        have : hi0 = 403 * sigmaPE 11 e3 - (d3 + 23) := by dsimp [hi0]; omega
        rw [this, Nat.sub_mul]
      have hsig_eq' : (∑ d ∈ (d3 * R').divisors, d) = 403 * sigmaPE 11 e3 * sigR' := by
        rw [hsig_n]; dsimp [sigR']; ring
      have h_fin : delta ≤ hi0 * sigR' := by omega
      simpa [sigR', mul_assoc] using h_fin
    rcases hcov5 delta h_big hdelta_hi with ⟨s, hs, hsum⟩
    exact hn_npp (pseudoperfect_of_complement hn_pos s (Finset.Subset.trans hs hA5_sub) (by omega))
  · by_cases h420 : 4 ≤ delta ∧ delta ≤ 20
    · rcases m0_small_evens_cover delta hdelta_even h420.1 h420.2 with ⟨s, hs, hsum⟩
      exact hn_npp (pseudoperfect_of_complement hn_pos s (Finset.Subset.trans hs hM0_sub_n) (by omega))
    · have hdelta_2_or_22 : delta = 2 ∨ delta = 22 := by
        obtain ⟨k, hk⟩ := hdelta_even; omega
      have h2n_lt : 2 * (225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 <
          403 * sigmaPE 11 e3 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
        have hm2 : 2 * (225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 = 2 * (d3 * R') := by
          dsimp [d3, R']; ring
        rw [hm2, ← hsig_n]
        exact hn_ab
      have hp5_lt482 : p5 < 482 := by
        have hgeom_p5 : 2 * (225 * 11 ^ e3 * 149 ^ e4) * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) <
            (403 * sigmaPE 11 e3 * sigmaPE 149 e4) * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) := by
          set d4 := 225 * 11 ^ e3 * 149 ^ e4
          set sd4 := 403 * sigmaPE 11 e3 * sigmaPE 149 e4
          have h2n_lt' : 2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 <
              sd4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
            simpa [d4, sd4, mul_assoc] using h2n_lt
          have hs5 := sigmaPE_mul_sub_lt p5 e5 hp5_pr.two_le
          have hs6 := sigmaPE_mul_sub_lt p6 e6 hp6_pr.two_le
          have hs7 := sigmaPE_mul_sub_lt p7 e7 hp7_pr.two_le
          have hs8 := sigmaPE_mul_sub_lt p8 e8 hp8_pr.two_le
          have hp5m : 0 < p5 - 1 := by have := hp5_pr.two_le; omega
          have hp6m : 0 < p6 - 1 := by have := hp6_pr.two_le; omega
          have hp7m : 0 < p7 - 1 := by have := hp7_pr.two_le; omega
          have hp8m : 0 < p8 - 1 := by have := hp8_pr.two_le; omega
          have hpos_d : 0 < (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp5m hp6m) hp7m) hp8m
          have hsig4 : (sigmaPE p5 e5 * (p5 - 1)) * (sigmaPE p6 e6 * (p6 - 1)) *
              (sigmaPE p7 e7 * (p7 - 1)) * (sigmaPE p8 e8 * (p8 - 1)) <
              (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by
            have h12 := Nat.mul_lt_mul'' hs5 hs6
            have h123 := Nat.mul_lt_mul'' h12 hs7
            exact Nat.mul_lt_mul'' h123 hs8
          have hsd4_pos : 0 < sd4 := Nat.mul_pos (Nat.mul_pos (by decide) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
          have hmul : 2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) <
              sd4 * (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by
            calc
              2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1))
                  < (sd4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8) *
                      ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) := Nat.mul_lt_mul_of_pos_right h2n_lt' hpos_d
              _ = sd4 * ((sigmaPE p5 e5 * (p5 - 1)) * (sigmaPE p6 e6 * (p6 - 1)) *
                    (sigmaPE p7 e7 * (p7 - 1)) * (sigmaPE p8 e8 * (p8 - 1))) := by ring
              _ < sd4 * ((p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8)) :=
                Nat.mul_lt_mul_of_pos_left hsig4 hsd4_pos
              _ = sd4 * (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := by ring
          have hcancel : 2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) < sd4 * p5 * p6 * p7 * p8 := by
            have hm : (2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
                (sd4 * p5 * p6 * p7 * p8) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
              calc
                (2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
                    = 2 * d4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * ((p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) := by ring
                _ < sd4 * (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (p7 * p7 ^ e7) * (p8 * p8 ^ e8) := hmul
                _ = (sd4 * p5 * p6 * p7 * p8) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
            exact Nat.lt_of_mul_lt_mul_right hm
          have hc6 : (p5 + 1) * p6 ≤ (p5 + 2) * (p6 - 1) := cross_le hp6_gt
          have hc7 : (p5 + 3) * p7 ≤ (p5 + 4) * (p7 - 1) := cross_le (by omega)
          have hc8 : (p5 + 5) * p8 ≤ (p5 + 6) * (p8 - 1) := cross_le (by omega)
          have h1 : 2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p6 * p7 * p8) ≤
              2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p5 + 2) * (p5 + 4) * (p5 + 6)) := by
            have hm678 : ((p5 + 1) * p6) * ((p5 + 3) * p7) * ((p5 + 5) * p8) ≤
                ((p5 + 2) * (p6 - 1)) * ((p5 + 4) * (p7 - 1)) * ((p5 + 6) * (p8 - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul hc6 hc7) hc8
            calc
              2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p6 * p7 * p8)
                  = (2 * d4 * (p5 - 1)) * (((p5 + 1) * p6) * ((p5 + 3) * p7) * ((p5 + 5) * p8)) := by ring
              _ ≤ (2 * d4 * (p5 - 1)) * (((p5 + 2) * (p6 - 1)) * ((p5 + 4) * (p7 - 1)) * ((p5 + 6) * (p8 - 1))) :=
                Nat.mul_le_mul_left _ hm678
              _ = 2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p5 + 2) * (p5 + 4) * (p5 + 6)) := by ring
          have h2 : 2 * d4 * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * ((p5 + 2) * (p5 + 4) * (p5 + 6)) <
              sd4 * p5 * p6 * p7 * p8 * ((p5 + 2) * (p5 + 4) * (p5 + 6)) :=
            Nat.mul_lt_mul_of_pos_right hcancel (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
          have hfin := h1.trans_lt h2
          have hfin' : (2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5)) * (p6 * p7 * p8) <
              (sd4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6)) * (p6 * p7 * p8) := by
            calc
              (2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5)) * (p6 * p7 * p8)
                  = 2 * d4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p6 * p7 * p8) := by ring
              _ < sd4 * p5 * p6 * p7 * p8 * ((p5 + 2) * (p5 + 4) * (p5 + 6)) := hfin
              _ = (sd4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6)) * (p6 * p7 * p8) := by ring
          exact Nat.lt_of_mul_lt_mul_right hfin'
        have hrat4 : 403 * sigmaPE 11 e3 * sigmaPE 149 e4 * (9 * 25 * 10 * 148) <
            (225 * 11 ^ e3 * 149 ^ e4) * (13 * 31 * 11 * 149) := by
          have hs11 := sigmaPE_mul_sub_lt 11 e3 (by decide)
          have hs151 := sigmaPE_mul_sub_lt 149 e4 (by decide)
          have hs_prod : (sigmaPE 11 e3 * 10) * (sigmaPE 149 e4 * 148) <
              (11 * 11 ^ e3) * (149 * 149 ^ e4) := Nat.mul_lt_mul'' hs11 hs151
          calc
            403 * sigmaPE 11 e3 * sigmaPE 149 e4 * (9 * 25 * 10 * 148)
                = (13 * 31 * 225) * ((sigmaPE 11 e3 * 10) * (sigmaPE 149 e4 * 148)) := by ring
            _ < (13 * 31 * 225) * ((11 * 11 ^ e3) * (149 * 149 ^ e4)) :=
              Nat.mul_lt_mul_of_pos_left hs_prod (by decide)
            _ = (225 * 11 ^ e3 * 149 ^ e4) * (13 * 31 * 11 * 149) := by ring
        by_contra h482
        have hm : 482 ≤ p5 := Nat.le_of_not_lt h482
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
        have ht : t + 482 - 1 = t + 481 := by omega
        rw [ht] at hgeom_p5
        have hpoly : (13 * 31 * 11 * 149) * (t + 482) * (t + 482 + 2) * (t + 482 + 4) * (t + 482 + 6) ≤
            2 * (9 * 25 * 10 * 148) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5) := by
          have hL : (13 * 31 * 11 * 149) * (t + 482) * (t + 482 + 2) * (t + 482 + 4) * (t + 482 + 6) =
              660517 * t ^ 4 + 1281402980 * t ^ 3 + 932214062780 * t ^ 2 +
              301411608955600 * t + 36545380741254528 := by ring
          have hR : 2 * (9 * 25 * 10 * 148) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5) =
              666000 * t ^ 4 + 1289376000 * t ^ 3 + 936080316000 * t ^ 2 +
              302037617376000 * t + 36545771636010000 := by ring
          rw [hL, hR]
          have c4 : 660517 * t ^ 4 ≤ 666000 * t ^ 4 := Nat.mul_le_mul_right _ (by decide)
          have c3 : 1281402980 * t ^ 3 ≤ 1289376000 * t ^ 3 := Nat.mul_le_mul_right _ (by decide)
          have c2 : 932214062780 * t ^ 2 ≤ 936080316000 * t ^ 2 := Nat.mul_le_mul_right _ (by decide)
          have c1 : 301411608955600 * t ≤ 302037617376000 * t := Nat.mul_le_mul_right _ (by decide)
          have c0 : (36545380741254528 : ℕ) ≤ 36545771636010000 := by decide
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c4 c3) c2) c1) c0
        have h1 : 2 * (225 * 11 ^ e3 * 149 ^ e4) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5) *
            (13 * 31 * 11 * 149) <
            403 * sigmaPE 11 e3 * sigmaPE 149 e4 * (t + 482) * (t + 482 + 2) * (t + 482 + 4) * (t + 482 + 6) *
            (13 * 31 * 11 * 149) := Nat.mul_lt_mul_of_pos_right hgeom_p5 (by decide)
        have h2 : 403 * sigmaPE 11 e3 * sigmaPE 149 e4 * (t + 482) * (t + 482 + 2) * (t + 482 + 4) * (t + 482 + 6) *
            (13 * 31 * 11 * 149) ≤
            (2 * (9 * 25 * 10 * 148) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5)) *
            (403 * sigmaPE 11 e3 * sigmaPE 149 e4) := by
          have hm1 : ((13 * 31 * 11 * 149) * (t + 482) * (t + 482 + 2) * (t + 482 + 4) * (t + 482 + 6)) *
              (403 * sigmaPE 11 e3 * sigmaPE 149 e4) ≤
              (2 * (9 * 25 * 10 * 148) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5)) *
              (403 * sigmaPE 11 e3 * sigmaPE 149 e4) :=
            Nat.mul_le_mul_right (403 * sigmaPE 11 e3 * sigmaPE 149 e4) hpoly
          have hreorder : 403 * sigmaPE 11 e3 * sigmaPE 149 e4 * (t + 482) * (t + 482 + 2) * (t + 482 + 4) * (t + 482 + 6) *
              (13 * 31 * 11 * 149) =
              ((13 * 31 * 11 * 149) * (t + 482) * (t + 482 + 2) * (t + 482 + 4) * (t + 482 + 6)) *
              (403 * sigmaPE 11 e3 * sigmaPE 149 e4) := by ring
          rw [hreorder]; exact hm1
        have h3 : (2 * (9 * 25 * 10 * 148) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5)) *
            (403 * sigmaPE 11 e3 * sigmaPE 149 e4) <
            2 * (225 * 11 ^ e3 * 149 ^ e4) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5) *
            (13 * 31 * 11 * 149) := by
          have hpos : 0 < 2 * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5) :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)) (by omega)
          calc
            (2 * (9 * 25 * 10 * 148) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5)) *
                (403 * sigmaPE 11 e3 * sigmaPE 149 e4)
                = (2 * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5)) *
                    (403 * sigmaPE 11 e3 * sigmaPE 149 e4 * (9 * 25 * 10 * 148)) := by ring
            _ < (2 * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5)) *
                  ((225 * 11 ^ e3 * 149 ^ e4) * (13 * 31 * 11 * 149)) := Nat.mul_lt_mul_of_pos_left hrat4 hpos
            _ = 2 * (225 * 11 ^ e3 * 149 ^ e4) * (t + 481) * (t + 482 + 1) * (t + 482 + 3) * (t + 482 + 5) *
                  (13 * 31 * 11 * 149) := by ring
        omega
      have hp5_mem : p5 ∈ primes481 := mem_primes481 hp5_pr hp5_151 hp5_lt482
      have hchk5 : checkP5 p5 = true := List.all_eq_true.mp delta2_all_ok p5 hp5_mem
      have hn' : 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < NB := by
        have hm1 : 225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 = d3 * R' := by
          dsimp [d3, R']; ring
        rwa [hm1]
      have heq' : 403 * sigmaPE 11 e3 * sigmaPE 149 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 =
          2 * (225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 + delta := by
        have hm1 : 2 * (225 * 11 ^ e3 * 149 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * p8 ^ e8 = 2 * (d3 * R') := by
          dsimp [d3, R']; ring
        rw [hm1, ← hsig_n]; exact hdelta_eq
      exact checkP5_sound hp5_151 hchk5 e3 e4 e5 p6 e6 p7 e7 p8 e8 delta
        he3 he4 he5 hp6_gt hp6_pr he6 hp7_gt hp7_pr hp7_odd' hp7_47 he7
        hp8_gt hp8_pr hp8_odd' hp8_47 he8 hn' hdelta_2_or_22 heq'

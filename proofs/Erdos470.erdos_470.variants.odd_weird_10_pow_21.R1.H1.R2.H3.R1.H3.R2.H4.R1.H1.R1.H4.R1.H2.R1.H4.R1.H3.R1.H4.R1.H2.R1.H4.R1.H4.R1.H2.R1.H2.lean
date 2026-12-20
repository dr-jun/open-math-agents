import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos470Leaf12

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) :
    m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma pow_ge_self {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = (∑ d ∈ n.divisors, d) - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

-- Subset-sum interval coverage
private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private lemma covered_mul_step {D E : Finset ℕ} {m hi bE : ℕ}
    (hm : 2 ≤ m) (hdisj : Disjoint D (E.image (m * ·)))
    (hcovD : Covered D 31 hi)
    (hcovE : Covered E 31 bE) (hbE : 31 ≤ bE)
    (hstep : 31 * m + 31 ≤ hi + 1) :
    Covered (D ∪ E.image (m * ·)) 31 (hi + m * bE) := by
  have hm_pos : 0 < m := by omega
  have hmul_inj : Function.Injective (m * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hm_pos h
  intro x hxlo hxhi
  by_cases h1 : x ≤ hi
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  · set y := min bE ((x - 31) / m)
    have hy_lo : 31 ≤ y := by
      apply le_min hbE
      exact (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have hy_hi : y ≤ bE := min_le_left _ _
    have hmy_le : m * y ≤ x - 31 :=
      (Nat.mul_le_mul_left m (min_le_right _ _)).trans (Nat.mul_div_le (x - 31) m)
    set z := x - m * y
    have hz_hi : z ≤ hi := by
      by_cases hmin : (x - 31) / m ≤ bE
      · have hy_eq : y = (x - 31) / m := min_eq_right hmin
        have hmod : (x - 31) - m * ((x - 31) / m) < m := by
          have := Nat.div_add_mod (x - 31) m
          have := Nat.mod_lt (x - 31) hm_pos
          omega
        have hm_le : m ≤ 31 * m := Nat.le_mul_of_pos_left m (by omega)
        change x - m * y ≤ hi
        rw [hy_eq]
        omega
      · have hy_eq : y = bE := min_eq_left (by omega)
        change x - m * y ≤ hi
        rw [hy_eq]
        omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (m * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (m * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, Finset.sum_image (fun a _ b _ h => hmul_inj h),
      ← Finset.mul_sum, hts2]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨_, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

private def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)


private lemma covered_scale_step12 {P : Finset ℕ} {S : ℕ} {q : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hq1 : 1 < q) (hcop : q.Coprime S)
    (hi : ℕ) (hcov : Covered P 12 hi) (hstep : 12 * q + 12 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ∧ x < S * q) ∧ Covered P' 12 (hi * (q + 1)) := by
  have hdisj : Disjoint P (P.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
    have hd : q ∣ S := dvd_trans (dvd_mul_right q y) (hS (q * y) hxP).1
    have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hd)
    omega
  have hq0 : 0 < q := by omega
  refine ⟨P ∪ P.image (q * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hyP, rfl⟩
    · exact ⟨dvd_mul_of_dvd_left (hS x hxP).1 q, lt_of_lt_of_le (hS x hxP).2 (Nat.le_mul_of_pos_right S hq0)⟩
    · exact ⟨(mul_dvd_mul_left q (hS y hyP).1).trans (by rw [mul_comm]), by rw [mul_comm S q]; exact Nat.mul_lt_mul_of_pos_left (hS y hyP).2 hq0⟩
  · intro s hs12 hshi
    by_cases hle : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs12 hle
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi ((s - 12) / q)
      let r := s - q * k
      have hdiv_mod := Nat.div_add_mod (s - 12) q
      have hmod_lt := Nat.mod_lt (s - 12) hq0
      have hk_lo : 12 ≤ k := by dsimp [k]; apply le_min (by omega); exact (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      have hk_hi : k ≤ hi := min_le_left _ _
      have hqk_le : q * k ≤ s - 12 := (Nat.mul_le_mul_left q (min_le_right _ _)).trans (Nat.mul_div_le (s - 12) q)
      have hr_lo : 12 ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : (s - 12) / q ≤ hi
        · rw [min_eq_right hcmp]
          have hmod : (s - 12) - q * ((s - 12) / q) < q := by omega
          omega
        · rw [min_eq_left (by omega)]
          have : hi * (q + 1) = q * hi + hi := by ring
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]; dsimp [r]; omega
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hq0 hab


private def divs_757 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 757, 975, 1053, 1755, 2025, 2271, 2925, 3785, 5265, 6813, 8775, 9841, 11355, 18925, 20439, 26325, 29523, 34065, 49205, 56775, 61317, 88569, 102195, 147615, 170325, 246025, 265707, 306585, 442845, 510975, 738075, 797121, 1328535, 1532925, 2214225, 3985605, 6642675]

private def chk_757 : Bool :=
  let pref := divs_757.take 7
  let rest := divs_757.drop 7
  strictlyInc divs_757 &&
  divs_757.all (fun d => 19928025 % d == 0 && decide (d < 19928025)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_757.sum = 19877587)

private lemma cov_757 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 19928025 ∧ d < 19928025) ∧ Covered D 12 19877575 := by
  have hchk : chk_757 = true := by decide +kernel
  unfold chk_757 at hchk
  set pref := divs_757.take 7 with hpref
  set rest := divs_757.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_757.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_757 := List.take_append_drop 7 divs_757
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 12 (pref.sum - 12) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 12 (pref.sum + rest.sum - 12) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_757.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_757.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_757.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_757 {q : ℕ} (hq : q.Prime) (hmin : 759 ≤ q) : Nat.Coprime 19928025 q := by
  have heq : 19928025 = 3 ^ 4 * 5 ^ 2 * 13 * 757 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 757 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_757 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (757, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 759) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, ep⟩, xs4, hp_slot, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  obtain ⟨_, hp3, _, he3b⟩ := h3
  obtain ⟨_, hp5, _, he5b⟩ := h5
  obtain ⟨_, hp13, _, he13b⟩ := h13
  obtain ⟨_, hpp, hep, _⟩ := hp_slot
  have he3_eq : e3 = 4 := (he3b rfl).symm
  have he5_eq : e5 = 2 := (he5b rfl).symm
  have he13_eq : e13 = 1 := (he13b rfl).symm
  subst he3_eq he5_eq he13_eq
  dsimp only at hp3 hp5 hp13 hpp hep
  subst hp3 hp5 hp13 hpp
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  dsimp [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1_p, ho1, hf1, h12, _, hq2_p, ho2, hf2, h23, _, hq3_p, ho3, hf3, h34, _, hq4_p, ho4, hf4, _⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn hweird hdef
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (757 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 757 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 761 ≤ q2 := by omega
  have hq3m : 763 ≤ q3 := by omega
  have hq4m : 765 ≤ q4 := by omega
  have gp : 757 ≤ 757 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 757) hep
  have g1 : 759 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 761 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 763 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 765 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 757 ^ 2 ≤ 757 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 757) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 757 ^ 2 * 759 * 761 * 763 * 765 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 757 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 757 ^ 2 * 759 * 761 * 763 * 765 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 759 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 ^ 2 * 761 * 763 * 765 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 757 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 ^ 2 * 761 * 763 * 765 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 761 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 * 761 ^ 2 * 763 * 765 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 757 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 * 761 ^ 2 * 763 * 765 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 763 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 * 761 * 763 ^ 2 * 765 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 757 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 * 761 * 763 ^ 2 * 765 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 765 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 * 761 * 763 * 765 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 757 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 757 * 759 * 761 * 763 * 765 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 757 = 19928025 by decide] at hn hweird hdef
  set m := 19928025 * q1 * q2 * q3
  set n := 19928025 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 113863 := by
    by_contra hnot
    have hq4g : 113864 ≤ q4 := by omega
    have hmul : 19928025 * 759 * 761 * 763 * 113864 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 19928025 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 19928025 * 759 * 761 * 763 * 113864 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 39805612 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (757, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
    have hprod : (ln.map fun (a, b) => a ^ b).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n]
      ring_nf
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | exact hq4_p | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 757 1 = 39805612 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 39805612 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (757, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 19928025 = 3 ^ 4 * 5 ^ 2 * 13 * 757 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 757 1 = 39805612 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hm_pos : 0 < m := by
    dsimp [m]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [show n = m * q4 by dsimp [n, m]]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m := def_sig hm_pos (hdef _ hm_mem)
  rw [hsdm] at hsig_m
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have he_lt : e < 2 * m := by
    have h1 : 39805612 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 19928025).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 759 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq hql
    have hnd : ¬ 3 ∣ q := by
      intro hd; rcases hq.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hmod3_sig : (∑ d ∈ n.divisors, d) % 3 = 0 ∨ (∑ d ∈ n.divisors, d) % 3 = 1 := by
    rw [hsn]
    have h1 := hq_not3 q1 hq1_p hq1_lo
    have h2 := hq_not3 q2 hq2_p (by omega)
    have h3 := hq_not3 q3 hq3_p (by omega)
    have h4 := hq_not3 q4 hq4_p (by omega)
    have hm : (39805612 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
        (1 * ((q1 % 3 + 1) % 3) * ((q2 % 3 + 1) % 3) * ((q3 % 3 + 1) % 3) * ((q4 % 3 + 1) % 3)) % 3 := by
      simp [Nat.mul_mod, Nat.add_mod]
    rw [hm]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      simp [h1, h2, h3, h4]
  have he_ne2 : e ≠ 2 := by
    intro he2
    obtain ⟨b, hb⟩ := h3_n
    have hs_mod : (∑ d ∈ n.divisors, d) % 3 = 2 := by rw [hse, he2, hb]; omega
    rcases hmod3_sig with h | h <;> omega
  have he_cases : e = 6 ∨ e = 10 ∨ 12 ≤ e := by
    by_cases h12 : 12 ≤ e
    · exact Or.inr (Or.inr h12)
    · omega
  rcases he_cases with he6 | he10 | he12
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 5}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 19928025 ≤ 19928025 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 19928025 * q1 ≤ 19928025 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 19928025 * q1 * q2 ≤ 19928025 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 19928025 * q1 * q2 * q3 ≤ 19928025 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 19928025 ≤ 19928025 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 19928025 * q1 ≤ 19928025 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 19928025 * q1 * q2 ≤ 19928025 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 19928025 * q1 * q2 * q3 ≤ 19928025 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 19928025 ≤ 19928025 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 19928025 * q1 ≤ 19928025 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 19928025 * q1 * q2 ≤ 19928025 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 19928025 * q1 * q2 * q3 ≤ 19928025 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 19928025 ≤ 19928025 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 19928025 * q1 ≤ 19928025 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 19928025 * q1 * q2 ≤ 19928025 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 19928025 * q1 * q2 * q3 ≤ 19928025 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_757
    have c1 : q1.Coprime 19928025 := (cop_757 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (19928025 * q1) := (cop_757 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (19928025 * q1 * q2) := ((cop_757 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_757 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 19877575 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 113863 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (19877575 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 19877575 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 113863 by omega)) 12) (by norm_num)
      have h2 : 19877575 ≤ 19877575 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (19877575 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 19877575 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 113863 by omega)) 12) (by norm_num)
      have h2 : 19877575 ≤ 19877575 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (19877575 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 19877575 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 19877575 ≤ 19877575 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 19877575 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 19928025 ≤ 19877575 * (q4 + 1) := le_trans (by norm_num : 2 * 19928025 ≤ 19877575 * 759) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 19928025) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (19877575 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 19877575 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩


private def divs_787 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 787, 975, 1053, 1755, 2025, 2361, 2925, 3935, 5265, 7083, 8775, 10231, 11805, 19675, 21249, 26325, 30693, 35415, 51155, 59025, 63747, 92079, 106245, 153465, 177075, 255775, 276237, 318735, 460395, 531225, 767325, 828711, 1381185, 1593675, 2301975, 4143555, 6905925]

private def chk_787 : Bool :=
  let pref := divs_787.take 7
  let rest := divs_787.drop 7
  strictlyInc divs_787 &&
  divs_787.all (fun d => 20717775 % d == 0 && decide (d < 20717775)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_787.sum = 20663257)

private lemma cov_787 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 20717775 ∧ d < 20717775) ∧ Covered D 12 20663245 := by
  have hchk : chk_787 = true := by decide +kernel
  unfold chk_787 at hchk
  set pref := divs_787.take 7 with hpref
  set rest := divs_787.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_787.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_787 := List.take_append_drop 7 divs_787
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 12 (pref.sum - 12) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 12 (pref.sum + rest.sum - 12) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_787.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_787.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_787.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_787 {q : ℕ} (hq : q.Prime) (hmin : 789 ≤ q) : Nat.Coprime 20717775 q := by
  have heq : 20717775 = 3 ^ 4 * 5 ^ 2 * 13 * 787 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 787 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_787 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (787, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 789) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, ep⟩, xs4, hp_slot, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  obtain ⟨_, hp3, _, he3b⟩ := h3
  obtain ⟨_, hp5, _, he5b⟩ := h5
  obtain ⟨_, hp13, _, he13b⟩ := h13
  obtain ⟨_, hpp, hep, _⟩ := hp_slot
  have he3_eq : e3 = 4 := (he3b rfl).symm
  have he5_eq : e5 = 2 := (he5b rfl).symm
  have he13_eq : e13 = 1 := (he13b rfl).symm
  subst he3_eq he5_eq he13_eq
  dsimp only at hp3 hp5 hp13 hpp hep
  subst hp3 hp5 hp13 hpp
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  dsimp [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1_p, ho1, hf1, h12, _, hq2_p, ho2, hf2, h23, _, hq3_p, ho3, hf3, h34, _, hq4_p, ho4, hf4, _⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn hweird hdef
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (787 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 787 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 791 ≤ q2 := by omega
  have hq3m : 793 ≤ q3 := by omega
  have hq4m : 795 ≤ q4 := by omega
  have gp : 787 ≤ 787 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 787) hep
  have g1 : 789 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 791 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 793 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 795 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 787 ^ 2 ≤ 787 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 787) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 787 ^ 2 * 789 * 791 * 793 * 795 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 787 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 787 ^ 2 * 789 * 791 * 793 * 795 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 789 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 ^ 2 * 791 * 793 * 795 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 787 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 ^ 2 * 791 * 793 * 795 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 791 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 * 791 ^ 2 * 793 * 795 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 787 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 * 791 ^ 2 * 793 * 795 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 793 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 * 791 * 793 ^ 2 * 795 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 787 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 * 791 * 793 ^ 2 * 795 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 795 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 * 791 * 793 * 795 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 787 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 787 * 789 * 791 * 793 * 795 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 787 = 20717775 by decide] at hn hweird hdef
  set m := 20717775 * q1 * q2 * q3
  set n := 20717775 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 97528 := by
    by_contra hnot
    have hq4g : 97529 ≤ q4 := by omega
    have hmul : 20717775 * 789 * 791 * 793 * 97529 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20717775 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 20717775 * 789 * 791 * 793 * 97529 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 41381032 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (787, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
    have hprod : (ln.map fun (a, b) => a ^ b).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n]
      ring_nf
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | exact hq4_p | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 787 1 = 41381032 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 41381032 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (787, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 20717775 = 3 ^ 4 * 5 ^ 2 * 13 * 787 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 787 1 = 41381032 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hm_pos : 0 < m := by
    dsimp [m]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [show n = m * q4 by dsimp [n, m]]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m := def_sig hm_pos (hdef _ hm_mem)
  rw [hsdm] at hsig_m
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have he_lt : e < 2 * m := by
    have h1 : 41381032 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 20717775).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 789 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq hql
    have hnd : ¬ 3 ∣ q := by
      intro hd; rcases hq.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hmod3_sig : (∑ d ∈ n.divisors, d) % 3 = 0 ∨ (∑ d ∈ n.divisors, d) % 3 = 1 := by
    rw [hsn]
    have h1 := hq_not3 q1 hq1_p hq1_lo
    have h2 := hq_not3 q2 hq2_p (by omega)
    have h3 := hq_not3 q3 hq3_p (by omega)
    have h4 := hq_not3 q4 hq4_p (by omega)
    have hm : (41381032 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
        (1 * ((q1 % 3 + 1) % 3) * ((q2 % 3 + 1) % 3) * ((q3 % 3 + 1) % 3) * ((q4 % 3 + 1) % 3)) % 3 := by
      simp [Nat.mul_mod, Nat.add_mod]
    rw [hm]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      simp [h1, h2, h3, h4]
  have he_ne2 : e ≠ 2 := by
    intro he2
    obtain ⟨b, hb⟩ := h3_n
    have hs_mod : (∑ d ∈ n.divisors, d) % 3 = 2 := by rw [hse, he2, hb]; omega
    rcases hmod3_sig with h | h <;> omega
  have he_cases : e = 6 ∨ e = 10 ∨ 12 ≤ e := by
    by_cases h12 : 12 ≤ e
    · exact Or.inr (Or.inr h12)
    · omega
  rcases he_cases with he6 | he10 | he12
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 5}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 20717775 ≤ 20717775 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 20717775 * q1 ≤ 20717775 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 20717775 * q1 * q2 ≤ 20717775 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 20717775 * q1 * q2 * q3 ≤ 20717775 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 20717775 ≤ 20717775 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 20717775 * q1 ≤ 20717775 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 20717775 * q1 * q2 ≤ 20717775 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 20717775 * q1 * q2 * q3 ≤ 20717775 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 20717775 ≤ 20717775 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 20717775 * q1 ≤ 20717775 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 20717775 * q1 * q2 ≤ 20717775 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 20717775 * q1 * q2 * q3 ≤ 20717775 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 20717775 ≤ 20717775 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 20717775 * q1 ≤ 20717775 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 20717775 * q1 * q2 ≤ 20717775 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 20717775 * q1 * q2 * q3 ≤ 20717775 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_787
    have c1 : q1.Coprime 20717775 := (cop_787 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (20717775 * q1) := (cop_787 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (20717775 * q1 * q2) := ((cop_787 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_787 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 20663245 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 97528 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (20663245 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 20663245 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 97528 by omega)) 12) (by norm_num)
      have h2 : 20663245 ≤ 20663245 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (20663245 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 20663245 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 97528 by omega)) 12) (by norm_num)
      have h2 : 20663245 ≤ 20663245 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (20663245 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 20663245 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 20663245 ≤ 20663245 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 20663245 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 20717775 ≤ 20663245 * (q4 + 1) := le_trans (by norm_num : 2 * 20717775 ≤ 20663245 * 789) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 20717775) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (20663245 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 20663245 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩


private def divs_811 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 811, 975, 1053, 1755, 2025, 2433, 2925, 4055, 5265, 7299, 8775, 10543, 12165, 20275, 21897, 26325, 31629, 36495, 52715, 60825, 65691, 94887, 109485, 158145, 182475, 263575, 284661, 328455, 474435, 547425, 790725, 853983, 1423305, 1642275, 2372175, 4269915, 7116525]

private def chk_811 : Bool :=
  let pref := divs_811.take 7
  let rest := divs_811.drop 7
  strictlyInc divs_811 &&
  divs_811.all (fun d => 21349575 % d == 0 && decide (d < 21349575)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_811.sum = 21291793)

private lemma cov_811 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 21349575 ∧ d < 21349575) ∧ Covered D 12 21291781 := by
  have hchk : chk_811 = true := by decide +kernel
  unfold chk_811 at hchk
  set pref := divs_811.take 7 with hpref
  set rest := divs_811.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_811.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_811 := List.take_append_drop 7 divs_811
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 12 (pref.sum - 12) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 12 (pref.sum + rest.sum - 12) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_811.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_811.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_811.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_811 {q : ℕ} (hq : q.Prime) (hmin : 813 ≤ q) : Nat.Coprime 21349575 q := by
  have heq : 21349575 = 3 ^ 4 * 5 ^ 2 * 13 * 811 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 811 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_811 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (811, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 813) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, ep⟩, xs4, hp_slot, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  obtain ⟨_, hp3, _, he3b⟩ := h3
  obtain ⟨_, hp5, _, he5b⟩ := h5
  obtain ⟨_, hp13, _, he13b⟩ := h13
  obtain ⟨_, hpp, hep, _⟩ := hp_slot
  have he3_eq : e3 = 4 := (he3b rfl).symm
  have he5_eq : e5 = 2 := (he5b rfl).symm
  have he13_eq : e13 = 1 := (he13b rfl).symm
  subst he3_eq he5_eq he13_eq
  dsimp only at hp3 hp5 hp13 hpp hep
  subst hp3 hp5 hp13 hpp
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  dsimp [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1_p, ho1, hf1, h12, _, hq2_p, ho2, hf2, h23, _, hq3_p, ho3, hf3, h34, _, hq4_p, ho4, hf4, _⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn hweird hdef
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (811 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 811 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 815 ≤ q2 := by omega
  have hq3m : 817 ≤ q3 := by omega
  have hq4m : 819 ≤ q4 := by omega
  have gp : 811 ≤ 811 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 811) hep
  have g1 : 813 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 815 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 817 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 819 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 811 ^ 2 ≤ 811 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 811) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 811 ^ 2 * 813 * 815 * 817 * 819 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 811 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 811 ^ 2 * 813 * 815 * 817 * 819 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 813 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 ^ 2 * 815 * 817 * 819 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 811 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 ^ 2 * 815 * 817 * 819 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 815 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 * 815 ^ 2 * 817 * 819 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 811 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 * 815 ^ 2 * 817 * 819 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 817 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 * 815 * 817 ^ 2 * 819 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 811 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 * 815 * 817 ^ 2 * 819 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 819 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 * 815 * 817 * 819 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 811 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 811 * 813 * 815 * 817 * 819 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 811 = 21349575 by decide] at hn hweird hdef
  set m := 21349575 * q1 * q2 * q3
  set n := 21349575 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 86524 := by
    by_contra hnot
    have hq4g : 86525 ≤ q4 := by omega
    have hmul : 21349575 * 813 * 815 * 817 * 86525 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 21349575 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 21349575 * 813 * 815 * 817 * 86525 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 42641368 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (811, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
    have hprod : (ln.map fun (a, b) => a ^ b).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n]
      ring_nf
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | exact hq4_p | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 811 1 = 42641368 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 42641368 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (811, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 21349575 = 3 ^ 4 * 5 ^ 2 * 13 * 811 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 811 1 = 42641368 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hm_pos : 0 < m := by
    dsimp [m]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [show n = m * q4 by dsimp [n, m]]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m := def_sig hm_pos (hdef _ hm_mem)
  rw [hsdm] at hsig_m
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have he_lt : e < 2 * m := by
    have h1 : 42641368 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 21349575).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 813 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq hql
    have hnd : ¬ 3 ∣ q := by
      intro hd; rcases hq.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hmod3_sig : (∑ d ∈ n.divisors, d) % 3 = 0 ∨ (∑ d ∈ n.divisors, d) % 3 = 1 := by
    rw [hsn]
    have h1 := hq_not3 q1 hq1_p hq1_lo
    have h2 := hq_not3 q2 hq2_p (by omega)
    have h3 := hq_not3 q3 hq3_p (by omega)
    have h4 := hq_not3 q4 hq4_p (by omega)
    have hm : (42641368 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
        (1 * ((q1 % 3 + 1) % 3) * ((q2 % 3 + 1) % 3) * ((q3 % 3 + 1) % 3) * ((q4 % 3 + 1) % 3)) % 3 := by
      simp [Nat.mul_mod, Nat.add_mod]
    rw [hm]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      simp [h1, h2, h3, h4]
  have he_ne2 : e ≠ 2 := by
    intro he2
    obtain ⟨b, hb⟩ := h3_n
    have hs_mod : (∑ d ∈ n.divisors, d) % 3 = 2 := by rw [hse, he2, hb]; omega
    rcases hmod3_sig with h | h <;> omega
  have he_cases : e = 6 ∨ e = 10 ∨ 12 ≤ e := by
    by_cases h12 : 12 ≤ e
    · exact Or.inr (Or.inr h12)
    · omega
  rcases he_cases with he6 | he10 | he12
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 5}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 21349575 ≤ 21349575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21349575 * q1 ≤ 21349575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21349575 * q1 * q2 ≤ 21349575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21349575 * q1 * q2 * q3 ≤ 21349575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 21349575 ≤ 21349575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21349575 * q1 ≤ 21349575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21349575 * q1 * q2 ≤ 21349575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21349575 * q1 * q2 * q3 ≤ 21349575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 21349575 ≤ 21349575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21349575 * q1 ≤ 21349575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21349575 * q1 * q2 ≤ 21349575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21349575 * q1 * q2 * q3 ≤ 21349575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 21349575 ≤ 21349575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21349575 * q1 ≤ 21349575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21349575 * q1 * q2 ≤ 21349575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21349575 * q1 * q2 * q3 ≤ 21349575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_811
    have c1 : q1.Coprime 21349575 := (cop_811 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (21349575 * q1) := (cop_811 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (21349575 * q1 * q2) := ((cop_811 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_811 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 21291781 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 86524 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (21291781 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 21291781 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 86524 by omega)) 12) (by norm_num)
      have h2 : 21291781 ≤ 21291781 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (21291781 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 21291781 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 86524 by omega)) 12) (by norm_num)
      have h2 : 21291781 ≤ 21291781 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (21291781 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 21291781 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 21291781 ≤ 21291781 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 21291781 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 21349575 ≤ 21291781 * (q4 + 1) := le_trans (by norm_num : 2 * 21349575 ≤ 21291781 * 813) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 21349575) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (21291781 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 21291781 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩

end Erdos470Leaf12

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2]
  exact ⟨Erdos470Leaf12.close_757, Erdos470Leaf12.close_787, Erdos470Leaf12.close_811⟩

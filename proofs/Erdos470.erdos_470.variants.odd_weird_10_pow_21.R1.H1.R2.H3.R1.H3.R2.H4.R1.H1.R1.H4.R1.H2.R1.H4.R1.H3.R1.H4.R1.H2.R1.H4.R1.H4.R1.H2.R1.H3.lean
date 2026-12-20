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


private def divs_823 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 823, 975, 1053, 1755, 2025, 2469, 2925, 4115, 5265, 7407, 8775, 10699, 12345, 20575, 22221, 26325, 32097, 37035, 53495, 61725, 66663, 96291, 111105, 160485, 185175, 267475, 288873, 333315, 481455, 555525, 802425, 866619, 1444365, 1666575, 2407275, 4333095, 7221825]

private def chk_823 : Bool :=
  let pref := divs_823.take 7
  let rest := divs_823.drop 7
  strictlyInc divs_823 &&
  divs_823.all (fun d => 21665475 % d == 0 && decide (d < 21665475)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_823.sum = 21606061)

private lemma cov_823 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 21665475 ∧ d < 21665475) ∧ Covered D 12 21606049 := by
  have hchk : chk_823 = true := by decide +kernel
  unfold chk_823 at hchk
  set pref := divs_823.take 7 with hpref
  set rest := divs_823.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_823.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_823 := List.take_append_drop 7 divs_823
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs_823.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_823.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_823.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_823 {q : ℕ} (hq : q.Prime) (hmin : 825 ≤ q) : Nat.Coprime 21665475 q := by
  have heq : 21665475 = 3 ^ 4 * 5 ^ 2 * 13 * 823 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 823 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_823 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (823, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 825) ∧ ys.length = 4 →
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
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (823 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 827 ≤ q2 := by omega
  have hq3m : 829 ≤ q3 := by omega
  have hq4m : 831 ≤ q4 := by omega
  have gp : 823 ≤ 823 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 823) hep
  have g1 : 825 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 827 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 829 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 831 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 823 ^ 2 ≤ 823 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 823) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 823 ^ 2 * 825 * 827 * 829 * 831 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 823 ^ 2 * 825 * 827 * 829 * 831 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 825 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 ^ 2 * 827 * 829 * 831 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 ^ 2 * 827 * 829 * 831 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 827 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 * 827 ^ 2 * 829 * 831 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 * 827 ^ 2 * 829 * 831 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 829 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 * 827 * 829 ^ 2 * 831 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 * 827 * 829 ^ 2 * 831 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 831 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 * 827 * 829 * 831 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 823 * 825 * 827 * 829 * 831 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 823 = 21665475 by decide] at hn hweird hdef
  set m := 21665475 * q1 * q2 * q3
  set n := 21665475 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 81605 := by
    by_contra hnot
    have hq4g : 81606 ≤ q4 := by omega
    have hmul : 21665475 * 825 * 827 * 829 * 81606 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 21665475 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 21665475 * 825 * 827 * 829 * 81606 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 43271536 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (823, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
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
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 823 1 = 43271536 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 43271536 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (823, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 21665475 = 3 ^ 4 * 5 ^ 2 * 13 * 823 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 823 1 = 43271536 := by decide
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
    have h1 : 43271536 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 21665475).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 825 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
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
    have hm : (43271536 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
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
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 21665475 ≤ 21665475 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21665475 * q1 ≤ 21665475 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21665475 * q1 * q2 ≤ 21665475 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21665475 * q1 * q2 * q3 ≤ 21665475 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 21665475 ≤ 21665475 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21665475 * q1 ≤ 21665475 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21665475 * q1 * q2 ≤ 21665475 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21665475 * q1 * q2 * q3 ≤ 21665475 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 21665475 ≤ 21665475 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21665475 * q1 ≤ 21665475 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21665475 * q1 * q2 ≤ 21665475 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21665475 * q1 * q2 * q3 ≤ 21665475 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 21665475 ≤ 21665475 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 21665475 * q1 ≤ 21665475 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 21665475 * q1 * q2 ≤ 21665475 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 21665475 * q1 * q2 * q3 ≤ 21665475 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_823
    have c1 : q1.Coprime 21665475 := (cop_823 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (21665475 * q1) := (cop_823 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (21665475 * q1 * q2) := ((cop_823 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_823 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 21606049 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 81605 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (21606049 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 21606049 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 81605 by omega)) 12) (by norm_num)
      have h2 : 21606049 ≤ 21606049 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (21606049 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 21606049 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 81605 by omega)) 12) (by norm_num)
      have h2 : 21606049 ≤ 21606049 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (21606049 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 21606049 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 21606049 ≤ 21606049 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 21606049 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 21665475 ≤ 21606049 * (q4 + 1) := le_trans (by norm_num : 2 * 21665475 ≤ 21606049 * 825) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 21665475) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (21606049 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 21606049 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩


private def divs_853 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 853, 975, 1053, 1755, 2025, 2559, 2925, 4265, 5265, 7677, 8775, 11089, 12795, 21325, 23031, 26325, 33267, 38385, 55445, 63975, 69093, 99801, 115155, 166335, 191925, 277225, 299403, 345465, 499005, 575775, 831675, 898209, 1497015, 1727325, 2495025, 4491045, 7485075]

private def chk_853 : Bool :=
  let pref := divs_853.take 7
  let rest := divs_853.drop 7
  strictlyInc divs_853 &&
  divs_853.all (fun d => 22455225 % d == 0 && decide (d < 22455225)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_853.sum = 22391731)

private lemma cov_853 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 22455225 ∧ d < 22455225) ∧ Covered D 12 22391719 := by
  have hchk : chk_853 = true := by decide +kernel
  unfold chk_853 at hchk
  set pref := divs_853.take 7 with hpref
  set rest := divs_853.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_853.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_853 := List.take_append_drop 7 divs_853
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs_853.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_853.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_853.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_853 {q : ℕ} (hq : q.Prime) (hmin : 855 ≤ q) : Nat.Coprime 22455225 q := by
  have heq : 22455225 = 3 ^ 4 * 5 ^ 2 * 13 * 853 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 853 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_853 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (853, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 855) ∧ ys.length = 4 →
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
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (853 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 853 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 857 ≤ q2 := by omega
  have hq3m : 859 ≤ q3 := by omega
  have hq4m : 861 ≤ q4 := by omega
  have gp : 853 ≤ 853 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 853) hep
  have g1 : 855 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 857 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 859 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 861 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 853 ^ 2 ≤ 853 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 853) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 853 ^ 2 * 855 * 857 * 859 * 861 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 853 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 853 ^ 2 * 855 * 857 * 859 * 861 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 855 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 ^ 2 * 857 * 859 * 861 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 853 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 ^ 2 * 857 * 859 * 861 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 857 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 * 857 ^ 2 * 859 * 861 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 853 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 * 857 ^ 2 * 859 * 861 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 859 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 * 857 * 859 ^ 2 * 861 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 853 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 * 857 * 859 ^ 2 * 861 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 861 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 * 857 * 859 * 861 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 853 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 853 * 855 * 857 * 859 * 861 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 853 = 22455225 by decide] at hn hweird hdef
  set m := 22455225 * q1 * q2 * q3
  set n := 22455225 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 70752 := by
    by_contra hnot
    have hq4g : 70753 ≤ q4 := by omega
    have hmul : 22455225 * 855 * 857 * 859 * 70753 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 22455225 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 22455225 * 855 * 857 * 859 * 70753 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 44846956 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (853, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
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
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 853 1 = 44846956 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 44846956 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (853, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 22455225 = 3 ^ 4 * 5 ^ 2 * 13 * 853 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 853 1 = 44846956 := by decide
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
    have h1 : 44846956 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 22455225).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 855 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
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
    have hm : (44846956 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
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
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 22455225 ≤ 22455225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 22455225 * q1 ≤ 22455225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 22455225 * q1 * q2 ≤ 22455225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 22455225 * q1 * q2 * q3 ≤ 22455225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 22455225 ≤ 22455225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 22455225 * q1 ≤ 22455225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 22455225 * q1 * q2 ≤ 22455225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 22455225 * q1 * q2 * q3 ≤ 22455225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 22455225 ≤ 22455225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 22455225 * q1 ≤ 22455225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 22455225 * q1 * q2 ≤ 22455225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 22455225 * q1 * q2 * q3 ≤ 22455225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 22455225 ≤ 22455225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 22455225 * q1 ≤ 22455225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 22455225 * q1 * q2 ≤ 22455225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 22455225 * q1 * q2 * q3 ≤ 22455225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_853
    have c1 : q1.Coprime 22455225 := (cop_853 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (22455225 * q1) := (cop_853 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (22455225 * q1 * q2) := ((cop_853 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_853 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 22391719 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 70752 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (22391719 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 22391719 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 70752 by omega)) 12) (by norm_num)
      have h2 : 22391719 ≤ 22391719 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (22391719 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 22391719 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 70752 by omega)) 12) (by norm_num)
      have h2 : 22391719 ≤ 22391719 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (22391719 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 22391719 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 22391719 ≤ 22391719 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 22391719 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 22455225 ≤ 22391719 * (q4 + 1) := le_trans (by norm_num : 2 * 22455225 ≤ 22391719 * 855) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 22455225) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (22391719 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 22391719 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩


private def divs_937 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 937, 975, 1053, 1755, 2025, 2811, 2925, 4685, 5265, 8433, 8775, 12181, 14055, 23425, 25299, 26325, 36543, 42165, 60905, 70275, 75897, 109629, 126495, 182715, 210825, 304525, 328887, 379485, 548145, 632475, 913575, 986661, 1644435, 1897425, 2740725, 4933305, 8222175]

private def chk_937 : Bool :=
  let pref := divs_937.take 7
  let rest := divs_937.drop 7
  strictlyInc divs_937 &&
  divs_937.all (fun d => 24666525 % d == 0 && decide (d < 24666525)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_937.sum = 24591607)

private lemma cov_937 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 24666525 ∧ d < 24666525) ∧ Covered D 12 24591595 := by
  have hchk : chk_937 = true := by decide +kernel
  unfold chk_937 at hchk
  set pref := divs_937.take 7 with hpref
  set rest := divs_937.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_937.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_937 := List.take_append_drop 7 divs_937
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs_937.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_937.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_937.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_937 {q : ℕ} (hq : q.Prime) (hmin : 939 ≤ q) : Nat.Coprime 24666525 q := by
  have heq : 24666525 = 3 ^ 4 * 5 ^ 2 * 13 * 937 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 937 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_937 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (937, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 939) ∧ ys.length = 4 →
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
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (937 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 937 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 941 ≤ q2 := by omega
  have hq3m : 943 ≤ q3 := by omega
  have hq4m : 945 ≤ q4 := by omega
  have gp : 937 ≤ 937 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 937) hep
  have g1 : 939 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 941 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 943 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 945 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 937 ^ 2 ≤ 937 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 937) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 937 ^ 2 * 939 * 941 * 943 * 945 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 937 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 937 ^ 2 * 939 * 941 * 943 * 945 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 939 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 ^ 2 * 941 * 943 * 945 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 937 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 ^ 2 * 941 * 943 * 945 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 941 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 * 941 ^ 2 * 943 * 945 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 937 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 * 941 ^ 2 * 943 * 945 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 943 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 * 941 * 943 ^ 2 * 945 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 937 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 * 941 * 943 ^ 2 * 945 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 945 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 * 941 * 943 * 945 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 937 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 937 * 939 * 941 * 943 * 945 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 937 = 24666525 by decide] at hn hweird hdef
  set m := 24666525 * q1 * q2 * q3
  set n := 24666525 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 48654 := by
    by_contra hnot
    have hq4g : 48655 ≤ q4 := by omega
    have hmul : 24666525 * 939 * 941 * 943 * 48655 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 24666525 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 24666525 * 939 * 941 * 943 * 48655 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 49258132 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (937, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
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
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 937 1 = 49258132 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 49258132 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (937, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 24666525 = 3 ^ 4 * 5 ^ 2 * 13 * 937 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 937 1 = 49258132 := by decide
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
    have h1 : 49258132 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 24666525).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 939 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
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
    have hm : (49258132 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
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
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 24666525 ≤ 24666525 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 24666525 * q1 ≤ 24666525 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 24666525 * q1 * q2 ≤ 24666525 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 24666525 * q1 * q2 * q3 ≤ 24666525 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 24666525 ≤ 24666525 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 24666525 * q1 ≤ 24666525 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 24666525 * q1 * q2 ≤ 24666525 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 24666525 * q1 * q2 * q3 ≤ 24666525 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 24666525 ≤ 24666525 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 24666525 * q1 ≤ 24666525 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 24666525 * q1 * q2 ≤ 24666525 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 24666525 * q1 * q2 * q3 ≤ 24666525 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 24666525 ≤ 24666525 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 24666525 * q1 ≤ 24666525 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 24666525 * q1 * q2 ≤ 24666525 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 24666525 * q1 * q2 * q3 ≤ 24666525 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_937
    have c1 : q1.Coprime 24666525 := (cop_937 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (24666525 * q1) := (cop_937 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (24666525 * q1 * q2) := ((cop_937 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_937 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 24591595 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 48654 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (24591595 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 24591595 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 48654 by omega)) 12) (by norm_num)
      have h2 : 24591595 ≤ 24591595 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (24591595 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 24591595 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 48654 by omega)) 12) (by norm_num)
      have h2 : 24591595 ≤ 24591595 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (24591595 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 24591595 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 24591595 ≤ 24591595 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 24591595 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 24666525 ≤ 24591595 * (q4 + 1) := le_trans (by norm_num : 2 * 24666525 ≤ 24591595 * 939) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 24666525) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (24591595 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 24591595 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩

end Erdos470Leaf12

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3]
  exact ⟨Erdos470Leaf12.close_823, Erdos470Leaf12.close_853, Erdos470Leaf12.close_937⟩

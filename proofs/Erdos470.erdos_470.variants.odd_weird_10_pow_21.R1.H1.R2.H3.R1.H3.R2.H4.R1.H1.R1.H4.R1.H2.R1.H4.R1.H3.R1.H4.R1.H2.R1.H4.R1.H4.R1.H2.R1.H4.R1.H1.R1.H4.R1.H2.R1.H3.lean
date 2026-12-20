import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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


private def divs_1171 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1171, 1755, 2025, 2925, 3513, 5265, 5855, 8775, 10539, 15223, 17565, 26325, 29275, 31617, 45669, 52695, 76115, 87825, 94851, 137007, 158085, 228345, 263475, 380575, 411021, 474255, 685035, 790425, 1141725, 1233063, 2055105, 2371275, 3425175, 6165315, 10275525]

private def chk_1171 : Bool :=
  let pref := divs_1171.take 7
  let rest := divs_1171.drop 7
  strictlyInc divs_1171 &&
  divs_1171.all (fun d => 30826575 % d == 0 && decide (d < 30826575)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_1171.sum = 30719833)

private lemma cov_1171 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 30826575 ∧ d < 30826575) ∧ Covered D 12 30719821 := by
  have hchk : chk_1171 = true := by decide +kernel
  unfold chk_1171 at hchk
  set pref := divs_1171.take 7 with hpref
  set rest := divs_1171.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_1171.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_1171 := List.take_append_drop 7 divs_1171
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs_1171.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_1171.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_1171.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_1171 {q : ℕ} (hq : q.Prime) (hmin : 1173 ≤ q) : Nat.Coprime 30826575 q := by
  have heq : 30826575 = 3 ^ 4 * 5 ^ 2 * 13 * 1171 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 1171 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_1171 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (1171, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1173) ∧ ys.length = 4 →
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
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (1171 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 1175 ≤ q2 := by omega
  have hq3m : 1177 ≤ q3 := by omega
  have hq4m : 1179 ≤ q4 := by omega
  have gp : 1171 ≤ 1171 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1171) hep
  have g1 : 1173 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 1175 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 1177 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 1179 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 1171 ^ 2 ≤ 1171 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 1171) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ 2 * 1173 * 1175 * 1177 * 1179 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ 2 * 1173 * 1175 * 1177 * 1179 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 1173 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 ^ 2 * 1175 * 1177 * 1179 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 ^ 2 * 1175 * 1177 * 1179 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 1175 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 * 1175 ^ 2 * 1177 * 1179 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 * 1175 ^ 2 * 1177 * 1179 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 1177 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 * 1175 * 1177 ^ 2 * 1179 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 * 1175 * 1177 ^ 2 * 1179 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 1179 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 * 1175 * 1177 * 1179 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1171 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1171 * 1173 * 1175 * 1177 * 1179 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 1171 = 30826575 by decide] at hn hweird hdef
  set m := 30826575 * q1 * q2 * q3
  set n := 30826575 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 19996 := by
    by_contra hnot
    have hq4g : 19997 ≤ q4 := by omega
    have hmul : 30826575 * 1173 * 1175 * 1177 * 19997 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 30826575 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 30826575 * 1173 * 1175 * 1177 * 19997 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 61546408 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (1171, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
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
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 1171 1 = 61546408 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 61546408 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (1171, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 30826575 = 3 ^ 4 * 5 ^ 2 * 13 * 1171 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 1171 1 = 61546408 := by decide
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
    have h1 : 61546408 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 30826575).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 1173 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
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
    have hm : (61546408 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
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
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 30826575 ≤ 30826575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 30826575 * q1 ≤ 30826575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 30826575 * q1 * q2 ≤ 30826575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 30826575 * q1 * q2 * q3 ≤ 30826575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 30826575 ≤ 30826575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 30826575 * q1 ≤ 30826575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 30826575 * q1 * q2 ≤ 30826575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 30826575 * q1 * q2 * q3 ≤ 30826575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 30826575 ≤ 30826575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 30826575 * q1 ≤ 30826575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 30826575 * q1 * q2 ≤ 30826575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 30826575 * q1 * q2 * q3 ≤ 30826575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 30826575 ≤ 30826575 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 30826575 * q1 ≤ 30826575 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 30826575 * q1 * q2 ≤ 30826575 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 30826575 * q1 * q2 * q3 ≤ 30826575 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_1171
    have c1 : q1.Coprime 30826575 := (cop_1171 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (30826575 * q1) := (cop_1171 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (30826575 * q1 * q2) := ((cop_1171 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_1171 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 30719821 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 19996 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (30719821 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 30719821 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 19996 by omega)) 12) (by norm_num)
      have h2 : 30719821 ≤ 30719821 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (30719821 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 30719821 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 19996 by omega)) 12) (by norm_num)
      have h2 : 30719821 ≤ 30719821 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (30719821 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 30719821 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 30719821 ≤ 30719821 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 30719821 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 30826575 ≤ 30719821 * (q4 + 1) := le_trans (by norm_num : 2 * 30826575 ≤ 30719821 * 1173) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 30826575) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (30719821 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 30719821 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩


private def divs_1201 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1201, 1755, 2025, 2925, 3603, 5265, 6005, 8775, 10809, 15613, 18015, 26325, 30025, 32427, 46839, 54045, 78065, 90075, 97281, 140517, 162135, 234195, 270225, 390325, 421551, 486405, 702585, 810675, 1170975, 1264653, 2107755, 2432025, 3512925, 6323265, 10538775]

private def chk_1201 : Bool :=
  let pref := divs_1201.take 7
  let rest := divs_1201.drop 7
  strictlyInc divs_1201 &&
  divs_1201.all (fun d => 31616325 % d == 0 && decide (d < 31616325)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_1201.sum = 31505503)

private lemma cov_1201 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 31616325 ∧ d < 31616325) ∧ Covered D 12 31505491 := by
  have hchk : chk_1201 = true := by decide +kernel
  unfold chk_1201 at hchk
  set pref := divs_1201.take 7 with hpref
  set rest := divs_1201.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_1201.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_1201 := List.take_append_drop 7 divs_1201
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs_1201.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_1201.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_1201.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_1201 {q : ℕ} (hq : q.Prime) (hmin : 1203 ≤ q) : Nat.Coprime 31616325 q := by
  have heq : 31616325 = 3 ^ 4 * 5 ^ 2 * 13 * 1201 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 1201 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_1201 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (1201, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1203) ∧ ys.length = 4 →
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
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (1201 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 1205 ≤ q2 := by omega
  have hq3m : 1207 ≤ q3 := by omega
  have hq4m : 1209 ≤ q4 := by omega
  have gp : 1201 ≤ 1201 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1201) hep
  have g1 : 1203 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 1205 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 1207 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 1209 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 1201 ^ 2 ≤ 1201 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 1201) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ 2 * 1203 * 1205 * 1207 * 1209 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ 2 * 1203 * 1205 * 1207 * 1209 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 1203 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 ^ 2 * 1205 * 1207 * 1209 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 ^ 2 * 1205 * 1207 * 1209 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 1205 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 * 1205 ^ 2 * 1207 * 1209 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 * 1205 ^ 2 * 1207 * 1209 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 1207 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 * 1205 * 1207 ^ 2 * 1209 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 * 1205 * 1207 ^ 2 * 1209 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 1209 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 * 1205 * 1207 * 1209 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1201 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1201 * 1203 * 1205 * 1207 * 1209 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 1201 = 31616325 by decide] at hn hweird hdef
  set m := 31616325 * q1 * q2 * q3
  set n := 31616325 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 18077 := by
    by_contra hnot
    have hq4g : 18078 ≤ q4 := by omega
    have hmul : 31616325 * 1203 * 1205 * 1207 * 18078 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 31616325 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 31616325 * 1203 * 1205 * 1207 * 18078 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 63121828 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (1201, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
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
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 1201 1 = 63121828 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 63121828 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (1201, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 31616325 = 3 ^ 4 * 5 ^ 2 * 13 * 1201 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 1201 1 = 63121828 := by decide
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
    have h1 : 63121828 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 31616325).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 1203 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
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
    have hm : (63121828 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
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
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 31616325 ≤ 31616325 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31616325 * q1 ≤ 31616325 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31616325 * q1 * q2 ≤ 31616325 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31616325 * q1 * q2 * q3 ≤ 31616325 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 31616325 ≤ 31616325 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31616325 * q1 ≤ 31616325 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31616325 * q1 * q2 ≤ 31616325 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31616325 * q1 * q2 * q3 ≤ 31616325 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 31616325 ≤ 31616325 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31616325 * q1 ≤ 31616325 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31616325 * q1 * q2 ≤ 31616325 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31616325 * q1 * q2 * q3 ≤ 31616325 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 31616325 ≤ 31616325 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31616325 * q1 ≤ 31616325 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31616325 * q1 * q2 ≤ 31616325 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31616325 * q1 * q2 * q3 ≤ 31616325 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_1201
    have c1 : q1.Coprime 31616325 := (cop_1201 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (31616325 * q1) := (cop_1201 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (31616325 * q1 * q2) := ((cop_1201 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_1201 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 31505491 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 18077 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (31505491 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 31505491 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 18077 by omega)) 12) (by norm_num)
      have h2 : 31505491 ≤ 31505491 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (31505491 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 31505491 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 18077 by omega)) 12) (by norm_num)
      have h2 : 31505491 ≤ 31505491 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (31505491 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 31505491 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 31505491 ≤ 31505491 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 31505491 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 31616325 ≤ 31505491 * (q4 + 1) := le_trans (by norm_num : 2 * 31616325 ≤ 31505491 * 1203) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 31616325) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (31505491 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 31505491 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩


private def divs_1213 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1213, 1755, 2025, 2925, 3639, 5265, 6065, 8775, 10917, 15769, 18195, 26325, 30325, 32751, 47307, 54585, 78845, 90975, 98253, 141921, 163755, 236535, 272925, 394225, 425763, 491265, 709605, 818775, 1182675, 1277289, 2128815, 2456325, 3548025, 6386445, 10644075]

private def chk_1213 : Bool :=
  let pref := divs_1213.take 7
  let rest := divs_1213.drop 7
  strictlyInc divs_1213 &&
  divs_1213.all (fun d => 31932225 % d == 0 && decide (d < 31932225)) &&
  decide (12 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 12 (pref.sum - 12) &&
  checkGreedy 12 pref.sum rest &&
  decide (divs_1213.sum = 31819771)

private lemma cov_1213 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 31932225 ∧ d < 31932225) ∧ Covered D 12 31819759 := by
  have hchk : chk_1213 = true := by decide +kernel
  unfold chk_1213 at hchk
  set pref := divs_1213.take 7 with hpref
  set rest := divs_1213.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_1213.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_1213 := List.take_append_drop 7 divs_1213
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs_1213.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_1213.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_1213.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_1213 {q : ℕ} (hq : q.Prime) (hmin : 1215 ≤ q) : Nat.Coprime 31932225 q := by
  have heq : 31932225 = 3 ^ 4 * 5 ^ 2 * 13 * 1213 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc13 : Nat.Coprime 13 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hcp : Nat.Coprime 1213 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc5.mul_left (hc13.mul_left hcp))

private lemma close_1213 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (1213, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1215) ∧ ys.length = 4 →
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
  have hnorm : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (1213 ^ ep * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)))))) =
      3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
  rw [hnorm] at hn hweird hdef
  have hq2m : 1217 ≤ q2 := by omega
  have hq3m : 1219 ≤ q3 := by omega
  have hq4m : 1221 ≤ q4 := by omega
  have gp : 1213 ≤ 1213 ^ ep := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1213) hep
  have g1 : 1215 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) hf1)
  have g2 : 1217 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q2) hf2)
  have g3 : 1219 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q3) hf3)
  have g4 : 1221 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 0 < q4) hf4)
  have hep_eq : ep = 1 := by
    by_contra hnot
    have h2ep : 2 ≤ ep := by omega
    have hsq : 1213 ^ 2 ≤ 1213 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 1213) h2ep
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ 2 * 1215 * 1217 * 1219 * 1221 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ 2 * 1215 * 1217 * 1219 * 1221 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hsq : 1215 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega : 0 < q1) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 ^ 2 * 1217 * 1219 * 1221 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 ^ 2 * 1217 * 1219 * 1221 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hsq : 1217 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega : 0 < q2) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 * 1217 ^ 2 * 1219 * 1221 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 * 1217 ^ 2 * 1219 * 1221 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hsq : 1219 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega : 0 < q3) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 * 1217 * 1219 ^ 2 * 1221 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 * 1217 * 1219 ^ 2 * 1221 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  have hf4_eq : f4 = 1 := by
    by_contra hnot
    have hsq : 1221 ^ 2 ≤ q4 ^ f4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega : 0 < q4) (by omega))
    have hm : 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 * 1217 * 1219 * 1221 ^ 2 ≤
        3 ^ 4 * 5 ^ 2 * 13 * 1213 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
    have hb : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1213 * 1215 * 1217 * 1219 * 1221 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hb hm) hn
  subst hep_eq hf1_eq hf2_eq hf3_eq hf4_eq
  simp only [pow_one] at hn hweird hdef
  rw [show 3 ^ 4 * 5 ^ 2 * 13 * 1213 = 31932225 by decide] at hn hweird hdef
  set m := 31932225 * q1 * q2 * q3
  set n := 31932225 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 17374 := by
    by_contra hnot
    have hq4g : 17375 ≤ q4 := by omega
    have hmul : 31932225 * 1215 * 1217 * 1219 * 17375 ≤ n := by dsimp [n]; refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 31932225 hq1_lo) hq2m) hq3m) hq4g
    have hbig : 10 ^ 21 ≤ 31932225 * 1215 * 1217 * 1219 * 17375 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = 63751996 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (1213, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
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
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 1213 1 = 63751996 := by decide
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 63751996 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (1213, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (a, b) => a ^ b).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
      rw [show 31932225 = 3 ^ 4 * 5 ^ 2 * 13 * 1213 by decide]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 1213 1 = 63751996 := by decide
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
    have h1 : 63751996 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hn_odd : Odd n := by
    dsimp [n]; exact ((((by decide : Odd 31932225).mul ho1).mul ho2).mul ho3).mul ho4
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨t, ht⟩ := h4_sig
    obtain ⟨u, hu⟩ := hn_odd
    omega
  have h3_n : 3 ∣ n := by
    dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have hq_not3 : ∀ q : ℕ, q.Prime → 1215 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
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
    have hm : (63751996 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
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
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 31932225 ≤ 31932225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31932225 * q1 ≤ 31932225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31932225 * q1 * q2 ≤ 31932225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31932225 * q1 * q2 * q3 ≤ 31932225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h5n : 5 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h5n, by dsimp [n]; have h1m : 31932225 ≤ 31932225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31932225 * q1 ≤ 31932225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31932225 * q1 * q2 ≤ 31932225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31932225 * q1 * q2 * q3 ≤ 31932225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 9}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by dsimp [n]; have h1m : 31932225 ≤ 31932225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31932225 * q1 ≤ 31932225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31932225 * q1 * q2 ≤ 31932225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31932225 * q1 * q2 * q3 ≤ 31932225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
      · have h9n : 9 ∣ n := by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        exact Nat.mem_properDivisors.mpr ⟨h9n, by dsimp [n]; have h1m : 31932225 ≤ 31932225 * q1 := Nat.le_mul_of_pos_right _ hq1_p.pos; have h2m : 31932225 * q1 ≤ 31932225 * q1 * q2 := Nat.le_mul_of_pos_right _ hq2_p.pos; have h3m : 31932225 * q1 * q2 ≤ 31932225 * q1 * q2 * q3 := Nat.le_mul_of_pos_right _ hq3_p.pos; have h4m : 31932225 * q1 * q2 * q3 ≤ 31932225 * q1 * q2 * q3 * q4 := Nat.le_mul_of_pos_right _ hq4_p.pos; omega⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; omega
  · obtain ⟨D, hD, hcov0⟩ := cov_1213
    have c1 : q1.Coprime 31932225 := (cop_1213 hq1_p hq1_lo).symm
    have c2 : q2.Coprime (31932225 * q1) := (cop_1213 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
    have c3 : q3.Coprime (31932225 * q1 * q2) := ((cop_1213 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
    have c4 : q4.Coprime m := (((cop_1213 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step12 hD (by omega) c1 31819759 hcov0 (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q1 ≤ 17374 by omega)) 12) (by norm_num))
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step12 hP1 (by omega) c2 (31819759 * (q1 + 1)) hcov1 (by
      have h1 : 12 * q2 + 12 ≤ 31819759 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q2 ≤ 17374 by omega)) 12) (by norm_num)
      have h2 : 31819759 ≤ 31819759 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step12 hP2 (by omega) c3 (31819759 * (q1 + 1) * (q2 + 1)) hcov2 (by
      have h1 : 12 * q3 + 12 ≤ 31819759 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (show q3 ≤ 17374 by omega)) 12) (by norm_num)
      have h2 : 31819759 ≤ 31819759 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step12 hP3 (by omega) c4 (31819759 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 (by
      have h1 : 12 * q4 + 12 ≤ 31819759 + 1 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hq4_le) 12) (by norm_num)
      have h2 : 31819759 ≤ 31819759 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans h1 (Nat.add_le_add_right h2 1))
    have he_le : e ≤ 31819759 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by repeat first | apply Nat.mul_le_mul | omega
      have hc : 2 * 31932225 ≤ 31819759 * (q4 + 1) := le_trans (by norm_num : 2 * 31932225 ≤ 31819759 * 1215) (Nat.mul_le_mul_left _ (by omega))
      calc e ≤ 2 * m := le_of_lt he_lt
        _ = (2 * 31932225) * (q1 * q2 * q3) := by dsimp [m]; ring
        _ ≤ (31819759 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
        _ = 31819759 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he12 he_le
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have hxn := hP4 x (ht_sub hx)
    rw [Nat.mem_properDivisors]
    exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩

end Erdos470Leaf12

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3]
  exact ⟨Erdos470Leaf12.close_1171, Erdos470Leaf12.close_1201, Erdos470Leaf12.close_1213⟩

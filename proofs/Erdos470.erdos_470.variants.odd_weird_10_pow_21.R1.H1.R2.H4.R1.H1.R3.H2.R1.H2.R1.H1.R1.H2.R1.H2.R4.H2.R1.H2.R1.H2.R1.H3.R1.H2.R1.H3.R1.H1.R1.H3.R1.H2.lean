import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1


namespace Erdos470Step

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

private def baseM : ℕ := 113591595
private def sigBaseM : ℕ := 227082240

private def baseDivs : List ℕ :=
  let all := [3, 5, 13, 19, 23, 31, 43].foldl
    (fun acc p => acc.flatMap fun x => [x, x * p]) [1]
  insSort (all.filter (· < baseM))

private def checkBaseM : Bool :=
  let pref := baseDivs.take 8
  let rest := baseDivs.drop 8
  strictlyInc baseDivs &&
  baseDivs.all (fun d => baseM % d == 0 && decide (d < baseM)) &&
  decide (31 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 31 (pref.sum - 31) &&
  checkGreedy 31 pref.sum rest &&
  decide (baseDivs.sum = 113490645)

private lemma base_covered :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ baseM ∧ d < baseM) ∧ Covered D 31 113490614 := by
  have hchk : checkBaseM = true := by decide +kernel
  unfold checkBaseM at hchk
  set pref := baseDivs.take 8 with hpref
  set rest := baseDivs.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : baseDivs.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = baseDivs := List.take_append_drop 8 baseDivs
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 31 (pref.sum - 31) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 31 (pref.sum + rest.sum - 31) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = baseDivs.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = baseDivs.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨baseDivs.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩


private def C0 : ℕ := 7569408
private def D0 : ℕ := 7572773

private def wheelOk (A B q2 : ℕ) : Bool :=
  (q2 % 3 == 0) || (q2 % 5 == 0) || (q2 % 7 == 0) || (q2 % 11 == 0) || (q2 % 13 == 0) ||
    ((B * q2 + B - 1) % (A * q2 - B) != 0)

private lemma wheelOk_sound {A B q2 : ℕ} (hq2 : q2.Prime) (h14 : 14 ≤ q2)
    (h : wheelOk A B q2 = true) : (B * q2 + B - 1) % (A * q2 - B) ≠ 0 := by
  have ndvd : ∀ d : ℕ, 2 ≤ d → d < q2 → q2 % d ≠ 0 := by
    intro d hd hlt hm
    rcases hq2.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with rfl | rfl <;> omega
  have h3 := ndvd 3 (by decide) (by omega)
  have h5 := ndvd 5 (by decide) (by omega)
  have h7 := ndvd 7 (by decide) (by omega)
  have h11 := ndvd 11 (by decide) (by omega)
  have h13 := ndvd 13 (by decide) (by omega)
  unfold wheelOk at h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  tauto

private def checkOddWheel (A B : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | q2, n + 1 => wheelOk A B q2 && checkOddWheel A B (q2 + 2) n

private lemma checkOddWheel_sound {A B : ℕ} : ∀ {q2 n : ℕ},
    checkOddWheel A B q2 n = true →
    ∀ x, q2 ≤ x → x < q2 + 2 * n → x % 2 = q2 % 2 → x.Prime → 14 ≤ x →
      (B * x + B - 1) % (A * x - B) ≠ 0
  | _, 0, _, x, h1, h2, _, _, _ => by omega
  | q2, n + 1, hchk, x, hlo, hhi, hpar, hxp, hx14 => by
    simp only [checkOddWheel, Bool.and_eq_true] at hchk
    by_cases heq : x = q2
    · subst heq
      exact wheelOk_sound hxp hx14 hchk.1
    · exact checkOddWheel_sound hchk.2 x (by omega) (by omega) (by omega) hxp hx14

private def checkQ2Seg (q1 lo len : ℕ) : Bool :=
  let A := 3365 * q1 - C0
  let B := C0 * (q1 + 1)
  checkOddWheel A B lo len

private lemma checkQ2Seg_sound {q1 lo len x : ℕ}
    (hchk : checkQ2Seg q1 lo len = true)
    (hlo : lo ≤ x) (hhi : x < lo + 2 * len) (hpar : x % 2 = lo % 2)
    (hxp : x.Prime) (hx14 : 14 ≤ x) :
    let A := 3365 * q1 - C0
    let B := C0 * (q1 + 1)
    (B * x + B - 1) % (A * x - B) ≠ 0 := by
  exact checkOddWheel_sound hchk x hlo hhi hpar hxp hx14

private lemma no_e30_of_seg (q1 lo hi : ℕ) (hlo_odd : lo % 2 = 1)
    (hlo_le : lo ≤ (C0 * (q1 + 1)) / (3365 * q1 - C0) + 1)
    (hhi_ge : (2 * (C0 * (q1 + 1))) / (3365 * q1 - C0) ≤ hi)
    (hq1_lo : 2475 ≤ q1)
    (hchk : ∀ x, lo ≤ x → x ≤ hi → Odd x → x.Prime →
      (C0 * (q1 + 1) * x + C0 * (q1 + 1) - 1) % ((3365 * q1 - C0) * x - C0 * (q1 + 1)) ≠ 0)
    {q2 q3 : ℕ} (hq2 : q2.Prime) (ho2 : Odd q2) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (heq : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3 = 1) : False := by
  have hsum_eq : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) = D0 * q1 * q2 * q3 + 1 := by omega
  have h3365 : C0 < 3365 * q1 := by dsimp [C0]; omega
  set A := 3365 * q1 - C0
  set B := C0 * (q1 + 1)
  have hposA : 0 < A := by omega
  have hposB : 0 < B := by dsimp [B, C0]; positivity
  have hz : (C0 : ℤ) * (q1 + 1) * (q2 + 1) * (q3 + 1) = (D0 : ℤ) * q1 * q2 * q3 + 1 := by
    exact_mod_cast hsum_eq
  have hdz : (D0 : ℤ) = (C0 : ℤ) + 3365 := by decide
  rw [hdz] at hz
  have hident : (((3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1)) * q3) -
      (C0 * (q1 + 1) * q2 + C0 * (q1 + 1) - 1) =
      ((C0 : ℤ) + 3365) * q1 * q2 * q3 + 1 - C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
  have hzeq : ((3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1)) * q3 =
      C0 * (q1 + 1) * q2 + C0 * (q1 + 1) - 1 := by linarith
  have hBA : B < A * q2 := by
    by_contra hnot
    have hle : (A : ℤ) * q2 ≤ B := by exact_mod_cast Nat.le_of_not_lt hnot
    have hAz : (A : ℤ) = 3365 * q1 - C0 := by dsimp [A]; omega
    have hBz : (B : ℤ) = C0 * (q1 + 1) := by simp [B]
    have hq3_nn : (0 : ℤ) ≤ q3 := Int.natCast_nonneg q3
    have hcoeff : (3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1) ≤ 0 := by
      rw [← hAz, ← hBz]; linarith
    have hnonpos : ((3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1)) * q3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff hq3_nn
    have hpos_rhs : (0 : ℤ) < C0 * (q1 + 1) * q2 + C0 * (q1 + 1) - 1 := by
      have hC0z : (1 : ℤ) < C0 := by norm_num [C0]
      have hq1p : (1 : ℤ) ≤ (q1 : ℤ) + 1 := by linarith [Int.natCast_nonneg q1]
      have h1 : (C0 : ℤ) ≤ C0 * ((q1 : ℤ) + 1) := le_mul_of_one_le_right (by linarith) hq1p
      have h2 : (0 : ℤ) ≤ C0 * ((q1 : ℤ) + 1) * q2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Int.natCast_nonneg q2)
      linarith
    linarith
  have hmul : (A * q2 - B) * q3 = B * q2 + B - 1 := by
    zify [h3365.le, hBA.le, show 1 ≤ B * q2 + B by omega]
    dsimp [A, B]
    zify [h3365.le]
    exact hzeq
  have hmod0 : (B * q2 + B - 1) % (A * q2 - B) = 0 := by
    rw [← hmul, Nat.mul_mod_right]
  have hdiv_le : B / A + 1 ≤ q2 := by
    have hdiv : B / A * A ≤ B := Nat.div_mul_le_self B A
    have hlt : B / A * A < q2 * A := by rw [Nat.mul_comm q2 A]; omega
    have hlt2 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hB_lt : B * q2 + B - 1 < B * (q2 + 2) := by
    have h2 : B * (q2 + 2) = B * q2 + 2 * B := by ring
    omega
  have hAB2 : A * q2 < 2 * B := by
    have hlt1 : (A * q2 - B) * (q2 + 2) ≤ (A * q2 - B) * q3 :=
      Nat.mul_le_mul_left _ h23
    have hlt3 : (A * q2 - B) * (q2 + 2) < B * (q2 + 2) := by omega
    have hlt4 := Nat.lt_of_mul_lt_mul_right hlt3
    omega
  have hq2_hiA : q2 ≤ (2 * B) / A := by
    have hle5 : q2 * A ≤ 2 * B := by rw [Nat.mul_comm q2 A]; omega
    exact (Nat.le_div_iff_mul_le hposA).mpr hle5
  exact hchk q2 (le_trans hlo_le hdiv_le) (le_trans hq2_hiA hhi_ge) ho2 hq2 hmod0

private lemma chk_2531_0 : checkQ2Seg 2531 20229 1000 = true := by decide +kernel
private lemma chk_2531_1 : checkQ2Seg 2531 22229 1000 = true := by decide +kernel
private lemma chk_2531_2 : checkQ2Seg 2531 24229 1000 = true := by decide +kernel
private lemma chk_2531_3 : checkQ2Seg 2531 26229 1000 = true := by decide +kernel
private lemma chk_2531_4 : checkQ2Seg 2531 28229 1000 = true := by decide +kernel
private lemma chk_2531_5 : checkQ2Seg 2531 30229 1000 = true := by decide +kernel
private lemma chk_2531_6 : checkQ2Seg 2531 32229 1000 = true := by decide +kernel
private lemma chk_2531_7 : checkQ2Seg 2531 34229 1000 = true := by decide +kernel
private lemma chk_2531_8 : checkQ2Seg 2531 36229 1000 = true := by decide +kernel
private lemma chk_2531_9 : checkQ2Seg 2531 38229 1000 = true := by decide +kernel
private lemma chk_2531_10 : checkQ2Seg 2531 40229 116 = true := by decide +kernel
private lemma no_e30_q1_2531 {q2 q3 : ℕ} (hq2 : q2.Prime) (ho2 : Odd q2) (h12 : 2531 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (heq : C0 * (2531 + 1) * (q2 + 1) * (q3 + 1) - D0 * 2531 * q2 * q3 = 1) : False := by
  refine no_e30_of_seg 2531 20229 40459 (by decide) (by decide) (by decide) (by decide) ?_ hq2 ho2 h12 h23 heq
  intro x hxlo hxhi ho hxp
  by_cases h0 : x < 22229
  · exact checkQ2Seg_sound chk_2531_0 (by omega) h0 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h1 : x < 24229
  · exact checkQ2Seg_sound chk_2531_1 (by omega) h1 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h2 : x < 26229
  · exact checkQ2Seg_sound chk_2531_2 (by omega) h2 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h3 : x < 28229
  · exact checkQ2Seg_sound chk_2531_3 (by omega) h3 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h4 : x < 30229
  · exact checkQ2Seg_sound chk_2531_4 (by omega) h4 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h5 : x < 32229
  · exact checkQ2Seg_sound chk_2531_5 (by omega) h5 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h6 : x < 34229
  · exact checkQ2Seg_sound chk_2531_6 (by omega) h6 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h7 : x < 36229
  · exact checkQ2Seg_sound chk_2531_7 (by omega) h7 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h8 : x < 38229
  · exact checkQ2Seg_sound chk_2531_8 (by omega) h8 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h9 : x < 40229
  · exact checkQ2Seg_sound chk_2531_9 (by omega) h9 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h10 : x < 40461
  · exact checkQ2Seg_sound chk_2531_10 (by omega) h10 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  omega

private lemma chk_2687_0 : checkQ2Seg 2687 13819 1000 = true := by decide +kernel
private lemma chk_2687_1 : checkQ2Seg 2687 15819 1000 = true := by decide +kernel
private lemma chk_2687_2 : checkQ2Seg 2687 17819 1000 = true := by decide +kernel
private lemma chk_2687_3 : checkQ2Seg 2687 19819 1000 = true := by decide +kernel
private lemma chk_2687_4 : checkQ2Seg 2687 21819 1000 = true := by decide +kernel
private lemma chk_2687_5 : checkQ2Seg 2687 23819 1000 = true := by decide +kernel
private lemma chk_2687_6 : checkQ2Seg 2687 25819 910 = true := by decide +kernel
private lemma no_e30_q1_2687 {q2 q3 : ℕ} (hq2 : q2.Prime) (ho2 : Odd q2) (h12 : 2687 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (heq : C0 * (2687 + 1) * (q2 + 1) * (q3 + 1) - D0 * 2687 * q2 * q3 = 1) : False := by
  refine no_e30_of_seg 2687 13819 27638 (by decide) (by decide) (by decide) (by decide) ?_ hq2 ho2 h12 h23 heq
  intro x hxlo hxhi ho hxp
  by_cases h0 : x < 15819
  · exact checkQ2Seg_sound chk_2687_0 (by omega) h0 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h1 : x < 17819
  · exact checkQ2Seg_sound chk_2687_1 (by omega) h1 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h2 : x < 19819
  · exact checkQ2Seg_sound chk_2687_2 (by omega) h2 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h3 : x < 21819
  · exact checkQ2Seg_sound chk_2687_3 (by omega) h3 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h4 : x < 23819
  · exact checkQ2Seg_sound chk_2687_4 (by omega) h4 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h5 : x < 25819
  · exact checkQ2Seg_sound chk_2687_5 (by omega) h5 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h6 : x < 27639
  · exact checkQ2Seg_sound chk_2687_6 (by omega) h6 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  omega

private lemma chk_2693_0 : checkQ2Seg 2693 13663 1000 = true := by decide +kernel
private lemma chk_2693_1 : checkQ2Seg 2693 15663 1000 = true := by decide +kernel
private lemma chk_2693_2 : checkQ2Seg 2693 17663 1000 = true := by decide +kernel
private lemma chk_2693_3 : checkQ2Seg 2693 19663 1000 = true := by decide +kernel
private lemma chk_2693_4 : checkQ2Seg 2693 21663 1000 = true := by decide +kernel
private lemma chk_2693_5 : checkQ2Seg 2693 23663 1000 = true := by decide +kernel
private lemma chk_2693_6 : checkQ2Seg 2693 25663 832 = true := by decide +kernel
private lemma no_e30_q1_2693 {q2 q3 : ℕ} (hq2 : q2.Prime) (ho2 : Odd q2) (h12 : 2693 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (heq : C0 * (2693 + 1) * (q2 + 1) * (q3 + 1) - D0 * 2693 * q2 * q3 = 1) : False := by
  refine no_e30_of_seg 2693 13663 27325 (by decide) (by decide) (by decide) (by decide) ?_ hq2 ho2 h12 h23 heq
  intro x hxlo hxhi ho hxp
  by_cases h0 : x < 15663
  · exact checkQ2Seg_sound chk_2693_0 (by omega) h0 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h1 : x < 17663
  · exact checkQ2Seg_sound chk_2693_1 (by omega) h1 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h2 : x < 19663
  · exact checkQ2Seg_sound chk_2693_2 (by omega) h2 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h3 : x < 21663
  · exact checkQ2Seg_sound chk_2693_3 (by omega) h3 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h4 : x < 23663
  · exact checkQ2Seg_sound chk_2693_4 (by omega) h4 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h5 : x < 25663
  · exact checkQ2Seg_sound chk_2693_5 (by omega) h5 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h6 : x < 27327
  · exact checkQ2Seg_sound chk_2693_6 (by omega) h6 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  omega

private lemma chk_2699_0 : checkQ2Seg 2699 13511 1000 = true := by decide +kernel
private lemma chk_2699_1 : checkQ2Seg 2699 15511 1000 = true := by decide +kernel
private lemma chk_2699_2 : checkQ2Seg 2699 17511 1000 = true := by decide +kernel
private lemma chk_2699_3 : checkQ2Seg 2699 19511 1000 = true := by decide +kernel
private lemma chk_2699_4 : checkQ2Seg 2699 21511 1000 = true := by decide +kernel
private lemma chk_2699_5 : checkQ2Seg 2699 23511 1000 = true := by decide +kernel
private lemma chk_2699_6 : checkQ2Seg 2699 25511 755 = true := by decide +kernel
private lemma no_e30_q1_2699 {q2 q3 : ℕ} (hq2 : q2.Prime) (ho2 : Odd q2) (h12 : 2699 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (heq : C0 * (2699 + 1) * (q2 + 1) * (q3 + 1) - D0 * 2699 * q2 * q3 = 1) : False := by
  refine no_e30_of_seg 2699 13511 27020 (by decide) (by decide) (by decide) (by decide) ?_ hq2 ho2 h12 h23 heq
  intro x hxlo hxhi ho hxp
  by_cases h0 : x < 15511
  · exact checkQ2Seg_sound chk_2699_0 (by omega) h0 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h1 : x < 17511
  · exact checkQ2Seg_sound chk_2699_1 (by omega) h1 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h2 : x < 19511
  · exact checkQ2Seg_sound chk_2699_2 (by omega) h2 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h3 : x < 21511
  · exact checkQ2Seg_sound chk_2699_3 (by omega) h3 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h4 : x < 23511
  · exact checkQ2Seg_sound chk_2699_4 (by omega) h4 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h5 : x < 25511
  · exact checkQ2Seg_sound chk_2699_5 (by omega) h5 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  by_cases h6 : x < 27021
  · exact checkQ2Seg_sound chk_2699_6 (by omega) h6 (by rcases ho with ⟨k, rfl⟩; omega) hxp (by omega)
  omega

private lemma coprime_baseM {q : ℕ} (hq : q.Prime) (h44 : 44 ≤ q) :
    Nat.Coprime baseM q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  rw [show baseM = 3 * 5 * 13 * 19 * 23 * 31 * 43 by decide] at hdvd
  have h1 : q ∣ 3 ∨ q ∣ 5 ∨ q ∣ 13 ∨ q ∣ 19 ∨ q ∣ 23 ∨ q ∣ 31 ∨ q ∣ 43 := by
    simp only [hq.dvd_mul] at hdvd
    tauto
  rcases h1 with h | h | h | h | h | h | h <;>
    exact absurd (Nat.le_of_dvd (by decide) h) (by omega)

private lemma covered_scale_step {D P : Finset ℕ} {M : List ℕ} {qprod hi sb : ℕ}
    (hD_dvd : ∀ d ∈ D, d ∣ baseM ∧ d < baseM)
    (hcop : Nat.Coprime baseM qprod)
    (hP_mem : ∀ x ∈ P, ∃ k ∈ M, k ∣ qprod ∧ ∃ d ∈ D, x = k * d)
    (hcovP : Covered P 31 hi)
    (hcovD : Covered D 31 sb) (hsb : 31 ≤ sb) (m : ℕ)
    (hm2 : 2 ≤ m) (hm_dvd : m ∣ qprod) (hm_not : m ∉ M)
    (hstep : 31 * m + 31 ≤ hi + 1) :
    ∃ P' : Finset ℕ,
      (∀ x ∈ P', ∃ k ∈ m :: M, k ∣ qprod ∧ ∃ d ∈ D, x = k * d) ∧
      Covered P' 31 (hi + m * sb) := by
  have hdisj : Disjoint P (D.image (m * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxE
    obtain ⟨k, hkM, hkdvd, d1, hd1, rfl⟩ := hP_mem x hxP
    obtain ⟨d2, hd2, heq⟩ := Finset.mem_image.mp hxE
    have hkm : k ≠ m := fun h => hm_not (h ▸ hkM)
    have hc1 : Nat.Coprime d1 m := (hcop.coprime_dvd_left (hD_dvd d1 hd1).1).coprime_dvd_right hm_dvd
    have hc2 : Nat.Coprime d2 k := (hcop.coprime_dvd_left (hD_dvd d2 hd2).1).coprime_dvd_right hkdvd
    have hk_m : k ∣ m := hc2.symm.dvd_of_dvd_mul_left ⟨d1, by linarith⟩
    have hm_k : m ∣ k := hc1.symm.dvd_of_dvd_mul_left ⟨d2, by linarith⟩
    exact hkm (Nat.dvd_antisymm hk_m hm_k)
  refine ⟨P ∪ D.image (m * ·), ?_, covered_mul_step hm2 hdisj hcovP hcovD hsb hstep⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxP | hxE
  · obtain ⟨k, hkM, hkdvd, d, hd, rfl⟩ := hP_mem x hxP
    exact ⟨k, List.mem_cons_of_mem _ hkM, hkdvd, d, hd, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨m, List.mem_cons_self .., hm_dvd, d, hd, rfl⟩

private lemma excess_subset_of_primes {q1 q2 q3 e : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h2475 : 2475 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (hq3_le : q3 ≤ 1435993)
    (he_ge31 : 31 ≤ e) (he_lt : e < 2 * (baseM * q1 * q2)) :
    ∃ t ⊆ (baseM * q1 * q2 * q3).properDivisors, ∑ d ∈ t, d = e := by
  set n := baseM * q1 * q2 * q3
  set d2 := baseM * q1 * q2
  have hd2_pos : 0 < d2 := Nat.mul_pos (Nat.mul_pos (by norm_num [baseM] : 0 < baseM) hq1.pos) hq2.pos
  have md2 : d2 ∈ n.properDivisors := by
    rw [show n = d2 * q3 by dsimp [n, d2]]
    exact mem_prop_mul hd2_pos (by omega)
  obtain ⟨D, hD_spec, hcovD⟩ := base_covered
  let SB : ℕ := 113490614
  have hSB_ge : 31 ≤ SB := by norm_num [SB]
  have hcop : Nat.Coprime baseM (q1 * q2 * q3) :=
    ((coprime_baseM hq1 (by omega)).mul_right (coprime_baseM hq2 (by omega))).mul_right
      (coprime_baseM hq3 (by omega))
  have h31_q3 : 31 * q3 + 31 ≤ SB := by dsimp [SB]; omega
  have hq3_mul : q3 < q1 * q2 := by
    have hmul : 2475 * 2477 ≤ q1 * q2 := Nat.mul_le_mul h2475 (by omega)
    omega
  have h2_q12 : 2 ≤ q1 * q2 := by
    have : 2475 * 2477 ≤ q1 * q2 := Nat.mul_le_mul h2475 (by omega)
    omega
  have h2_q13 : 2 ≤ q1 * q3 := by
    have : 2475 * 2479 ≤ q1 * q3 := Nat.mul_le_mul h2475 (by omega)
    omega
  have h_q12_q13 : q1 * q2 < q1 * q3 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h_q3_q13 : q3 < q1 * q3 := lt_mul_of_one_lt_left (by omega) (by omega)
  have h_q2_q13 : q2 < q1 * q3 := lt_trans (by omega) h_q3_q13
  have h_q1_q13 : q1 < q1 * q3 := lt_mul_of_one_lt_right (by omega) (by omega)
  have h_1_q13 : 1 < q1 * q3 := by omega
  have hP0 : ∀ x ∈ D, ∃ k ∈ ([1] : List ℕ), k ∣ q1 * q2 * q3 ∧ ∃ d ∈ D, x = k * d :=
    fun x hx => ⟨1, List.mem_cons_self .., one_dvd _, x, hx, by ring⟩
  have hstep1 : 31 * q1 + 31 ≤ SB + 1 := by omega
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step hD_spec hcop hP0 hcovD hcovD hSB_ge q1
    (by omega) ⟨q2 * q3, by ring⟩ (by simp; omega) hstep1
  have hstep2 : 31 * q2 + 31 ≤ SB + q1 * SB + 1 :=
    Nat.le_trans (by omega : 31 * q2 + 31 ≤ SB) (Nat.le_trans (Nat.le_add_right SB _) (Nat.le_add_right _ 1))
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step hD_spec hcop hP1 hcov1 hcovD hSB_ge q2
    (by omega) ⟨q1 * q3, by ring⟩ (by simp; omega) hstep2
  have hstep3 : 31 * q3 + 31 ≤ SB + q1 * SB + q2 * SB + 1 :=
    Nat.le_trans h31_q3 (Nat.le_trans (Nat.le_add_right SB (q1 * SB))
      (Nat.le_trans (Nat.le_add_right _ (q2 * SB)) (Nat.le_add_right _ 1)))
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step hD_spec hcop hP2 hcov2 hcovD hSB_ge q3
    (by omega) ⟨q1 * q2, by ring⟩ (by simp; omega) hstep3
  have hstep4 : 31 * (q1 * q2) + 31 ≤ (SB + q1 * SB + q2 * SB + q3 * SB) + 1 := by
    have hq1_q3 : q1 ≤ q3 := by omega
    have h31_q2 : 31 ≤ 31 * q2 := Nat.le_mul_of_pos_right 31 hq2.pos
    have h1 : 31 * (q1 * q2) + 31 ≤ (31 * q3 + 31) * q2 := by
      calc 31 * (q1 * q2) + 31 ≤ 31 * (q3 * q2) + 31 * q2 :=
            Nat.add_le_add (Nat.mul_le_mul_left 31 (Nat.mul_le_mul_right q2 hq1_q3)) h31_q2
        _ = (31 * q3 + 31) * q2 := by ring
    have h2 : (31 * q3 + 31) * q2 ≤ SB * q2 := Nat.mul_le_mul_right q2 h31_q3
    have h3 : SB * q2 = q2 * SB := Nat.mul_comm _ _
    calc 31 * (q1 * q2) + 31 ≤ q2 * SB := by omega
      _ ≤ (SB + q1 * SB) + q2 * SB := Nat.le_add_left _ _
      _ ≤ ((SB + q1 * SB) + q2 * SB) + q3 * SB := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ 1
  have hm4_not : q1 * q2 ∉ [q3, q2, q1, 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    have hq2_q12 : q2 < q1 * q2 := lt_mul_of_one_lt_left (by omega) (by omega)
    have hq1_q12 : q1 < q1 * q2 := lt_mul_of_one_lt_right (by omega) (by omega)
    exact ⟨hq3_mul.ne', hq2_q12.ne', hq1_q12.ne', by omega⟩
  obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step hD_spec hcop hP3 hcov3 hcovD hSB_ge (q1 * q2)
    h2_q12 ⟨q3, by ring⟩ hm4_not hstep4
  have hstep5 : 31 * (q1 * q3) + 31 ≤ (SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB) + 1 := by
    have hq1_q3 : q1 ≤ q3 := by omega
    have h31_q3' : 31 ≤ 31 * q3 := Nat.le_mul_of_pos_right 31 hq3.pos
    have h1 : 31 * (q1 * q3) + 31 ≤ (31 * q3 + 31) * q3 := by
      calc 31 * (q1 * q3) + 31 ≤ 31 * (q3 * q3) + 31 * q3 :=
            Nat.add_le_add (Nat.mul_le_mul_left 31 (Nat.mul_le_mul_right q3 hq1_q3)) h31_q3'
        _ = (31 * q3 + 31) * q3 := by ring
    have h2 : (31 * q3 + 31) * q3 ≤ SB * q3 := Nat.mul_le_mul_right q3 h31_q3
    have h3 : SB * q3 = q3 * SB := Nat.mul_comm _ _
    calc 31 * (q1 * q3) + 31 ≤ q3 * SB := by omega
      _ ≤ (SB + q1 * SB + q2 * SB) + q3 * SB := Nat.le_add_left _ _
      _ ≤ ((SB + q1 * SB + q2 * SB) + q3 * SB) + q1 * q2 * SB := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ 1
  have hm5_not : q1 * q3 ∉ [q1 * q2, q3, q2, q1, 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h_q12_q13.ne', h_q3_q13.ne', h_q2_q13.ne', h_q1_q13.ne', h_1_q13.ne'⟩
  obtain ⟨P5, hP5, hcov5⟩ := covered_scale_step hD_spec hcop hP4 hcov4 hcovD hSB_ge (q1 * q3)
    h2_q13 ⟨q2, by ring⟩ hm5_not hstep5
  have hd2_not : d2 ∉ P5 := by
    intro hm
    obtain ⟨k, _, hkdvd, d, hd, heq⟩ := hP5 d2 hm
    have hkc := hcop.coprime_dvd_right hkdvd
    have hbd : baseM ∣ d := hkc.dvd_of_dvd_mul_left ⟨q1 * q2, by dsimp [d2] at heq; linarith⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (hD_spec d hd).1 (by decide)
    have hle : baseM ≤ d := Nat.le_of_dvd hd_pos hbd
    exact absurd hle (not_le_of_gt (hD_spec d hd).2)
  have hd2_le_sum : d2 ≤ (q1 * q2) * SB + (q1 * q3) * SB := by
    have h2SB : baseM ≤ 2 * SB := by norm_num [baseM, SB]
    have hle1 : d2 ≤ 2 * (q1 * q2) * SB := by
      calc d2 = baseM * (q1 * q2) := by dsimp [d2]; ring
        _ ≤ (2 * SB) * (q1 * q2) := Nat.mul_le_mul_right _ h2SB
        _ = 2 * (q1 * q2) * SB := by ring
    have hle2 : 2 * (q1 * q2) * SB ≤ (q1 * q2) * SB + (q1 * q3) * SB := by
      have hle : (q1 * q2) * SB ≤ (q1 * q3) * SB := Nat.mul_le_mul_right SB h_q12_q13.le
      calc 2 * (q1 * q2) * SB = (q1 * q2) * SB + (q1 * q2) * SB := by ring
        _ ≤ (q1 * q2) * SB + (q1 * q3) * SB := Nat.add_le_add_left hle _
    exact hle1.trans hle2
  have hd2_step : 31 + d2 ≤ (SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB + (q1 * q3) * SB) + 1 := by
    linarith
  have hcov_final := subsetSumIntervalInsert hd2_not hcov5 hd2_step
  have hhi_ok : e ≤ SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB + (q1 * q3) * SB + d2 := by
    have he2 : e < d2 + d2 := by omega
    linarith
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov_final e he_ge31 hhi_ok
  refine ⟨t, ?_, ht_sum⟩
  intro x hx
  have hx' := ht_sub hx
  rcases Finset.mem_insert.mp hx' with rfl | hxP5
  · exact md2
  · obtain ⟨k, _, hkdvd, d, hd, rfl⟩ := hP5 x hxP5
    have hd_dvd := (hD_spec d hd).1
    have hd_lt := (hD_spec d hd).2
    have hqprod_pos : 0 < q1 * q2 * q3 := Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd hqprod_pos
    have hk_le : k ≤ q1 * q2 * q3 := Nat.le_of_dvd hqprod_pos hkdvd
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · calc k * d ∣ (q1 * q2 * q3) * baseM := mul_dvd_mul hkdvd hd_dvd
        _ = n := by dsimp [n]; ring
    · calc k * d < k * baseM := Nat.mul_lt_mul_of_pos_left hd_lt hk_pos
        _ ≤ (q1 * q2 * q3) * baseM := Nat.mul_le_mul_right baseM hk_le
        _ = n := by dsimp [n]; ring


private lemma close_fixed_q1 (q1 : ℕ) (hq1_p : q1.Prime) (h2475 : 2475 ≤ q1)
    (hno30 : ∀ {q2 q3 : ℕ}, q2.Prime → Odd q2 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 →
      C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3 = 1 → False)
    (hbig_f1 : 10 ^ 21 ≤ baseM * q1 ^ 2 * (q1 + 2) * (q1 + 4))
    (hbig_f2 : 10 ^ 21 ≤ baseM * q1 * (q1 + 2) ^ 2 * (q1 + 4))
    (hbig_f3 : 10 ^ 21 ≤ baseM * q1 * (q1 + 2) * (q1 + 4) ^ 2) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true),
         (23, 1, true), (31, 1, true), (43, 1, true), (q1, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) (q1 + 2)) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, e23⟩, xs5, h23, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨_, e31⟩, xs6, h31, hxs6, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs6 with ⟨⟨_, e43⟩, xs7, h43, hxs7, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs7 with ⟨⟨_, f1⟩, xs8, hq1_s, hxs8, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs8 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h13 with ⟨_, rfl, _, he13_eq⟩
  rcases h19 with ⟨_, rfl, _, he19_eq⟩
  rcases h23 with ⟨_, rfl, _, he23_eq⟩
  rcases h31 with ⟨_, rfl, _, he31_eq⟩
  rcases h43 with ⟨_, rfl, _, he43_eq⟩
  rcases hq1_s with ⟨_, rfl, hf1, _⟩
  dsimp only at he3_eq he5_eq he13_eq he19_eq he23_eq he31_eq he43_eq hf1
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he13 : e13 = 1 := (he13_eq rfl).symm
  have he19 : e19 = 1 := (he19_eq rfl).symm
  have he23 : e23 = 1 := (he23_eq rfl).symm
  have he31 : e31 = 1 := (he31_eq rfl).symm
  have he43 : e43 = 1 := (he43_eq rfl).symm
  subst he3 he5 he13 he19 he23 he31 he43
  rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h12, _, hq2, ho2, hf2, h23, _, hq3, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q1, f1)] ++
        [(q2, f2), (q3, f3)])).prod) =
      baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, baseM]
    ring
  rw [hn_eq] at hn hdef hweird
  have gq1 : q1 ≤ q1 ^ f1 := pow_ge_self (by omega) hf1
  have gq2 : q2 ≤ q2 ^ f2 := pow_ge_self (by omega) hf2
  have gq3 : q3 ≤ q3 ^ f3 := pow_ge_self (by omega) hf3
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hq1_2 : q1 ^ 2 ≤ q1 ^ f1 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : baseM * q1 ^ 2 * (q1 + 2) * (q1 + 4) ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc baseM * q1 ^ 2 * (q1 + 2) * (q1 + 4)
          ≤ baseM * q1 ^ 2 * q2 * q3 := by gcongr <;> omega
        _ ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    exact not_lt_of_ge (le_trans hbig_f1 hmul) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hq2_2 : q2 ^ 2 ≤ q2 ^ f2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : baseM * q1 * (q1 + 2) ^ 2 * (q1 + 4) ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc baseM * q1 * (q1 + 2) ^ 2 * (q1 + 4)
          ≤ baseM * q1 * q2 ^ 2 * q3 := by gcongr <;> omega
        _ ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    exact not_lt_of_ge (le_trans hbig_f2 hmul) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hq3_2 : q3 ^ 2 ≤ q3 ^ f3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : baseM * q1 * (q1 + 2) * (q1 + 4) ^ 2 ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc baseM * q1 * (q1 + 2) * (q1 + 4) ^ 2
          ≤ baseM * q1 * q2 * q3 ^ 2 := by gcongr <;> omega
        _ ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    exact not_lt_of_ge (le_trans hbig_f3 hmul) hn
  subst hf1_eq hf2_eq hf3_eq
  simp only [pow_one] at hn hdef hweird
  set n := baseM * q1 * q2 * q3
  have hq3_le : q3 ≤ 1435993 := by
    by_contra hnot
    have hmul : baseM * 2475 * 2477 * 1435994 ≤ n := by
      dsimp [n]; gcongr <;> omega
    have hbig : 10 ^ 21 ≤ baseM * 2475 * 2477 * 1435994 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hsn : ∑ d ∈ n.divisors, d = sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let ln : List (ℕ × ℕ) :=
      [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n, baseM]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    simp only [hs1, sigBaseM]; ring
  set d2 := baseM * q1 * q2
  have hd2_pos : 0 < d2 := Nat.mul_pos (Nat.mul_pos (by decide : 0 < baseM) hq1_p.pos) hq2.pos
  have md2 : d2 ∈ n.properDivisors := by
    rw [show n = d2 * q3 by dsimp [n, d2]]
    exact mem_prop_mul hd2_pos (by omega)
  have hsig_d2 := def_sig hd2_pos (hdef _ md2)
  have hsd2 : ∑ d ∈ d2.divisors, d = sigBaseM * (q1 + 1) * (q2 + 1) := by
    let ld2 : List (ℕ × ℕ) :=
      [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, d2, baseM]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    simp only [hs1, sigBaseM]; ring
  rw [hsd2] at hsig_d2
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_lt : e < 2 * d2 := by
    have h1 : sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) < (2 * d2) * (q3 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_d2 (by omega)
    have h2 : (2 * d2) * (q3 + 1) = 2 * n + 2 * d2 := by dsimp [n, d2]; ring
    omega
  have hsig30 : sigBaseM = 30 * C0 := by decide
  have hbase30 : 2 * baseM = 30 * D0 := by decide
  have h2n : 2 * n = 30 * (D0 * q1 * q2 * q3) := by
    calc 2 * n = (2 * baseM) * (q1 * q2 * q3) := by dsimp [n]; ring
      _ = 30 * (D0 * q1 * q2 * q3) := by rw [hbase30]; ring
  have hsn30 : ∑ d ∈ n.divisors, d = 30 * (C0 * (q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    rw [hsn, hsig30]; ring
  have he_form : e = 30 * (C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3) := by
    dsimp [e]; rw [hsn30, h2n, ← Nat.mul_sub_left_distrib]
  have he_ge31 : 31 ≤ e := by
    have hdiff_pos : 1 ≤ C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3 := by
      by_contra h0
      have hle : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) ≤ D0 * q1 * q2 * q3 := by omega
      have hmul : ∑ d ∈ n.divisors, d ≤ 2 * n := by
        rw [hsn30, h2n]; exact Nat.mul_le_mul_left 30 hle
      omega
    by_cases h1 : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3 = 1
    · exact False.elim (hno30 hq2 ho2 h12 h23 h1)
    · rw [he_form]; omega
  obtain ⟨t, ht_prop, ht_sum⟩ :=
    excess_subset_of_primes hq1_p hq2 hq3 h2475 h12 h23 hq3_le he_ge31 he_lt
  exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 ht_prop ht_sum)


end Erdos470Step

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2]
  exact ⟨Erdos470Step.close_fixed_q1 2531 (by norm_num) (by decide) Erdos470Step.no_e30_q1_2531 (by decide) (by decide) (by decide),
    Erdos470Step.close_fixed_q1 2687 (by norm_num) (by decide) Erdos470Step.no_e30_q1_2687 (by decide) (by decide) (by decide),
    Erdos470Step.close_fixed_q1 2693 (by norm_num) (by decide) Erdos470Step.no_e30_q1_2693 (by decide) (by decide) (by decide),
    Erdos470Step.close_fixed_q1 2699 (by norm_num) (by decide) Erdos470Step.no_e30_q1_2699 (by decide) (by decide) (by decide)⟩

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1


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


private lemma amgm3_sq (x y z : ℕ) : 27 * x * y * z ≤ (x + y + z) ^ 3 := by
  have h : (27 : ℤ) * x * y * z ≤ ((x : ℤ) + y + z) ^ 3 := by
    have id : 2 * (((x : ℤ) + y + z) ^ 3 - 27 * x * y * z) =
        ((x : ℤ) + y + z) * (((x : ℤ) - y) ^ 2 + ((y : ℤ) - z) ^ 2 + ((z : ℤ) - x) ^ 2) +
        6 * ((x : ℤ) * ((y : ℤ) - z) ^ 2 + (y : ℤ) * ((z : ℤ) - x) ^ 2 + (z : ℤ) * ((x : ℤ) - y) ^ 2) := by
      ring
    have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg x
    have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg y
    have hz : (0 : ℤ) ≤ z := Int.natCast_nonneg z
    nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((y : ℤ) - z), sq_nonneg ((z : ℤ) - x),
      mul_nonneg hx (sq_nonneg ((y : ℤ) - z)),
      mul_nonneg hy (sq_nonneg ((z : ℤ) - x)),
      mul_nonneg hz (sq_nonneg ((x : ℤ) - y)),
      mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
        (add_nonneg (add_nonneg (sq_nonneg ((x : ℤ) - y)) (sq_nonneg ((y : ℤ) - z)))
          (sq_nonneg ((z : ℤ) - x)))]
  exact_mod_cast h

private lemma e_ge_of_amgm3 {baseM sigBaseM C_lo Pmax q1 q2 q3 e : ℕ}
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3)
    (hP_lo : C_lo ≤ q1 * q2 * q3)
    (hP_hi : q1 * q2 * q3 ≤ Pmax)
    (heq : sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) = 2 * baseM * (q1 * q2 * q3) + e)
    (hcond : 2 * baseM ≤ sigBaseM ∨ (2 * baseM - sigBaseM + 1) ^ 3 * Pmax < 27 * sigBaseM ^ 3)
    (hsig_lo : C_lo ≤ sigBaseM) : C_lo ≤ e := by
  set P := q1 * q2 * q3
  set S := q1 * q2 + q1 * q3 + q2 * q3
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos hq1 hq2) hq3
  have hprod_lb : P + S ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have : (q1 + 1) * (q2 + 1) * (q3 + 1) = P + S + q1 + q2 + q3 + 1 := by dsimp [P, S]; ring
    omega
  have hsig_lb : sigBaseM * P + sigBaseM * S ≤ 2 * baseM * P + e := by
    calc sigBaseM * P + sigBaseM * S
        = sigBaseM * (P + S) := by ring
      _ ≤ sigBaseM * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul_left _ hprod_lb
      _ = sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
      _ = 2 * baseM * P + e := heq
  rcases hcond with hle | hgap
  · have hS1 : 1 ≤ S := by dsimp [S]; nlinarith
    have h1 : 2 * baseM * P ≤ sigBaseM * P := Nat.mul_le_mul_right P hle
    have h2 : sigBaseM ≤ sigBaseM * S := Nat.le_mul_of_pos_right sigBaseM hS1
    omega
  · by_contra hlt
    have he_lt : e < C_lo := by omega
    set d := 2 * baseM - sigBaseM
    have hd_eq : 2 * baseM = sigBaseM + d := by
      by_cases hcmp : 2 * baseM ≤ sigBaseM
      · have hS1 : 1 ≤ S := by dsimp [S]; nlinarith
        have h1 : 2 * baseM * P ≤ sigBaseM * P := Nat.mul_le_mul_right P hcmp
        have h2 : sigBaseM ≤ sigBaseM * S := Nat.le_mul_of_pos_right sigBaseM hS1
        omega
      · dsimp [d]; omega
    have hCS : sigBaseM * S ≤ (d + 1) * P := by
      have : sigBaseM * P + sigBaseM * S ≤ sigBaseM * P + d * P + P := by
        rw [hd_eq] at hsig_lb; nlinarith
      nlinarith
    have hcube : sigBaseM ^ 3 * S ^ 3 ≤ (d + 1) ^ 3 * P ^ 3 := by
      have h := Nat.pow_le_pow_left hCS 3
      calc sigBaseM ^ 3 * S ^ 3 = (sigBaseM * S) ^ 3 := by ring
        _ ≤ ((d + 1) * P) ^ 3 := h
        _ = (d + 1) ^ 3 * P ^ 3 := by ring
    have ham : 27 * P ^ 2 ≤ S ^ 3 := by
      have h := amgm3_sq (q1 * q2) (q1 * q3) (q2 * q3)
      have heq_xyz : (q1 * q2) * (q1 * q3) * (q2 * q3) = P ^ 2 := by dsimp [P]; ring
      calc 27 * P ^ 2 = 27 * ((q1 * q2) * (q1 * q3) * (q2 * q3)) := by rw [heq_xyz]
        _ = 27 * (q1 * q2) * (q1 * q3) * (q2 * q3) := by ring
        _ ≤ (q1 * q2 + q1 * q3 + q2 * q3) ^ 3 := h
    have hmul : 27 * sigBaseM ^ 3 * P ^ 2 ≤ (d + 1) ^ 3 * P ^ 2 * Pmax := by
      calc 27 * sigBaseM ^ 3 * P ^ 2
          = sigBaseM ^ 3 * (27 * P ^ 2) := by ring
        _ ≤ sigBaseM ^ 3 * S ^ 3 := Nat.mul_le_mul_left _ ham
        _ ≤ (d + 1) ^ 3 * P ^ 3 := hcube
        _ = (d + 1) ^ 3 * P ^ 2 * P := by ring
        _ ≤ (d + 1) ^ 3 * P ^ 2 * Pmax := Nat.mul_le_mul_left _ hP_hi
    have hP2_pos : 0 < P ^ 2 := by positivity
    have hfin : 27 * sigBaseM ^ 3 ≤ (d + 1) ^ 3 * Pmax := by
      have hmul' : (27 * sigBaseM ^ 3) * P ^ 2 ≤ ((d + 1) ^ 3 * Pmax) * P ^ 2 := by
        calc (27 * sigBaseM ^ 3) * P ^ 2 = 27 * sigBaseM ^ 3 * P ^ 2 := by ring
          _ ≤ (d + 1) ^ 3 * P ^ 2 * Pmax := hmul
          _ = ((d + 1) ^ 3 * Pmax) * P ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right hmul' hP2_pos
    omega


private lemma covered_mul_step_gen {C_lo : ℕ} {D E : Finset ℕ} {m hi bE : ℕ}
    (hm : 2 ≤ m) (hdisj : Disjoint D (E.image (m * ·)))
    (hcovD : Covered D C_lo hi)
    (hcovE : Covered E C_lo bE) (hbE : C_lo ≤ bE) (hC_pos : 1 ≤ C_lo)
    (hstep : C_lo * m + C_lo ≤ hi + 1) :
    Covered (D ∪ E.image (m * ·)) C_lo (hi + m * bE) := by
  have hm_pos : 0 < m := by omega
  have hmul_inj : Function.Injective (m * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hm_pos h
  intro x hxlo hxhi
  by_cases h1 : x ≤ hi
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  · set y := min bE ((x - C_lo) / m)
    have hy_lo : C_lo ≤ y := by
      apply le_min hbE
      exact (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have hy_hi : y ≤ bE := min_le_left _ _
    have hmy_le : m * y ≤ x - C_lo :=
      (Nat.mul_le_mul_left m (min_le_right _ _)).trans (Nat.mul_div_le (x - C_lo) m)
    set z := x - m * y
    have hz_lo : C_lo ≤ z := by change C_lo ≤ x - m * y; omega
    have hz_hi : z ≤ hi := by
      by_cases hmin : (x - C_lo) / m ≤ bE
      · have hy_eq : y = (x - C_lo) / m := min_eq_right hmin
        have hmod : (x - C_lo) - m * ((x - C_lo) / m) < m := by
          have := Nat.div_add_mod (x - C_lo) m
          have := Nat.mod_lt (x - C_lo) hm_pos
          omega
        have hm_le : m ≤ C_lo * m := Nat.le_mul_of_pos_left m hC_pos
        change x - m * y ≤ hi; rw [hy_eq]; omega
      · have hy_eq : y = bE := min_eq_left (by omega)
        change x - m * y ≤ hi; rw [hy_eq]; omega
    obtain ⟨t1, ht1, hs1⟩ := hcovD z hz_lo hz_hi
    obtain ⟨t2, ht2, hs2⟩ := hcovE y hy_lo hy_hi
    have hdt : Disjoint t1 (t2.image (m * ·)) :=
      hdisj.mono ht1 (Finset.image_subset_image ht2)
    refine ⟨t1 ∪ t2.image (m * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdt, hs1, Finset.sum_image (fun a _ b _ h => hmul_inj h)]
    have hms : ∑ i ∈ t2, m * i = m * ∑ i ∈ t2, i := (Finset.mul_sum t2 id m).symm
    rw [hms, hs2]
    change z + m * y = x; dsimp [z]; omega

private lemma covered_scale_step_gen {baseM C_lo : ℕ} {D P : Finset ℕ} {M : List ℕ} {qprod hi sb : ℕ}
    (hD_dvd : ∀ d ∈ D, d ∣ baseM ∧ d < baseM)
    (hcop : Nat.Coprime baseM qprod)
    (hP_mem : ∀ x ∈ P, ∃ k ∈ M, k ∣ qprod ∧ ∃ d ∈ D, x = k * d)
    (hcovP : Covered P C_lo hi)
    (hcovD : Covered D C_lo sb) (hsb : C_lo ≤ sb) (hC_pos : 1 ≤ C_lo) (m : ℕ)
    (hm2 : 2 ≤ m) (hm_dvd : m ∣ qprod) (hm_not : m ∉ M)
    (hstep : C_lo * m + C_lo ≤ hi + 1) :
    ∃ P' : Finset ℕ,
      (∀ x ∈ P', ∃ k ∈ m :: M, k ∣ qprod ∧ ∃ d ∈ D, x = k * d) ∧
      Covered P' C_lo (hi + m * sb) := by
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
  refine ⟨P ∪ D.image (m * ·), ?_, covered_mul_step_gen hm2 hdisj hcovP hcovD hsb hC_pos hstep⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxP | hxE
  · obtain ⟨k, hkM, hkdvd, d, hd, rfl⟩ := hP_mem x hxP
    exact ⟨k, List.mem_cons_of_mem _ hkM, hkdvd, d, hd, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨m, List.mem_cons_self .., hm_dvd, d, hd, rfl⟩

private lemma close_base3 {baseM sigBaseM C_lo SB q1_min q3_max Pmax : ℕ}
    {D : Finset ℕ}
    (hBM_pos : 0 < baseM)
    (hD_spec : ∀ d ∈ D, d ∣ baseM ∧ d < baseM)
    (hcovD : Covered D C_lo SB)
    (hSB_ge : C_lo ≤ SB)
    (hC_lo_pos : 1 ≤ C_lo)
    (hsig_lo : C_lo ≤ sigBaseM)
    (hcond : 2 * baseM ≤ sigBaseM ∨ (2 * baseM - sigBaseM + 1) ^ 3 * Pmax < 27 * sigBaseM ^ 3)
    (hq1_min_ge : 2 ≤ q1_min)
    (hC_lo_q3 : C_lo * q3_max + C_lo ≤ SB)
    (hBM_SB : baseM ≤ 2 * SB)
    (hSB_big : 2 * C_lo + 2 ≤ SB)
    (hP_lo_min : C_lo ≤ q1_min * (q1_min + 2) * (q1_min + 4))
    (hq3_lt_q12 : q3_max < q1_min * (q1_min + 2))
    (hP_max_ok : ∀ q1 q2 q3, q1_min ≤ q1 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 →
      baseM * q1 * q2 * q3 < 10 ^ 21 → q3 ≤ q3_max ∧ q1 * q2 * q3 ≤ Pmax)
    (hcop_fn : ∀ q, q.Prime → q1_min ≤ q → Nat.Coprime baseM q)
    {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : q1_min ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hsn_eq : ∀ n, n = baseM * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1))
    (hsd2_eq : ∀ d2, d2 = baseM * q1 * q2 →
      ∑ d ∈ d2.divisors, d = sigBaseM * (q1 + 1) * (q2 + 1))
    (hn : baseM * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (baseM * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (baseM * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  set n := baseM * q1 * q2 * q3
  set d2 := baseM * q1 * q2
  obtain ⟨hq3_le, hP_hi⟩ := hP_max_ok q1 q2 q3 hq1_lo h12 h23 hn
  have hd2_pos : 0 < d2 := Nat.mul_pos (Nat.mul_pos hBM_pos hq1.pos) hq2.pos
  have md2 : d2 ∈ n.properDivisors := by
    rw [show n = d2 * q3 by dsimp [n, d2]]
    exact mem_prop_mul hd2_pos (by omega)
  have hsig_d2 := def_sig hd2_pos (hdef _ md2)
  rw [hsd2_eq d2 rfl] at hsig_d2
  have hsn := hsn_eq n rfl
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_lt : e < 2 * d2 := by
    have h1 : sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) < (2 * d2) * (q3 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_d2 (by omega)
    have h2 : (2 * d2) * (q3 + 1) = 2 * n + 2 * d2 := by dsimp [n, d2]; ring
    omega
  have heq_e : sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) = 2 * baseM * (q1 * q2 * q3) + e := by
    rw [← hsn]
    have h2n : 2 * baseM * (q1 * q2 * q3) = 2 * n := by dsimp [n]; ring
    rw [h2n]; omega
  have hP_lo : C_lo ≤ q1 * q2 * q3 := le_trans hP_lo_min (by gcongr <;> omega)
  have he_ge : C_lo ≤ e := e_ge_of_amgm3 hq1.pos hq2.pos hq3.pos hP_lo hP_hi heq_e hcond hsig_lo
  have hcop : Nat.Coprime baseM (q1 * q2 * q3) :=
    ((hcop_fn q1 hq1 hq1_lo).mul_right (hcop_fn q2 hq2 (by omega))).mul_right
      (hcop_fn q3 hq3 (by omega))
  have hq3_mul : q3 < q1 * q2 := by
    have h1 : q1_min * (q1_min + 2) ≤ q1 * q2 := Nat.mul_le_mul hq1_lo (by omega)
    omega
  have h2_q12 : 2 ≤ q1 * q2 := by nlinarith
  have h2_q13 : 2 ≤ q1 * q3 := by nlinarith
  have h_q12_q13 : q1 * q2 < q1 * q3 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h_q3_q13 : q3 < q1 * q3 := lt_mul_of_one_lt_left (by omega) (by omega)
  have h_q2_q13 : q2 < q1 * q3 := lt_trans (by omega) h_q3_q13
  have h_q1_q13 : q1 < q1 * q3 := lt_mul_of_one_lt_right (by omega) (by omega)
  have h_1_q13 : 1 < q1 * q3 := by omega
  have hC_q3 : C_lo * q3 + C_lo ≤ SB := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left C_lo hq3_le) C_lo) hC_lo_q3
  have hP0 : ∀ x ∈ D, ∃ k ∈ ([1] : List ℕ), k ∣ q1 * q2 * q3 ∧ ∃ d ∈ D, x = k * d :=
    fun x hx => ⟨1, List.mem_cons_self .., one_dvd _, x, hx, by ring⟩
  have hstep1 : C_lo * q1 + C_lo ≤ SB + 1 := by
    have := Nat.mul_le_mul_left C_lo (show q1 ≤ q3 by omega); omega
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step_gen hD_spec hcop hP0 hcovD hcovD hSB_ge hC_lo_pos q1
    (by omega) ⟨q2 * q3, by ring⟩ (by simp; omega) hstep1
  have hstep2 : C_lo * q2 + C_lo ≤ SB + q1 * SB + 1 :=
    Nat.le_trans (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left C_lo (show q2 ≤ q3 by omega)) C_lo) hC_q3 : C_lo * q2 + C_lo ≤ SB)
      (Nat.le_trans (Nat.le_add_right SB _) (Nat.le_add_right _ 1))
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step_gen hD_spec hcop hP1 hcov1 hcovD hSB_ge hC_lo_pos q2
    (by omega) ⟨q1 * q3, by ring⟩ (by simp; omega) hstep2
  have hstep3 : C_lo * q3 + C_lo ≤ SB + q1 * SB + q2 * SB + 1 :=
    Nat.le_trans hC_q3 (Nat.le_trans (Nat.le_add_right SB (q1 * SB))
      (Nat.le_trans (Nat.le_add_right _ (q2 * SB)) (Nat.le_add_right _ 1)))
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step_gen hD_spec hcop hP2 hcov2 hcovD hSB_ge hC_lo_pos q3
    (by omega) ⟨q1 * q2, by ring⟩ (by simp; omega) hstep3
  have hstep4 : C_lo * (q1 * q2) + C_lo ≤ (SB + q1 * SB + q2 * SB + q3 * SB) + 1 := by
    have h1 : C_lo * (q1 * q2) + C_lo ≤ (C_lo * q3 + C_lo) * q2 := by
      have : C_lo ≤ C_lo * q2 := Nat.le_mul_of_pos_right C_lo hq2.pos
      calc C_lo * (q1 * q2) + C_lo ≤ C_lo * (q3 * q2) + C_lo * q2 :=
            Nat.add_le_add (Nat.mul_le_mul_left C_lo (Nat.mul_le_mul_right q2 (by omega))) this
        _ = (C_lo * q3 + C_lo) * q2 := by ring
    have h2 : (C_lo * q3 + C_lo) * q2 ≤ SB * q2 := Nat.mul_le_mul_right q2 hC_q3
    have h3 : SB * q2 = q2 * SB := Nat.mul_comm _ _
    calc C_lo * (q1 * q2) + C_lo ≤ q2 * SB := by omega
      _ ≤ (SB + q1 * SB) + q2 * SB := Nat.le_add_left _ _
      _ ≤ ((SB + q1 * SB) + q2 * SB) + q3 * SB := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ 1
  have hm4_not : q1 * q2 ∉ [q3, q2, q1, 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hq3_mul.ne', (lt_mul_of_one_lt_left (by omega) (by omega)).ne',
      (lt_mul_of_one_lt_right (by omega) (by omega)).ne', by omega⟩
  obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step_gen hD_spec hcop hP3 hcov3 hcovD hSB_ge hC_lo_pos (q1 * q2)
    h2_q12 ⟨q3, by ring⟩ hm4_not hstep4
  have hstep5 : C_lo * (q1 * q3) + C_lo ≤
      (SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB) + 1 := by
    have h1 : C_lo * (q1 * q3) + C_lo ≤ (C_lo * q3 + C_lo) * q3 := by
      have : C_lo ≤ C_lo * q3 := Nat.le_mul_of_pos_right C_lo hq3.pos
      calc C_lo * (q1 * q3) + C_lo ≤ C_lo * (q3 * q3) + C_lo * q3 :=
            Nat.add_le_add (Nat.mul_le_mul_left C_lo (Nat.mul_le_mul_right q3 (by omega))) this
        _ = (C_lo * q3 + C_lo) * q3 := by ring
    have h2 : (C_lo * q3 + C_lo) * q3 ≤ SB * q3 := Nat.mul_le_mul_right q3 hC_q3
    have h3 : SB * q3 = q3 * SB := Nat.mul_comm _ _
    calc C_lo * (q1 * q3) + C_lo ≤ q3 * SB := by omega
      _ ≤ ((SB + q1 * SB) + q2 * SB) + q3 * SB := Nat.le_add_left _ _
      _ ≤ (((SB + q1 * SB) + q2 * SB) + q3 * SB) + (q1 * q2) * SB := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ 1
  have hm5_not : q1 * q3 ∉ [q1 * q2, q3, q2, q1, 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h_q12_q13.ne', h_q3_q13.ne', h_q2_q13.ne', h_q1_q13.ne', by omega⟩
  obtain ⟨P5, hP5, hcov5⟩ := covered_scale_step_gen hD_spec hcop hP4 hcov4 hcovD hSB_ge hC_lo_pos (q1 * q3)
    h2_q13 ⟨q2, by ring⟩ hm5_not hstep5
  have hd2_not : d2 ∉ P5 := by
    intro hd2P
    obtain ⟨k, _, hkdvd, d, hd, heq⟩ := hP5 d2 hd2P
    have hd_lt := (hD_spec d hd).2
    have hd_dvd := (hD_spec d hd).1
    have hcop_dk : Nat.Coprime d (q1 * q2 * q3) := hcop.coprime_dvd_left hd_dvd
    have hd_d2 : d ∣ baseM * (q1 * q2) := by
      rw [show baseM * (q1 * q2) = d2 by dsimp [d2]; ring]
      exact ⟨k, by linarith⟩
    have hd_base : d ∣ baseM := hcop_dk.dvd_of_dvd_mul_right (by
      have hsub : d ∣ baseM * (q1 * q2 * q3) := dvd_trans hd_d2 (by exact ⟨q3, by ring⟩)
      exact hsub)
    have hk_le : k ≤ q1 * q2 := by
      have h1 : k ∣ baseM * (q1 * q2) := ⟨d, by dsimp [d2] at heq; linarith⟩
      have hc : Nat.Coprime k baseM := (hcop.coprime_dvd_right hkdvd).symm
      exact Nat.le_of_dvd (Nat.mul_pos hq1.pos hq2.pos) (hc.dvd_of_dvd_mul_left h1)
    have hlt : k * d < (q1 * q2) * baseM := by
      calc k * d < k * baseM := Nat.mul_lt_mul_of_pos_left hd_lt (Nat.pos_of_dvd_of_pos hkdvd (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos))
        _ ≤ (q1 * q2) * baseM := Nat.mul_le_mul_right baseM hk_le
    dsimp [d2] at heq; linarith
  have hd2_le_q12 : d2 ≤ 2 * (q1 * q2) * SB := by
    dsimp [d2]
    calc baseM * q1 * q2 ≤ (2 * SB) * q1 * q2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBM_SB)
      _ = 2 * (q1 * q2) * SB := by ring
  have hq12_le_q13 : (q1 * q2) * SB ≤ (q1 * q3) * SB :=
    Nat.mul_le_mul_right SB (le_of_lt h_q12_q13)
  have hd2_le_sum : d2 ≤ (q1 * q2) * SB + (q1 * q3) * SB := by linarith
  have hd2_step : C_lo + C_lo + d2 ≤ (SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB + (q1 * q3) * SB) + 1 := by omega
  have hcov_final := subsetSumIntervalInsert hd2_not hcov5 (by omega)
  have hhi_ok : e ≤ SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB + (q1 * q3) * SB + d2 := by omega
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov_final e he_ge hhi_ok
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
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


private def divs_p823_3_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 823, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2469, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5761, 6479, 6517, 7161, 7407, 8379, 9053, 10241, 10633, 11319, 12369, 13167, 13671, 15637, 16709, 17283, 19437, 19551, 21483, 25513, 27159, 28861, 30723, 31899, 33957, 37107, 40327, 45353, 46911, 50127, 51849, 58311, 58653, 63371, 71687, 76539, 81477, 86583, 92169, 95697, 109459, 116963, 120981, 136059, 140733, 150381, 172007, 178591, 190113, 202027, 215061, 229617, 259749, 280643, 282289, 317471, 328377, 350889, 362943, 408177, 443597, 484747, 516021, 535773, 570339, 606081, 645183, 766213, 841929, 846867, 952413, 985131, 1052667, 1204049, 1250137, 1330791, 1454241, 1548063, 1607319, 1818243, 1964501, 2222297, 2298639, 2525787, 2540601, 2857239, 3105179, 3393229, 3612147, 3750411, 3992373, 4362723, 5332217, 5363491, 5893503, 6666891, 6895917, 8428343, 8750959, 9315537, 10179687, 10836441, 11251233, 13751507, 15996651, 16090473, 17680509, 20000673, 23752603, 25285029, 26252877, 27946611, 30539061, 37325519, 41254521, 47989953, 48271419, 58998401, 71257809, 75855087, 78758631, 96260549, 111976557, 123763563, 166268221, 176995203, 213773427, 261278633, 288781647, 335929671, 498804663, 530985609, 783835899, 866344941, 1496413989, 1828950431, 2351507697, 5486851293]

private def chk_p823_3_1 : Bool :=
  let pref := divs_p823_3_1.take 7
  let rest := divs_p823_3_1.drop 7
  strictlyInc divs_p823_3_1 &&
  divs_p823_3_1.all (fun d => 16460553879 % d == 0 && decide (d < 16460553879)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p823_3_1.sum = 16446710121)

private lemma cov_p823_3_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 16460553879 ∧ d < 16460553879) ∧ Covered D 7 16446710114 := by
  have hchk : chk_p823_3_1 = true := by decide +kernel
  unfold chk_p823_3_1 at hchk
  set pref := divs_p823_3_1.take 7 with hpref
  set rest := divs_p823_3_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p823_3_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p823_3_1 := List.take_append_drop 7 divs_p823_3_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p823_3_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p823_3_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p823_3_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p823_3_1 {q : ℕ} (hq : q.Prime) (hmin : 825 ≤ q) :
    Nat.Coprime 16460553879 q := by
  have heq : 16460553879 = 3 ^ 2 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1 * 31 * 823 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_823 : Nat.Coprime (823 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_823)))))

private lemma close_p823_3_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 825 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 16460553879 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (16460553879 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (16460553879 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p823_3_1
  have hPmax : ∀ a b c, 825 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      16460553879 * a * b * c < 10 ^ 21 → c ≤ 89042 ∧ a * b * c ≤ 60751297152 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 89043 ≤ c := by omega
      have hmul : 16460553879 * 825 * 827 * 89043 ≤ 16460553879 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 16460553879 * 825 * 827 * 89043 := by decide
      omega
    · by_contra hnot
      have hp : 60751297153 ≤ a * b * c := by omega
      have hmul : 16460553879 * 60751297153 ≤ 16460553879 * a * b * c := by
        calc 16460553879 * 60751297153 ≤ 16460553879 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 16460553879 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 16460553879 * 60751297153 := by decide
      omega
  have hsn : ∀ n, n = 16460553879 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 32907264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 1), (823, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 823 1) = 32907264000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 16460553879 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 32907264000 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 1), (823, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 823 1) = 32907264000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p823_3_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p823_3_2 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 823, 931, 961, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2469, 2793, 2883, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5761, 6479, 6517, 6727, 7161, 7407, 8379, 8649, 9053, 10241, 10571, 10633, 11319, 12369, 13167, 13671, 15637, 16709, 17283, 18259, 19437, 19551, 20181, 21483, 25513, 27159, 28861, 30723, 31713, 31899, 33957, 37107, 40327, 45353, 46911, 47089, 50127, 51849, 54777, 58311, 58653, 60543, 63371, 71687, 73997, 76539, 81477, 86583, 92169, 95139, 95697, 109459, 116963, 120981, 127813, 136059, 140733, 141267, 150381, 164331, 172007, 178591, 190113, 200849, 202027, 215061, 221991, 229617, 259749, 280643, 282289, 317471, 328377, 329623, 350889, 362943, 383439, 408177, 423801, 443597, 484747, 516021, 517979, 535773, 570339, 602547, 606081, 645183, 665973, 766213, 790903, 841929, 846867, 894691, 952413, 985131, 988869, 1052667, 1150317, 1204049, 1250137, 1330791, 1405943, 1454241, 1548063, 1553937, 1607319, 1807641, 1818243, 1964501, 2222297, 2298639, 2372709, 2525787, 2540601, 2684073, 2857239, 2966607, 3105179, 3393229, 3612147, 3625853, 3750411, 3992373, 4217829, 4362723, 4661811, 5332217, 5363491, 5536321, 5893503, 6262837, 6666891, 6895917, 7118127, 8052219, 8428343, 8699933, 8750959, 9315537, 9841601, 10179687, 10836441, 10877559, 11251233, 12653487, 13751507, 15027157, 15996651, 16090473, 16608963, 17680509, 18788511, 20000673, 23752603, 25285029, 26099799, 26252877, 27946611, 29524803, 30539061, 32632677, 37325519, 38754247, 41254521, 45081471, 47989953, 48271419, 49826889, 56365533, 58998401, 60899531, 68891207, 71257809, 75855087, 78299397, 78758631, 88574409, 96260549, 105190099, 111976557, 116262741, 123763563, 135244413, 165298727, 166268221, 176995203, 182698593, 206673621, 213773427, 261278633, 271279729, 288781647, 315570297, 335929671, 348788223, 426296717, 495896181, 498804663, 530985609, 548095779, 620020863, 736330693, 783835899, 813839187, 866344941, 946710891, 1157091089, 1278890151, 1487688543, 1496413989, 1828950431, 2208992079, 2351507697, 2441517561, 2984077019, 3471273267, 3836670453, 5154314851, 5486851293, 6626976237, 8099637623, 8952231057, 10413819801, 15462944553, 16460553879, 24298912869, 26856693171, 46388833659, 56697463361, 72896738607, 170092390083]

private def chk_p823_3_2 : Bool :=
  let pref := divs_p823_3_2.take 7
  let rest := divs_p823_3_2.drop 7
  strictlyInc divs_p823_3_2 &&
  divs_p823_3_2.all (fun d => 510277170249 % d == 0 && decide (d < 510277170249)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p823_3_2.sum = 510876365751)

private lemma cov_p823_3_2 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 510277170249 ∧ d < 510277170249) ∧ Covered D 7 510876365744 := by
  have hchk : chk_p823_3_2 = true := by decide +kernel
  unfold chk_p823_3_2 at hchk
  set pref := divs_p823_3_2.take 7 with hpref
  set rest := divs_p823_3_2.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p823_3_2.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p823_3_2 := List.take_append_drop 7 divs_p823_3_2
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p823_3_2.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p823_3_2.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p823_3_2.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p823_3_2 {q : ℕ} (hq : q.Prime) (hmin : 825 ≤ q) :
    Nat.Coprime 510277170249 q := by
  have heq : 510277170249 = 3 ^ 2 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1 * 31 ^ 2 * 823 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_823 : Nat.Coprime (823 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_823)))))

private lemma close_p823_3_2 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 825 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 510277170249 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (510277170249 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (510277170249 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p823_3_2
  have hPmax : ∀ a b c, 825 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      510277170249 * a * b * c < 10 ^ 21 → c ≤ 2872 ∧ a * b * c ≤ 1959719262 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 2873 ≤ c := by omega
      have hmul : 510277170249 * 825 * 827 * 2873 ≤ 510277170249 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 510277170249 * 825 * 827 * 2873 := by decide
      omega
    · by_contra hnot
      have hp : 1959719263 ≤ a * b * c := by omega
      have hmul : 510277170249 * 1959719263 ≤ 510277170249 * a * b * c := by
        calc 510277170249 * 1959719263 ≤ 510277170249 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 510277170249 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 510277170249 * 1959719263 := by decide
      omega
  have hsn : ∀ n, n = 510277170249 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 1021153536000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (823, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 * sigmaPE 823 1) = 1021153536000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 510277170249 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 1021153536000 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (823, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 * sigmaPE 823 1) = 1021153536000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p823_3_2 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p823_4_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 823, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2469, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5761, 6479, 6517, 7161, 7203, 7407, 8379, 9053, 10241, 10633, 11319, 12369, 13167, 13671, 15637, 16709, 17283, 19437, 19551, 21483, 21609, 25513, 26411, 27159, 28861, 30723, 31899, 33957, 37107, 40327, 45353, 45619, 46911, 50127, 51849, 58311, 58653, 63371, 71687, 74431, 76539, 79233, 81477, 86583, 92169, 95697, 109459, 116963, 120981, 136059, 136857, 140733, 150381, 172007, 178591, 190113, 202027, 215061, 223293, 229617, 237699, 259749, 280643, 282289, 317471, 328377, 350889, 362943, 408177, 410571, 443597, 484747, 501809, 516021, 535773, 570339, 606081, 645183, 669879, 766213, 818741, 841929, 846867, 952413, 985131, 1052667, 1204049, 1250137, 1330791, 1414189, 1454241, 1505427, 1548063, 1607319, 1818243, 1964501, 1976023, 2222297, 2298639, 2456223, 2525787, 2540601, 2857239, 3105179, 3393229, 3612147, 3750411, 3992373, 4242567, 4362723, 4516281, 5332217, 5363491, 5893503, 5928069, 6666891, 6895917, 7368669, 8428343, 8750959, 9315537, 10179687, 10836441, 11251233, 12727701, 13751507, 15556079, 15996651, 16090473, 17680509, 17784207, 20000673, 21736253, 23752603, 25285029, 26252877, 27946611, 30539061, 37325519, 37544437, 41254521, 46668237, 47989953, 48271419, 58998401, 61256713, 65208759, 71257809, 75855087, 78758631, 96260549, 111976557, 112633311, 123763563, 140004711, 166268221, 176995203, 183770139, 195626277, 213773427, 261278633, 288781647, 335929671, 337899933, 412988807, 498804663, 530985609, 551310417, 673823843, 783835899, 866344941, 1163877547, 1238966421, 1496413989, 1828950431, 2021471529, 2351507697, 3491632641, 3716899263, 5486851293, 6064414587, 10474897923, 12802653017, 16460553879, 38407959051]

private def chk_p823_4_1 : Bool :=
  let pref := divs_p823_4_1.take 7
  let rest := divs_p823_4_1.drop 7
  strictlyInc divs_p823_4_1 &&
  divs_p823_4_1.all (fun d => 115223877153 % d == 0 && decide (d < 115223877153)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p823_4_1.sum = 115209239007)

private lemma cov_p823_4_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 115223877153 ∧ d < 115223877153) ∧ Covered D 7 115209239000 := by
  have hchk : chk_p823_4_1 = true := by decide +kernel
  unfold chk_p823_4_1 at hchk
  set pref := divs_p823_4_1.take 7 with hpref
  set rest := divs_p823_4_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p823_4_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p823_4_1 := List.take_append_drop 7 divs_p823_4_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p823_4_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p823_4_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p823_4_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p823_4_1 {q : ℕ} (hq : q.Prime) (hmin : 825 ≤ q) :
    Nat.Coprime 115223877153 q := by
  have heq : 115223877153 = 3 ^ 2 * 7 ^ 4 * 11 ^ 1 * 19 ^ 1 * 31 * 823 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_823 : Nat.Coprime (823 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_823)))))

private lemma close_p823_4_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 825 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 115223877153 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (115223877153 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (115223877153 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p823_4_1
  have hPmax : ∀ a b c, 825 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      115223877153 * a * b * c < 10 ^ 21 → c ≤ 12720 ∧ a * b * c ≤ 8678756736 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 12721 ≤ c := by omega
      have hmul : 115223877153 * 825 * 827 * 12721 ≤ 115223877153 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 115223877153 * 825 * 827 * 12721 := by decide
      omega
    · by_contra hnot
      have hp : 8678756737 ≤ a * b * c := by omega
      have hmul : 115223877153 * 8678756737 ≤ 115223877153 * a * b * c := by
        calc 115223877153 * 8678756737 ≤ 115223877153 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 115223877153 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 115223877153 * 8678756737 := by decide
      omega
  have hsn : ∀ n, n = 115223877153 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 230433116160 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (823, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 823 1) = 230433116160 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 115223877153 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 230433116160 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (823, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 823 1) = 230433116160 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p823_4_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p823_5_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 823, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2469, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5761, 6479, 6517, 7161, 7203, 7407, 8379, 9053, 10241, 10633, 11319, 12369, 13167, 13671, 15637, 16709, 16807, 17283, 19437, 19551, 21483, 21609, 25513, 26411, 27159, 28861, 30723, 31899, 33957, 37107, 40327, 45353, 45619, 46911, 50127, 50421, 51849, 58311, 58653, 63371, 71687, 74431, 76539, 79233, 81477, 86583, 92169, 95697, 109459, 116963, 120981, 136059, 136857, 140733, 150381, 151263, 172007, 178591, 184877, 190113, 202027, 215061, 223293, 229617, 237699, 259749, 280643, 282289, 317471, 319333, 328377, 350889, 362943, 408177, 410571, 443597, 484747, 501809, 516021, 521017, 535773, 554631, 570339, 606081, 645183, 669879, 766213, 818741, 841929, 846867, 952413, 957999, 985131, 1052667, 1204049, 1250137, 1330791, 1414189, 1454241, 1505427, 1548063, 1563051, 1607319, 1663893, 1818243, 1964501, 1976023, 2222297, 2298639, 2456223, 2525787, 2540601, 2857239, 2873997, 3105179, 3393229, 3512663, 3612147, 3750411, 3992373, 4242567, 4362723, 4516281, 4689153, 5332217, 5363491, 5731187, 5893503, 5928069, 6666891, 6895917, 7368669, 8428343, 8750959, 9315537, 9899323, 10179687, 10537989, 10836441, 11251233, 12727701, 13751507, 13832161, 15556079, 15996651, 16090473, 17193561, 17680509, 17784207, 20000673, 21736253, 23752603, 25285029, 26252877, 27946611, 29697969, 30539061, 31613967, 37325519, 37544437, 41254521, 41496483, 46668237, 47989953, 48271419, 51580683, 58998401, 61256713, 65208759, 71257809, 75855087, 78758631, 89093907, 96260549, 108892553, 111976557, 112633311, 123763563, 124489449, 140004711, 152153771, 166268221, 176995203, 183770139, 195626277, 213773427, 261278633, 262811059, 288781647, 326677659, 335929671, 337899933, 412988807, 428796991, 456461313, 498804663, 530985609, 551310417, 673823843, 783835899, 788433177, 866344941, 980032977, 1163877547, 1238966421, 1286390973, 1369383939, 1496413989, 1828950431, 2021471529, 2351507697, 2365299531, 2890921649, 3491632641, 3716899263, 3859172919, 4716766901, 5486851293, 6064414587, 8147142829, 8672764947, 10474897923, 12802653017, 14150300703, 16460553879, 24441428487, 26018294841, 38407959051, 42450902109, 73324285461, 89618571119, 115223877153, 268855713357]

private def chk_p823_5_1 : Bool :=
  let pref := divs_p823_5_1.take 7
  let rest := divs_p823_5_1.drop 7
  strictlyInc divs_p823_5_1 &&
  divs_p823_5_1.all (fun d => 806567140071 % d == 0 && decide (d < 806567140071)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p823_5_1.sum = 806546941209)

private lemma cov_p823_5_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 806567140071 ∧ d < 806567140071) ∧ Covered D 7 806546941202 := by
  have hchk : chk_p823_5_1 = true := by decide +kernel
  unfold chk_p823_5_1 at hchk
  set pref := divs_p823_5_1.take 7 with hpref
  set rest := divs_p823_5_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p823_5_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p823_5_1 := List.take_append_drop 7 divs_p823_5_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p823_5_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p823_5_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p823_5_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p823_5_1 {q : ℕ} (hq : q.Prime) (hmin : 825 ≤ q) :
    Nat.Coprime 806567140071 q := by
  have heq : 806567140071 = 3 ^ 2 * 7 ^ 5 * 11 ^ 1 * 19 ^ 1 * 31 * 823 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 5) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 5
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_823 : Nat.Coprime (823 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_823)))))

private lemma close_p823_5_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 825 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 806567140071 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (806567140071 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (806567140071 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p823_5_1
  have hPmax : ∀ a b c, 825 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      806567140071 * a * b * c < 10 ^ 21 → c ≤ 1817 ∧ a * b * c ≤ 1239822390 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 1818 ≤ c := by omega
      have hmul : 806567140071 * 825 * 827 * 1818 ≤ 806567140071 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 806567140071 * 825 * 827 * 1818 := by decide
      omega
    · by_contra hnot
      have hp : 1239822391 ≤ a * b * c := by omega
      have hmul : 806567140071 * 1239822391 ≤ 806567140071 * a * b * c := by
        calc 806567140071 * 1239822391 ≤ 806567140071 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 806567140071 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 806567140071 * 1239822391 := by decide
      omega
  have hsn : ∀ n, n = 806567140071 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 1613114081280 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (823, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 823 1) = 1613114081280 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 806567140071 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 1613114081280 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (823, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 823 1) = 1613114081280 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p823_5_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private lemma close_box_823 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (7, 3, false), (11, 1, true), (19, 1, true), (31, 1, false), (823, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 825) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e7⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, e31⟩, xs5, h31, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨_, ep⟩, xs6, hp, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, he7, _⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases h19 with ⟨_, rfl, _, he19_eq⟩
  rcases h31 with ⟨_, rfl, he31, _⟩
  rcases hp with ⟨_, rfl, hep, _⟩
  dsimp only at he3_eq he7 he11_eq he19_eq he31 hep
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  have he19 : e19 = 1 := (he19_eq rfl).symm
  subst he3 he11 he19
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1, _, hf1, h12, _, hq2, _, hf2, h23, _, hq3, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 2), (7, e7), (11, 1), (19, 1), (31, e31), (823, ep)] ++ [(q1, f1), (q2, f2), (q3, f3)])).prod) =
      3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  dsimp only at hn hweird hdef
  rw [hn_eq] at hn hweird hdef
  have h7_ge : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
  have h31_ge : 31 ^ 1 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) he31
  have h31_ge1 : 31 ≤ 31 ^ e31 := by simpa using h31_ge
  have hp_ge : 823 ^ 1 ≤ 823 ^ ep := Nat.pow_le_pow_right (by decide) hep
  have hq1m : 825 ≤ q1 := hq1_lo
  have hq2m : 827 ≤ q2 := by omega
  have hq3m : 829 ≤ q3 := by omega
  have gq1 : 825 ≤ q1 ^ f1 := le_trans hq1m (pow_ge_self (by omega) hf1)
  have gq2 : 827 ≤ q2 ^ f2 := le_trans hq2m (pow_ge_self (by omega) hf2)
  have gq3 : 829 ≤ q3 ^ f3 := le_trans hq3m (pow_ge_self (by omega) hf3)
  have hep1 : ep = 1 := by
    by_contra hnot
    have hp2 : 823 ^ 2 ≤ 823 ^ ep := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 2 * 825 * 827 * 829 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 2 * 825 * 827 * 829 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hf1_2 : 825 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 1 * 825 ^ 2 * 827 * 829 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 1 * 825 ^ 2 * 827 * 829 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hf2_2 : 827 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 1 * 825 * 827 ^ 2 * 829 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 1 * 825 * 827 ^ 2 * 829 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hf3_2 : 829 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 1 * 825 * 827 * 829 ^ 2 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 823 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 ^ 1 * 825 * 827 * 829 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  subst hep1 hf1_eq hf2_eq hf3_eq
  simp only [pow_one] at hn hweird hdef
  have he7_le : e7 ≤ 5 := by
    by_contra hnot
    have h7_6 : 7 ^ 6 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 823 * 825 * 827 * 829 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 823 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 823 * 825 * 827 * 829 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have he31_le : e31 ≤ 2 := by
    by_contra hnot
    have h31_3 : 31 ^ 3 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 823 * 825 * 827 * 829 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 823 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 823 * 825 * 827 * 829 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  interval_cases e7 <;> interval_cases e31
  · have hmeq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 823 = 16460553879 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p823_3_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 823 = 510277170249 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p823_3_2 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 * 823 = 115223877153 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p823_4_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 823 * 825 * 827 * 829 := by decide
    have hmul : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 823 * 825 * 827 * 829 ≤
        3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 823 * q1 * q2 * q3 := by gcongr
    omega
  · have hmeq : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 * 823 = 806567140071 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p823_5_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 823 * 825 * 827 * 829 := by decide
    have hmul : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 823 * 825 * 827 * 829 ≤
        3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 823 * q1 * q2 * q3 := by gcongr
    omega


private def divs_p829_3_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 829, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2487, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5803, 6479, 6517, 7161, 7461, 8379, 9119, 10241, 10633, 11319, 12369, 13167, 13671, 15751, 16709, 17409, 19437, 19551, 21483, 25699, 27357, 28861, 30723, 31899, 33957, 37107, 40621, 45353, 47253, 50127, 52227, 58311, 58653, 63833, 71687, 77097, 82071, 86583, 92169, 95697, 110257, 116963, 121863, 136059, 141759, 150381, 173261, 179893, 191499, 202027, 215061, 231291, 259749, 282689, 284347, 317471, 330771, 350889, 365589, 408177, 446831, 488281, 519783, 539679, 574497, 606081, 645183, 771799, 848067, 853041, 952413, 992313, 1052667, 1212827, 1259251, 1340493, 1464843, 1559349, 1619037, 1818243, 1978823, 2222297, 2315397, 2544201, 2559123, 2857239, 3127817, 3417967, 3638481, 3777753, 4021479, 4394529, 5371091, 5402593, 5936469, 6666891, 6946191, 8489789, 8814757, 9383451, 10253901, 10915443, 11333259, 13851761, 16113273, 16207779, 17809407, 20000673, 23925769, 25469367, 26444271, 28150353, 30761703, 37597637, 41555283, 48339819, 48623337, 59428523, 71777307, 76408101, 79332813, 96962327, 112792911, 124665849, 167480383, 178285569, 215331921, 263183459, 290886981, 338378733, 502441149, 534856707, 789550377, 872660943, 1507323447, 1842284213, 2368651131, 5526852639]

private def chk_p829_3_1 : Bool :=
  let pref := divs_p829_3_1.take 7
  let rest := divs_p829_3_1.drop 7
  strictlyInc divs_p829_3_1 &&
  divs_p829_3_1.all (fun d => 16580557917 % d == 0 && decide (d < 16580557917)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p829_3_1.sum = 16566322083)

private lemma cov_p829_3_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 16580557917 ∧ d < 16580557917) ∧ Covered D 7 16566322076 := by
  have hchk : chk_p829_3_1 = true := by decide +kernel
  unfold chk_p829_3_1 at hchk
  set pref := divs_p829_3_1.take 7 with hpref
  set rest := divs_p829_3_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p829_3_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p829_3_1 := List.take_append_drop 7 divs_p829_3_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p829_3_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p829_3_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p829_3_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p829_3_1 {q : ℕ} (hq : q.Prime) (hmin : 831 ≤ q) :
    Nat.Coprime 16580557917 q := by
  have heq : 16580557917 = 3 ^ 2 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1 * 31 * 829 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_829 : Nat.Coprime (829 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_829)))))

private lemma close_p829_3_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 831 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 16580557917 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (16580557917 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (16580557917 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p829_3_1
  have hPmax : ∀ a b c, 831 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      16580557917 * a * b * c < 10 ^ 21 → c ≤ 87127 ∧ a * b * c ≤ 60311601395 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 87128 ≤ c := by omega
      have hmul : 16580557917 * 831 * 833 * 87128 ≤ 16580557917 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 16580557917 * 831 * 833 * 87128 := by decide
      omega
    · by_contra hnot
      have hp : 60311601396 ≤ a * b * c := by omega
      have hmul : 16580557917 * 60311601396 ≤ 16580557917 * a * b * c := by
        calc 16580557917 * 60311601396 ≤ 16580557917 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 16580557917 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 16580557917 * 60311601396 := by decide
      omega
  have hsn : ∀ n, n = 16580557917 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 33146880000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 1), (829, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 829 1) = 33146880000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 16580557917 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 33146880000 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 1), (829, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 829 1) = 33146880000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p829_3_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p829_3_2 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 829, 931, 961, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2487, 2793, 2883, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5803, 6479, 6517, 6727, 7161, 7461, 8379, 8649, 9119, 10241, 10571, 10633, 11319, 12369, 13167, 13671, 15751, 16709, 17409, 18259, 19437, 19551, 20181, 21483, 25699, 27357, 28861, 30723, 31713, 31899, 33957, 37107, 40621, 45353, 47089, 47253, 50127, 52227, 54777, 58311, 58653, 60543, 63833, 71687, 73997, 77097, 82071, 86583, 92169, 95139, 95697, 110257, 116963, 121863, 127813, 136059, 141267, 141759, 150381, 164331, 173261, 179893, 191499, 200849, 202027, 215061, 221991, 231291, 259749, 282689, 284347, 317471, 329623, 330771, 350889, 365589, 383439, 408177, 423801, 446831, 488281, 517979, 519783, 539679, 574497, 602547, 606081, 645183, 665973, 771799, 796669, 848067, 853041, 894691, 952413, 988869, 992313, 1052667, 1150317, 1212827, 1259251, 1340493, 1405943, 1464843, 1553937, 1559349, 1619037, 1807641, 1818243, 1978823, 2222297, 2315397, 2390007, 2544201, 2559123, 2684073, 2857239, 2966607, 3127817, 3417967, 3625853, 3638481, 3777753, 4021479, 4217829, 4394529, 4661811, 5371091, 5402593, 5576683, 5936469, 6262837, 6666891, 6946191, 7170021, 8052219, 8489789, 8763359, 8814757, 9383451, 9841601, 10253901, 10877559, 10915443, 11333259, 12653487, 13851761, 15136711, 16113273, 16207779, 16730049, 17809407, 18788511, 20000673, 23925769, 25469367, 26290077, 26444271, 28150353, 29524803, 30761703, 32632677, 37597637, 39036781, 41555283, 45410133, 48339819, 48623337, 50190147, 56365533, 59428523, 61343513, 68891207, 71777307, 76408101, 78870231, 79332813, 88574409, 96962327, 105956977, 112792911, 117110343, 124665849, 136230399, 166503821, 167480383, 178285569, 184030539, 206673621, 215331921, 263183459, 273257467, 290886981, 317870931, 338378733, 351331029, 429404591, 499511463, 502441149, 534856707, 552091617, 620020863, 741698839, 789550377, 819772401, 872660943, 953612793, 1165526747, 1288213773, 1498534389, 1507323447, 1842284213, 2225096517, 2368651131, 2459317203, 3005832137, 3496580241, 3864641319, 5191891873, 5526852639, 6675289551, 8158687229, 9017496411, 10489740723, 15575675619, 16580557917, 24476061687, 27052489233, 46727026857, 57110810603, 73428185061, 171332431809]

private def chk_p829_3_2 : Bool :=
  let pref := divs_p829_3_2.take 7
  let rest := divs_p829_3_2.drop 7
  strictlyInc divs_p829_3_2 &&
  divs_p829_3_2.all (fun d => 513997295427 % d == 0 && decide (d < 513997295427)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p829_3_2.sum = 514591824573)

private lemma cov_p829_3_2 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 513997295427 ∧ d < 513997295427) ∧ Covered D 7 514591824566 := by
  have hchk : chk_p829_3_2 = true := by decide +kernel
  unfold chk_p829_3_2 at hchk
  set pref := divs_p829_3_2.take 7 with hpref
  set rest := divs_p829_3_2.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p829_3_2.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p829_3_2 := List.take_append_drop 7 divs_p829_3_2
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p829_3_2.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p829_3_2.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p829_3_2.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p829_3_2 {q : ℕ} (hq : q.Prime) (hmin : 831 ≤ q) :
    Nat.Coprime 513997295427 q := by
  have heq : 513997295427 = 3 ^ 2 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1 * 31 ^ 2 * 829 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_829 : Nat.Coprime (829 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_829)))))

private lemma close_p829_3_2 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 831 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 513997295427 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (513997295427 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (513997295427 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p829_3_2
  have hPmax : ∀ a b c, 831 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      513997295427 * a * b * c < 10 ^ 21 → c ≤ 2810 ∧ a * b * c ≤ 1945535528 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 2811 ≤ c := by omega
      have hmul : 513997295427 * 831 * 833 * 2811 ≤ 513997295427 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 513997295427 * 831 * 833 * 2811 := by decide
      omega
    · by_contra hnot
      have hp : 1945535529 ≤ a * b * c := by omega
      have hmul : 513997295427 * 1945535529 ≤ 513997295427 * a * b * c := by
        calc 513997295427 * 1945535529 ≤ 513997295427 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 513997295427 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 513997295427 * 1945535529 := by decide
      omega
  have hsn : ∀ n, n = 513997295427 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 1028589120000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (829, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 * sigmaPE 829 1) = 1028589120000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 513997295427 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 1028589120000 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (829, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 * sigmaPE 829 1) = 1028589120000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p829_3_2 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p829_4_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 829, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2487, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5803, 6479, 6517, 7161, 7203, 7461, 8379, 9119, 10241, 10633, 11319, 12369, 13167, 13671, 15751, 16709, 17409, 19437, 19551, 21483, 21609, 25699, 26411, 27357, 28861, 30723, 31899, 33957, 37107, 40621, 45353, 45619, 47253, 50127, 52227, 58311, 58653, 63833, 71687, 74431, 77097, 79233, 82071, 86583, 92169, 95697, 110257, 116963, 121863, 136059, 136857, 141759, 150381, 173261, 179893, 191499, 202027, 215061, 223293, 231291, 237699, 259749, 282689, 284347, 317471, 330771, 350889, 365589, 408177, 410571, 446831, 488281, 501809, 519783, 539679, 574497, 606081, 645183, 669879, 771799, 818741, 848067, 853041, 952413, 992313, 1052667, 1212827, 1259251, 1340493, 1414189, 1464843, 1505427, 1559349, 1619037, 1818243, 1978823, 1990429, 2222297, 2315397, 2456223, 2544201, 2559123, 2857239, 3127817, 3417967, 3638481, 3777753, 4021479, 4242567, 4394529, 4516281, 5371091, 5402593, 5936469, 5971287, 6666891, 6946191, 7368669, 8489789, 8814757, 9383451, 10253901, 10915443, 11333259, 12727701, 13851761, 15556079, 16113273, 16207779, 17809407, 17913861, 20000673, 21894719, 23925769, 25469367, 26444271, 28150353, 30761703, 37597637, 37818151, 41555283, 46668237, 48339819, 48623337, 59428523, 61703299, 65684157, 71777307, 76408101, 79332813, 96962327, 112792911, 113454453, 124665849, 140004711, 167480383, 178285569, 185109897, 197052471, 215331921, 263183459, 290886981, 338378733, 340363359, 415999661, 502441149, 534856707, 555329691, 678736289, 789550377, 872660943, 1172362681, 1247998983, 1507323447, 1842284213, 2036208867, 2368651131, 3517088043, 3743996949, 5526852639, 6108626601, 10551264129, 12895989491, 16580557917, 38687968473]

private def chk_p829_4_1 : Bool :=
  let pref := divs_p829_4_1.take 7
  let rest := divs_p829_4_1.drop 7
  strictlyInc divs_p829_4_1 &&
  divs_p829_4_1.all (fun d => 116063905419 % d == 0 && decide (d < 116063905419)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p829_4_1.sum = 116047121781)

private lemma cov_p829_4_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 116063905419 ∧ d < 116063905419) ∧ Covered D 7 116047121774 := by
  have hchk : chk_p829_4_1 = true := by decide +kernel
  unfold chk_p829_4_1 at hchk
  set pref := divs_p829_4_1.take 7 with hpref
  set rest := divs_p829_4_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p829_4_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p829_4_1 := List.take_append_drop 7 divs_p829_4_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p829_4_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p829_4_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p829_4_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p829_4_1 {q : ℕ} (hq : q.Prime) (hmin : 831 ≤ q) :
    Nat.Coprime 116063905419 q := by
  have heq : 116063905419 = 3 ^ 2 * 7 ^ 4 * 11 ^ 1 * 19 ^ 1 * 31 * 829 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_829 : Nat.Coprime (829 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_829)))))

private lemma close_p829_4_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 831 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 116063905419 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (116063905419 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (116063905419 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p829_4_1
  have hPmax : ∀ a b c, 831 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      116063905419 * a * b * c < 10 ^ 21 → c ≤ 12446 ∧ a * b * c ≤ 8615943056 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 12447 ≤ c := by omega
      have hmul : 116063905419 * 831 * 833 * 12447 ≤ 116063905419 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 116063905419 * 831 * 833 * 12447 := by decide
      omega
    · by_contra hnot
      have hp : 8615943057 ≤ a * b * c := by omega
      have hmul : 116063905419 * 8615943057 ≤ 116063905419 * a * b * c := by
        calc 116063905419 * 8615943057 ≤ 116063905419 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 116063905419 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 116063905419 * 8615943057 := by decide
      omega
  have hsn : ∀ n, n = 116063905419 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 232111027200 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (829, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 829 1) = 232111027200 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 116063905419 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 232111027200 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (829, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 829 1) = 232111027200 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p829_4_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p829_5_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 829, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2487, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 5803, 6479, 6517, 7161, 7203, 7461, 8379, 9119, 10241, 10633, 11319, 12369, 13167, 13671, 15751, 16709, 16807, 17409, 19437, 19551, 21483, 21609, 25699, 26411, 27357, 28861, 30723, 31899, 33957, 37107, 40621, 45353, 45619, 47253, 50127, 50421, 52227, 58311, 58653, 63833, 71687, 74431, 77097, 79233, 82071, 86583, 92169, 95697, 110257, 116963, 121863, 136059, 136857, 141759, 150381, 151263, 173261, 179893, 184877, 191499, 202027, 215061, 223293, 231291, 237699, 259749, 282689, 284347, 317471, 319333, 330771, 350889, 365589, 408177, 410571, 446831, 488281, 501809, 519783, 521017, 539679, 554631, 574497, 606081, 645183, 669879, 771799, 818741, 848067, 853041, 952413, 957999, 992313, 1052667, 1212827, 1259251, 1340493, 1414189, 1464843, 1505427, 1559349, 1563051, 1619037, 1663893, 1818243, 1978823, 1990429, 2222297, 2315397, 2456223, 2544201, 2559123, 2857239, 2873997, 3127817, 3417967, 3512663, 3638481, 3777753, 4021479, 4242567, 4394529, 4516281, 4689153, 5371091, 5402593, 5731187, 5936469, 5971287, 6666891, 6946191, 7368669, 8489789, 8814757, 9383451, 9899323, 10253901, 10537989, 10915443, 11333259, 12727701, 13851761, 13933003, 15556079, 16113273, 16207779, 17193561, 17809407, 17913861, 20000673, 21894719, 23925769, 25469367, 26444271, 28150353, 29697969, 30761703, 31613967, 37597637, 37818151, 41555283, 41799009, 46668237, 48339819, 48623337, 51580683, 59428523, 61703299, 65684157, 71777307, 76408101, 79332813, 89093907, 96962327, 108892553, 112792911, 113454453, 124665849, 125397027, 140004711, 153263033, 167480383, 178285569, 185109897, 197052471, 215331921, 263183459, 264727057, 290886981, 326677659, 338378733, 340363359, 415999661, 431923093, 459789099, 502441149, 534856707, 555329691, 678736289, 789550377, 794181171, 872660943, 980032977, 1172362681, 1247998983, 1295769279, 1379367297, 1507323447, 1842284213, 2036208867, 2368651131, 2382543513, 2911997627, 3517088043, 3743996949, 3887307837, 4751154023, 5526852639, 6108626601, 8206538767, 8735992881, 10551264129, 12895989491, 14253462069, 16580557917, 24619616301, 26207978643, 38687968473, 42760386207, 73858848903, 90271926437, 116063905419, 270815779311]

private def chk_p829_5_1 : Bool :=
  let pref := divs_p829_5_1.take 7
  let rest := divs_p829_5_1.drop 7
  strictlyInc divs_p829_5_1 &&
  divs_p829_5_1.all (fun d => 812447337933 % d == 0 && decide (d < 812447337933)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p829_5_1.sum = 812412719667)

private lemma cov_p829_5_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 812447337933 ∧ d < 812447337933) ∧ Covered D 7 812412719660 := by
  have hchk : chk_p829_5_1 = true := by decide +kernel
  unfold chk_p829_5_1 at hchk
  set pref := divs_p829_5_1.take 7 with hpref
  set rest := divs_p829_5_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p829_5_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p829_5_1 := List.take_append_drop 7 divs_p829_5_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p829_5_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p829_5_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p829_5_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p829_5_1 {q : ℕ} (hq : q.Prime) (hmin : 831 ≤ q) :
    Nat.Coprime 812447337933 q := by
  have heq : 812447337933 = 3 ^ 2 * 7 ^ 5 * 11 ^ 1 * 19 ^ 1 * 31 * 829 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 5) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 5
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_829 : Nat.Coprime (829 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_829)))))

private lemma close_p829_5_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 831 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 812447337933 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (812447337933 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (812447337933 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p829_5_1
  have hPmax : ∀ a b c, 831 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      812447337933 * a * b * c < 10 ^ 21 → c ≤ 1778 ∧ a * b * c ≤ 1230849008 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 1779 ≤ c := by omega
      have hmul : 812447337933 * 831 * 833 * 1779 ≤ 812447337933 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 812447337933 * 831 * 833 * 1779 := by decide
      omega
    · by_contra hnot
      have hp : 1230849009 ≤ a * b * c := by omega
      have hmul : 812447337933 * 1230849009 ≤ 812447337933 * a * b * c := by
        calc 812447337933 * 1230849009 ≤ 812447337933 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 812447337933 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 812447337933 * 1230849009 := by decide
      omega
  have hsn : ∀ n, n = 812447337933 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 1624860057600 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (829, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 829 1) = 1624860057600 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 812447337933 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 1624860057600 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (829, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 829 1) = 1624860057600 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p829_5_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private lemma close_box_829 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (7, 3, false), (11, 1, true), (19, 1, true), (31, 1, false), (829, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 831) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e7⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, e31⟩, xs5, h31, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨_, ep⟩, xs6, hp, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, he7, _⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases h19 with ⟨_, rfl, _, he19_eq⟩
  rcases h31 with ⟨_, rfl, he31, _⟩
  rcases hp with ⟨_, rfl, hep, _⟩
  dsimp only at he3_eq he7 he11_eq he19_eq he31 hep
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  have he19 : e19 = 1 := (he19_eq rfl).symm
  subst he3 he11 he19
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1, _, hf1, h12, _, hq2, _, hf2, h23, _, hq3, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 2), (7, e7), (11, 1), (19, 1), (31, e31), (829, ep)] ++ [(q1, f1), (q2, f2), (q3, f3)])).prod) =
      3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 829 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  dsimp only at hn hweird hdef
  rw [hn_eq] at hn hweird hdef
  have h7_ge : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
  have h31_ge : 31 ^ 1 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) he31
  have h31_ge1 : 31 ≤ 31 ^ e31 := by simpa using h31_ge
  have hp_ge : 829 ^ 1 ≤ 829 ^ ep := Nat.pow_le_pow_right (by decide) hep
  have hq1m : 831 ≤ q1 := hq1_lo
  have hq2m : 833 ≤ q2 := by omega
  have hq3m : 835 ≤ q3 := by omega
  have gq1 : 831 ≤ q1 ^ f1 := le_trans hq1m (pow_ge_self (by omega) hf1)
  have gq2 : 833 ≤ q2 ^ f2 := le_trans hq2m (pow_ge_self (by omega) hf2)
  have gq3 : 835 ≤ q3 ^ f3 := le_trans hq3m (pow_ge_self (by omega) hf3)
  have hep1 : ep = 1 := by
    by_contra hnot
    have hp2 : 829 ^ 2 ≤ 829 ^ ep := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 2 * 831 * 833 * 835 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 829 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 2 * 831 * 833 * 835 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hf1_2 : 831 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 1 * 831 ^ 2 * 833 * 835 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 829 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 1 * 831 ^ 2 * 833 * 835 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hf2_2 : 833 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 1 * 831 * 833 ^ 2 * 835 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 829 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 1 * 831 * 833 ^ 2 * 835 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hf3_2 : 835 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 1 * 831 * 833 * 835 ^ 2 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 829 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 ^ 1 * 831 * 833 * 835 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  subst hep1 hf1_eq hf2_eq hf3_eq
  simp only [pow_one] at hn hweird hdef
  have he7_le : e7 ≤ 5 := by
    by_contra hnot
    have h7_6 : 7 ^ 6 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 829 * 831 * 833 * 835 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 829 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 829 * 831 * 833 * 835 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have he31_le : e31 ≤ 2 := by
    by_contra hnot
    have h31_3 : 31 ^ 3 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 829 * 831 * 833 * 835 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 829 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 829 * 831 * 833 * 835 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  interval_cases e7 <;> interval_cases e31
  · have hmeq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 829 = 16580557917 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p829_3_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 829 = 513997295427 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p829_3_2 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 * 829 = 116063905419 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p829_4_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 829 * 831 * 833 * 835 := by decide
    have hmul : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 829 * 831 * 833 * 835 ≤
        3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 829 * q1 * q2 * q3 := by gcongr
    omega
  · have hmeq : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 * 829 = 812447337933 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p829_5_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 829 * 831 * 833 * 835 := by decide
    have hmul : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 829 * 831 * 833 * 835 ≤
        3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 829 * q1 * q2 * q3 := by gcongr
    omega


private def divs_p859_3_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 859, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2577, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6013, 6479, 6517, 7161, 7731, 8379, 9449, 10241, 10633, 11319, 12369, 13167, 13671, 16321, 16709, 18039, 19437, 19551, 21483, 26629, 28347, 28861, 30723, 31899, 33957, 37107, 42091, 45353, 48963, 50127, 54117, 58311, 58653, 66143, 71687, 79887, 85041, 86583, 92169, 95697, 114247, 116963, 126273, 136059, 146889, 150381, 179531, 186403, 198429, 202027, 215061, 239661, 259749, 292919, 294637, 317471, 342741, 350889, 378819, 408177, 463001, 505951, 538593, 559209, 595287, 606081, 645183, 799729, 878757, 883911, 952413, 1028223, 1052667, 1256717, 1304821, 1389003, 1517853, 1615779, 1677627, 1818243, 2050433, 2222297, 2399187, 2636271, 2651733, 2857239, 3241007, 3541657, 3770151, 3914463, 4167009, 4553559, 5565461, 5598103, 6151299, 6666891, 7197561, 8797019, 9133747, 9723021, 10624971, 11310453, 11743389, 14353031, 16696383, 16794309, 18453897, 20000673, 24791599, 26391057, 27401241, 29169063, 31874913, 38958227, 43059093, 50089149, 50382927, 61579133, 74374797, 79173171, 82203723, 100471217, 116874681, 129177279, 173541193, 184737399, 223124391, 272707589, 301413651, 350624043, 520623579, 554212197, 818122767, 904240953, 1561870737, 1908953123, 2454368301, 5726859369]

private def chk_p859_3_1 : Bool :=
  let pref := divs_p859_3_1.take 7
  let rest := divs_p859_3_1.drop 7
  strictlyInc divs_p859_3_1 &&
  divs_p859_3_1.all (fun d => 17180578107 % d == 0 && decide (d < 17180578107)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p859_3_1.sum = 17164381893)

private lemma cov_p859_3_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 17180578107 ∧ d < 17180578107) ∧ Covered D 7 17164381886 := by
  have hchk : chk_p859_3_1 = true := by decide +kernel
  unfold chk_p859_3_1 at hchk
  set pref := divs_p859_3_1.take 7 with hpref
  set rest := divs_p859_3_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p859_3_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p859_3_1 := List.take_append_drop 7 divs_p859_3_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p859_3_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p859_3_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p859_3_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p859_3_1 {q : ℕ} (hq : q.Prime) (hmin : 861 ≤ q) :
    Nat.Coprime 17180578107 q := by
  have heq : 17180578107 = 3 ^ 2 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1 * 31 * 859 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_859 : Nat.Coprime (859 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_859)))))

private lemma close_p859_3_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 861 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 17180578107 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (17180578107 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (17180578107 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p859_3_1
  have hPmax : ∀ a b c, 861 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      17180578107 * a * b * c < 10 ^ 21 → c ≤ 78333 ∧ a * b * c ≤ 58205259088 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 78334 ≤ c := by omega
      have hmul : 17180578107 * 861 * 863 * 78334 ≤ 17180578107 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 17180578107 * 861 * 863 * 78334 := by decide
      omega
    · by_contra hnot
      have hp : 58205259089 ≤ a * b * c := by omega
      have hmul : 17180578107 * 58205259089 ≤ 17180578107 * a * b * c := by
        calc 17180578107 * 58205259089 ≤ 17180578107 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 17180578107 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 17180578107 * 58205259089 := by decide
      omega
  have hsn : ∀ n, n = 17180578107 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 34344960000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 1), (859, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 859 1) = 34344960000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 17180578107 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 34344960000 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 1), (859, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 859 1) = 34344960000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p859_3_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p859_3_2 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 859, 931, 961, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2577, 2793, 2883, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6013, 6479, 6517, 6727, 7161, 7731, 8379, 8649, 9449, 10241, 10571, 10633, 11319, 12369, 13167, 13671, 16321, 16709, 18039, 18259, 19437, 19551, 20181, 21483, 26629, 28347, 28861, 30723, 31713, 31899, 33957, 37107, 42091, 45353, 47089, 48963, 50127, 54117, 54777, 58311, 58653, 60543, 66143, 71687, 73997, 79887, 85041, 86583, 92169, 95139, 95697, 114247, 116963, 126273, 127813, 136059, 141267, 146889, 150381, 164331, 179531, 186403, 198429, 200849, 202027, 215061, 221991, 239661, 259749, 292919, 294637, 317471, 329623, 342741, 350889, 378819, 383439, 408177, 423801, 463001, 505951, 517979, 538593, 559209, 595287, 602547, 606081, 645183, 665973, 799729, 825499, 878757, 883911, 894691, 952413, 988869, 1028223, 1052667, 1150317, 1256717, 1304821, 1389003, 1405943, 1517853, 1553937, 1615779, 1677627, 1807641, 1818243, 2050433, 2222297, 2399187, 2476497, 2636271, 2651733, 2684073, 2857239, 2966607, 3241007, 3541657, 3625853, 3770151, 3914463, 4167009, 4217829, 4553559, 4661811, 5565461, 5598103, 5778493, 6151299, 6262837, 6666891, 7197561, 7429491, 8052219, 8797019, 9080489, 9133747, 9723021, 9841601, 10624971, 10877559, 11310453, 11743389, 12653487, 14353031, 15684481, 16696383, 16794309, 17335479, 18453897, 18788511, 20000673, 24791599, 26391057, 27241467, 27401241, 29169063, 29524803, 31874913, 32632677, 38958227, 40449451, 43059093, 47053443, 50089149, 50382927, 52006437, 56365533, 61579133, 63563423, 68891207, 74374797, 79173171, 81724401, 82203723, 88574409, 100471217, 109791367, 116874681, 121348353, 129177279, 141160329, 172529291, 173541193, 184737399, 190690269, 206673621, 223124391, 272707589, 283146157, 301413651, 329374101, 350624043, 364045059, 444943961, 517587873, 520623579, 554212197, 572070807, 620020863, 768539569, 818122767, 849438471, 904240953, 988122303, 1207705037, 1334831883, 1552763619, 1561870737, 1908953123, 2305618707, 2454368301, 2548315413, 3114607727, 3623115111, 4004495649, 5379776983, 5726859369, 6916856121, 8453935259, 9343823181, 10869345333, 16139330949, 17180578107, 25361805777, 28031469543, 48417992847, 59177546813, 76085417331, 177532640439]

private def chk_p859_3_2 : Bool :=
  let pref := divs_p859_3_2.take 7
  let rest := divs_p859_3_2.drop 7
  strictlyInc divs_p859_3_2 &&
  divs_p859_3_2.all (fun d => 532597921317 % d == 0 && decide (d < 532597921317)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p859_3_2.sum = 533169118683)

private lemma cov_p859_3_2 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 532597921317 ∧ d < 532597921317) ∧ Covered D 7 533169118676 := by
  have hchk : chk_p859_3_2 = true := by decide +kernel
  unfold chk_p859_3_2 at hchk
  set pref := divs_p859_3_2.take 7 with hpref
  set rest := divs_p859_3_2.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p859_3_2.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p859_3_2 := List.take_append_drop 7 divs_p859_3_2
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p859_3_2.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p859_3_2.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p859_3_2.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p859_3_2 {q : ℕ} (hq : q.Prime) (hmin : 861 ≤ q) :
    Nat.Coprime 532597921317 q := by
  have heq : 532597921317 = 3 ^ 2 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1 * 31 ^ 2 * 859 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_859 : Nat.Coprime (859 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_859)))))

private lemma close_p859_3_2 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 861 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 532597921317 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (532597921317 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (532597921317 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p859_3_2
  have hPmax : ∀ a b c, 861 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      532597921317 * a * b * c < 10 ^ 21 → c ≤ 2526 ∧ a * b * c ≤ 1877589002 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 2527 ≤ c := by omega
      have hmul : 532597921317 * 861 * 863 * 2527 ≤ 532597921317 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 532597921317 * 861 * 863 * 2527 := by decide
      omega
    · by_contra hnot
      have hp : 1877589003 ≤ a * b * c := by omega
      have hmul : 532597921317 * 1877589003 ≤ 532597921317 * a * b * c := by
        calc 532597921317 * 1877589003 ≤ 532597921317 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 532597921317 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 532597921317 * 1877589003 := by decide
      omega
  have hsn : ∀ n, n = 532597921317 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 1065767040000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (859, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 * sigmaPE 859 1) = 1065767040000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 532597921317 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 1065767040000 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (859, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 * sigmaPE 859 1) = 1065767040000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p859_3_2 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p859_4_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 859, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2577, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6013, 6479, 6517, 7161, 7203, 7731, 8379, 9449, 10241, 10633, 11319, 12369, 13167, 13671, 16321, 16709, 18039, 19437, 19551, 21483, 21609, 26411, 26629, 28347, 28861, 30723, 31899, 33957, 37107, 42091, 45353, 45619, 48963, 50127, 54117, 58311, 58653, 66143, 71687, 74431, 79233, 79887, 85041, 86583, 92169, 95697, 114247, 116963, 126273, 136059, 136857, 146889, 150381, 179531, 186403, 198429, 202027, 215061, 223293, 237699, 239661, 259749, 292919, 294637, 317471, 342741, 350889, 378819, 408177, 410571, 463001, 501809, 505951, 538593, 559209, 595287, 606081, 645183, 669879, 799729, 818741, 878757, 883911, 952413, 1028223, 1052667, 1256717, 1304821, 1389003, 1414189, 1505427, 1517853, 1615779, 1677627, 1818243, 2050433, 2062459, 2222297, 2399187, 2456223, 2636271, 2651733, 2857239, 3241007, 3541657, 3770151, 3914463, 4167009, 4242567, 4516281, 4553559, 5565461, 5598103, 6151299, 6187377, 6666891, 7197561, 7368669, 8797019, 9133747, 9723021, 10624971, 11310453, 11743389, 12727701, 14353031, 15556079, 16696383, 16794309, 18453897, 18562131, 20000673, 22687049, 24791599, 26391057, 27401241, 29169063, 31874913, 38958227, 39186721, 43059093, 46668237, 50089149, 50382927, 61579133, 63936229, 68061147, 74374797, 79173171, 82203723, 100471217, 116874681, 117560163, 129177279, 140004711, 173541193, 184737399, 191808687, 204183441, 223124391, 272707589, 301413651, 350624043, 352680489, 431053931, 520623579, 554212197, 575426061, 703298519, 818122767, 904240953, 1214788351, 1293161793, 1561870737, 1908953123, 2109895557, 2454368301, 3644365053, 3879485379, 5726859369, 6329686671, 10933095159, 13362671861, 17180578107, 40088015583]

private def chk_p859_4_1 : Bool :=
  let pref := divs_p859_4_1.take 7
  let rest := divs_p859_4_1.drop 7
  strictlyInc divs_p859_4_1 &&
  divs_p859_4_1.all (fun d => 120264046749 % d == 0 && decide (d < 120264046749)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p859_4_1.sum = 120236535651)

private lemma cov_p859_4_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 120264046749 ∧ d < 120264046749) ∧ Covered D 7 120236535644 := by
  have hchk : chk_p859_4_1 = true := by decide +kernel
  unfold chk_p859_4_1 at hchk
  set pref := divs_p859_4_1.take 7 with hpref
  set rest := divs_p859_4_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p859_4_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p859_4_1 := List.take_append_drop 7 divs_p859_4_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p859_4_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p859_4_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p859_4_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p859_4_1 {q : ℕ} (hq : q.Prime) (hmin : 861 ≤ q) :
    Nat.Coprime 120264046749 q := by
  have heq : 120264046749 = 3 ^ 2 * 7 ^ 4 * 11 ^ 1 * 19 ^ 1 * 31 * 859 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_859 : Nat.Coprime (859 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_859)))))

private lemma close_p859_4_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 861 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 120264046749 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (120264046749 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (120264046749 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p859_4_1
  have hPmax : ∀ a b c, 861 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      120264046749 * a * b * c < 10 ^ 21 → c ≤ 11190 ∧ a * b * c ≤ 8315037012 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 11191 ≤ c := by omega
      have hmul : 120264046749 * 861 * 863 * 11191 ≤ 120264046749 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 120264046749 * 861 * 863 * 11191 := by decide
      omega
    · by_contra hnot
      have hp : 8315037013 ≤ a * b * c := by omega
      have hmul : 120264046749 * 8315037013 ≤ 120264046749 * a * b * c := by
        calc 120264046749 * 8315037013 ≤ 120264046749 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 120264046749 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 120264046749 * 8315037013 := by decide
      omega
  have hsn : ∀ n, n = 120264046749 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 240500582400 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (859, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 859 1) = 240500582400 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 120264046749 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 240500582400 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (859, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 859 1) = 240500582400 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p859_4_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p859_5_1 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 859, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2577, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6013, 6479, 6517, 7161, 7203, 7731, 8379, 9449, 10241, 10633, 11319, 12369, 13167, 13671, 16321, 16709, 16807, 18039, 19437, 19551, 21483, 21609, 26411, 26629, 28347, 28861, 30723, 31899, 33957, 37107, 42091, 45353, 45619, 48963, 50127, 50421, 54117, 58311, 58653, 66143, 71687, 74431, 79233, 79887, 85041, 86583, 92169, 95697, 114247, 116963, 126273, 136059, 136857, 146889, 150381, 151263, 179531, 184877, 186403, 198429, 202027, 215061, 223293, 237699, 239661, 259749, 292919, 294637, 317471, 319333, 342741, 350889, 378819, 408177, 410571, 463001, 501809, 505951, 521017, 538593, 554631, 559209, 595287, 606081, 645183, 669879, 799729, 818741, 878757, 883911, 952413, 957999, 1028223, 1052667, 1256717, 1304821, 1389003, 1414189, 1505427, 1517853, 1563051, 1615779, 1663893, 1677627, 1818243, 2050433, 2062459, 2222297, 2399187, 2456223, 2636271, 2651733, 2857239, 2873997, 3241007, 3512663, 3541657, 3770151, 3914463, 4167009, 4242567, 4516281, 4553559, 4689153, 5565461, 5598103, 5731187, 6151299, 6187377, 6666891, 7197561, 7368669, 8797019, 9133747, 9723021, 9899323, 10537989, 10624971, 11310453, 11743389, 12727701, 14353031, 14437213, 15556079, 16696383, 16794309, 17193561, 18453897, 18562131, 20000673, 22687049, 24791599, 26391057, 27401241, 29169063, 29697969, 31613967, 31874913, 38958227, 39186721, 43059093, 43311639, 46668237, 50089149, 50382927, 51580683, 61579133, 63936229, 68061147, 74374797, 79173171, 82203723, 89093907, 100471217, 108892553, 116874681, 117560163, 129177279, 129934917, 140004711, 158809343, 173541193, 184737399, 191808687, 204183441, 223124391, 272707589, 274307047, 301413651, 326677659, 350624043, 352680489, 431053931, 447553603, 476428029, 520623579, 554212197, 575426061, 703298519, 818122767, 822921141, 904240953, 980032977, 1214788351, 1293161793, 1342660809, 1429284087, 1561870737, 1908953123, 2109895557, 2454368301, 2468763423, 3017377517, 3644365053, 3879485379, 4027982427, 4923089633, 5726859369, 6329686671, 8503518457, 9052132551, 10933095159, 13362671861, 14769268899, 17180578107, 25510555371, 27156397653, 40088015583, 44307806697, 76531666113, 93538703027, 120264046749, 280616109081]

private def chk_p859_5_1 : Bool :=
  let pref := divs_p859_5_1.take 7
  let rest := divs_p859_5_1.drop 7
  strictlyInc divs_p859_5_1 &&
  divs_p859_5_1.all (fun d => 841848327243 % d == 0 && decide (d < 841848327243)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs_p859_5_1.sum = 841741611957)

private lemma cov_p859_5_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 841848327243 ∧ d < 841848327243) ∧ Covered D 7 841741611950 := by
  have hchk : chk_p859_5_1 = true := by decide +kernel
  unfold chk_p859_5_1 at hchk
  set pref := divs_p859_5_1.take 7 with hpref
  set rest := divs_p859_5_1.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p859_5_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p859_5_1 := List.take_append_drop 7 divs_p859_5_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 7 (pref.sum - 7) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 7 (pref.sum + rest.sum - 7) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p859_5_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p859_5_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p859_5_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p859_5_1 {q : ℕ} (hq : q.Prime) (hmin : 861 ≤ q) :
    Nat.Coprime 841848327243 q := by
  have heq : 841848327243 = 3 ^ 2 * 7 ^ 5 * 11 ^ 1 * 19 ^ 1 * 31 * 859 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_7 : Nat.Coprime (7 ^ 5) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 5
  have hcop_11 : Nat.Coprime (11 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_19 : Nat.Coprime (19 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_859 : Nat.Coprime (859 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_7.mul_left (hcop_11.mul_left (hcop_19.mul_left (hcop_31.mul_left (hcop_859)))))

private lemma close_p859_5_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 861 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 841848327243 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (841848327243 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (841848327243 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p859_5_1
  have hPmax : ∀ a b c, 861 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      841848327243 * a * b * c < 10 ^ 21 → c ≤ 1598 ∧ a * b * c ≤ 1187862430 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 1599 ≤ c := by omega
      have hmul : 841848327243 * 861 * 863 * 1599 ≤ 841848327243 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 841848327243 * 861 * 863 * 1599 := by decide
      omega
    · by_contra hnot
      have hp : 1187862431 ≤ a * b * c := by omega
      have hmul : 841848327243 * 1187862431 ≤ 841848327243 * a * b * c := by
        calc 841848327243 * 1187862431 ≤ 841848327243 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 841848327243 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 841848327243 * 1187862431 := by decide
      omega
  have hsn : ∀ n, n = 841848327243 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 1683589939200 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (859, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 859 1) = 1683589939200 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 841848327243 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 1683589939200 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (859, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 * sigmaPE 859 1) = 1683589939200 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p859_5_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private lemma close_box_859 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (7, 3, false), (11, 1, true), (19, 1, true), (31, 1, false), (859, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 861) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e7⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, e31⟩, xs5, h31, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨_, ep⟩, xs6, hp, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, he7, _⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases h19 with ⟨_, rfl, _, he19_eq⟩
  rcases h31 with ⟨_, rfl, he31, _⟩
  rcases hp with ⟨_, rfl, hep, _⟩
  dsimp only at he3_eq he7 he11_eq he19_eq he31 hep
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  have he19 : e19 = 1 := (he19_eq rfl).symm
  subst he3 he11 he19
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1, _, hf1, h12, _, hq2, _, hf2, h23, _, hq3, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 2), (7, e7), (11, 1), (19, 1), (31, e31), (859, ep)] ++ [(q1, f1), (q2, f2), (q3, f3)])).prod) =
      3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 859 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  dsimp only at hn hweird hdef
  rw [hn_eq] at hn hweird hdef
  have h7_ge : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
  have h31_ge : 31 ^ 1 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) he31
  have h31_ge1 : 31 ≤ 31 ^ e31 := by simpa using h31_ge
  have hp_ge : 859 ^ 1 ≤ 859 ^ ep := Nat.pow_le_pow_right (by decide) hep
  have hq1m : 861 ≤ q1 := hq1_lo
  have hq2m : 863 ≤ q2 := by omega
  have hq3m : 865 ≤ q3 := by omega
  have gq1 : 861 ≤ q1 ^ f1 := le_trans hq1m (pow_ge_self (by omega) hf1)
  have gq2 : 863 ≤ q2 ^ f2 := le_trans hq2m (pow_ge_self (by omega) hf2)
  have gq3 : 865 ≤ q3 ^ f3 := le_trans hq3m (pow_ge_self (by omega) hf3)
  have hep1 : ep = 1 := by
    by_contra hnot
    have hp2 : 859 ^ 2 ≤ 859 ^ ep := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 2 * 861 * 863 * 865 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 859 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 2 * 861 * 863 * 865 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hf1_2 : 861 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 1 * 861 ^ 2 * 863 * 865 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 859 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 1 * 861 ^ 2 * 863 * 865 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hf2_2 : 863 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 1 * 861 * 863 ^ 2 * 865 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 859 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 1 * 861 * 863 ^ 2 * 865 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hf3_2 : 865 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 1 * 861 * 863 * 865 ^ 2 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 859 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 ^ 1 * 861 * 863 * 865 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  subst hep1 hf1_eq hf2_eq hf3_eq
  simp only [pow_one] at hn hweird hdef
  have he7_le : e7 ≤ 5 := by
    by_contra hnot
    have h7_6 : 7 ^ 6 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 859 * 861 * 863 * 865 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 859 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 859 * 861 * 863 * 865 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have he31_le : e31 ≤ 2 := by
    by_contra hnot
    have h31_3 : 31 ^ 3 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 859 * 861 * 863 * 865 ≤
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 859 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 859 * 861 * 863 * 865 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  interval_cases e7 <;> interval_cases e31
  · have hmeq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 859 = 17180578107 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p859_3_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 859 = 532597921317 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p859_3_2 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 * 859 = 120264046749 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p859_4_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 859 * 861 * 863 * 865 := by decide
    have hmul : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 859 * 861 * 863 * 865 ≤
        3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 859 * q1 * q2 * q3 := by gcongr
    omega
  · have hmeq : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 * 859 = 841848327243 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p859_5_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 859 * 861 * 863 * 865 := by decide
    have hmul : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 859 * 861 * 863 * 865 ≤
        3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 859 * q1 * q2 * q3 := by gcongr
    omega

end Erdos470Step

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1.H2]
  exact ⟨Erdos470Step.close_box_823, Erdos470Step.close_box_829, Erdos470Step.close_box_859⟩

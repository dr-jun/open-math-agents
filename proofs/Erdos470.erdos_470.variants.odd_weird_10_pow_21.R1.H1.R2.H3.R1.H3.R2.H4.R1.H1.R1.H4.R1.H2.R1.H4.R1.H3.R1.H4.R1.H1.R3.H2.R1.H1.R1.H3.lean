import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1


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


private def divs_p1303_2_1 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1303, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3909, 5025, 5445, 6515, 6633, 8107, 9075, 11055, 11727, 14333, 15075, 18425, 19545, 24321, 27225, 32575, 33165, 40535, 42999, 55275, 58635, 71665, 72963, 87301, 97725, 121605, 128997, 157663, 165825, 202675, 214995, 261903, 293175, 358325, 364815, 436505, 472989, 608025, 644985, 785709, 788315, 960311, 1074975, 1309515, 1418967, 1824075, 2182525, 2364945, 2880933, 3224925, 3928545, 3941575, 4801555, 6547575, 7094835, 8642799, 10563421, 11824725, 14404665, 19642725, 24007775, 31690263, 35474175, 43213995, 52817105, 72023325, 95070789, 158451315, 216069975, 264085525, 475353945, 792256575]

private def chk_p1303_2_1 : Bool :=
  let pref := divs_p1303_2_1.take 8
  let rest := divs_p1303_2_1.drop 8
  strictlyInc divs_p1303_2_1 &&
  divs_p1303_2_1.all (fun d => 2376769725 % d == 0 && decide (d < 2376769725)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1303_2_1.sum = 2375960803)

private lemma cov_p1303_2_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 2376769725 ∧ d < 2376769725) ∧ Covered D 24 2375960779 := by
  have hchk : chk_p1303_2_1 = true := by decide +kernel
  unfold chk_p1303_2_1 at hchk
  set pref := divs_p1303_2_1.take 8 with hpref
  set rest := divs_p1303_2_1.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1303_2_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1303_2_1 := List.take_append_drop 8 divs_p1303_2_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1303_2_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1303_2_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1303_2_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1303_2_1 {q : ℕ} (hq : q.Prime) (hmin : 1305 ≤ q) :
    Nat.Coprime 2376769725 q := by
  have heq : 2376769725 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_67 : Nat.Coprime (67 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_1303 : Nat.Coprime (1303 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1303))))

private lemma close_p1303_2_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1305 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 2376769725 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (2376769725 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (2376769725 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1303_2_1
  have hPmax : ∀ a b c, 1305 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      2376769725 * a * b * c < 10 ^ 21 → c ≤ 246675 ∧ a * b * c ≤ 420739118931 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 246676 ≤ c := by omega
      have hmul : 2376769725 * 1305 * 1307 * 246676 ≤ 2376769725 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 2376769725 * 1305 * 1307 * 246676 := by decide
      omega
    · by_contra hnot
      have hp : 420739118932 ≤ a * b * c := by omega
      have hmul : 2376769725 * 420739118932 ≤ 2376769725 * a * b * c := by
        calc 2376769725 * 420739118932 ≤ 2376769725 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 2376769725 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 2376769725 * 420739118932 := by decide
      omega
  have hsn : ∀ n, n = 2376769725 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 4752730528 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 1 * sigmaPE 1303 1) = 4752730528 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 2376769725 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 4752730528 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 1), (1303, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 1 * sigmaPE 1303 1) = 4752730528 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1303_2_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p1303_2_2 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1303, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3909, 4489, 5025, 5445, 6515, 6633, 8107, 9075, 11055, 11727, 13467, 14333, 15075, 18425, 19545, 22445, 24321, 27225, 32575, 33165, 40401, 40535, 42999, 49379, 55275, 58635, 67335, 71665, 72963, 87301, 97725, 112225, 121605, 128997, 148137, 157663, 165825, 202005, 202675, 214995, 246895, 261903, 293175, 336675, 358325, 364815, 436505, 444411, 472989, 543169, 608025, 644985, 740685, 785709, 788315, 960311, 1010025, 1074975, 1234475, 1309515, 1418967, 1629507, 1824075, 2182525, 2222055, 2364945, 2715845, 2880933, 3224925, 3703425, 3928545, 3941575, 4801555, 4888521, 5849167, 6547575, 7094835, 8147535, 8642799, 10563421, 11110275, 11824725, 13579225, 14404665, 17547501, 19642725, 24007775, 24442605, 29245835, 31690263, 35474175, 40737675, 43213995, 52642503, 52817105, 64340837, 72023325, 87737505, 95070789, 122213025, 146229175, 158451315, 193022511, 216069975, 263212515, 264085525, 321704185, 438687525, 475353945, 579067533, 707749207, 792256575, 965112555, 1316062575, 1608520925, 2123247621, 2376769725, 2895337665, 3538746035, 4825562775, 6369742863, 10616238105, 14476688325, 17693730175, 31848714315, 53081190525]

private def chk_p1303_2_2 : Bool :=
  let pref := divs_p1303_2_2.take 8
  let rest := divs_p1303_2_2.drop 8
  strictlyInc divs_p1303_2_2 &&
  divs_p1303_2_2.all (fun d => 159243571575 % d == 0 && decide (d < 159243571575)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1303_2_2.sum = 159259266897)

private lemma cov_p1303_2_2 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 159243571575 ∧ d < 159243571575) ∧ Covered D 24 159259266873 := by
  have hchk : chk_p1303_2_2 = true := by decide +kernel
  unfold chk_p1303_2_2 at hchk
  set pref := divs_p1303_2_2.take 8 with hpref
  set rest := divs_p1303_2_2.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1303_2_2.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1303_2_2 := List.take_append_drop 8 divs_p1303_2_2
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1303_2_2.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1303_2_2.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1303_2_2.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1303_2_2 {q : ℕ} (hq : q.Prime) (hmin : 1305 ≤ q) :
    Nat.Coprime 159243571575 q := by
  have heq : 159243571575 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 * 1303 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_67 : Nat.Coprime (67 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_1303 : Nat.Coprime (1303 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1303))))

private lemma close_p1303_2_2 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1305 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 159243571575 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (159243571575 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (159243571575 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1303_2_2
  have hPmax : ∀ a b c, 1305 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      159243571575 * a * b * c < 10 ^ 21 → c ≤ 3681 ∧ a * b * c ≤ 6279688342 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 3682 ≤ c := by omega
      have hmul : 159243571575 * 1305 * 1307 * 3682 ≤ 159243571575 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 159243571575 * 1305 * 1307 * 3682 := by decide
      omega
    · by_contra hnot
      have hp : 6279688343 ≤ a * b * c := by omega
      have hmul : 159243571575 * 6279688343 ≤ 159243571575 * a * b * c := by
        calc 159243571575 * 6279688343 ≤ 159243571575 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 159243571575 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 159243571575 * 6279688343 := by decide
      omega
  have hsn : ∀ n, n = 159243571575 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 318502838472 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 2), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 2 * sigmaPE 1303 1) = 318502838472 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 159243571575 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 318502838472 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 2), (1303, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 2 * sigmaPE 1303 1) = 318502838472 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1303_2_2 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p1303_3_1 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1303, 1331, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3909, 3993, 5025, 5445, 6515, 6633, 6655, 8107, 9075, 11055, 11727, 11979, 14333, 15075, 18425, 19545, 19965, 24321, 27225, 32575, 33165, 33275, 40535, 42999, 55275, 58635, 59895, 71665, 72963, 87301, 89177, 97725, 99825, 121605, 128997, 157663, 165825, 202675, 214995, 261903, 267531, 293175, 299475, 358325, 364815, 436505, 445885, 472989, 608025, 644985, 785709, 788315, 802593, 960311, 1074975, 1309515, 1337655, 1418967, 1734293, 1824075, 2182525, 2229425, 2364945, 2880933, 3224925, 3928545, 3941575, 4012965, 4801555, 5202879, 6547575, 6688275, 7094835, 8642799, 8671465, 10563421, 11824725, 14404665, 15608637, 19642725, 20064825, 24007775, 26014395, 31690263, 35474175, 43213995, 43357325, 52817105, 72023325, 78043185, 95070789, 116197631, 130071975, 158451315, 216069975, 264085525, 348592893, 390215925, 475353945, 580988155, 792256575, 1045778679, 1742964465, 2376769725, 2904940775, 5228893395, 8714822325]

private def chk_p1303_3_1 : Bool :=
  let pref := divs_p1303_3_1.take 8
  let rest := divs_p1303_3_1.drop 8
  strictlyInc divs_p1303_3_1 &&
  divs_p1303_3_1.all (fun d => 26144466975 % d == 0 && decide (d < 26144466975)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1303_3_1.sum = 26171303649)

private lemma cov_p1303_3_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 26144466975 ∧ d < 26144466975) ∧ Covered D 24 26171303625 := by
  have hchk : chk_p1303_3_1 = true := by decide +kernel
  unfold chk_p1303_3_1 at hchk
  set pref := divs_p1303_3_1.take 8 with hpref
  set rest := divs_p1303_3_1.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1303_3_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1303_3_1 := List.take_append_drop 8 divs_p1303_3_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1303_3_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1303_3_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1303_3_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1303_3_1 {q : ℕ} (hq : q.Prime) (hmin : 1305 ≤ q) :
    Nat.Coprime 26144466975 q := by
  have heq : 26144466975 = 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 * 1303 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_67 : Nat.Coprime (67 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_1303 : Nat.Coprime (1303 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1303))))

private lemma close_p1303_3_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1305 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 26144466975 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (26144466975 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (26144466975 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1303_3_1
  have hPmax : ∀ a b c, 1305 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      26144466975 * a * b * c < 10 ^ 21 → c ≤ 22425 ∧ a * b * c ≤ 38249010811 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 22426 ≤ c := by omega
      have hmul : 26144466975 * 1305 * 1307 * 22426 ≤ 26144466975 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 26144466975 * 1305 * 1307 * 22426 := by decide
      omega
    · by_contra hnot
      have hp : 38249010812 ≤ a * b * c := by omega
      have hmul : 26144466975 * 38249010812 ≤ 26144466975 * a * b * c := by
        calc 26144466975 * 38249010812 ≤ 26144466975 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 26144466975 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 26144466975 * 38249010812 := by decide
      omega
  have hsn : ∀ n, n = 26144466975 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 52315770624 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 3), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 3 * sigmaPE 67 1 * sigmaPE 1303 1) = 52315770624 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 26144466975 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 52315770624 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 3), (67, 1), (1303, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 3 * sigmaPE 67 1 * sigmaPE 1303 1) = 52315770624 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1303_3_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p1303_4_1 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1303, 1331, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3909, 3993, 5025, 5445, 6515, 6633, 6655, 8107, 9075, 11055, 11727, 11979, 14333, 14641, 15075, 18425, 19545, 19965, 24321, 27225, 32575, 33165, 33275, 40535, 42999, 43923, 55275, 58635, 59895, 71665, 72963, 73205, 87301, 89177, 97725, 99825, 121605, 128997, 131769, 157663, 165825, 202675, 214995, 219615, 261903, 267531, 293175, 299475, 358325, 364815, 366025, 436505, 445885, 472989, 608025, 644985, 658845, 785709, 788315, 802593, 960311, 980947, 1074975, 1098075, 1309515, 1337655, 1418967, 1734293, 1824075, 2182525, 2229425, 2364945, 2880933, 2942841, 3224925, 3294225, 3928545, 3941575, 4012965, 4801555, 4904735, 5202879, 6547575, 6688275, 7094835, 8642799, 8671465, 8828523, 10563421, 11824725, 14404665, 14714205, 15608637, 19077223, 19642725, 20064825, 24007775, 24523675, 26014395, 31690263, 35474175, 43213995, 43357325, 44142615, 52817105, 57231669, 72023325, 73571025, 78043185, 95070789, 95386115, 116197631, 130071975, 158451315, 171695007, 216069975, 220713075, 264085525, 286158345, 348592893, 390215925, 475353945, 476930575, 580988155, 792256575, 858475035, 1045778679, 1278173941, 1430791725, 1742964465, 2376769725, 2904940775, 3834521823, 4292375175, 5228893395, 6390869705, 8714822325, 11503565469, 19172609115, 26144466975, 31954348525, 57517827345, 95863045575]

private def chk_p1303_4_1 : Bool :=
  let pref := divs_p1303_4_1.take 8
  let rest := divs_p1303_4_1.drop 8
  strictlyInc divs_p1303_4_1 &&
  divs_p1303_4_1.all (fun d => 287589136725 % d == 0 && decide (d < 287589136725)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1303_4_1.sum = 287920074955)

private lemma cov_p1303_4_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 287589136725 ∧ d < 287589136725) ∧ Covered D 24 287920074931 := by
  have hchk : chk_p1303_4_1 = true := by decide +kernel
  unfold chk_p1303_4_1 at hchk
  set pref := divs_p1303_4_1.take 8 with hpref
  set rest := divs_p1303_4_1.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1303_4_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1303_4_1 := List.take_append_drop 8 divs_p1303_4_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1303_4_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1303_4_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1303_4_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1303_4_1 {q : ℕ} (hq : q.Prime) (hmin : 1305 ≤ q) :
    Nat.Coprime 287589136725 q := by
  have heq : 287589136725 = 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 * 1303 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hcop_67 : Nat.Coprime (67 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_1303 : Nat.Coprime (1303 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1303))))

private lemma close_p1303_4_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1305 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 287589136725 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (287589136725 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (287589136725 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1303_4_1
  have hPmax : ∀ a b c, 1305 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      287589136725 * a * b * c < 10 ^ 21 → c ≤ 2038 ∧ a * b * c ≤ 3477182801 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 2039 ≤ c := by omega
      have hmul : 287589136725 * 1305 * 1307 * 2039 ≤ 287589136725 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 287589136725 * 1305 * 1307 * 2039 := by decide
      omega
    · by_contra hnot
      have hp : 3477182802 ≤ a * b * c := by omega
      have hmul : 287589136725 * 3477182802 ≤ 287589136725 * a * b * c := by
        calc 287589136725 * 3477182802 ≤ 287589136725 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 287589136725 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 287589136725 * 3477182802 := by decide
      omega
  have hsn : ∀ n, n = 287589136725 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 575509211680 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 4), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 4 * sigmaPE 67 1 * sigmaPE 1303 1) = 575509211680 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 287589136725 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 575509211680 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 4), (67, 1), (1303, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 4 * sigmaPE 67 1 * sigmaPE 1303 1) = 575509211680 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1303_4_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private lemma close_box_1303 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 2, true), (11, 2, false), (67, 1, false), (1303, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1305) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e67⟩, xs4, h67, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, ep⟩, xs5, hp, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h11 with ⟨_, rfl, he11, _⟩
  rcases h67 with ⟨_, rfl, he67, _⟩
  rcases hp with ⟨_, rfl, hep, _⟩
  dsimp only at he3_eq he5_eq he11 he67 hep
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 2 := (he5_eq rfl).symm
  subst he3 he5
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1, _, hf1, h12, _, hq2, _, hf2, h23, _, hq3, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 2), (5, 2), (11, e11), (67, e67), (1303, ep)] ++ [(q1, f1), (q2, f2), (q3, f3)])).prod) =
      3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1303 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  dsimp only at hn hweird hdef
  rw [hn_eq] at hn hweird hdef
  have h11_ge : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11
  have h67_ge : 67 ^ 1 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide) he67
  have h67_ge1 : 67 ≤ 67 ^ e67 := by simpa using h67_ge
  have hp_ge : 1303 ^ 1 ≤ 1303 ^ ep := Nat.pow_le_pow_right (by decide) hep
  have hq1m : 1305 ≤ q1 := hq1_lo
  have hq2m : 1307 ≤ q2 := by omega
  have hq3m : 1309 ≤ q3 := by omega
  have gq1 : 1305 ≤ q1 ^ f1 := le_trans hq1m (pow_ge_self (by omega) hf1)
  have gq2 : 1307 ≤ q2 ^ f2 := le_trans hq2m (pow_ge_self (by omega) hf2)
  have gq3 : 1309 ≤ q3 ^ f3 := le_trans hq3m (pow_ge_self (by omega) hf3)
  have hep1 : ep = 1 := by
    by_contra hnot
    have hp2 : 1303 ^ 2 ≤ 1303 ^ ep := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 2 * 1305 * 1307 * 1309 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1303 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 2 * 1305 * 1307 * 1309 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hf1_2 : 1305 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 1 * 1305 ^ 2 * 1307 * 1309 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1303 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 1 * 1305 ^ 2 * 1307 * 1309 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hf2_2 : 1307 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 1 * 1305 * 1307 ^ 2 * 1309 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1303 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 1 * 1305 * 1307 ^ 2 * 1309 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hf3_2 : 1309 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 1 * 1305 * 1307 * 1309 ^ 2 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1303 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 ^ 1 * 1305 * 1307 * 1309 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  subst hep1 hf1_eq hf2_eq hf3_eq
  simp only [pow_one] at hn hweird hdef
  have he11_le : e11 ≤ 4 := by
    by_contra hnot
    have h11_5 : 11 ^ 5 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 5 * 67 ^ 1 * 1303 * 1305 * 1307 * 1309 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1303 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 5 * 67 ^ 1 * 1303 * 1305 * 1307 * 1309 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have he67_le : e67 ≤ 2 := by
    by_contra hnot
    have h67_3 : 67 ^ 3 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 3 * 1303 * 1305 * 1307 * 1309 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1303 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 3 * 1303 * 1305 * 1307 * 1309 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  interval_cases e11 <;> interval_cases e67
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1303 = 2376769725 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1303_2_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 * 1303 = 159243571575 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1303_2_2 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 * 1303 = 26144466975 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1303_3_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 2 * 1303 * 1305 * 1307 * 1309 := by decide
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 2 * 1303 * 1305 * 1307 * 1309 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 2 * 1303 * q1 * q2 * q3 := by gcongr
    omega
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 * 1303 = 287589136725 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1303_4_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 2 * 1303 * 1305 * 1307 * 1309 := by decide
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 2 * 1303 * 1305 * 1307 * 1309 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 2 * 1303 * q1 * q2 * q3 := by gcongr
    omega


private def divs_p1321_2_1 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1321, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3963, 5025, 5445, 6605, 6633, 8107, 9075, 11055, 11889, 14531, 15075, 18425, 19815, 24321, 27225, 33025, 33165, 40535, 43593, 55275, 59445, 72655, 72963, 88507, 99075, 121605, 130779, 159841, 165825, 202675, 217965, 265521, 297225, 363275, 364815, 442535, 479523, 608025, 653895, 796563, 799205, 973577, 1089825, 1327605, 1438569, 1824075, 2212675, 2397615, 2920731, 3269475, 3982815, 3996025, 4867885, 6638025, 7192845, 8762193, 10709347, 11988075, 14603655, 19914075, 24339425, 32128041, 35964225, 43810965, 53546735, 73018275, 96384123, 160640205, 219054825, 267733675, 481920615, 803201025]

private def chk_p1321_2_1 : Bool :=
  let pref := divs_p1321_2_1.take 8
  let rest := divs_p1321_2_1.drop 8
  strictlyInc divs_p1321_2_1 &&
  divs_p1321_2_1.all (fun d => 2409603075 % d == 0 && decide (d < 2409603075)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1321_2_1.sum = 2408732629)

private lemma cov_p1321_2_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 2409603075 ∧ d < 2409603075) ∧ Covered D 24 2408732605 := by
  have hchk : chk_p1321_2_1 = true := by decide +kernel
  unfold chk_p1321_2_1 at hchk
  set pref := divs_p1321_2_1.take 8 with hpref
  set rest := divs_p1321_2_1.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1321_2_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1321_2_1 := List.take_append_drop 8 divs_p1321_2_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1321_2_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1321_2_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1321_2_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1321_2_1 {q : ℕ} (hq : q.Prime) (hmin : 1323 ≤ q) :
    Nat.Coprime 2409603075 q := by
  have heq : 2409603075 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_67 : Nat.Coprime (67 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_1321 : Nat.Coprime (1321 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1321))))

private lemma close_p1321_2_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1323 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 2409603075 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (2409603075 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (2409603075 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1321_2_1
  have hPmax : ∀ a b c, 1323 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      2409603075 * a * b * c < 10 ^ 21 → c ≤ 236743 ∧ a * b * c ≤ 415006110498 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 236744 ≤ c := by omega
      have hmul : 2409603075 * 1323 * 1325 * 236744 ≤ 2409603075 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 2409603075 * 1323 * 1325 * 236744 := by decide
      omega
    · by_contra hnot
      have hp : 415006110499 ≤ a * b * c := by omega
      have hmul : 2409603075 * 415006110499 ≤ 2409603075 * a * b * c := by
        calc 2409603075 * 415006110499 ≤ 2409603075 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 2409603075 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 2409603075 * 415006110499 := by decide
      omega
  have hsn : ∀ n, n = 2409603075 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 4818335704 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 1), (1321, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 1 * sigmaPE 1321 1) = 4818335704 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 2409603075 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 4818335704 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 1), (1321, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 1 * sigmaPE 1321 1) = 4818335704 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1321_2_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p1321_2_2 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1321, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3963, 4489, 5025, 5445, 6605, 6633, 8107, 9075, 11055, 11889, 13467, 14531, 15075, 18425, 19815, 22445, 24321, 27225, 33025, 33165, 40401, 40535, 43593, 49379, 55275, 59445, 67335, 72655, 72963, 88507, 99075, 112225, 121605, 130779, 148137, 159841, 165825, 202005, 202675, 217965, 246895, 265521, 297225, 336675, 363275, 364815, 442535, 444411, 479523, 543169, 608025, 653895, 740685, 796563, 799205, 973577, 1010025, 1089825, 1234475, 1327605, 1438569, 1629507, 1824075, 2212675, 2222055, 2397615, 2715845, 2920731, 3269475, 3703425, 3982815, 3996025, 4867885, 4888521, 5929969, 6638025, 7192845, 8147535, 8762193, 10709347, 11110275, 11988075, 13579225, 14603655, 17789907, 19914075, 24339425, 24442605, 29649845, 32128041, 35964225, 40737675, 43810965, 53369721, 53546735, 65229659, 73018275, 88949535, 96384123, 122213025, 148249225, 160640205, 195688977, 219054825, 266848605, 267733675, 326148295, 444747675, 481920615, 587066931, 717526249, 803201025, 978444885, 1334243025, 1630741475, 2152578747, 2409603075, 2935334655, 3587631245, 4892224425, 6457736241, 10762893735, 14676673275, 17938156225, 32288681205, 53814468675]

private def chk_p1321_2_2 : Bool :=
  let pref := divs_p1321_2_2.take 8
  let rest := divs_p1321_2_2.drop 8
  strictlyInc divs_p1321_2_2 &&
  divs_p1321_2_2.all (fun d => 161443406025 % d == 0 && decide (d < 161443406025)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1321_2_2.sum = 161455944021)

private lemma cov_p1321_2_2 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 161443406025 ∧ d < 161443406025) ∧ Covered D 24 161455943997 := by
  have hchk : chk_p1321_2_2 = true := by decide +kernel
  unfold chk_p1321_2_2 at hchk
  set pref := divs_p1321_2_2.take 8 with hpref
  set rest := divs_p1321_2_2.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1321_2_2.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1321_2_2 := List.take_append_drop 8 divs_p1321_2_2
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1321_2_2.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1321_2_2.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1321_2_2.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1321_2_2 {q : ℕ} (hq : q.Prime) (hmin : 1323 ≤ q) :
    Nat.Coprime 161443406025 q := by
  have heq : 161443406025 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 * 1321 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_67 : Nat.Coprime (67 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_1321 : Nat.Coprime (1321 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1321))))

private lemma close_p1321_2_2 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1323 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 161443406025 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (161443406025 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (161443406025 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1321_2_2
  have hPmax : ∀ a b c, 1323 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      161443406025 * a * b * c < 10 ^ 21 → c ≤ 3533 ∧ a * b * c ≤ 6194121052 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 3534 ≤ c := by omega
      have hmul : 161443406025 * 1323 * 1325 * 3534 ≤ 161443406025 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 161443406025 * 1323 * 1325 * 3534 := by decide
      omega
    · by_contra hnot
      have hp : 6194121053 ≤ a * b * c := by omega
      have hmul : 161443406025 * 6194121053 ≤ 161443406025 * a * b * c := by
        calc 161443406025 * 6194121053 ≤ 161443406025 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 161443406025 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 161443406025 * 6194121053 := by decide
      omega
  have hsn : ∀ n, n = 161443406025 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 322899350046 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 2), (1321, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 2 * sigmaPE 1321 1) = 322899350046 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 161443406025 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 322899350046 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 2), (67, 2), (1321, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 2 * sigmaPE 1321 1) = 322899350046 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1321_2_2 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p1321_3_1 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1321, 1331, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3963, 3993, 5025, 5445, 6605, 6633, 6655, 8107, 9075, 11055, 11889, 11979, 14531, 15075, 18425, 19815, 19965, 24321, 27225, 33025, 33165, 33275, 40535, 43593, 55275, 59445, 59895, 72655, 72963, 88507, 89177, 99075, 99825, 121605, 130779, 159841, 165825, 202675, 217965, 265521, 267531, 297225, 299475, 363275, 364815, 442535, 445885, 479523, 608025, 653895, 796563, 799205, 802593, 973577, 1089825, 1327605, 1337655, 1438569, 1758251, 1824075, 2212675, 2229425, 2397615, 2920731, 3269475, 3982815, 3996025, 4012965, 4867885, 5274753, 6638025, 6688275, 7192845, 8762193, 8791255, 10709347, 11988075, 14603655, 15824259, 19914075, 20064825, 24339425, 26373765, 32128041, 35964225, 43810965, 43956275, 53546735, 73018275, 79121295, 96384123, 117802817, 131868825, 160640205, 219054825, 267733675, 353408451, 395606475, 481920615, 589014085, 803201025, 1060225353, 1767042255, 2409603075, 2945070425, 5301126765, 8835211275]

private def chk_p1321_3_1 : Bool :=
  let pref := divs_p1321_3_1.take 8
  let rest := divs_p1321_3_1.drop 8
  strictlyInc divs_p1321_3_1 &&
  divs_p1321_3_1.all (fun d => 26505633825 % d == 0 && decide (d < 26505633825)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1321_3_1.sum = 26532287007)

private lemma cov_p1321_3_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 26505633825 ∧ d < 26505633825) ∧ Covered D 24 26532286983 := by
  have hchk : chk_p1321_3_1 = true := by decide +kernel
  unfold chk_p1321_3_1 at hchk
  set pref := divs_p1321_3_1.take 8 with hpref
  set rest := divs_p1321_3_1.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1321_3_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1321_3_1 := List.take_append_drop 8 divs_p1321_3_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1321_3_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1321_3_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1321_3_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1321_3_1 {q : ℕ} (hq : q.Prime) (hmin : 1323 ≤ q) :
    Nat.Coprime 26505633825 q := by
  have heq : 26505633825 = 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 * 1321 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hcop_67 : Nat.Coprime (67 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_1321 : Nat.Coprime (1321 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1321))))

private lemma close_p1321_3_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1323 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 26505633825 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (26505633825 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (26505633825 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1321_3_1
  have hPmax : ∀ a b c, 1323 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      26505633825 * a * b * c < 10 ^ 21 → c ≤ 21522 ∧ a * b * c ≤ 37727828227 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 21523 ≤ c := by omega
      have hmul : 26505633825 * 1323 * 1325 * 21523 ≤ 26505633825 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 26505633825 * 1323 * 1325 * 21523 := by decide
      omega
    · by_contra hnot
      have hp : 37727828228 ≤ a * b * c := by omega
      have hmul : 26505633825 * 37727828228 ≤ 26505633825 * a * b * c := by
        calc 26505633825 * 37727828228 ≤ 26505633825 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 26505633825 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 26505633825 * 37727828228 := by decide
      omega
  have hsn : ∀ n, n = 26505633825 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 53037920832 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 3), (67, 1), (1321, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 3 * sigmaPE 67 1 * sigmaPE 1321 1) = 53037920832 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 26505633825 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 53037920832 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 3), (67, 1), (1321, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 3 * sigmaPE 67 1 * sigmaPE 1321 1) = 53037920832 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1321_3_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private def divs_p1321_4_1 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1321, 1331, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 3963, 3993, 5025, 5445, 6605, 6633, 6655, 8107, 9075, 11055, 11889, 11979, 14531, 14641, 15075, 18425, 19815, 19965, 24321, 27225, 33025, 33165, 33275, 40535, 43593, 43923, 55275, 59445, 59895, 72655, 72963, 73205, 88507, 89177, 99075, 99825, 121605, 130779, 131769, 159841, 165825, 202675, 217965, 219615, 265521, 267531, 297225, 299475, 363275, 364815, 366025, 442535, 445885, 479523, 608025, 653895, 658845, 796563, 799205, 802593, 973577, 980947, 1089825, 1098075, 1327605, 1337655, 1438569, 1758251, 1824075, 2212675, 2229425, 2397615, 2920731, 2942841, 3269475, 3294225, 3982815, 3996025, 4012965, 4867885, 4904735, 5274753, 6638025, 6688275, 7192845, 8762193, 8791255, 8828523, 10709347, 11988075, 14603655, 14714205, 15824259, 19340761, 19914075, 20064825, 24339425, 24523675, 26373765, 32128041, 35964225, 43810965, 43956275, 44142615, 53546735, 58022283, 73018275, 73571025, 79121295, 96384123, 96703805, 117802817, 131868825, 160640205, 174066849, 219054825, 220713075, 267733675, 290111415, 353408451, 395606475, 481920615, 483519025, 589014085, 803201025, 870334245, 1060225353, 1295830987, 1450557075, 1767042255, 2409603075, 2945070425, 3887492961, 4351671225, 5301126765, 6479154935, 8835211275, 11662478883, 19437464805, 26505633825, 32395774675, 58312394415, 97187324025]

private def chk_p1321_4_1 : Bool :=
  let pref := divs_p1321_4_1.take 8
  let rest := divs_p1321_4_1.drop 8
  strictlyInc divs_p1321_4_1 &&
  divs_p1321_4_1.all (fun d => 291561972075 % d == 0 && decide (d < 291561972075)) &&
  decide (24 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 24 (pref.sum - 24) &&
  checkGreedy 24 pref.sum rest &&
  decide (divs_p1321_4_1.sum = 291891385165)

private lemma cov_p1321_4_1 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 291561972075 ∧ d < 291561972075) ∧ Covered D 24 291891385141 := by
  have hchk : chk_p1321_4_1 = true := by decide +kernel
  unfold chk_p1321_4_1 at hchk
  set pref := divs_p1321_4_1.take 8 with hpref
  set rest := divs_p1321_4_1.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs_p1321_4_1.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs_p1321_4_1 := List.take_append_drop 8 divs_p1321_4_1
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 24 (pref.sum - 24) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 24 (pref.sum + rest.sum - 24) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = divs_p1321_4_1.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs_p1321_4_1.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs_p1321_4_1.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cop_p1321_4_1 {q : ℕ} (hq : q.Prime) (hmin : 1323 ≤ q) :
    Nat.Coprime 291561972075 q := by
  have heq : 291561972075 = 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 * 1321 ^ 1 := by decide
  rw [heq]
  have hcop_3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_5 : Nat.Coprime (5 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hcop_11 : Nat.Coprime (11 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hcop_67 : Nat.Coprime (67 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  have hcop_1321 : Nat.Coprime (1321 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hcop_3.mul_left (hcop_5.mul_left (hcop_11.mul_left (hcop_67.mul_left (hcop_1321))))

private lemma close_p1321_4_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 1323 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (hn : 291561972075 * q1 * q2 * q3 < 10 ^ 21)
    (hweird : (291561972075 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (291561972075 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  obtain ⟨D, hD_spec, hcovD⟩ := cov_p1321_4_1
  have hPmax : ∀ a b c, 1323 ≤ a → a + 2 ≤ b → b + 2 ≤ c →
      291561972075 * a * b * c < 10 ^ 21 → c ≤ 1956 ∧ a * b * c ≤ 3429802566 := by
    intro a b c ha hab hbc hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hc : 1957 ≤ c := by omega
      have hmul : 291561972075 * 1323 * 1325 * 1957 ≤ 291561972075 * a * b * c := by gcongr <;> omega
      have hbig : 10 ^ 21 ≤ 291561972075 * 1323 * 1325 * 1957 := by decide
      omega
    · by_contra hnot
      have hp : 3429802567 ≤ a * b * c := by omega
      have hmul : 291561972075 * 3429802567 ≤ 291561972075 * a * b * c := by
        calc 291561972075 * 3429802567 ≤ 291561972075 * (a * b * c) := Nat.mul_le_mul_left _ hp
          _ = 291561972075 * a * b * c := by ring
      have hbig : 10 ^ 21 ≤ 291561972075 * 3429802567 := by decide
      omega
  have hsn : ∀ n, n = 291561972075 * q1 * q2 * q3 →
      ∑ d ∈ n.divisors, d = 583453357240 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    intro n hn_eq
    let ln : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 4), (67, 1), (1321, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hn_eq]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 4 * sigmaPE 67 1 * sigmaPE 1321 1) = 583453357240 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hsd2 : ∀ d2, d2 = 291561972075 * q1 * q2 →
      ∑ d ∈ d2.divisors, d = 583453357240 * (q1 + 1) * (q2 + 1) := by
    intro d2 hd2_eq
    let ld2 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, 4), (67, 1), (1321, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hd2_eq]; ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : (sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 4 * sigmaPE 67 1 * sigmaPE 1321 1) = 583453357240 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2]; ring
  exact close_base3 (by decide) hD_spec hcovD (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPmax
    (fun q hq hm => cop_p1321_4_1 hq hm) hq1 hq2 hq3 hq1_lo h12 h23 hsn hsd2 hn hweird hdef


private lemma close_box_1321 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 2, true), (11, 2, false), (67, 1, false), (1321, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1323) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e67⟩, xs4, h67, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, ep⟩, xs5, hp, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h11 with ⟨_, rfl, he11, _⟩
  rcases h67 with ⟨_, rfl, he67, _⟩
  rcases hp with ⟨_, rfl, hep, _⟩
  dsimp only at he3_eq he5_eq he11 he67 hep
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 2 := (he5_eq rfl).symm
  subst he3 he5
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1, _, hf1, h12, _, hq2, _, hf2, h23, _, hq3, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 2), (5, 2), (11, e11), (67, e67), (1321, ep)] ++ [(q1, f1), (q2, f2), (q3, f3)])).prod) =
      3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1321 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  dsimp only at hn hweird hdef
  rw [hn_eq] at hn hweird hdef
  have h11_ge : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11
  have h67_ge : 67 ^ 1 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide) he67
  have h67_ge1 : 67 ≤ 67 ^ e67 := by simpa using h67_ge
  have hp_ge : 1321 ^ 1 ≤ 1321 ^ ep := Nat.pow_le_pow_right (by decide) hep
  have hq1m : 1323 ≤ q1 := hq1_lo
  have hq2m : 1325 ≤ q2 := by omega
  have hq3m : 1327 ≤ q3 := by omega
  have gq1 : 1323 ≤ q1 ^ f1 := le_trans hq1m (pow_ge_self (by omega) hf1)
  have gq2 : 1325 ≤ q2 ^ f2 := le_trans hq2m (pow_ge_self (by omega) hf2)
  have gq3 : 1327 ≤ q3 ^ f3 := le_trans hq3m (pow_ge_self (by omega) hf3)
  have hep1 : ep = 1 := by
    by_contra hnot
    have hp2 : 1321 ^ 2 ≤ 1321 ^ ep := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 2 * 1323 * 1325 * 1327 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1321 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 2 * 1323 * 1325 * 1327 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hf1_2 : 1323 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left hq1m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 1 * 1323 ^ 2 * 1325 * 1327 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1321 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 1 * 1323 ^ 2 * 1325 * 1327 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hf2_2 : 1325 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 1 * 1323 * 1325 ^ 2 * 1327 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1321 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 1 * 1323 * 1325 ^ 2 * 1327 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hf3_2 : 1327 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 1 * 1323 * 1325 * 1327 ^ 2 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1321 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 ^ 1 * 1323 * 1325 * 1327 ^ 2 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  subst hep1 hf1_eq hf2_eq hf3_eq
  simp only [pow_one] at hn hweird hdef
  have he11_le : e11 ≤ 4 := by
    by_contra hnot
    have h11_5 : 11 ^ 5 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 5 * 67 ^ 1 * 1321 * 1323 * 1325 * 1327 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1321 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 5 * 67 ^ 1 * 1321 * 1323 * 1325 * 1327 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  have he67_le : e67 ≤ 2 := by
    by_contra hnot
    have h67_3 : 67 ^ 3 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 3 * 1321 * 1323 * 1325 * 1327 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1321 * q1 * q2 * q3 := by gcongr
    have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 3 * 1321 * 1323 * 1325 * 1327 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn
  interval_cases e11 <;> interval_cases e67
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 * 1321 = 2409603075 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1321_2_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 * 1321 = 161443406025 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1321_2_2 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 * 1321 = 26505633825 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1321_3_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 2 * 1321 * 1323 * 1325 * 1327 := by decide
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 2 * 1321 * 1323 * 1325 * 1327 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 2 * 1321 * q1 * q2 * q3 := by gcongr
    omega
  · have hmeq : 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 * 1321 = 291561972075 := by decide
    try simp only [pow_one] at hn hweird hdef
    rw [hmeq] at hn hweird hdef
    exact close_p1321_4_1 hq1 hq2 hq3 hq1_lo h12 h23 hn hweird hdef
  · have hbig : 10 ^ 21 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 2 * 1321 * 1323 * 1325 * 1327 := by decide
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 2 * 1321 * 1323 * 1325 * 1327 ≤
        3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 2 * 1321 * q1 * q2 * q3 := by gcongr
    omega

end Erdos470Step

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1.H3 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1.H3]
  exact ⟨Erdos470Step.close_box_1303, Erdos470Step.close_box_1321⟩

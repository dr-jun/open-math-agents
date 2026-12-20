import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

namespace Erdos470_163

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

private lemma sigmaPE_mono_ratio (p e0 e : ℕ) (he : e0 ≤ e) :
    sigmaPE p e0 * p ^ e ≤ sigmaPE p e * p ^ e0 := by
  induction e with
  | zero =>
    have : e0 = 0 := by omega
    subst this; simp
  | succ e ih =>
    by_cases h : e0 = e + 1
    · subst h; simp
    · have ih' := ih (by omega)
      have hstep : sigmaPE p e * p ≤ sigmaPE p (e + 1) := by
        have hpos : ∀ k, sigmaPE p k * p + 1 = sigmaPE p (k + 1) := by
          intro k
          induction k with
          | zero => simp [sigmaPE, add_comm]
          | succ k ihk =>
            rw [sigmaPE, sigmaPE]
            calc (sigmaPE p k + p ^ (k + 1)) * p + 1
                = (sigmaPE p k * p + 1) + p ^ (k + 2) := by ring
              _ = sigmaPE p (k + 1) + p ^ (k + 2) := by rw [ihk]
        rw [← hpos e]; exact Nat.le_succ _
      calc sigmaPE p e0 * p ^ (e + 1)
          = (sigmaPE p e0 * p ^ e) * p := by ring
        _ ≤ (sigmaPE p e * p ^ e0) * p := Nat.mul_le_mul_right p ih'
        _ = (sigmaPE p e * p) * p ^ e0 := by ring
        _ ≤ sigmaPE p (e + 1) * p ^ e0 := Nat.mul_le_mul_right _ hstep

private lemma sigmaPE_ge_two_terms (p e : ℕ) (he : 1 ≤ e) :
    p ^ (e - 1) * (p + 1) ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, sigmaPE]
    have hlast : p ^ k ≤ sigmaPE p k := by
      rw [sigmaPE_eq_sum]
      exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    calc p ^ k * (p + 1) = p ^ k + p ^ (k + 1) := by ring
      _ ≤ sigmaPE p k + p ^ (k + 1) := Nat.add_le_add_right hlast _

-- AM-GM-4
private lemma amgm4_sq (a b c d : ℕ) :
    256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have two_sq : ∀ u v : ℕ, 4 * u * v ≤ (u + v) ^ 2 := fun u v => by
    have : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 - 2 * u * v = (u - v : ℤ) ^ 2 := by ring
    zify; nlinarith
  have h1 := two_sq a b
  have h2 := two_sq c d
  have h3 := two_sq (a + b) (c + d)
  have h4 : 16 * a * b * c * d ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    calc 16 * a * b * c * d = (4 * a * b) * (4 * c * d) := by ring
      _ ≤ (a + b) ^ 2 * (c + d) ^ 2 := Nat.mul_le_mul h1 h2
  have h5 : (4 * (a + b) * (c + d)) ^ 2 ≤ (((a + b) + (c + d)) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h3 2
  calc 256 * a * b * c * d = 16 * (16 * a * b * c * d) := by ring
    _ ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) := Nat.mul_le_mul_left 16 h4
    _ = (4 * (a + b) * (c + d)) ^ 2 := by ring
    _ ≤ (((a + b) + (c + d)) ^ 2) ^ 2 := h5
    _ = (a + b + c + d) ^ 4 := by ring

private lemma e_ge24_scaled_amgm4 {M_lo s_lo Pmax M' q1 q2 q3 q4 e : ℕ}
    (hM_lo_pos : 0 < M_lo)
    (hs_lo_pos : 0 < s_lo)
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3) (hq4 : 1 ≤ q4)
    (hM'_ge : M_lo ≤ M')
    (hP_hi : q1 * q2 * q3 * q4 ≤ Pmax)
    (hs_le_2M : s_lo ≤ 2 * M_lo)
    (hbound : (2 * M_lo - s_lo + 24) ^ 4 * Pmax < 256 * s_lo ^ 4)
    (hineq : s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤
      M_lo * (2 * M' * (q1 * q2 * q3 * q4) + e)) :
    24 ≤ e := by
  by_contra hlt
  set P := q1 * q2 * q3 * q4
  set S := q1 * q2 * q3 + q1 * q2 * q4 + q1 * q3 * q4 + q2 * q3 * q4
  have hP_pos : 0 < P := by dsimp [P]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hM'_pos : 0 < M' := lt_of_lt_of_le hM_lo_pos hM'_ge
  have hprod_lb : P + S ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have : (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        P + S + q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4 + q1 + q2 + q3 + q4 + 1 := by
      dsimp [P, S]; ring
    omega
  have h1 : s_lo * M' * (P + S) ≤ M_lo * (2 * M' * P + 24) := by
    calc s_lo * M' * (P + S)
        ≤ s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := Nat.mul_le_mul_left _ hprod_lb
      _ ≤ M_lo * (2 * M' * P + e) := hineq
      _ ≤ M_lo * (2 * M' * P + 24) := Nat.mul_le_mul_left _ (by omega)
  have h24 : M_lo * 24 ≤ M' * (24 * P) := by
    calc M_lo * 24 ≤ M' * 24 := Nat.mul_le_mul_right 24 hM'_ge
      _ = M' * (24 * 1) := by ring
      _ ≤ M' * (24 * P) := Nat.mul_le_mul_left M' (Nat.mul_le_mul_left 24 hP_pos)
  have hCS_M' : M' * (s_lo * S) ≤ M' * ((2 * M_lo - s_lo + 24) * P) := by
    have hsplit : s_lo * M' * (P + S) = M' * (s_lo * P) + M' * (s_lo * S) := by ring
    have hsplit2 : M_lo * (2 * M' * P + 24) = M' * (2 * M_lo * P) + M_lo * 24 := by ring
    have hsub : M' * (s_lo * P) + M' * ((2 * M_lo - s_lo) * P) = M' * (2 * M_lo * P) := by
      have : s_lo + (2 * M_lo - s_lo) = 2 * M_lo := by omega
      calc M' * (s_lo * P) + M' * ((2 * M_lo - s_lo) * P)
          = M' * ((s_lo + (2 * M_lo - s_lo)) * P) := by ring
        _ = M' * (2 * M_lo * P) := by rw [this]
    have hadd : M' * ((2 * M_lo - s_lo + 24) * P) = M' * ((2 * M_lo - s_lo) * P) + M' * (24 * P) := by ring
    omega
  have hCS : s_lo * S ≤ (2 * M_lo - s_lo + 24) * P := Nat.le_of_mul_le_mul_left hCS_M' hM'_pos
  have ham : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_sq (q1 * q2 * q3) (q1 * q2 * q4) (q1 * q3 * q4) (q2 * q3 * q4)
    have hp3 : (q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4) = P ^ 3 := by
      dsimp [P]; ring
    calc 256 * P ^ 3 = 256 * ((q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4)) := by rw [hp3]
      _ = 256 * (q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4) := by ring
      _ ≤ S ^ 4 := h
  have hpow4 : s_lo ^ 4 * S ^ 4 ≤ (2 * M_lo - s_lo + 24) ^ 4 * P ^ 4 := by
    calc s_lo ^ 4 * S ^ 4 = (s_lo * S) ^ 4 := by ring
      _ ≤ ((2 * M_lo - s_lo + 24) * P) ^ 4 := Nat.pow_le_pow_left hCS 4
      _ = (2 * M_lo - s_lo + 24) ^ 4 * P ^ 4 := by ring
  have hmul : (256 * s_lo ^ 4) * P ^ 3 ≤ ((2 * M_lo - s_lo + 24) ^ 4 * Pmax) * P ^ 3 := by
    calc (256 * s_lo ^ 4) * P ^ 3 = s_lo ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ s_lo ^ 4 * S ^ 4 := Nat.mul_le_mul_left _ ham
      _ ≤ (2 * M_lo - s_lo + 24) ^ 4 * P ^ 4 := hpow4
      _ = (2 * M_lo - s_lo + 24) ^ 4 * P * P ^ 3 := by ring
      _ ≤ (2 * M_lo - s_lo + 24) ^ 4 * Pmax * P ^ 3 := by gcongr
  have hfin : 256 * s_lo ^ 4 ≤ (2 * M_lo - s_lo + 24) ^ 4 * Pmax :=
    Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hP_pos)
  omega

-- Divisor extraction helpers
private lemma dvd_prime_pow_mul {p a b d : ℕ} (hp : p.Prime) (hpb : p.Coprime b)
    (hd : d ∣ p ^ a * b) : ∃ i ≤ a, ∃ d', d' ∣ b ∧ d = p ^ i * d' := by
  have hg : Nat.gcd d (p ^ a) ∣ p ^ a := Nat.gcd_dvd_right _ _
  obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow hp).mp hg
  have hd_eq : d = p ^ i * (d / p ^ i) := by
    have hdvd : p ^ i ∣ d := heq ▸ Nat.gcd_dvd_left d (p ^ a)
    exact (Nat.mul_div_cancel' hdvd).symm
  have hcop_rem : Nat.Coprime (d / p ^ i) (p ^ (a - i)) := by
    have : Nat.gcd (d / p ^ i) (p ^ (a - i)) = 1 := by
      have hm := Nat.gcd_mul_left (p ^ i) (d / p ^ i) (p ^ (a - i))
      rw [← hd_eq, ← pow_add, show i + (a - i) = a by omega, heq] at hm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (by simpa using hm.symm)
    exact this
  have hd'_dvd : d / p ^ i ∣ b := by
    have h1 : p ^ i * (d / p ^ i) ∣ p ^ i * (p ^ (a - i) * b) := by
      rw [← hd_eq, ← mul_assoc, ← pow_add, show i + (a - i) = a by omega]
      exact hd
    have h2 : d / p ^ i ∣ p ^ (a - i) * b := (mul_dvd_mul_iff_left (Nat.pow_pos hp.pos).ne').mp h1
    exact hcop_rem.dvd_of_dvd_mul_left h2
  exact ⟨i, hi, d / p ^ i, hd'_dvd, hd_eq⟩

private lemma dvd_three_primes {p1 p2 p3 a b c d : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hd : d ∣ p1 ^ a * p2 ^ b * p3 ^ c) :
    ∃ i j k, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ d = p1 ^ i * p2 ^ j * p3 ^ k := by
  have hc1 : p1.Coprime (p2 ^ b * p3 ^ c) :=
    (((Nat.coprime_primes hp1 hp2).mpr h12).pow_right b).mul_right
      (((Nat.coprime_primes hp1 hp3).mpr h13).pow_right c)
  obtain ⟨i, hi, d1, hd1, rfl⟩ := dvd_prime_pow_mul hp1 hc1 (by simpa [mul_assoc] using hd)
  have hc2 : p2.Coprime (p3 ^ c) := ((Nat.coprime_primes hp2 hp3).mpr h23).pow_right c
  obtain ⟨j, hj, d2, hd2, rfl⟩ := dvd_prime_pow_mul hp2 hc2 hd1
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp3).mp hd2
  exact ⟨i, j, k, hi, hj, hk, by ring⟩

-- Subset-sum interval coverage
private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private def checkBitsRange (mask start len : ℕ) : Bool :=
  (List.range (len + 1)).all (fun i => mask.testBit (start + i))

private def checkGreedy (lo cur : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (lo + d ≤ cur + 1) && checkGreedy lo (cur + d) ds

private def checkGapList (scale rhs cur : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (scale * d ≤ rhs + scale * cur) && checkGapList scale rhs (cur + d) ds

private lemma mem_of_strictlyInc_tail : ∀ {a : ℕ} {l : List ℕ},
    strictlyInc (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by cases hx
  | a, b :: rest, h, x, hx => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (mem_of_strictlyInc_tail h.2 x hx')

private lemma nodup_of_strictlyInc : ∀ {l : List ℕ}, strictlyInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have hlt := mem_of_strictlyInc_tail h
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun ha => (hlt a ha).false, nodup_of_strictlyInc h.2⟩

private lemma exists_subset_of_testBit : ∀ {l : List ℕ} {s : ℕ},
    l.Nodup → (subsetMask l).testBit s = true → ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = s
  | [], s, _, h => by
    simp only [subsetMask] at h
    have hs : s = 0 := by
      by_contra hne
      have : Nat.testBit 1 s = false := by
        cases s with
        | zero => contradiction
        | succ k =>
          have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by have : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (by omega) (by decide); exact this)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rw [this] at h; cases h
    exact ⟨∅, Finset.empty_subset _, by simp [hs]⟩
  | d :: ds, s, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨t, ht, hs⟩ := exists_subset_of_testBit hnd.2 h1
      exact ⟨t, ht.trans (by simp [List.toFinset_cons]), hs⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨t, ht, hs⟩ := exists_subset_of_testBit hnd.2 h2.2
      have hdt : d ∉ t := fun hm => hnd.1 (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp [List.toFinset_cons]
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (ht hx')))
      · rw [Finset.sum_insert hdt, hs]; omega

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
    rw [Finset.sum_insert hvt, hs]; omega

private lemma covered_greedy : ∀ {D : Finset ℕ} {lo cur : ℕ} {rest : List ℕ},
    rest.Nodup → (∀ x ∈ rest, x ∉ D) → Covered D lo cur →
    checkGreedy lo cur rest = true →
    Covered (D ∪ rest.toFinset) lo (cur + rest.sum)
  | D, lo, cur, [], _, _, hcov, _ => by simpa using hcov
  | D, lo, cur, d :: ds, hnd, hdisj, hcov, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov' : Covered (insert d D) lo (cur + d) := subsetSumIntervalInsert hd_not hcov hchk.1
    have hdisj' : ∀ x ∈ ds, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hxD
    have hres := covered_greedy hnd.2 hdisj' hcov' hchk.2
    have hset : insert d D ∪ ds.toFinset = D ∪ (d :: ds).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hset] at hres
    simpa [List.sum_cons, Nat.add_assoc] using hres

private lemma covered_of_check_cur {lo cur hi : ℕ} {pref rest : List ℕ}
    (hinc : strictlyInc (pref ++ rest) = true)
    (hlo_cur : lo ≤ cur)
    (hbits : checkBitsRange (subsetMask pref) lo (cur - lo) = true)
    (hgreedy : checkGreedy lo cur rest = true)
    (hhi : hi ≤ cur + rest.sum) :
    Covered (pref ++ rest).toFinset lo hi := by
  have hnd : (pref ++ rest).Nodup := nodup_of_strictlyInc hinc
  rw [List.nodup_append] at hnd
  have hcov0 : Covered pref.toFinset lo cur := by
    intro s hs1 hs2
    simp only [checkBitsRange, List.all_eq_true, List.mem_range] at hbits
    have hb := hbits (s - lo) (by omega)
    rw [show lo + (s - lo) = s by omega] at hb
    exact exists_subset_of_testBit hnd.1 hb
  have hdisj : ∀ x ∈ rest, x ∉ pref.toFinset := fun x hx hmem =>
    hnd.2.2 x (List.mem_toFinset.mp hmem) x hx rfl
  have hres := covered_greedy hnd.2.1 hdisj hcov0 hgreedy
  have hset : pref.toFinset ∪ rest.toFinset = (pref ++ rest).toFinset := by
    ext x; simp [List.toFinset_append]
  rw [hset] at hres
  intro x hx1 hx2
  exact hres x hx1 (by omega)

private lemma list_eq_properDivisors (L : List ℕ) (R : ℕ) (hR_pos : 0 < R)
    (hinc : strictlyInc L = true)
    (hall : L.all (fun d => R % d == 0 && decide (d < R)) = true)
    (hsum : L.sum + R = ∑ d ∈ R.divisors, d) :
    L.toFinset = R.properDivisors := by
  have hsub : L.toFinset ⊆ R.properDivisors := by
    intro d hd
    have hmem := List.mem_toFinset.mp hd
    have ha := (List.all_eq_true.mp hall) d hmem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero ha.1, ha.2⟩
  have hnd := nodup_of_strictlyInc hinc
  have hsum_eq : ∑ d ∈ L.toFinset, d = ∑ d ∈ R.properDivisors, d := by
    have hsL : ∑ d ∈ L.toFinset, d = L.sum := by simpa using List.sum_toFinset id hnd
    rw [hsL]; have := propsum hR_pos; omega
  by_contra hne
  have hss : L.toFinset ⊂ R.properDivisors := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨x, hxR, hxL⟩ := Finset.exists_of_ssubset hss
  have hlt : ∑ d ∈ L.toFinset, d < ∑ d ∈ R.properDivisors, d :=
    Finset.sum_lt_sum_of_subset hsub hxR hxL (Nat.pos_of_mem_properDivisors hxR) (fun _ _ _ => Nat.zero_le _)
  omega

private lemma sum_prop_of_list (L : List ℕ) (R : ℕ) (hR_pos : 0 < R)
    (hinc : strictlyInc L = true)
    (hall : L.all (fun d => R % d == 0 && decide (d < R)) = true)
    (hsum : L.sum + R = ∑ d ∈ R.divisors, d) :
    ∑ x ∈ R.properDivisors, x = L.sum := by
  have heq := list_eq_properDivisors L R hR_pos hinc hall hsum
  rw [← heq]; simpa using List.sum_toFinset id (nodup_of_strictlyInc hinc)

private lemma gap_list_sound : ∀ {S : Finset ℕ} {scale rhs : ℕ} {done rest : List ℕ},
    done.Nodup → strictlyInc rest = true →
    (∀ x ∈ done, ∀ y ∈ rest, x < y) →
    (∀ x ∈ done, x ∈ S) → (∀ x ∈ rest, x ∈ S) →
    checkGapList scale rhs done.sum rest = true →
    ∀ d ∈ rest, scale * d ≤ rhs + scale * ∑ x ∈ S.filter (· < d), x
  | _, _, _, _, [], _, _, _, _, _, _, d, hd => by cases hd
  | S, scale, rhs, done, d0 :: ds, hnd, hinc, hord, hsub1, hsub2, hchk, d, hd => by
    simp only [checkGapList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have htail := mem_of_strictlyInc_tail hinc
    by_cases hdeq : d = d0
    · subst hdeq
      have hfs : done.toFinset ⊆ S.filter (· < d) := by
        intro x hx
        have hxd := List.mem_toFinset.mp hx
        exact Finset.mem_filter.mpr ⟨hsub1 x hxd, hord x hxd d (List.mem_cons_self ..)⟩
      have hsle : done.sum ≤ ∑ x ∈ S.filter (· < d), x := by
        calc done.sum = ∑ x ∈ done.toFinset, x := by simpa using (List.sum_toFinset id hnd).symm
          _ ≤ ∑ x ∈ S.filter (· < d), x := Finset.sum_le_sum_of_subset hfs
      exact le_trans hchk.1 (Nat.add_le_add_left (Nat.mul_le_mul_left scale hsle) rhs)
    · have hds : d ∈ ds := (List.mem_cons.mp hd).resolve_left hdeq
      have hnd' : (done ++ [d0]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton d0, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; rw [hy]
        exact (hord x hx d0 (List.mem_cons_self ..)).ne
      have hinc' : strictlyInc ds = true := by
        cases ds with
        | nil => rfl
        | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hinc).2
      have hord' : ∀ x ∈ done ++ [d0], ∀ y ∈ ds, x < y := by
        intro x hx y hy
        rcases List.mem_append.mp hx with hxd | hx0
        · exact hord x hxd y (List.mem_cons_of_mem d0 hy)
        · simp only [List.mem_singleton] at hx0; rw [hx0]
          exact htail y hy
      have hsub1' : ∀ x ∈ done ++ [d0], x ∈ S := by
        intro x hx
        rcases List.mem_append.mp hx with hxd | hx0
        · exact hsub1 x hxd
        · simp only [List.mem_singleton] at hx0; rw [hx0]
          exact hsub2 d0 (List.mem_cons_self ..)
      have hsub2' : ∀ x ∈ ds, x ∈ S := fun x hx => hsub2 x (List.mem_cons_of_mem d0 hx)
      exact gap_list_sound hnd' hinc' hord' hsub1' hsub2' (by simpa [List.sum_append] using hchk.2) d hds

private lemma gap_of_list (L : List ℕ) (R scale rhs : ℕ) (hR_pos : 0 < R)
    (hinc : strictlyInc L = true)
    (hall : L.all (fun d => R % d == 0 && decide (d < R)) = true)
    (hsum : L.sum + R = ∑ d ∈ R.divisors, d)
    (hchk : checkGapList scale rhs 0 L = true) :
    ∀ d ∈ R.properDivisors, scale * d ≤ rhs + scale * ∑ x ∈ R.properDivisors.filter (· < d), x := by
  have heq := list_eq_properDivisors L R hR_pos hinc hall hsum
  have hmem : ∀ x ∈ L, x ∈ R.properDivisors := fun x hx => heq ▸ List.mem_toFinset.mpr hx
  have hs := gap_list_sound (S := R.properDivisors) (done := []) (rest := L)
    List.nodup_nil hinc (by simp) (by simp) hmem (by simpa using hchk)
  intro d hd
  exact hs d (List.mem_toFinset.mp (heq ▸ hd))

private lemma prev_sum_mul_ge {m Q N d0 : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hd0 : d0 ∣ Q) (hmQ : m * Q ∣ N) :
    m * ∑ x ∈ Q.properDivisors.filter (· < d0), x ≤
      ∑ x ∈ N.properDivisors.filter (· < m * d0), x := by
  have hQ_pos : 0 < Q := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left Q m) hmQ) hN
  have hd0_le : d0 ≤ Q := Nat.le_of_dvd hQ_pos hd0
  have hsub : (Q.properDivisors.filter (· < d0)).image (m * ·) ⊆ N.properDivisors.filter (· < m * d0) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hxP, hxlt⟩ := Finset.mem_filter.mp hx
    have ⟨hx1, _⟩ := Nat.mem_properDivisors.mp hxP
    have hlt_N : m * x < N := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hxlt hd0_le) hm) (Nat.le_of_dvd hN hmQ)
    exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_left m hx1) hmQ, hlt_N⟩, Nat.mul_lt_mul_of_pos_left hxlt hm⟩
  calc m * ∑ x ∈ Q.properDivisors.filter (· < d0), x
      = ∑ x ∈ Q.properDivisors.filter (· < d0), m * x := Finset.mul_sum ..
    _ = ∑ y ∈ (Q.properDivisors.filter (· < d0)).image (m * ·), y := by
        rw [Finset.sum_image]; intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hm h
    _ ≤ ∑ y ∈ N.properDivisors.filter (· < m * d0), y := Finset.sum_le_sum_of_subset hsub

private lemma prev_sum_mul_ge_all {m Q N : ℕ} (hm : 0 < m) (hmQ : m * Q ∣ N) (hlt : m * Q < N) :
    m * ∑ x ∈ Q.properDivisors, x ≤ ∑ x ∈ N.properDivisors.filter (· < m * Q), x := by
  have hsub : Q.properDivisors.image (m * ·) ⊆ N.properDivisors.filter (· < m * Q) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hx1, hx2⟩ := Nat.mem_properDivisors.mp hx
    refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_left m hx1) hmQ, lt_trans (Nat.mul_lt_mul_of_pos_left hx2 hm) hlt⟩, Nat.mul_lt_mul_of_pos_left hx2 hm⟩
  calc m * ∑ x ∈ Q.properDivisors, x
      = ∑ x ∈ Q.properDivisors, m * x := Finset.mul_sum ..
    _ = ∑ y ∈ Q.properDivisors.image (m * ·), y := by
        rw [Finset.sum_image]; intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hm h
    _ ≤ ∑ y ∈ N.properDivisors.filter (· < m * Q), y := Finset.sum_le_sum_of_subset hsub


-- Base M0 = 22188375
private def divs_M0 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 163, 165, 225, 275, 363, 375, 489, 495, 605, 815, 825, 1089, 1125, 1375, 1467, 1793, 1815, 2445, 2475, 3025, 4075, 4125, 5379, 5445, 7335, 8965, 9075, 12225, 12375, 15125, 16137, 19723, 20375, 26895, 27225, 36675, 44825, 45375, 59169, 61125, 80685, 98615, 134475, 136125, 177507, 183375, 224125, 295845, 403425, 493075, 672375, 887535, 1479225, 2017125, 2465375, 4437675, 7396125]
private def chk_M0 : Bool :=
  strictlyInc divs_M0 &&
  divs_M0.all (fun d => 22188375 % d == 0 && decide (d < 22188375)) &&
  checkBitsRange (subsetMask (divs_M0.take 10)) 24 (179 - 24) &&
  checkGreedy 24 179 (divs_M0.drop 10) &&
  decide (divs_M0.sum = 22046361)

private lemma cov_M0 : Covered (22188375 : ℕ).properDivisors 24 22046337 := by
  have hchk : chk_M0 = true := by decide +kernel
  unfold chk_M0 at hchk
  set pref := divs_M0.take 10 with hpref
  set rest := divs_M0.drop 10 with hrest
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsp : pref ++ rest = divs_M0 := List.take_append_drop 10 divs_M0
  have hsum_rest : rest.sum = 22046159 := by decide +kernel
  have hcov_lo := covered_of_check_cur (hi := 22046314) (hsp.symm ▸ hchk.1.1.1.1) (by decide) hchk.1.1.2 hchk.1.2 (by rw [hsum_rest]; decide)
  rw [hsp] at hcov_lo
  have hsub : divs_M0.toFinset ⊆ (22188375 : ℕ).properDivisors := by
    intro d hd
    have hmem := List.mem_toFinset.mp hd
    have hall := (List.all_eq_true.mp hchk.1.1.1.2) d hmem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hall.1, hall.2⟩
  have hsum_all : ∑ d ∈ divs_M0.toFinset, d = 22046361 := by
    simpa [hchk.2] using List.sum_toFinset id (nodup_of_strictlyInc hchk.1.1.1.1)
  intro x hx1 hx2
  by_cases hle : x ≤ 22046314
  · obtain ⟨t, ht, hts⟩ := hcov_lo x hx1 hle
    exact ⟨t, ht.trans hsub, hts⟩
  · have hy1 : 24 ≤ 22046361 - x := by omega
    have hy2 : 22046361 - x ≤ 22046314 := by omega
    obtain ⟨t, ht, hts⟩ := hcov_lo (22046361 - x) hy1 hy2
    refine ⟨divs_M0.toFinset \ t, Finset.sdiff_subset.trans hsub, ?_⟩
    have hd := Finset.sum_sdiff (f := fun d : ℕ => d) ht
    omega



private lemma gbase_5_0_0_prop :
    ∀ d0 ∈ (9 : ℕ).properDivisors,
      5000 * d0 ≤ 175731930 + 5000 * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3] 9 5000 175731930 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_0_0_full :
    45000 ≤ 175731930 + 5000 * ∑ x ∈ (9 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (9 : ℕ).properDivisors, x = 4 := by
    have h := sum_prop_of_list [1, 3] 9 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3] : List ℕ).sum = 4 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_0_1_prop :
    ∀ d0 ∈ (1467 : ℕ).properDivisors,
      5000 * d0 ≤ 175731930 + 5000 * ∑ x ∈ (1467 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 163, 489] 1467 5000 175731930 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (163, 1)]).prod = 1467 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (163, 1)]).prod = 2132 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_0_1_full :
    7335000 ≤ 175731930 + 5000 * ∑ x ∈ (1467 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1467 : ℕ).properDivisors, x = 665 := by
    have h := sum_prop_of_list [1, 3, 9, 163, 489] 1467 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (163, 1)]).prod = 1467 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (163, 1)]).prod = 2132 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 163, 489] : List ℕ).sum = 665 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_1_0_prop :
    ∀ d0 ∈ (99 : ℕ).properDivisors,
      5000 * d0 ≤ 175731930 + 5000 * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33] 99 5000 175731930 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_1_0_full :
    495000 ≤ 175731930 + 5000 * ∑ x ∈ (99 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (99 : ℕ).properDivisors, x = 57 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33] 99 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33] : List ℕ).sum = 57 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_1_1_prop :
    ∀ d0 ∈ (16137 : ℕ).properDivisors,
      5000 * d0 ≤ 175731930 + 5000 * ∑ x ∈ (16137 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 163, 489, 1467, 1793, 5379] 16137 5000 175731930 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1), (163, 1)]).prod = 16137 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1), (163, 1)]).prod = 25584 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_1_1_full :
    80685000 ≤ 175731930 + 5000 * ∑ x ∈ (16137 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (16137 : ℕ).properDivisors, x = 9447 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 163, 489, 1467, 1793, 5379] 16137 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1), (163, 1)]).prod = 16137 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1), (163, 1)]).prod = 25584 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 163, 489, 1467, 1793, 5379] : List ℕ).sum = 9447 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_2_0_prop :
    ∀ d0 ∈ (1089 : ℕ).properDivisors,
      5000 * d0 ≤ 175731930 + 5000 * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 5000 175731930 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_2_0_full :
    5445000 ≤ 175731930 + 5000 * ∑ x ∈ (1089 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1089 : ℕ).properDivisors, x = 640 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 121, 363] : List ℕ).sum = 640 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_2_1_prop :
    ∀ d0 ∈ (177507 : ℕ).properDivisors,
      5000 * d0 ≤ 175731930 + 5000 * ∑ x ∈ (177507 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 121, 163, 363, 489, 1089, 1467, 1793, 5379, 16137, 19723, 59169] 177507 5000 175731930 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2), (163, 1)]).prod = 177507 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2), (163, 1)]).prod = 283556 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_2_1_full :
    887535000 ≤ 1933051230 + 5000 * ∑ x ∈ (177507 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (177507 : ℕ).properDivisors, x = 106049 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 121, 163, 363, 489, 1089, 1467, 1793, 5379, 16137, 19723, 59169] 177507 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2), (163, 1)]).prod = 177507 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2), (163, 1)]).prod = 283556 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 121, 163, 363, 489, 1089, 1467, 1793, 5379, 16137, 19723, 59169] : List ℕ).sum = 106049 by decide +kernel] using h
  rw [hs]; decide

private lemma gap_Q_5 (A B : ℕ) (hA : 2 ≤ A) (hB : 1 ≤ B) :
    ∀ d ∈ (3 ^ 2 * 11 ^ A * 163 ^ B).properDivisors,
      5000 * d ≤ 990 * (3 ^ 2 * 11 ^ A * 163 ^ B) +
        5000 * ∑ x ∈ (3 ^ 2 * 11 ^ A * 163 ^ B).properDivisors.filter (· < d), x := by
  set Q := 3 ^ 2 * 11 ^ A * 163 ^ B
  have hQ_pos : 0 < Q := by dsimp [Q]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  intro d hd
  have hd_dvd : d ∣ Q := (Nat.mem_properDivisors.mp hd).1
  obtain ⟨i, j, k, hi, hj, hk, hd_fac⟩ := dvd_three_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd_dvd
  generalize hj0_def : min j 2 = j0
  generalize hk0_def : min k 1 = k0
  set m := 11 ^ (j - j0) * 163 ^ (k - k0)
  set Q0 := 3 ^ 2 * 11 ^ j0 * 163 ^ k0
  set d0 := 3 ^ i * 11 ^ j0 * 163 ^ k0
  have hm_pos : 0 < m := by dsimp [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hQ0_pos : 0 < Q0 := by dsimp [Q0]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hd_eq : d = m * d0 := by
    dsimp [m, d0]
    rw [hd_fac]
    have hq1_e : 11 ^ (j - j0) * 11 ^ j0 = 11 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 163 ^ (k - k0) * 163 ^ k0 = 163 ^ k := by rw [← pow_add]; congr 1; omega
    calc 3 ^ i * 11 ^ j * 163 ^ k
        = 3 ^ i * (11 ^ (j - j0) * 11 ^ j0) * (163 ^ (k - k0) * 163 ^ k0) := by rw [hq1_e, hq2_e]
      _ = _ := by ring
  have hd0_dvd : d0 ∣ Q0 := by
    dsimp [d0, Q0]
    exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 hi) (dvd_refl _)) (dvd_refl _)
  have hj0_le : j0 ≤ 2 := hj0_def ▸ min_le_right j 2
  have hk0_le : k0 ≤ 1 := hk0_def ▸ min_le_right k 1
  have hj0_lj : j0 ≤ j := hj0_def ▸ min_le_left j 2
  have hk0_lk : k0 ≤ k := hk0_def ▸ min_le_left k 1
  have hmQ0_dvd : m * Q0 ∣ Q := by
    have hq1_e : 11 ^ (j - j0) * 11 ^ j0 = 11 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 163 ^ (k - k0) * 163 ^ k0 = 163 ^ k := by rw [← pow_add]; congr 1; omega
    have hmQ0_eq : 11 ^ (j - j0) * 163 ^ (k - k0) * (3 ^ 2 * 11 ^ j0 * 163 ^ k0) = 3 ^ 2 * 11 ^ j * 163 ^ k := by
      calc 11 ^ (j - j0) * 163 ^ (k - k0) * (3 ^ 2 * 11 ^ j0 * 163 ^ k0)
          = 3 ^ 2 * (11 ^ (j - j0) * 11 ^ j0) * (163 ^ (k - k0) * 163 ^ k0) := by ring
        _ = 3 ^ 2 * 11 ^ j * 163 ^ k := by rw [hq1_e, hq2_e]
    change 11 ^ (j - j0) * 163 ^ (k - k0) * (3 ^ 2 * 11 ^ j0 * 163 ^ k0) ∣ 3 ^ 2 * 11 ^ A * 163 ^ B
    rw [hmQ0_eq]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 11 hj)) (Nat.pow_dvd_pow 163 hk)
  interval_cases hjj : j0 <;> interval_cases hkk : k0
  · have hQ0 : Q0 = 9 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 19723 * (m * Q0) ≤ Q := by
      have h1 : Q = (19723 * (m * Q0)) * (11 ^ (A - max j 2) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 19723 = 11 ^ (2 - 0) * 163 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 163 ^ B
            = 3 ^ 2 * (11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2)) * (163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (9 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_0_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 9) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 175731930 = 990 * (19723 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 19723 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 9) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_0_0_full
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 175731930 = 990 * (19723 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 9 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 45000 := by rw [hdeq2]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (9 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1467 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 121 * (m * Q0) ≤ Q := by
      have h1 : Q = (121 * (m * Q0)) * (11 ^ (A - max j 2) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 121 = 11 ^ (2 - 0) * 163 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 163 ^ B
            = 3 ^ 2 * (11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2)) * (163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1467 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_0_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1467) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 175731930 = 990 * (121 * (m * 1467)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (1467 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 121 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1467) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_0_1_full
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 175731930 = 990 * (121 * (m * 1467)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1467 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 7335000 := by rw [hdeq2]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (1467 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 99 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1793 * (m * Q0) ≤ Q := by
      have h1 : Q = (1793 * (m * Q0)) * (11 ^ (A - max j 2) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1793 = 11 ^ (2 - 1) * 163 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 163 ^ B
            = 3 ^ 2 * (11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2)) * (163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (99 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_1_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 99) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 175731930 = 990 * (1793 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 1793 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 99) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_1_0_full
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 175731930 = 990 * (1793 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 99 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 495000 := by rw [hdeq2]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (99 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 16137 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 11 * (m * Q0) ≤ Q := by
      have h1 : Q = (11 * (m * Q0)) * (11 ^ (A - max j 2) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 11 = 11 ^ (2 - 1) * 163 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 163 ^ B
            = 3 ^ 2 * (11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2)) * (163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (16137 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_1_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 16137) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 175731930 = 990 * (11 * (m * 16137)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (16137 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 11 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 16137) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_1_1_full
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 175731930 = 990 * (11 * (m * 16137)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 16137 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 80685000 := by rw [hdeq2]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (16137 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1089 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 163 * (m * Q0) ≤ Q := by
      have h1 : Q = (163 * (m * Q0)) * (11 ^ (A - max j 2) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 163 = 11 ^ (2 - 2) * 163 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 163 ^ B
            = 3 ^ 2 * (11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2)) * (163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1089 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_2_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1089) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 175731930 = 990 * (163 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 163 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1089) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_2_0_full
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 175731930 = 990 * (163 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1089 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 5445000 := by rw [hdeq2]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 177507 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1 * (m * Q0) ≤ Q := by
      have h1 : Q = (1 * (m * Q0)) * (11 ^ (A - max j 2) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1 = 11 ^ (2 - 2) * 163 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 163 ^ B
            = 3 ^ 2 * (11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2)) * (163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (177507 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_2_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 177507) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 175731930 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 175731930 = 990 * (1 * (m * 177507)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 175731930 + 5000 * (m * ∑ x ∈ (177507 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 11 * (m * Q0) ≤ Q := by
        obtain ⟨t, ht⟩ := hmQ0_dvd
        have ht_gt : 1 < t := by
          by_contra hle; have ht1 : t ≤ 1 := by omega
          have : m * Q0 * t ≤ m * Q0 := by simpa using Nat.mul_le_mul_left (m * Q0) ht1
          omega
        have h1 : Q = (m * Q0) * (11 ^ (A - j) * 163 ^ (B - k)) := by
          dsimp only [Q, m, Q0]; rw [hjj, hkk]
          have hq1_eq : 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - j) = 11 ^ A := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hq2_eq : 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - k) = 163 ^ B := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc 3 ^ 2 * 11 ^ A * 163 ^ B
              = 3 ^ 2 * (11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - j)) * (163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - k)) := by rw [hq1_eq, hq2_eq]
            _ = _ := by ring
        have hteq : t = 11 ^ (A - j) * 163 ^ (B - k) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm_pos hQ0_pos) (ht.symm.trans h1)
        have hge : 11 ≤ t := by
          rw [hteq]
          by_cases hAj : j < A
          · have ha1 : 11 ≤ 11 ^ (A - j) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ A - j by omega)
            have hb1 : 1 ≤ 163 ^ (B - k) := Nat.one_le_pow _ _ (by decide)
            calc 11 ≤ 11 := by decide
              _ = 11 * 1 := by ring
              _ ≤ 11 ^ (A - j) * 163 ^ (B - k) := Nat.mul_le_mul ha1 hb1
          · have hBk : k < B := by
              by_contra hnb
              have hAeq : A - j = 0 := by omega
              have hBeq : B - k = 0 := by omega
              rw [hteq, hAeq, hBeq] at ht_gt; simp at ht_gt
            have ha1 : 1 ≤ 11 ^ (A - j) := Nat.one_le_pow _ _ (by decide)
            have hb1 : 163 ≤ 163 ^ (B - k) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ B - k by omega)
            calc 11 ≤ 163 := by decide
              _ = 1 * 163 := by ring
              _ ≤ 11 ^ (A - j) * 163 ^ (B - k) := Nat.mul_le_mul ha1 hb1
        rw [ht]; exact le_trans (Nat.mul_le_mul_right _ hge) (by rw [mul_comm])
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 177507) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_2_1_full
      have h990 : m * 1933051230 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 1933051230 = 990 * (11 * (m * 177507)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 177507 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 887535000 := by rw [hdeq2]; ring
        _ ≤ m * 1933051230 + 5000 * (m * ∑ x ∈ (177507 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))

private lemma gbase_11_0_0_prop :
    ∀ d0 ∈ (9 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3] 9 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_0_0_full :
    99000 ≤ 181541250 + 11000 * ∑ x ∈ (9 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (9 : ℕ).properDivisors, x = 4 := by
    have h := sum_prop_of_list [1, 3] 9 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3] : List ℕ).sum = 4 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_0_1_prop :
    ∀ d0 ∈ (1467 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (1467 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 163, 489] 1467 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (163, 1)]).prod = 1467 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (163, 1)]).prod = 2132 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_0_1_full :
    16137000 ≤ 181541250 + 11000 * ∑ x ∈ (1467 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1467 : ℕ).properDivisors, x = 665 := by
    have h := sum_prop_of_list [1, 3, 9, 163, 489] 1467 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (163, 1)]).prod = 1467 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (163, 1)]).prod = 2132 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 163, 489] : List ℕ).sum = 665 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_1_0_prop :
    ∀ d0 ∈ (45 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15] 45 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_1_0_full :
    495000 ≤ 181541250 + 11000 * ∑ x ∈ (45 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (45 : ℕ).properDivisors, x = 33 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15] 45 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15] : List ℕ).sum = 33 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_1_1_prop :
    ∀ d0 ∈ (7335 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (7335 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 45, 163, 489, 815, 1467, 2445] 7335 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (163, 1)]).prod = 7335 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (163, 1)]).prod = 12792 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_1_1_full :
    80685000 ≤ 181541250 + 11000 * ∑ x ∈ (7335 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (7335 : ℕ).properDivisors, x = 5457 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 45, 163, 489, 815, 1467, 2445] 7335 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (163, 1)]).prod = 7335 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (163, 1)]).prod = 12792 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 45, 163, 489, 815, 1467, 2445] : List ℕ).sum = 5457 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_2_0_prop :
    ∀ d0 ∈ (225 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_2_0_full :
    2475000 ≤ 181541250 + 11000 * ∑ x ∈ (225 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (225 : ℕ).properDivisors, x = 178 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75] : List ℕ).sum = 178 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_2_1_prop :
    ∀ d0 ∈ (36675 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (36675 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 163, 225, 489, 815, 1467, 2445, 4075, 7335, 12225] 36675 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (163, 1)]).prod = 36675 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (163, 1)]).prod = 66092 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_2_1_full :
    403425000 ≤ 181541250 + 11000 * ∑ x ∈ (36675 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (36675 : ℕ).properDivisors, x = 29417 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 163, 225, 489, 815, 1467, 2445, 4075, 7335, 12225] 36675 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (163, 1)]).prod = 36675 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (163, 1)]).prod = 66092 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 163, 225, 489, 815, 1467, 2445, 4075, 7335, 12225] : List ℕ).sum = 29417 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_3_0_prop :
    ∀ d0 ∈ (1125 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_3_0_full :
    12375000 ≤ 181541250 + 11000 * ∑ x ∈ (1125 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1125 : ℕ).properDivisors, x = 903 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] : List ℕ).sum = 903 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_3_1_prop :
    ∀ d0 ∈ (183375 : ℕ).properDivisors,
      11000 * d0 ≤ 181541250 + 11000 * ∑ x ∈ (183375 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 163, 225, 375, 489, 815, 1125, 1467, 2445, 4075, 7335, 12225, 20375, 36675, 61125] 183375 11000 181541250 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (163, 1)]).prod = 183375 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (163, 1)]).prod = 332592 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_3_1_full :
    2017125000 ≤ 907706250 + 11000 * ∑ x ∈ (183375 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (183375 : ℕ).properDivisors, x = 149217 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 163, 225, 375, 489, 815, 1125, 1467, 2445, 4075, 7335, 12225, 20375, 36675, 61125] 183375 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (163, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (163, 1)]).prod = 183375 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (163, 1)]).prod = 332592 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 125, 163, 225, 375, 489, 815, 1125, 1467, 2445, 4075, 7335, 12225, 20375, 36675, 61125] : List ℕ).sum = 149217 by decide +kernel] using h
  rw [hs]; decide

private lemma gap_Q_11 (A B : ℕ) (hA : 3 ≤ A) (hB : 1 ≤ B) :
    ∀ d ∈ (3 ^ 2 * 5 ^ A * 163 ^ B).properDivisors,
      11000 * d ≤ 990 * (3 ^ 2 * 5 ^ A * 163 ^ B) +
        11000 * ∑ x ∈ (3 ^ 2 * 5 ^ A * 163 ^ B).properDivisors.filter (· < d), x := by
  set Q := 3 ^ 2 * 5 ^ A * 163 ^ B
  have hQ_pos : 0 < Q := by dsimp [Q]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  intro d hd
  have hd_dvd : d ∣ Q := (Nat.mem_properDivisors.mp hd).1
  obtain ⟨i, j, k, hi, hj, hk, hd_fac⟩ := dvd_three_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd_dvd
  generalize hj0_def : min j 3 = j0
  generalize hk0_def : min k 1 = k0
  set m := 5 ^ (j - j0) * 163 ^ (k - k0)
  set Q0 := 3 ^ 2 * 5 ^ j0 * 163 ^ k0
  set d0 := 3 ^ i * 5 ^ j0 * 163 ^ k0
  have hm_pos : 0 < m := by dsimp [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hQ0_pos : 0 < Q0 := by dsimp [Q0]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hd_eq : d = m * d0 := by
    dsimp [m, d0]
    rw [hd_fac]
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 163 ^ (k - k0) * 163 ^ k0 = 163 ^ k := by rw [← pow_add]; congr 1; omega
    calc 3 ^ i * 5 ^ j * 163 ^ k
        = 3 ^ i * (5 ^ (j - j0) * 5 ^ j0) * (163 ^ (k - k0) * 163 ^ k0) := by rw [hq1_e, hq2_e]
      _ = _ := by ring
  have hd0_dvd : d0 ∣ Q0 := by
    dsimp [d0, Q0]
    exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 hi) (dvd_refl _)) (dvd_refl _)
  have hj0_le : j0 ≤ 3 := hj0_def ▸ min_le_right j 3
  have hk0_le : k0 ≤ 1 := hk0_def ▸ min_le_right k 1
  have hj0_lj : j0 ≤ j := hj0_def ▸ min_le_left j 3
  have hk0_lk : k0 ≤ k := hk0_def ▸ min_le_left k 1
  have hmQ0_dvd : m * Q0 ∣ Q := by
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 163 ^ (k - k0) * 163 ^ k0 = 163 ^ k := by rw [← pow_add]; congr 1; omega
    have hmQ0_eq : 5 ^ (j - j0) * 163 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 163 ^ k0) = 3 ^ 2 * 5 ^ j * 163 ^ k := by
      calc 5 ^ (j - j0) * 163 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 163 ^ k0)
          = 3 ^ 2 * (5 ^ (j - j0) * 5 ^ j0) * (163 ^ (k - k0) * 163 ^ k0) := by ring
        _ = 3 ^ 2 * 5 ^ j * 163 ^ k := by rw [hq1_e, hq2_e]
    change 5 ^ (j - j0) * 163 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 163 ^ k0) ∣ 3 ^ 2 * 5 ^ A * 163 ^ B
    rw [hmQ0_eq]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 5 hj)) (Nat.pow_dvd_pow 163 hk)
  interval_cases hjj : j0 <;> interval_cases hkk : k0
  · have hQ0 : Q0 = 9 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 20375 * (m * Q0) ≤ Q := by
      have h1 : Q = (20375 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 20375 = 5 ^ (3 - 0) * 163 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (9 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_0_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 9) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (20375 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 20375 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 9) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_0_0_full
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 181541250 = 990 * (20375 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 9 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 99000 := by rw [hdeq2]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (9 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1467 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 125 * (m * Q0) ≤ Q := by
      have h1 : Q = (125 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 125 = 5 ^ (3 - 0) * 163 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1467 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_0_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1467) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (125 * (m * 1467)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (1467 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 125 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1467) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_0_1_full
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 181541250 = 990 * (125 * (m * 1467)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1467 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 16137000 := by rw [hdeq2]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (1467 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 45 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 4075 * (m * Q0) ≤ Q := by
      have h1 : Q = (4075 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 4075 = 5 ^ (3 - 1) * 163 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (45 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_1_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 45) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (4075 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 4075 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 45) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_1_0_full
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 181541250 = 990 * (4075 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 45 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 495000 := by rw [hdeq2]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (45 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 7335 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 25 * (m * Q0) ≤ Q := by
      have h1 : Q = (25 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 25 = 5 ^ (3 - 1) * 163 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (7335 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_1_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 7335) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (25 * (m * 7335)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (7335 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 25 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 7335) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_1_1_full
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 181541250 = 990 * (25 * (m * 7335)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 7335 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 80685000 := by rw [hdeq2]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (7335 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 225 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 815 * (m * Q0) ≤ Q := by
      have h1 : Q = (815 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 815 = 5 ^ (3 - 2) * 163 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (225 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_2_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 225) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (815 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 815 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 225) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_2_0_full
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 181541250 = 990 * (815 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 225 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 2475000 := by rw [hdeq2]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (225 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 36675 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 5 * (m * Q0) ≤ Q := by
      have h1 : Q = (5 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 5 = 5 ^ (3 - 2) * 163 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (36675 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_2_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 36675) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (5 * (m * 36675)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (36675 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 36675) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_2_1_full
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 181541250 = 990 * (5 * (m * 36675)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 36675 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 403425000 := by rw [hdeq2]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (36675 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1125 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 163 * (m * Q0) ≤ Q := by
      have h1 : Q = (163 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 163 = 5 ^ (3 - 3) * 163 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (163 ^ (1 - 0) * 163 ^ (k - 0) * 163 ^ 0 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1125 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_3_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1125) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (163 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 163 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1125) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_3_0_full
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 181541250 = 990 * (163 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1125 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 12375000 := by rw [hdeq2]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 183375 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1 * (m * Q0) ≤ Q := by
      have h1 : Q = (1 * (m * Q0)) * (5 ^ (A - max j 3) * 163 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1) = 163 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1 = 5 ^ (3 - 3) * 163 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 163 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (163 ^ (1 - 1) * 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (183375 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_3_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 183375) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 181541250 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 181541250 = 990 * (1 * (m * 183375)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 181541250 + 11000 * (m * ∑ x ∈ (183375 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := by
        obtain ⟨t, ht⟩ := hmQ0_dvd
        have ht_gt : 1 < t := by
          by_contra hle; have ht1 : t ≤ 1 := by omega
          have : m * Q0 * t ≤ m * Q0 := by simpa using Nat.mul_le_mul_left (m * Q0) ht1
          omega
        have h1 : Q = (m * Q0) * (5 ^ (A - j) * 163 ^ (B - k)) := by
          dsimp only [Q, m, Q0]; rw [hjj, hkk]
          have hq1_eq : 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j) = 5 ^ A := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hq2_eq : 163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - k) = 163 ^ B := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc 3 ^ 2 * 5 ^ A * 163 ^ B
              = 3 ^ 2 * (5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j)) * (163 ^ (k - 1) * 163 ^ 1 * 163 ^ (B - k)) := by rw [hq1_eq, hq2_eq]
            _ = _ := by ring
        have hteq : t = 5 ^ (A - j) * 163 ^ (B - k) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm_pos hQ0_pos) (ht.symm.trans h1)
        have hge : 5 ≤ t := by
          rw [hteq]
          by_cases hAj : j < A
          · have ha1 : 5 ≤ 5 ^ (A - j) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ A - j by omega)
            have hb1 : 1 ≤ 163 ^ (B - k) := Nat.one_le_pow _ _ (by decide)
            calc 5 ≤ 5 := by decide
              _ = 5 * 1 := by ring
              _ ≤ 5 ^ (A - j) * 163 ^ (B - k) := Nat.mul_le_mul ha1 hb1
          · have hBk : k < B := by
              by_contra hnb
              have hAeq : A - j = 0 := by omega
              have hBeq : B - k = 0 := by omega
              rw [hteq, hAeq, hBeq] at ht_gt; simp at ht_gt
            have ha1 : 1 ≤ 5 ^ (A - j) := Nat.one_le_pow _ _ (by decide)
            have hb1 : 163 ≤ 163 ^ (B - k) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ B - k by omega)
            calc 5 ≤ 163 := by decide
              _ = 1 * 163 := by ring
              _ ≤ 5 ^ (A - j) * 163 ^ (B - k) := Nat.mul_le_mul ha1 hb1
        rw [ht]; exact le_trans (Nat.mul_le_mul_right _ hge) (by rw [mul_comm])
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 183375) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_3_1_full
      have h990 : m * 907706250 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 907706250 = 990 * (5 * (m * 183375)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 183375 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 2017125000 := by rw [hdeq2]; ring
        _ ≤ m * 907706250 + 11000 * (m * ∑ x ∈ (183375 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))

private lemma gbase_163_0_0_prop :
    ∀ d0 ∈ (9 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3] 9 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_0_0_full :
    1467000 ≤ 134763750 + 163000 * ∑ x ∈ (9 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (9 : ℕ).properDivisors, x = 4 := by
    have h := sum_prop_of_list [1, 3] 9 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3] : List ℕ).sum = 4 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_0_1_prop :
    ∀ d0 ∈ (99 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33] 99 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_0_1_full :
    16137000 ≤ 134763750 + 163000 * ∑ x ∈ (99 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (99 : ℕ).properDivisors, x = 57 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33] 99 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33] : List ℕ).sum = 57 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_0_2_prop :
    ∀ d0 ∈ (1089 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_0_2_full :
    177507000 ≤ 134763750 + 163000 * ∑ x ∈ (1089 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1089 : ℕ).properDivisors, x = 640 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 121, 363] : List ℕ).sum = 640 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_1_0_prop :
    ∀ d0 ∈ (45 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15] 45 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_1_0_full :
    7335000 ≤ 134763750 + 163000 * ∑ x ∈ (45 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (45 : ℕ).properDivisors, x = 33 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15] 45 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15] : List ℕ).sum = 33 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_1_1_prop :
    ∀ d0 ∈ (495 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (495 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165] 495 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 1)]).prod = 495 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 1)]).prod = 936 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_1_1_full :
    80685000 ≤ 134763750 + 163000 * ∑ x ∈ (495 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (495 : ℕ).properDivisors, x = 441 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165] 495 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 1)]).prod = 495 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 1)]).prod = 936 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165] : List ℕ).sum = 441 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_1_2_prop :
    ∀ d0 ∈ (5445 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (5445 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 121, 165, 363, 495, 605, 1089, 1815] 5445 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 2)]).prod = 5445 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 2)]).prod = 10374 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_1_2_full :
    887535000 ≤ 134763750 + 163000 * ∑ x ∈ (5445 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (5445 : ℕ).properDivisors, x = 4929 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 121, 165, 363, 495, 605, 1089, 1815] 5445 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 2)]).prod = 5445 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 2)]).prod = 10374 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 121, 165, 363, 495, 605, 1089, 1815] : List ℕ).sum = 4929 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_2_0_prop :
    ∀ d0 ∈ (225 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_2_0_full :
    36675000 ≤ 134763750 + 163000 * ∑ x ∈ (225 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (225 : ℕ).properDivisors, x = 178 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75] : List ℕ).sum = 178 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_2_1_prop :
    ∀ d0 ∈ (2475 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (2475 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825] 2475 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 1)]).prod = 2475 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 1)]).prod = 4836 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_2_1_full :
    403425000 ≤ 134763750 + 163000 * ∑ x ∈ (2475 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (2475 : ℕ).properDivisors, x = 2361 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825] 2475 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 1)]).prod = 2475 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 1)]).prod = 4836 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825] : List ℕ).sum = 2361 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_2_2_prop :
    ∀ d0 ∈ (27225 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (27225 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075] 27225 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 2)]).prod = 27225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 2)]).prod = 53599 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_2_2_full :
    4437675000 ≤ 134763750 + 2465375000 + 163000 * ∑ x ∈ (27225 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (27225 : ℕ).properDivisors, x = 26374 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075] 27225 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 2)]).prod = 27225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 2)]).prod = 53599 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075] : List ℕ).sum = 26374 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_3_0_prop :
    ∀ d0 ∈ (1125 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_3_0_full :
    183375000 ≤ 134763750 + 163000 * ∑ x ∈ (1125 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1125 : ℕ).properDivisors, x = 903 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] : List ℕ).sum = 903 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_3_1_prop :
    ∀ d0 ∈ (12375 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (12375 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 125, 165, 225, 275, 375, 495, 825, 1125, 1375, 2475, 4125] 12375 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 1)]).prod = 12375 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 1)]).prod = 24336 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_3_1_full :
    2017125000 ≤ 134763750 + 163000 * ∑ x ∈ (12375 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (12375 : ℕ).properDivisors, x = 11961 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 125, 165, 225, 275, 375, 495, 825, 1125, 1375, 2475, 4125] 12375 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 1)]).prod = 12375 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 1)]).prod = 24336 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 125, 165, 225, 275, 375, 495, 825, 1125, 1375, 2475, 4125] : List ℕ).sum = 11961 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_163_3_2_prop :
    ∀ d0 ∈ (136125 : ℕ).properDivisors,
      163000 * d0 ≤ 134763750 + 163000 * ∑ x ∈ (136125 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 165, 225, 275, 363, 375, 495, 605, 825, 1089, 1125, 1375, 1815, 2475, 3025, 4125, 5445, 9075, 12375, 15125, 27225, 45375] 136125 163000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 2)]).prod = 136125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 2)]).prod = 269724 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_163_3_2_full :
    22188375000 ≤ 673818750 + 163000 * ∑ x ∈ (136125 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (136125 : ℕ).properDivisors, x = 133599 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 165, 225, 275, 363, 375, 495, 605, 825, 1089, 1125, 1375, 1815, 2475, 3025, 4125, 5445, 9075, 12375, 15125, 27225, 45375] 136125 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 2)]).prod = 136125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 2)]).prod = 269724 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 165, 225, 275, 363, 375, 495, 605, 825, 1089, 1125, 1375, 1815, 2475, 3025, 4125, 5445, 9075, 12375, 15125, 27225, 45375] : List ℕ).sum = 133599 by decide +kernel] using h
  rw [hs]; decide

private lemma gap_Q_163 (A B : ℕ) (hA : 3 ≤ A) (hB : 2 ≤ B) :
    ∀ d ∈ (3 ^ 2 * 5 ^ A * 11 ^ B).properDivisors,
      163000 * d ≤ 990 * (3 ^ 2 * 5 ^ A * 11 ^ B) +
        163000 * ∑ x ∈ (3 ^ 2 * 5 ^ A * 11 ^ B).properDivisors.filter (· < d), x := by
  set Q := 3 ^ 2 * 5 ^ A * 11 ^ B
  have hQ_pos : 0 < Q := by dsimp [Q]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  intro d hd
  have hd_dvd : d ∣ Q := (Nat.mem_properDivisors.mp hd).1
  obtain ⟨i, j, k, hi, hj, hk, hd_fac⟩ := dvd_three_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd_dvd
  generalize hj0_def : min j 3 = j0
  generalize hk0_def : min k 2 = k0
  set m := 5 ^ (j - j0) * 11 ^ (k - k0)
  set Q0 := 3 ^ 2 * 5 ^ j0 * 11 ^ k0
  set d0 := 3 ^ i * 5 ^ j0 * 11 ^ k0
  have hm_pos : 0 < m := by dsimp [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hQ0_pos : 0 < Q0 := by dsimp [Q0]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hd_eq : d = m * d0 := by
    dsimp [m, d0]
    rw [hd_fac]
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 11 ^ (k - k0) * 11 ^ k0 = 11 ^ k := by rw [← pow_add]; congr 1; omega
    calc 3 ^ i * 5 ^ j * 11 ^ k
        = 3 ^ i * (5 ^ (j - j0) * 5 ^ j0) * (11 ^ (k - k0) * 11 ^ k0) := by rw [hq1_e, hq2_e]
      _ = _ := by ring
  have hd0_dvd : d0 ∣ Q0 := by
    dsimp [d0, Q0]
    exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 hi) (dvd_refl _)) (dvd_refl _)
  have hj0_le : j0 ≤ 3 := hj0_def ▸ min_le_right j 3
  have hk0_le : k0 ≤ 2 := hk0_def ▸ min_le_right k 2
  have hj0_lj : j0 ≤ j := hj0_def ▸ min_le_left j 3
  have hk0_lk : k0 ≤ k := hk0_def ▸ min_le_left k 2
  have hmQ0_dvd : m * Q0 ∣ Q := by
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 11 ^ (k - k0) * 11 ^ k0 = 11 ^ k := by rw [← pow_add]; congr 1; omega
    have hmQ0_eq : 5 ^ (j - j0) * 11 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 11 ^ k0) = 3 ^ 2 * 5 ^ j * 11 ^ k := by
      calc 5 ^ (j - j0) * 11 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 11 ^ k0)
          = 3 ^ 2 * (5 ^ (j - j0) * 5 ^ j0) * (11 ^ (k - k0) * 11 ^ k0) := by ring
        _ = 3 ^ 2 * 5 ^ j * 11 ^ k := by rw [hq1_e, hq2_e]
    change 5 ^ (j - j0) * 11 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 11 ^ k0) ∣ 3 ^ 2 * 5 ^ A * 11 ^ B
    rw [hmQ0_eq]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 5 hj)) (Nat.pow_dvd_pow 11 hk)
  interval_cases hjj : j0 <;> interval_cases hkk : k0
  · have hQ0 : Q0 = 9 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 15125 * (m * Q0) ≤ Q := by
      have h1 : Q = (15125 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 15125 = 5 ^ (3 - 0) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (9 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_0_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 9) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (15125 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 15125 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 9) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_0_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (15125 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 9 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 1467000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (9 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 99 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1375 * (m * Q0) ≤ Q := by
      have h1 : Q = (1375 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1375 = 5 ^ (3 - 0) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (99 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_0_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 99) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (1375 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 1375 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 99) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_0_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (1375 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 99 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 16137000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (99 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1089 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 125 * (m * Q0) ≤ Q := by
      have h1 : Q = (125 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 125 = 5 ^ (3 - 0) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1089 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_0_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1089) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (125 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 125 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1089) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_0_2_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (125 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1089 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 177507000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 45 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 3025 * (m * Q0) ≤ Q := by
      have h1 : Q = (3025 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 3025 = 5 ^ (3 - 1) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (45 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_1_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 45) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (3025 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 3025 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 45) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_1_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (3025 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 45 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 7335000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (45 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 495 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 275 * (m * Q0) ≤ Q := by
      have h1 : Q = (275 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 275 = 5 ^ (3 - 1) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (495 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_1_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 495) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (275 * (m * 495)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (495 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 275 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 495) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_1_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (275 * (m * 495)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 495 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 80685000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (495 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 5445 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 25 * (m * Q0) ≤ Q := by
      have h1 : Q = (25 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 25 = 5 ^ (3 - 1) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (5445 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_1_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 5445) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (25 * (m * 5445)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (5445 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 25 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 5445) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_1_2_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (25 * (m * 5445)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 5445 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 887535000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (5445 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 225 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 605 * (m * Q0) ≤ Q := by
      have h1 : Q = (605 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 605 = 5 ^ (3 - 2) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (225 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_2_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 225) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (605 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 605 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 225) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_2_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (605 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 225 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 36675000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (225 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 2475 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 55 * (m * Q0) ≤ Q := by
      have h1 : Q = (55 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 55 = 5 ^ (3 - 2) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (2475 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_2_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 2475) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (55 * (m * 2475)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (2475 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 55 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 2475) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_2_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (55 * (m * 2475)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 2475 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 403425000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (2475 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 27225 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 5 * (m * Q0) ≤ Q := by
      have h1 : Q = (5 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 5 = 5 ^ (3 - 2) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (27225 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_2_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 27225) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (5 * (m * 27225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (27225 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 27225) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hj_eq2 : j = 2 := by omega
      have hm15125_dvd : m * 15125 ∣ Q := by
        dsimp only [Q, m]; rw [hjj, hkk, hj_eq2]
        have h5 : 5 ^ (2 - 2) * 5 ^ 3 = 5 ^ 3 := by decide
        have h11 : 11 ^ (k - 2) * 11 ^ 2 = 11 ^ k := by rw [← pow_add]; congr 1; omega
        have heq1 : 5 ^ (2 - 2) * 11 ^ (k - 2) * 15125 = 5 ^ 3 * 11 ^ k := by
          have : 15125 = 5 ^ 3 * 11 ^ 2 := by decide
          rw [this]
          calc 5 ^ (2 - 2) * 11 ^ (k - 2) * (5 ^ 3 * 11 ^ 2)
              = (5 ^ (2 - 2) * 5 ^ 3) * (11 ^ (k - 2) * 11 ^ 2) := by ring
            _ = 5 ^ 3 * 11 ^ k := by rw [h5, h11]
        rw [heq1]
        exact mul_dvd_mul (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 hA) (3 ^ 2)) (Nat.pow_dvd_pow 11 hk)
      have hm15125_mem : m * 15125 ∈ Q.properDivisors.filter (· < d) := by
        rw [Finset.mem_filter, Nat.mem_properDivisors]
        have hlt1 : m * 15125 < d := by
          rw [hd_eq, hd0eq, hQ0]; exact Nat.mul_lt_mul_of_pos_left (by decide) hm_pos
        exact ⟨⟨hm15125_dvd, lt_trans hlt1 (Nat.mem_properDivisors.mp hd).2⟩, hlt1⟩
      have hm15125_not : m * 15125 ∉ (27225 : ℕ).properDivisors.image (m * ·) := by
        intro hmem
        obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
        have hx15125 : x = 15125 := Nat.eq_of_mul_eq_mul_left hm_pos hxeq
        rw [hx15125, Nat.mem_properDivisors] at hx
        exact absurd hx.1 (by decide)
      have hsub_ext : insert (m * 15125) ((27225 : ℕ).properDivisors.image (m * ·)) ⊆ Q.properDivisors.filter (· < d) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · exact hm15125_mem
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy2
          rw [Finset.mem_filter, Nat.mem_properDivisors]
          have hxp := Nat.mem_properDivisors.mp hx
          have hlt2 : m * x < d := by rw [hd_eq, hd0eq, hQ0]; exact Nat.mul_lt_mul_of_pos_left hxp.2 hm_pos
          exact ⟨⟨dvd_trans (mul_dvd_mul_left m hxp.1) (hQ0 ▸ hmQ0_dvd), lt_trans hlt2 (Nat.mem_properDivisors.mp hd).2⟩, hlt2⟩
      have hprev_ext : m * 15125 + m * ∑ x ∈ (27225 : ℕ).properDivisors, x ≤ ∑ x ∈ Q.properDivisors.filter (· < d), x := by
        have hsum_ins := Finset.sum_insert (f := fun y : ℕ => y) hm15125_not
        have hsum_im : ∑ y ∈ (27225 : ℕ).properDivisors.image (m * ·), y = m * ∑ x ∈ (27225 : ℕ).properDivisors, x := by
          rw [Finset.sum_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hm_pos h), Finset.mul_sum]
        have hle := Finset.sum_le_sum_of_subset (f := fun y : ℕ => y) hsub_ext
        rw [hsum_ins, hsum_im] at hle; exact hle
      have hm1 := Nat.mul_le_mul_left m gbase_163_2_2_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (5 * (m * 27225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 27225 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 4437675000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * 15125 + m * ∑ x ∈ (27225 : ℕ).properDivisors, x) := by
          have := hm1; ring_nf at this ⊢; exact this
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev_ext)
  · have hQ0 : Q0 = 1125 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 121 * (m * Q0) ≤ Q := by
      have h1 : Q = (121 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 121 = 5 ^ (3 - 3) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1125 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_3_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1125) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (121 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 121 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1125) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_3_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (121 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1125 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 183375000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 12375 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 11 * (m * Q0) ≤ Q := by
      have h1 : Q = (11 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 11 = 5 ^ (3 - 3) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (12375 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_3_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 12375) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (11 * (m * 12375)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (12375 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 11 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 12375) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_3_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (11 * (m * 12375)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 12375 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 2017125000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (12375 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 136125 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1 * (m * Q0) ≤ Q := by
      have h1 : Q = (1 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1 = 5 ^ (3 - 3) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (136125 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_163_3_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 136125) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (1 * (m * 136125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 163000 * d = m * (163000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 163000 * (m * ∑ x ∈ (136125 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := by
        obtain ⟨t, ht⟩ := hmQ0_dvd
        have ht_gt : 1 < t := by
          by_contra hle; have ht1 : t ≤ 1 := by omega
          have : m * Q0 * t ≤ m * Q0 := by simpa using Nat.mul_le_mul_left (m * Q0) ht1
          omega
        have h1 : Q = (m * Q0) * (5 ^ (A - j) * 11 ^ (B - k)) := by
          dsimp only [Q, m, Q0]; rw [hjj, hkk]
          have hq1_eq : 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j) = 5 ^ A := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hq2_eq : 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - k) = 11 ^ B := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc 3 ^ 2 * 5 ^ A * 11 ^ B
              = 3 ^ 2 * (5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j)) * (11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - k)) := by rw [hq1_eq, hq2_eq]
            _ = _ := by ring
        have hteq : t = 5 ^ (A - j) * 11 ^ (B - k) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm_pos hQ0_pos) (ht.symm.trans h1)
        have hge : 5 ≤ t := by
          rw [hteq]
          by_cases hAj : j < A
          · have ha1 : 5 ≤ 5 ^ (A - j) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ A - j by omega)
            have hb1 : 1 ≤ 11 ^ (B - k) := Nat.one_le_pow _ _ (by decide)
            calc 5 ≤ 5 := by decide
              _ = 5 * 1 := by ring
              _ ≤ 5 ^ (A - j) * 11 ^ (B - k) := Nat.mul_le_mul ha1 hb1
          · have hBk : k < B := by
              by_contra hnb
              have hAeq : A - j = 0 := by omega
              have hBeq : B - k = 0 := by omega
              rw [hteq, hAeq, hBeq] at ht_gt; simp at ht_gt
            have ha1 : 1 ≤ 5 ^ (A - j) := Nat.one_le_pow _ _ (by decide)
            have hb1 : 11 ≤ 11 ^ (B - k) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ B - k by omega)
            calc 5 ≤ 11 := by decide
              _ = 1 * 11 := by ring
              _ ≤ 5 ^ (A - j) * 11 ^ (B - k) := Nat.mul_le_mul ha1 hb1
        rw [ht]; exact le_trans (Nat.mul_le_mul_right _ hge) (by rw [mul_comm])
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 136125) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_163_3_2_full
      have h990 : m * 673818750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 673818750 = 990 * (5 * (m * 136125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 136125 := by rw [hd_eq, hd0eq, hQ0]
      calc 163000 * d = m * 22188375000 := by rw [hdeq2]; ring
        _ ≤ m * 673818750 + 163000 * (m * ∑ x ∈ (136125 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 163000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 163000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))

private def Good24 (M : ℕ) : Prop :=
  22188375 ≤ M ∧
  Covered M.properDivisors 24 (∑ d ∈ M.properDivisors, d - 24) ∧
  993 * M ≤ 1000 * (∑ d ∈ M.properDivisors, d)

private lemma insert_finset_sorted {D : Finset ℕ} {lo hi : ℕ} (S : Finset ℕ)
    (hdisj : Disjoint D S) (hcov : Covered D lo hi)
    (hstep : ∀ v ∈ S, lo + v ≤ hi + (∑ x ∈ S.filter (· < v), x) + 1) :
    Covered (D ∪ S) lo (hi + ∑ x ∈ S, x) := by
  induction hn : S.card generalizing D hi S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS; simpa using hcov
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let v := S.min' hne
    have hv : v ∈ S := Finset.min'_mem S hne
    have hmin : ∀ x ∈ S, v ≤ x := fun x hx => Finset.min'_le S x hx
    have hfilt_v : S.filter (· < v) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      exact hmin x
    have hv_step : lo + v ≤ hi + 1 := by
      have := hstep v hv; rw [hfilt_v] at this; simpa using this
    have hv_notD : v ∉ D := fun hmem => Finset.disjoint_left.mp hdisj hmem hv
    have hcov1 : Covered (insert v D) lo (hi + v) := subsetSumIntervalInsert hv_notD hcov hv_step
    let S' := S.erase v
    have hcard : S'.card = k := by
      change (S.erase v).card = k; rw [Finset.card_erase_of_mem hv, hn]; simp
    have hdisj' : Disjoint (insert v D) S' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxv : x ≠ v := (Finset.mem_erase.mp hx2).1
      have hxS : x ∈ S := (Finset.mem_erase.mp hx2).2
      rcases Finset.mem_insert.mp hx1 with rfl | hxD
      · exact hxv rfl
      · exact Finset.disjoint_left.mp hdisj hxD hxS
    have hstep' : ∀ w ∈ S', lo + w ≤ (hi + v) + (∑ x ∈ S'.filter (· < w), x) + 1 := by
      intro w hw
      have hwv : v < w := lt_of_le_of_ne (hmin w (Finset.mem_erase.mp hw).2) (Finset.mem_erase.mp hw).1.symm
      have hsum_split : ∑ x ∈ S.filter (· < w), x = v + ∑ x ∈ S'.filter (· < w), x := by
        have heq : S.filter (· < w) = insert v (S'.filter (· < w)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, S']
          constructor
          · rintro ⟨hxS, hxw⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨⟨hxv, hxS⟩, hxw⟩
          · rintro (rfl | ⟨⟨_, hxS⟩, hxw⟩)
            · exact ⟨hv, hwv⟩
            · exact ⟨hxS, hxw⟩
        have hvn : v ∉ S'.filter (· < w) := by simp [S']
        rw [heq, Finset.sum_insert hvn]
      have hw_orig := hstep w (Finset.mem_erase.mp hw).2
      rw [hsum_split] at hw_orig; omega
    have hres := ih S' hdisj' hcov1 hstep' hcard
    have hunion : insert v D ∪ S' = D ∪ S := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, S']
      constructor
      · rintro ((rfl | hxD) | ⟨_, hxS⟩)
        · exact Or.inr hv
        · exact Or.inl hxD
        · exact Or.inr hxS
      · rintro (hxD | hxS)
        · exact Or.inl (Or.inr hxD)
        · by_cases hxv : x = v
          · exact Or.inl (Or.inl hxv)
          · exact Or.inr ⟨hxv, hxS⟩
    have hsum_all : (hi + v) + ∑ x ∈ S', x = hi + ∑ x ∈ S, x := by
      have := Finset.add_sum_erase S id hv
      change v + ∑ x ∈ S', x = ∑ x ∈ S, x at this
      omega
    rw [hunion, hsum_all] at hres
    exact hres

private lemma good24_mul_prime {p e Q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hcop : p.Coprime Q) (hQ_pos : 0 < Q)
    (hG : Good24 (p ^ e * Q))
    (hgap : ∀ d ∈ Q.properDivisors, 1000 * p * d ≤ 990 * Q + 1000 * p * ∑ x ∈ Q.properDivisors.filter (· < d), x) :
    Good24 (p ^ (e + 1) * Q) := by
  set M := p ^ e * Q
  set M' := p ^ (e + 1) * Q
  have hM_eq : M' = M * p := by dsimp [M, M']; ring
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) hG.1
  have hM'_pos : 0 < M' := Nat.mul_pos (Nat.pow_pos hp.pos) hQ_pos
  have hM_ge : 22188375 ≤ M' := le_trans hG.1 (by nlinarith)
  have hp_pos : 0 < p := hp.pos
  have hpe1_pos : 0 < p ^ (e + 1) := Nat.pow_pos hp_pos
  let S_new := Q.properDivisors.image (p ^ (e + 1) * ·)
  have hpart : M'.properDivisors = (M.properDivisors ∪ S_new) ∪ {M} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_properDivisors, Finset.mem_image, S_new]
    constructor
    · rintro ⟨hx_dvd, hx_lt⟩
      obtain ⟨i, hi, d', hd', rfl⟩ := dvd_prime_pow_mul hp hcop hx_dvd
      by_cases hi_le : i ≤ e
      · have hdvdM : p ^ i * d' ∣ M := mul_dvd_mul (Nat.pow_dvd_pow p hi_le) hd'
        have hleM : p ^ i * d' ≤ M := Nat.le_of_dvd hM_pos hdvdM
        by_cases hltM : p ^ i * d' < M
        · exact Or.inl (Or.inl ⟨hdvdM, hltM⟩)
        · exact Or.inr (le_antisymm hleM (by omega))
      · have hi_eq : i = e + 1 := by omega
        subst hi_eq
        have hd'_lt : d' < Q := by
          by_contra hnb
          have : d' = Q := le_antisymm (Nat.le_of_dvd hQ_pos hd') (by omega)
          subst this; omega
        exact Or.inl (Or.inr ⟨d', ⟨hd', hd'_lt⟩, rfl⟩)
    · rintro ((⟨h1, h2⟩ | ⟨d', ⟨hd1, hd2⟩, rfl⟩) | rfl)
      · exact ⟨dvd_trans h1 (by rw [hM_eq]; exact dvd_mul_right M p), lt_of_lt_of_le h2 (by nlinarith)⟩
      · exact ⟨mul_dvd_mul_left _ hd1, Nat.mul_lt_mul_of_pos_left hd2 hpe1_pos⟩
      · exact ⟨by rw [hM_eq]; exact dvd_mul_right M p, by nlinarith⟩
  have hdisj1 : Disjoint M.properDivisors S_new := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hx2
    have hxM : p ^ (e + 1) * d' ∣ p ^ e * Q := (Nat.mem_properDivisors.mp hx1).1
    have hd'_pos : 0 < d' := Nat.pos_of_mem_properDivisors hd'
    have hpe1_dvd : p ^ (e + 1) ∣ p ^ e * Q := dvd_trans (dvd_mul_right _ _) hxM
    have hp_dvd_Q : p ∣ Q := by
      have : p ^ e * p ∣ p ^ e * Q := by simpa [pow_succ] using hpe1_dvd
      exact (mul_dvd_mul_iff_left (Nat.pow_pos hp_pos).ne').mp this
    have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd_Q)
    omega
  have hM_not_in : M ∉ M.properDivisors ∪ S_new := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Nat.self_notMem_properDivisors h1
    · obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp h2
      have hpe1_dvd : p ^ (e + 1) ∣ p ^ e * Q := by rw [show p ^ e * Q = M from rfl, ← heq]; exact dvd_mul_right (p ^ (e + 1)) d'
      have hp_dvd_Q : p ∣ Q := by
        have : p ^ e * p ∣ p ^ e * Q := by simpa [pow_succ] using hpe1_dvd
        exact (mul_dvd_mul_iff_left (Nat.pow_pos hp_pos).ne').mp this
      have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd_Q)
      omega
  set HM := ∑ d ∈ M.properDivisors, d
  have hstep1 : ∀ v ∈ S_new, 24 + v ≤ (HM - 24) + (∑ x ∈ S_new.filter (· < v), x) + 1 := by
    intro v hv
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hv
    have hg := hgap d' hd'
    have hfilt_eq : S_new.filter (· < p ^ (e + 1) * d') = (Q.properDivisors.filter (· < d')).image (p ^ (e + 1) * ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, S_new]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
        exact ⟨a, ⟨ha, (Nat.mul_lt_mul_left hpe1_pos).mp hlt⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, Nat.mul_lt_mul_of_pos_left hlt hpe1_pos⟩
    have hsum_f : ∑ x ∈ S_new.filter (· < p ^ (e + 1) * d'), x = p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x := by
      rw [hfilt_eq, Finset.sum_image]
      · exact (Finset.mul_sum ..).symm
      · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hpe1_pos h
    have hmul_g := Nat.mul_le_mul_left (p ^ e) hg
    have hpe1_Q : p ^ e * (990 * Q) = 990 * M := by dsimp [M]; ring
    have hpe1_d : p ^ e * (1000 * p * d') = 1000 * (p ^ (e + 1) * d') := by ring
    have hpe1_s : p ^ e * (1000 * p * ∑ x ∈ Q.properDivisors.filter (· < d'), x) = 1000 * (p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := by ring
    have h994 := hG.2.2
    have hM_big : 22188375 ≤ M := hG.1
    have h1000 : 1000 * (p ^ (e + 1) * d') ≤ 990 * M + 1000 * (p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := by
      calc 1000 * (p ^ (e + 1) * d') = p ^ e * (1000 * p * d') := hpe1_d.symm
        _ ≤ p ^ e * (990 * Q + 1000 * p * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := hmul_g
        _ = 990 * M + 1000 * (p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := by rw [mul_add, hpe1_Q, hpe1_s]
    rw [hsum_f]; omega
  have hcov1 : Covered (M.properDivisors ∪ S_new) 24 ((HM - 24) + ∑ x ∈ S_new, x) :=
    insert_finset_sorted S_new hdisj1 hG.2.1 hstep1
  have hsum_part : ∑ d ∈ M'.properDivisors, d = HM + ∑ x ∈ S_new, x + M := by
    rw [hpart, show (M.properDivisors ∪ S_new) ∪ {M} = insert M (M.properDivisors ∪ S_new) by ext x; simp [or_comm],
      Finset.sum_insert hM_not_in, Finset.sum_union hdisj1]
    ring
  have hsum_Snew : ∑ x ∈ S_new, x = p ^ (e + 1) * ∑ d ∈ Q.properDivisors, d := by
    dsimp [S_new]
    rw [Finset.sum_image]
    · exact (Finset.mul_sum ..).symm
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hpe1_pos h
  have hM_step : 24 + M ≤ ((HM - 24) + ∑ x ∈ S_new, x) + 1 := by
    have hsig_M : ∑ d ∈ M.divisors, d = sigmaPE p e * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left e), sum_divisors_prime_pow_eq_sigmaPE hp e]
    have hsig_M' : ∑ d ∈ M'.divisors, d = sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left (e + 1)), sum_divisors_prime_pow_eq_sigmaPE hp (e + 1)]
    have hratio : sigmaPE p e * p ≤ sigmaPE p (e + 1) := by
      have := sigmaPE_mono_ratio p e (e + 1) (by omega)
      have h1 : sigmaPE p e * p ^ (e + 1) = (sigmaPE p e * p) * p ^ e := by ring
      rw [h1] at this
      exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos hp_pos)
    have hsig_ge : p * ∑ d ∈ M.divisors, d ≤ ∑ d ∈ M'.divisors, d := by
      rw [hsig_M, hsig_M']
      calc p * (sigmaPE p e * ∑ d ∈ Q.divisors, d) = (sigmaPE p e * p) * ∑ d ∈ Q.divisors, d := by ring
        _ ≤ sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := Nat.mul_le_mul_right _ hratio
    have hHM_eq : HM + M = ∑ d ∈ M.divisors, d := propsum hM_pos
    have hHM'_eq : ∑ d ∈ M'.properDivisors, d + M' = ∑ d ∈ M'.divisors, d := propsum hM'_pos
    have h994 := hG.2.2
    have hM_big : 22188375 ≤ M := hG.1
    have hpHM_le : p * HM ≤ ∑ d ∈ M'.properDivisors, d := by
      have h1 : p * HM + M' = p * ∑ d ∈ M.divisors, d := by rw [← hHM_eq, hM_eq]; ring
      omega
    have h5HM : 5 * HM ≤ ∑ d ∈ M'.properDivisors, d := le_trans (Nat.mul_le_mul_right HM hp5) hpHM_le
    omega
  have hcov2 := subsetSumIntervalInsert hM_not_in hcov1 hM_step
  have hcov_final : Covered M'.properDivisors 24 (∑ d ∈ M'.properDivisors, d - 24) := by
    have htop : ∑ d ∈ M'.properDivisors, d - 24 = (HM - 24) + ∑ x ∈ S_new, x + M := by
      have h994 := hG.2.2; have hM_big : 22188375 ≤ M := hG.1; omega
    rw [htop, hpart, show (M.properDivisors ∪ S_new) ∪ {M} = insert M (M.properDivisors ∪ S_new) by ext x; simp [or_comm]]
    exact hcov2
  have h994_new : 993 * M' ≤ 1000 * ∑ d ∈ M'.properDivisors, d := by
    have hsig_M : ∑ d ∈ M.divisors, d = sigmaPE p e * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left e), sum_divisors_prime_pow_eq_sigmaPE hp e]
    have hsig_M' : ∑ d ∈ M'.divisors, d = sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left (e + 1)), sum_divisors_prime_pow_eq_sigmaPE hp (e + 1)]
    have hratio : sigmaPE p e * p ≤ sigmaPE p (e + 1) := by
      have := sigmaPE_mono_ratio p e (e + 1) (by omega)
      have h1 : sigmaPE p e * p ^ (e + 1) = (sigmaPE p e * p) * p ^ e := by ring
      rw [h1] at this
      exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos hp_pos)
    have hsig_ge : p * ∑ d ∈ M.divisors, d ≤ ∑ d ∈ M'.divisors, d := by
      rw [hsig_M, hsig_M']
      calc p * (sigmaPE p e * ∑ d ∈ Q.divisors, d) = (sigmaPE p e * p) * ∑ d ∈ Q.divisors, d := by ring
        _ ≤ sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := Nat.mul_le_mul_right _ hratio
    have hHM_eq : HM + M = ∑ d ∈ M.divisors, d := propsum hM_pos
    have hHM'_eq : ∑ d ∈ M'.properDivisors, d + M' = ∑ d ∈ M'.divisors, d := propsum hM'_pos
    have h994 := hG.2.2
    have hpHM_le : p * HM ≤ ∑ d ∈ M'.properDivisors, d := by
      have h1 : p * HM + M' = p * ∑ d ∈ M.divisors, d := by rw [← hHM_eq, hM_eq]; ring
      omega
    calc 993 * M' = p * (993 * M) := by rw [hM_eq]; ring
      _ ≤ p * (1000 * HM) := Nat.mul_le_mul_left p h994
      _ = 1000 * (p * HM) := by ring
      _ ≤ 1000 * ∑ d ∈ M'.properDivisors, d := Nat.mul_le_mul_left 1000 hpHM_le
  exact ⟨hM_ge, hcov_final, h994_new⟩



private lemma good24_all (e5 e11 ep : ℕ) (h5 : 3 ≤ e5) (h11 : 2 ≤ e11) (hp_ge : 1 ≤ ep) :
    Good24 (3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 163 ^ ep) := by
  have hbase : Good24 (3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 163 ^ 1) := by
    have heq : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 163 ^ 1 = 22188375 := by decide
    rw [heq]
    have hsig : ∑ d ∈ (22188375 : ℕ).divisors, d = 44234736 := by
      have h := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 2), (163, 1)]
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num) (by simp)
      have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 2), (163, 1)]).prod = 22188375 := by decide
      have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 2), (163, 1)]).prod = 44234736 := by decide
      rw [hp, hs] at h; exact h
    have hps : ∑ d ∈ (22188375 : ℕ).properDivisors, d = 22046361 := by
      have hp0 := propsum (N := 22188375) (by decide); rw [hsig] at hp0
      exact Nat.add_right_cancel (hp0.trans (by decide : 44234736 = 22046361 + 22188375))
    refine ⟨le_refl _, ?_, ?_⟩
    · rw [hps]; exact cov_M0
    · rw [hps]; decide
  have step5 : ∀ a, 3 ≤ a → Good24 (3 ^ 2 * 5 ^ a * 11 ^ 2 * 163 ^ 1) := by
    intro a ha
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases h : a + 1 = 3
      · rw [h]; exact hbase
      · have ih' := ih (by omega)
        have hcop : Nat.Coprime 5 (3 ^ 2 * 11 ^ 2 * 163 ^ 1) := by decide
        have hG' : Good24 (5 ^ a * (3 ^ 2 * 11 ^ 2 * 163 ^ 1)) := by
          convert ih' using 1; ring
        have hres := good24_mul_prime (p := 5) (e := a) (Q := 3 ^ 2 * 11 ^ 2 * 163 ^ 1)
          (by norm_num) (by decide) (by omega) hcop (by decide) hG' (gap_Q_5 2 1 (le_refl _) (le_refl _))
        convert hres using 1; ring
  have step11 : ∀ b, 2 ≤ b → Good24 (3 ^ 2 * 5 ^ e5 * 11 ^ b * 163 ^ 1) := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : b + 1 = 2
      · rw [h]; exact step5 e5 h5
      · have ih' := ih (by omega)
        have hcop : Nat.Coprime 11 (3 ^ 2 * 5 ^ e5 * 163 ^ 1) := by
          have c3 : Nat.Coprime 11 (3 ^ 2) := (by decide : Nat.Coprime 11 3).pow_right 2
          have c5 : Nat.Coprime 11 (5 ^ e5) := (by decide : Nat.Coprime 11 5).pow_right e5
          have cp : Nat.Coprime 11 (163 ^ 1) := (by decide : Nat.Coprime 11 163).pow_right 1
          exact (c3.mul_right c5).mul_right cp
        have hG' : Good24 (11 ^ b * (3 ^ 2 * 5 ^ e5 * 163 ^ 1)) := by
          convert ih' using 1; ring
        have hres := good24_mul_prime (p := 11) (e := b) (Q := 3 ^ 2 * 5 ^ e5 * 163 ^ 1)
          (by norm_num) (by decide) (by omega) hcop (by positivity) hG' (gap_Q_11 e5 1 h5 (le_refl _))
        convert hres using 1; ring
  induction ep with
  | zero => omega
  | succ c ih =>
    by_cases h : c + 1 = 1
    · rw [h]; exact step11 e11 h11
    · have ih' := ih (by omega)
      have hcop : Nat.Coprime 163 (3 ^ 2 * 5 ^ e5 * 11 ^ e11) := by
        have c3 : Nat.Coprime 163 (3 ^ 2) := (by decide : Nat.Coprime 163 3).pow_right 2
        have c5 : Nat.Coprime 163 (5 ^ e5) := (by decide : Nat.Coprime 163 5).pow_right e5
        have c11 : Nat.Coprime 163 (11 ^ e11) := (by decide : Nat.Coprime 163 11).pow_right e11
        exact (c3.mul_right c5).mul_right c11
      have hG' : Good24 (163 ^ c * (3 ^ 2 * 5 ^ e5 * 11 ^ e11)) := by
        convert ih' using 1; ring
      have hres := good24_mul_prime (p := 163) (e := c) (Q := 3 ^ 2 * 5 ^ e5 * 11 ^ e11)
        (by norm_num) (by decide) (by omega) hcop (by positivity) hG' (gap_Q_163 e5 e11 h5 h11)
      convert hres using 1; ring


-- Scaling by a coprime prime q^f (f ∈ (1, 2))
private lemma covered_scale_q {P : Finset ℕ} {S q hi : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hq : 1 < q) (hcop : q.Coprime S)
    (hcov : Covered P 24 hi)
    (hstep : 24 * q + 24 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ∧ x < S * q) ∧ Covered P' 24 (hi * (q + 1)) := by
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
  · intro s hs24 hshi
    by_cases hle : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs24 hle
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi ((s - 24) / q)
      let r := s - q * k
      have hdiv_mod := Nat.div_add_mod (s - 24) q
      have hmod_lt := Nat.mod_lt (s - 24) hq0
      have hk_lo : 24 ≤ k := by dsimp [k]; apply le_min (by omega); exact (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      have hk_hi : k ≤ hi := min_le_left _ _
      have hqk_le : q * k ≤ s - 24 := (Nat.mul_le_mul_left q (min_le_right _ _)).trans (Nat.mul_div_le (s - 24) q)
      have hr_lo : 24 ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : (s - 24) / q ≤ hi
        · rw [min_eq_right hcmp]
          have hmod : (s - 24) - q * ((s - 24) / q) < q := by omega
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

private lemma covered_scale_pow {P : Finset ℕ} {S q f hi : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hq : 1 < q) (hf : 1 ≤ f) (hcop : q.Coprime S)
    (hcov : Covered P 24 hi)
    (hstep : 24 * q + 24 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ^ f ∧ x < S * q ^ f) ∧ Covered P' 24 (hi * q ^ f) := by
  have hq0 : 0 < q := by omega
  have hgen : ∀ k : ℕ, ∃ Pk : Finset ℕ,
      (∀ x ∈ Pk, x ∣ S * q ^ k ∧ x < S * q ^ k) ∧ Covered Pk 24 (hi * q ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨P, by simpa using hS, by simpa using hcov⟩
    | succ k ih =>
      obtain ⟨Pk, hPk, hcovk⟩ := ih
      have hdisj : Disjoint Pk (P.image (q ^ (k + 1) * ·)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
        have hdv : q ^ (k + 1) ∣ S * q ^ k := dvd_trans (dvd_mul_right _ _) (hPk (q ^ (k + 1) * y) hx1).1
        have hdv2 : q ∣ S := by
          have : q ^ k * q ∣ q ^ k * S := by rw [← pow_succ, mul_comm (q ^ k) S]; exact hdv
          exact (mul_dvd_mul_iff_left (Nat.pow_pos hq0).ne').mp this
        have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdv2)
        omega
      have hqk_pos : 0 < q ^ (k + 1) := Nat.pow_pos hq0
      have hstepk : 24 * q ^ (k + 1) + 24 ≤ hi * q ^ k + 1 := by
        have h1 := Nat.mul_le_mul_right (q ^ k) hstep
        have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq0
        have h2 : 24 * q ^ (k + 1) = (24 * q) * q ^ k := by rw [pow_succ]; ring
        nlinarith
      have hcov_new : Covered (Pk ∪ P.image (q ^ (k + 1) * ·)) 24 (hi * q ^ k + q ^ (k + 1) * hi) := by
        intro s hs24 hshi
        by_cases hle : s ≤ hi * q ^ k
        · obtain ⟨t, ht, hsum⟩ := hcovk s hs24 hle
          exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
        · let a := min hi ((s - 24) / q ^ (k + 1))
          let r := s - q ^ (k + 1) * a
          have hdiv_mod := Nat.div_add_mod (s - 24) (q ^ (k + 1))
          have hmod_lt := Nat.mod_lt (s - 24) hqk_pos
          have ha_lo : 24 ≤ a := by
            dsimp [a]; apply le_min (by omega)
            exact (Nat.le_div_iff_mul_le hqk_pos).mpr (by omega)
          have ha_hi : a ≤ hi := min_le_left _ _
          have hqa_le : q ^ (k + 1) * a ≤ s - 24 :=
            (Nat.mul_le_mul_left (q ^ (k + 1)) (min_le_right _ _)).trans (Nat.mul_div_le (s - 24) (q ^ (k + 1)))
          have hr_lo : 24 ≤ r := by dsimp [r]; omega
          have hr_hi : r ≤ hi * q ^ k := by
            dsimp [a, r]
            by_cases hcmp : (s - 24) / q ^ (k + 1) ≤ hi
            · rw [min_eq_right hcmp]
              have hmod : (s - 24) - q ^ (k + 1) * ((s - 24) / q ^ (k + 1)) < q ^ (k + 1) := by omega
              omega
            · rw [min_eq_left (by omega)]
              omega
          obtain ⟨t1, ht1, hsum1⟩ := hcovk r hr_lo hr_hi
          obtain ⟨t2, ht2, hsum2⟩ := hcov a ha_lo ha_hi
          have hdt : Disjoint t1 (t2.image (q ^ (k + 1) * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
          refine ⟨t1 ∪ t2.image (q ^ (k + 1) * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
          rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
          · have hqsum : ∑ x ∈ t2, q ^ (k + 1) * x = q ^ (k + 1) * ∑ x ∈ t2, x := (Finset.mul_sum t2 id (q ^ (k + 1))).symm
            rw [hqsum, hsum2]; dsimp [r]; omega
          · intro u _ v _ huv; exact Nat.eq_of_mul_eq_mul_left hqk_pos huv
      refine ⟨Pk ∪ P.image (q ^ (k + 1) * ·), ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_image] at hx
        rcases hx with hx1 | ⟨y, hyP, rfl⟩
        · have ⟨hd1, hlt1⟩ := hPk x hx1
          exact ⟨dvd_trans hd1 (by rw [pow_succ, ← mul_assoc]; exact dvd_mul_right _ q),
            lt_of_lt_of_le hlt1 (by rw [pow_succ, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hq0)⟩
        · have ⟨hd1, hlt1⟩ := hS y hyP
          exact ⟨(mul_dvd_mul_left (q ^ (k + 1)) hd1).trans (by rw [mul_comm]),
            by rw [mul_comm S (q ^ (k + 1))]; exact Nat.mul_lt_mul_of_pos_left hlt1 hqk_pos⟩
      · exact fun x hx1 hx2 => hcov_new x hx1 (by
          have : hi * q ^ (k + 1) = q ^ (k + 1) * hi := mul_comm _ _
          omega)
  exact hgen f

private lemma cop_M {q e5 e11 ep : ℕ} (hq : q.Prime) (hmin : 165 ≤ q) :
    q.Coprime (3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 163 ^ ep) := by
  have c3 : q.Coprime (3 ^ 2) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right 2
  have c5 : q.Coprime (5 ^ e5) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right e5
  have c11 : q.Coprime (11 ^ e11) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right e11
  have cp : q.Coprime (163 ^ ep) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right ep
  exact ((c3.mul_right c5).mul_right c11).mul_right cp

private lemma close_main :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 3, false), (11, 2, false), (163, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 165) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, ep⟩, xs4, hp_slot, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  obtain ⟨_, hp3, _, he3b⟩ := h3
  obtain ⟨_, hp5, he5, _⟩ := h5
  obtain ⟨_, hp11, he11, _⟩ := h11
  obtain ⟨_, hpp, hep, _⟩ := hp_slot
  have he3_eq : e3 = 2 := (he3b rfl).symm
  subst he3_eq
  dsimp only at hp3 hp5 hp11 hpp
  subst hp3 hp5 hp11 hpp
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  dsimp [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1, ho1, hf1, h12, _, hq2, ho2, hf2, h23, _, hq3, ho3, hf3, h34, _, hq4, ho4, hf4, _⟩
  set M := 3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 163 ^ ep
  set n := M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
  have hn_eq : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) ([(3, 2), (5, e5), (11, e11), (163, ep)] ++ [(q1, f1), (q2, f2), (q3, f3), (q4, f4)])).prod = n := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, n, M]
    ring
  rw [hn_eq] at hn hweird hdef
  have hq2m : 167 ≤ q2 := by omega
  have hq3m : 169 ≤ q3 := by omega
  have hq4m : 171 ≤ q4 := by omega
  have h5_ge : 5 ^ 3 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 5) he5
  have h11_ge : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11
  have hp_ge_pow : 163 ^ 1 ≤ 163 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 163) hep
  have hM_ge_M0 : 22188375 ≤ M := by
    dsimp [M]; have : 22188375 = 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 163 ^ 1 := by decide
    rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) h5_ge) h11_ge) hp_ge_pow
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) hM_ge_M0
  have gq1 : 165 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
  have gq2 : 167 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
  have gq3 : 169 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
  have gq4 : 171 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
  have hsn : ∑ d ∈ n.divisors, d =
      sigmaPE 3 2 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 163 ep *
      sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 := by
    let ln : List (ℕ × ℕ) := [(3, 2), (5, e5), (11, e11), (163, ep), (q1, f1), (q2, f2), (q3, f3), (q4, f4)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n, M]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | exact hq4 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  set sM := sigmaPE 3 2 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 163 ep
  set M' := M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)
  have hsig_lb : sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤ ∑ d ∈ n.divisors, d := by
    rw [hsn]
    have t1 := sigmaPE_ge_two_terms q1 f1 hf1
    have t2 := sigmaPE_ge_two_terms q2 f2 hf2
    have t3 := sigmaPE_ge_two_terms q3 f3 hf3
    have t4 := sigmaPE_ge_two_terms q4 f4 hf4
    have hprod : (q1 ^ (f1 - 1) * (q1 + 1)) * (q2 ^ (f2 - 1) * (q2 + 1)) * (q3 ^ (f3 - 1) * (q3 + 1)) * (q4 ^ (f4 - 1) * (q4 + 1)) ≤
        sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 := by gcongr
    have hlhs : sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
        sM * ((q1 ^ (f1 - 1) * (q1 + 1)) * (q2 ^ (f2 - 1) * (q2 + 1)) * (q3 ^ (f3 - 1) * (q3 + 1)) * (q4 ^ (f4 - 1) * (q4 + 1))) := by ring
    rw [hlhs, show sM * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 = sM * (sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4) by ring]
    exact Nat.mul_le_mul_left sM hprod
  have hn_M' : n = M' * (q1 * q2 * q3 * q4) := by
    dsimp [n, M']
    have e1' : q1 ^ (f1 - 1) * q1 = q1 ^ f1 := by rw [← pow_succ]; congr 1; omega
    have e2' : q2 ^ (f2 - 1) * q2 = q2 ^ f2 := by rw [← pow_succ]; congr 1; omega
    have e3' : q3 ^ (f3 - 1) * q3 = q3 ^ f3 := by rw [← pow_succ]; congr 1; omega
    have e4' : q4 ^ (f4 - 1) * q4 = q4 ^ f4 := by rw [← pow_succ]; congr 1; omega
    calc M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
        = M * (q1 ^ (f1 - 1) * q1) * (q2 ^ (f2 - 1) * q2) * (q3 ^ (f3 - 1) * q3) * (q4 ^ (f4 - 1) * q4) := by rw [e1', e2', e3', e4']
      _ = _ := by ring
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * M' * (q1 * q2 * q3 * q4) + e := by
    have : 2 * M' * (q1 * q2 * q3 * q4) = 2 * n := by rw [hn_M']; ring
    rw [this]; omega
  have hsM_ge : ∀ a0 b0 c0 : ℕ, a0 ≤ e5 → b0 ≤ e11 → c0 ≤ ep →
      (sigmaPE 3 2 * sigmaPE 5 a0 * sigmaPE 11 b0 * sigmaPE 163 c0) * M ≤
      sM * (3 ^ 2 * 5 ^ a0 * 11 ^ b0 * 163 ^ c0) := by
    intro a0 b0 c0 ha hb hc
    have m5 := sigmaPE_mono_ratio 5 a0 e5 ha
    have m11 := sigmaPE_mono_ratio 11 b0 e11 hb
    have mp := sigmaPE_mono_ratio 163 c0 ep hc
    have hmul : (sigmaPE 3 2 * 3 ^ 2) * (sigmaPE 5 a0 * 5 ^ e5) * (sigmaPE 11 b0 * 11 ^ e11) * (sigmaPE 163 c0 * 163 ^ ep) ≤
        (sigmaPE 3 2 * 3 ^ 2) * (sigmaPE 5 e5 * 5 ^ a0) * (sigmaPE 11 e11 * 11 ^ b0) * (sigmaPE 163 ep * 163 ^ c0) := by gcongr
    dsimp [sM, M]; linarith
  have amgm_case : ∀ M_lo s_lo Pmax : ℕ, 0 < M_lo → 0 < s_lo → s_lo ≤ 2 * M_lo →
      M_lo ≤ M' → M_lo * (q1 * q2 * q3 * q4) < 10 ^ 21 →
      10 ^ 21 ≤ M_lo * (Pmax + 1) →
      (2 * M_lo - s_lo + 24) ^ 4 * Pmax < 256 * s_lo ^ 4 →
      s_lo * M ≤ sM * M_lo →
      24 ≤ e := by
    intro M_lo s_lo Pmax hMlo_p hslo_p hs2M hM'_ge hprod_lt hPmax_ub hbd hsM_c
    have hP_hi : q1 * q2 * q3 * q4 ≤ Pmax :=
      Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hMlo_p).mp (lt_of_lt_of_le hprod_lt hPmax_ub))
    have hineq : s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤ M_lo * (2 * M' * (q1 * q2 * q3 * q4) + e) := by
      have h1 : s_lo * M' ≤ sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * M_lo := by
        dsimp [M']
        calc s_lo * (M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1))
            = (s_lo * M) * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := by ring
          _ ≤ (sM * M_lo) * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := Nat.mul_le_mul_right _ hsM_c
          _ = _ := by ring
      calc s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))
          ≤ (sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * M_lo) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := Nat.mul_le_mul_right _ h1
        _ = M_lo * (sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by ring
        _ ≤ M_lo * (∑ d ∈ n.divisors, d) := Nat.mul_le_mul_left M_lo hsig_lb
        _ = M_lo * (2 * M' * (q1 * q2 * q3 * q4) + e) := by rw [hsig_eq]
    exact e_ge24_scaled_amgm4 hMlo_p hslo_p (by omega) (by omega) (by omega) (by omega) hM'_ge hP_hi hs2M hbd hineq
  have h24_or_small : e = 6 ∨ e = 18 ∨ 24 ≤ e := by
    by_cases hbase_case : e5 = 3 ∧ e11 = 2 ∧ ep = 1 ∧ f1 = 1 ∧ f2 = 1 ∧ f3 = 1 ∧ f4 = 1
    · rcases hbase_case with ⟨he5e, he11e, hepe, hf1e, hf2e, hf3e, hf4e⟩
      have hM_eq : M = 22188375 := by dsimp [M]; rw [he5e, he11e, hepe]; decide
      have hsM_eq : sM = 44234736 := by dsimp [sM]; rw [he5e, he11e, hepe]; decide
      have hsn_val : ∑ d ∈ n.divisors, d = 44234736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
        rw [hsn, hf1e, hf2e, hf3e, hf4e]
        have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
        rw [hs1 q1, hs1 q2, hs1 q3, hs1 q4]
        change sM * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = _
        rw [hsM_eq]
      have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsn_val]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
      have h3_n : 3 ∣ n := by dsimp [n]; rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
      have hn_odd : Odd n := by
        dsimp [n]; rw [hM_eq, hf1e, hf2e, hf3e, hf4e]; simp only [pow_one]
        exact ((((by decide : Odd 22188375).mul ho1).mul ho2).mul ho3).mul ho4
      have hmod12_2n : (2 * n) % 12 = 6 := by
        obtain ⟨k, hk⟩ := h3_n
        obtain ⟨m, hm⟩ := hn_odd
        omega
      have he_mod : e % 12 = 6 := by
        have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
        obtain ⟨t, ht⟩ := h12_sig
        omega
      by_cases he6 : e = 6
      · exact Or.inl he6
      · by_cases he18 : e = 18
        · exact Or.inr (Or.inl he18)
        · exact Or.inr (Or.inr (by omega))
    · right; right
      by_cases h5g : 4 ≤ e5
      ·
        have hM'_ge : 110941875 ≤ M' := by
          have : 3 ^ 2 * 5 ^ 4 * 11 ^ 2 * 163 ^ 1 ≤ M := by
            dsimp [M]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) (Nat.pow_le_pow_right (by decide : 0 < 5) h5g)) (Nat.pow_le_pow_right (by decide : 0 < 11) he11)) (Nat.pow_le_pow_right (by decide : 0 < 163) hep)
          have heq0 : 3 ^ 2 * 5 ^ 4 * 11 ^ 2 * 163 ^ 1 = 110941875 := by decide
          rw [heq0] at this
          dsimp [M']
          exact le_trans this (by have p1 := Nat.one_le_pow (f1 - 1) q1 hq1.pos; have p2 := Nat.one_le_pow (f2 - 1) q2 hq2.pos; have p3 := Nat.one_le_pow (f3 - 1) q3 hq3.pos; have p4 := Nat.one_le_pow (f4 - 1) q4 hq4.pos; calc M = M * 1 * 1 * 1 * 1 := by ring
                _ ≤ M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by gcongr)
        have hsM_c : 221457236 * M ≤ sM * 110941875 := by
          have := hsM_ge 4 2 1 h5g he11 hep
          have h1 : sigmaPE 3 2 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 163 1 = 221457236 := by decide
          have h2 : 3 ^ 2 * 5 ^ 4 * 11 ^ 2 * 163 ^ 1 = 110941875 := by decide
          rwa [h1, h2] at this
        have hlt : 110941875 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
          calc 110941875 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
            _ = n := hn_M'.symm
            _ < 10 ^ 21 := hn
        exact amgm_case 110941875 221457236 9013729036038 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
      · by_cases h11g : 3 ≤ e11
        ·
          have hM'_ge : 244072125 ≤ M' := by
            have : 3 ^ 2 * 5 ^ 3 * 11 ^ 3 * 163 ^ 1 ≤ M := by
              dsimp [M]
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) (Nat.pow_le_pow_right (by decide : 0 < 5) he5)) (Nat.pow_le_pow_right (by decide : 0 < 11) h11g)) (Nat.pow_le_pow_right (by decide : 0 < 163) hep)
            have heq0 : 3 ^ 2 * 5 ^ 3 * 11 ^ 3 * 163 ^ 1 = 244072125 := by decide
            rw [heq0] at this
            dsimp [M']
            exact le_trans this (by have p1 := Nat.one_le_pow (f1 - 1) q1 hq1.pos; have p2 := Nat.one_le_pow (f2 - 1) q2 hq2.pos; have p3 := Nat.one_le_pow (f3 - 1) q3 hq3.pos; have p4 := Nat.one_le_pow (f4 - 1) q4 hq4.pos; calc M = M * 1 * 1 * 1 * 1 := by ring
                _ ≤ M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by gcongr)
          have hsM_c : 486914688 * M ≤ sM * 244072125 := by
            have := hsM_ge 3 3 1 he5 h11g hep
            have h1 : sigmaPE 3 2 * sigmaPE 5 3 * sigmaPE 11 3 * sigmaPE 163 1 = 486914688 := by decide
            have h2 : 3 ^ 2 * 5 ^ 3 * 11 ^ 3 * 163 ^ 1 = 244072125 := by decide
            rwa [h1, h2] at this
          have hlt : 244072125 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
            calc 244072125 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
              _ = n := hn_M'.symm
              _ < 10 ^ 21 := hn
          exact amgm_case 244072125 486914688 4097149561835 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
        · by_cases hpg : 2 ≤ ep
          ·
            have hM'_ge : 3616705125 ≤ M' := by
              have : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 163 ^ 2 ≤ M := by
                dsimp [M]
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) (Nat.pow_le_pow_right (by decide : 0 < 5) he5)) (Nat.pow_le_pow_right (by decide : 0 < 11) he11)) (Nat.pow_le_pow_right (by decide : 0 < 163) hpg)
              have heq0 : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 163 ^ 2 = 3616705125 := by decide
              rw [heq0] at this
              exact le_trans this (by dsimp [M']; have p1 := Nat.one_le_pow (f1 - 1) q1 hq1.pos; have p2 := Nat.one_le_pow (f2 - 1) q2 hq2.pos; have p3 := Nat.one_le_pow (f3 - 1) q3 hq3.pos; have p4 := Nat.one_le_pow (f4 - 1) q4 hq4.pos; calc M = M * 1 * 1 * 1 * 1 := by ring
                _ ≤ M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by gcongr)
            have hsM_c : 7210531692 * M ≤ sM * 3616705125 := by
              have := hsM_ge 3 2 2 he5 he11 hpg
              have h1 : sigmaPE 3 2 * sigmaPE 5 3 * sigmaPE 11 2 * sigmaPE 163 2 = 7210531692 := by decide
              have h2 : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 163 ^ 2 = 3616705125 := by decide
              rwa [h1, h2] at this
            have hlt : 3616705125 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
              calc 3616705125 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                _ = n := hn_M'.symm
                _ < 10 ^ 21 := hn
            exact amgm_case 3616705125 7210531692 276494755706 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
          · have hsome : 2 ≤ f1 ∨ 2 ≤ f2 ∨ 2 ≤ f3 ∨ 2 ≤ f4 := by
              by_contra hnone
              push Not at hnone
              exact hbase_case ⟨Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h5g)) he5,
                Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h11g)) he11,
                Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hpg)) hep,
                Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.1) hf1,
                Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.2.1) hf2,
                Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.2.2.1) hf3,
                Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.2.2.2) hf4⟩
            have hfg : 165 ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by
              rcases hsome with h | h | h | h
              · have a1 : 165 ≤ q1 ^ (f1 - 1) := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) (show 1 ≤ f1 - 1 by omega))
                calc 165 ≤ q1 ^ (f1 - 1) := a1
                  _ = q1 ^ (f1 - 1) * 1 * 1 * 1 := by ring
                  _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
              · have a2 : 165 ≤ q2 ^ (f2 - 1) := le_trans (by omega : 165 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) (show 1 ≤ f2 - 1 by omega))
                calc 165 ≤ q2 ^ (f2 - 1) := a2
                  _ = 1 * q2 ^ (f2 - 1) * 1 * 1 := by ring
                  _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hq1.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
              · have a3 : 165 ≤ q3 ^ (f3 - 1) := le_trans (by omega : 165 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) (show 1 ≤ f3 - 1 by omega))
                calc 165 ≤ q3 ^ (f3 - 1) := a3
                  _ = 1 * 1 * q3 ^ (f3 - 1) * 1 := by ring
                  _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (le_refl _)) (Nat.one_le_pow _ _ hq4.pos)
              · have a4 : 165 ≤ q4 ^ (f4 - 1) := le_trans (by omega : 165 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) (show 1 ≤ f4 - 1 by omega))
                calc 165 ≤ q4 ^ (f4 - 1) := a4
                  _ = 1 * 1 * 1 * q4 ^ (f4 - 1) := by ring
                  _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (le_refl _)
            have hM'_ge : 3661081875 ≤ M' := by
              calc 3661081875 = 22188375 * 165 := by decide
                _ ≤ M * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := Nat.mul_le_mul hM_ge_M0 hfg
                _ = M' := by dsimp [M']; ring
            have hsM_c : 7298731440 * M ≤ sM * 3661081875 := by
              have := hsM_ge 3 2 1 he5 he11 hep
              have h1 : sigmaPE 3 2 * sigmaPE 5 3 * sigmaPE 11 2 * sigmaPE 163 1 = 44234736 := by decide
              have h2 : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 163 ^ 1 = 22188375 := by decide
              rw [h1, h2] at this
              calc 7298731440 * M = 165 * (44234736 * M) := by ring
                _ ≤ 165 * (sM * 22188375) := Nat.mul_le_mul_left 165 this
                _ = sM * 3661081875 := by ring
            have hlt : 3661081875 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
              calc 3661081875 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                _ = n := hn_M'.symm
                _ < 10 ^ 21 := hn
            exact amgm_case 3661081875 7298731440 273143304122 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
  rcases h24_or_small with he6 | he18 | he24
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 5}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, lt_of_lt_of_le (by decide : 1 < 22188375) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
      · have h5M : 5 ∣ M := by
          dsimp [M]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (by decide : 5 ∣ 5 ^ 3) (Nat.pow_dvd_pow 5 he5)) _) _) _
        have h5n : 5 ∣ n := by dsimp [n]; exact dvd_trans h5M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _)
        exact Nat.mem_properDivisors.mpr ⟨h5n, lt_of_lt_of_le (by decide : 5 < 22188375) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {3, 15}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have h3M : 3 ∣ M := by dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 3 ^ 2) _) _) _
        have h3n : 3 ∣ n := by dsimp [n]; exact dvd_trans h3M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _)
        exact Nat.mem_properDivisors.mpr ⟨h3n, lt_of_lt_of_le (by decide : 3 < 22188375) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
      · have h15M : 15 ∣ M := by
          dsimp [M]
          have h3d : 3 ∣ 3 ^ 2 := by decide
          have h5d : 5 ∣ 5 ^ e5 := dvd_trans (by decide : 5 ∣ 5 ^ 3) (Nat.pow_dvd_pow 5 he5)
          have h15d : 15 ∣ 3 ^ 2 * 5 ^ e5 := by simpa using mul_dvd_mul h3d h5d
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h15d _) _
        have h15n : 15 ∣ n := by dsimp [n]; exact dvd_trans h15M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _)
        exact Nat.mem_properDivisors.mpr ⟨h15n, lt_of_lt_of_le (by decide : 15 < 22188375) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
    · rw [Finset.sum_pair (by decide : (3 : ℕ) ≠ 15)]; omega
  · have hG := good24_all e5 e11 ep he5 he11 hep
    set HM := ∑ d ∈ M.properDivisors, d - 24
    have hHM_lb : 22033032 ≤ HM := by
      have h1 : 993 * M ≤ 1000 * ∑ d ∈ M.properDivisors, d := hG.2.2
      have h2 : 22188375 ≤ M := hG.1
      dsimp [HM]; omega
    have hHM_rat : 990 * M ≤ 1000 * HM := by
      have h1 : 993 * M ≤ 1000 * ∑ d ∈ M.properDivisors, d := hG.2.2
      have h2 : 22188375 ≤ M := hG.1
      dsimp [HM]; omega
    have c1 : q1.Coprime M := cop_M hq1 hq1_lo
    have c2 : q2.Coprime (M * q1 ^ f1) := (cop_M hq2 (by omega)).mul_right (((hq2.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1.pos hd) (by omega))).pow_right f1)
    have c3 : q3.Coprime (M * q1 ^ f1 * q2 ^ f2) := ((cop_M hq3 (by omega)).mul_right (((hq3.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1.pos hd) (by omega))).pow_right f1)).mul_right (((hq3.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2.pos hd) (by omega))).pow_right f2)
    have c4 : q4.Coprime (M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := (((cop_M hq4 (by omega)).mul_right (((hq4.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1.pos hd) (by omega))).pow_right f1)).mul_right (((hq4.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2.pos hd) (by omega))).pow_right f2)).mul_right (((hq4.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3.pos hd) (by omega))).pow_right f3)
    have hq1_ub : q1 ≤ 2588 := by
      by_contra hnot
      have hm : 22188375 * 2589 * 2591 * 2593 * 2595 ≤ n := by
        dsimp [n]
        have a1 : 2589 ≤ q1 ^ f1 := le_trans (by omega : 2589 ≤ q1) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
        have a2 : 2591 ≤ q2 ^ f2 := le_trans (by omega : 2591 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
        have a3 : 2593 ≤ q3 ^ f3 := le_trans (by omega : 2593 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
        have a4 : 2595 ≤ q4 ^ f4 := le_trans (by omega : 2595 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 a1) a2) a3) a4
      have hb : 10 ^ 21 ≤ 22188375 * 2589 * 2591 * 2593 * 2595 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hq2_ub : q2 ≤ 6486 := by
      by_contra hnot
      have hm : 22188375 * 165 * 6487 * 6489 * 6491 ≤ n := by
        dsimp [n]
        have a2 : 6487 ≤ q2 ^ f2 := le_trans (by omega : 6487 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
        have a3 : 6489 ≤ q3 ^ f3 := le_trans (by omega : 6489 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
        have a4 : 6491 ≤ q4 ^ f4 := le_trans (by omega : 6491 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 gq1) a2) a3) a4
      have hb : 10 ^ 21 ≤ 22188375 * 165 * 6487 * 6489 * 6491 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hq3_ub : q3 ≤ 40441 := by
      by_contra hnot
      have hm : 22188375 * 165 * 167 * 40442 * 40444 ≤ n := by
        dsimp [n]
        have a3 : 40442 ≤ q3 ^ f3 := le_trans (by omega : 40442 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
        have a4 : 40444 ≤ q4 ^ f4 := le_trans (by omega : 40444 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 gq1) gq2) a3) a4
      have hb : 10 ^ 21 ≤ 22188375 * 165 * 167 * 40442 * 40444 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hq4_ub : q4 ≤ 9678039 := by
      by_contra hnot
      have hm : 22188375 * 165 * 167 * 169 * 9678040 ≤ n := by
        dsimp [n]
        have a4 : 9678040 ≤ q4 ^ f4 := le_trans (by omega : 9678040 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 gq1) gq2) gq3) a4
      have hb : 10 ^ 21 ≤ 22188375 * 165 * 167 * 169 * 9678040 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hP0_spec : ∀ x ∈ M.properDivisors, x ∣ M ∧ x < M := fun x hx => Nat.mem_properDivisors.mp hx
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_pow hP0_spec (by omega) hf1 c1 hG.2.1 (by
      exact le_trans (by omega : 24 * q1 + 24 ≤ 22033032 + 1) (Nat.add_le_add_right hHM_lb 1))
    have hP1_hi : 22033032 * 165 ≤ HM * q1 ^ f1 := Nat.mul_le_mul hHM_lb gq1
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_pow hP1 (by omega) hf2 c2 hcov1 (by
      exact le_trans (by omega : 24 * q2 + 24 ≤ 22033032 * 165 + 1) (Nat.add_le_add_right hP1_hi 1))
    have hP2_hi : 22033032 * 165 * 167 ≤ HM * q1 ^ f1 * q2 ^ f2 := by
      have := Nat.mul_le_mul hP1_hi gq2; linarith
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_pow hP2 (by omega) hf3 c3 hcov2 (by
      exact le_trans (by omega : 24 * q3 + 24 ≤ 22033032 * 165 * 167 + 1) (Nat.add_le_add_right hP2_hi 1))
    have hP3_hi : 22033032 * 165 * 167 * 169 ≤ HM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      have := Nat.mul_le_mul hP2_hi gq3; linarith
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_pow hP3 (by omega) hf4 c4 hcov3 (by
      exact le_trans (by omega : 24 * q4 + 24 ≤ 22033032 * 165 * 167 * 169 + 1) (Nat.add_le_add_right hP3_hi 1))
    have hhi_lb : 990 * n ≤ 1000 * (HM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      have := Nat.mul_le_mul_right (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) hHM_rat
      dsimp [n]; linarith
    set m := M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3
    have hm_pos : 0 < m := by
      dsimp [m]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos (Nat.pow_pos hq1.pos)) (Nat.pow_pos hq2.pos)) (Nat.pow_pos hq3.pos)
    have hm_mem : m ∈ n.properDivisors := by
      have : n = m * q4 ^ f4 := by dsimp [n, m]
      rw [this]; exact mem_prop_mul hm_pos (by omega)
    have hsig_m := def_sig hm_pos (hdef _ hm_mem)
    have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q4 f4 := by
      have : n = m * q4 ^ f4 := by dsimp [n, m]
      rw [this, sum_divisors_mul_coprime (c4.symm.pow_right f4), sum_divisors_prime_pow_eq_sigmaPE hq4 f4]
    have hsig_q4_tight : sigmaPE q4 f4 * q4 ≤ q4 ^ f4 * (q4 + 2) := by
      have hgen : ∀ k, 1 ≤ k → sigmaPE q4 k * q4 ≤ q4 ^ k * (q4 + 2) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero =>
            simp only [sigmaPE, Nat.zero_add, pow_one]
            calc (1 + q4) * q4 = q4 * q4 + q4 := by ring
              _ ≤ q4 * q4 + 2 * q4 := Nat.add_le_add_left (by omega) _
              _ = q4 * (q4 + 2) := by ring
          | succ k' =>
            have ihk := ih (by omega)
            rw [sigmaPE]
            have h2k : 2 * q4 ^ (k' + 1) ≤ q4 * q4 ^ (k' + 1) :=
              Nat.mul_le_mul_right _ (by omega : 2 ≤ q4)
            have hpk2 : q4 ^ (k' + 2) = q4 ^ (k' + 1) * q4 := by rw [pow_succ]
            have hmul_eq : q4 * q4 ^ (k' + 1) = q4 ^ (k' + 2) := by rw [hpk2, mul_comm]
            calc (sigmaPE q4 (k' + 1) + q4 ^ (k' + 2)) * q4
                = sigmaPE q4 (k' + 1) * q4 + q4 ^ (k' + 2) * q4 := by rw [add_mul]
              _ ≤ q4 ^ (k' + 1) * (q4 + 2) + q4 ^ (k' + 2) * q4 := Nat.add_le_add_right ihk _
              _ = q4 ^ (k' + 2) * q4 + q4 ^ (k' + 2) + 2 * q4 ^ (k' + 1) := by rw [hpk2]; ring
              _ ≤ q4 ^ (k' + 2) * q4 + q4 ^ (k' + 2) + q4 ^ (k' + 2) := Nat.add_le_add_left (hmul_eq ▸ h2k) _
              _ = q4 ^ (k' + 2) * (q4 + 2) := by ring
      exact hgen f4 hf4
    have he_ub : 1000 * e ≤ 990 * n := by
      have h1 : (∑ d ∈ n.divisors, d) * q4 ≤ (2 * m) * (q4 ^ f4 * (q4 + 2)) := by
        rw [hsig_n_eq]
        calc (∑ d ∈ m.divisors, d) * sigmaPE q4 f4 * q4
            = (∑ d ∈ m.divisors, d) * (sigmaPE q4 f4 * q4) := by ring
          _ ≤ (2 * m) * (q4 ^ f4 * (q4 + 2)) := Nat.mul_le_mul (le_of_lt hsig_m) hsig_q4_tight
      have h2 : (2 * m) * (q4 ^ f4 * (q4 + 2)) = 2 * n * q4 + 4 * n := by
        have : m * q4 ^ f4 = n := by dsimp [n, m]
        calc (2 * m) * (q4 ^ f4 * (q4 + 2)) = 2 * (m * q4 ^ f4) * q4 + 4 * (m * q4 ^ f4) := by ring
          _ = 2 * n * q4 + 4 * n := by rw [this]
      have h3 : e * q4 ≤ 4 * n := by
        have : (∑ d ∈ n.divisors, d) * q4 = 2 * n * q4 + e * q4 := by
          have : ∑ d ∈ n.divisors, d = 2 * n + e := by omega
          rw [this]; ring
        omega
      have h4 : e * 171 ≤ 4 * n := le_trans (Nat.mul_le_mul_left e hq4m) h3
      omega
    have he_hi : e ≤ HM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.le_of_mul_le_mul_left (le_trans he_ub hhi_lb) (by decide : 0 < 1000)
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he24 he_hi
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have ⟨hx1, hx2⟩ := hP4 x (ht_sub hx)
    exact Nat.mem_properDivisors.mpr ⟨by dsimp [n]; exact hx1, by dsimp [n]; exact hx2⟩

end Erdos470_163

namespace Erdos470_193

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

private lemma sigmaPE_mono_ratio (p e0 e : ℕ) (he : e0 ≤ e) :
    sigmaPE p e0 * p ^ e ≤ sigmaPE p e * p ^ e0 := by
  induction e with
  | zero =>
    have : e0 = 0 := by omega
    subst this; simp
  | succ e ih =>
    by_cases h : e0 = e + 1
    · subst h; simp
    · have ih' := ih (by omega)
      have hstep : sigmaPE p e * p ≤ sigmaPE p (e + 1) := by
        have hpos : ∀ k, sigmaPE p k * p + 1 = sigmaPE p (k + 1) := by
          intro k
          induction k with
          | zero => simp [sigmaPE, add_comm]
          | succ k ihk =>
            rw [sigmaPE, sigmaPE]
            calc (sigmaPE p k + p ^ (k + 1)) * p + 1
                = (sigmaPE p k * p + 1) + p ^ (k + 2) := by ring
              _ = sigmaPE p (k + 1) + p ^ (k + 2) := by rw [ihk]
        rw [← hpos e]; exact Nat.le_succ _
      calc sigmaPE p e0 * p ^ (e + 1)
          = (sigmaPE p e0 * p ^ e) * p := by ring
        _ ≤ (sigmaPE p e * p ^ e0) * p := Nat.mul_le_mul_right p ih'
        _ = (sigmaPE p e * p) * p ^ e0 := by ring
        _ ≤ sigmaPE p (e + 1) * p ^ e0 := Nat.mul_le_mul_right _ hstep

private lemma sigmaPE_ge_two_terms (p e : ℕ) (he : 1 ≤ e) :
    p ^ (e - 1) * (p + 1) ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, sigmaPE]
    have hlast : p ^ k ≤ sigmaPE p k := by
      rw [sigmaPE_eq_sum]
      exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    calc p ^ k * (p + 1) = p ^ k + p ^ (k + 1) := by ring
      _ ≤ sigmaPE p k + p ^ (k + 1) := Nat.add_le_add_right hlast _

-- AM-GM-4
private lemma amgm4_sq (a b c d : ℕ) :
    256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have two_sq : ∀ u v : ℕ, 4 * u * v ≤ (u + v) ^ 2 := fun u v => by
    have : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 - 2 * u * v = (u - v : ℤ) ^ 2 := by ring
    zify; nlinarith
  have h1 := two_sq a b
  have h2 := two_sq c d
  have h3 := two_sq (a + b) (c + d)
  have h4 : 16 * a * b * c * d ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    calc 16 * a * b * c * d = (4 * a * b) * (4 * c * d) := by ring
      _ ≤ (a + b) ^ 2 * (c + d) ^ 2 := Nat.mul_le_mul h1 h2
  have h5 : (4 * (a + b) * (c + d)) ^ 2 ≤ (((a + b) + (c + d)) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h3 2
  calc 256 * a * b * c * d = 16 * (16 * a * b * c * d) := by ring
    _ ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) := Nat.mul_le_mul_left 16 h4
    _ = (4 * (a + b) * (c + d)) ^ 2 := by ring
    _ ≤ (((a + b) + (c + d)) ^ 2) ^ 2 := h5
    _ = (a + b + c + d) ^ 4 := by ring

private lemma e_ge24_scaled_amgm4 {M_lo s_lo Pmax M' q1 q2 q3 q4 e : ℕ}
    (hM_lo_pos : 0 < M_lo)
    (hs_lo_pos : 0 < s_lo)
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3) (hq4 : 1 ≤ q4)
    (hM'_ge : M_lo ≤ M')
    (hP_hi : q1 * q2 * q3 * q4 ≤ Pmax)
    (hs_le_2M : s_lo ≤ 2 * M_lo)
    (hbound : (2 * M_lo - s_lo + 24) ^ 4 * Pmax < 256 * s_lo ^ 4)
    (hineq : s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤
      M_lo * (2 * M' * (q1 * q2 * q3 * q4) + e)) :
    24 ≤ e := by
  by_contra hlt
  set P := q1 * q2 * q3 * q4
  set S := q1 * q2 * q3 + q1 * q2 * q4 + q1 * q3 * q4 + q2 * q3 * q4
  have hP_pos : 0 < P := by dsimp [P]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hM'_pos : 0 < M' := lt_of_lt_of_le hM_lo_pos hM'_ge
  have hprod_lb : P + S ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have : (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        P + S + q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4 + q1 + q2 + q3 + q4 + 1 := by
      dsimp [P, S]; ring
    omega
  have h1 : s_lo * M' * (P + S) ≤ M_lo * (2 * M' * P + 24) := by
    calc s_lo * M' * (P + S)
        ≤ s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := Nat.mul_le_mul_left _ hprod_lb
      _ ≤ M_lo * (2 * M' * P + e) := hineq
      _ ≤ M_lo * (2 * M' * P + 24) := Nat.mul_le_mul_left _ (by omega)
  have h24 : M_lo * 24 ≤ M' * (24 * P) := by
    calc M_lo * 24 ≤ M' * 24 := Nat.mul_le_mul_right 24 hM'_ge
      _ = M' * (24 * 1) := by ring
      _ ≤ M' * (24 * P) := Nat.mul_le_mul_left M' (Nat.mul_le_mul_left 24 hP_pos)
  have hCS_M' : M' * (s_lo * S) ≤ M' * ((2 * M_lo - s_lo + 24) * P) := by
    have hsplit : s_lo * M' * (P + S) = M' * (s_lo * P) + M' * (s_lo * S) := by ring
    have hsplit2 : M_lo * (2 * M' * P + 24) = M' * (2 * M_lo * P) + M_lo * 24 := by ring
    have hsub : M' * (s_lo * P) + M' * ((2 * M_lo - s_lo) * P) = M' * (2 * M_lo * P) := by
      have : s_lo + (2 * M_lo - s_lo) = 2 * M_lo := by omega
      calc M' * (s_lo * P) + M' * ((2 * M_lo - s_lo) * P)
          = M' * ((s_lo + (2 * M_lo - s_lo)) * P) := by ring
        _ = M' * (2 * M_lo * P) := by rw [this]
    have hadd : M' * ((2 * M_lo - s_lo + 24) * P) = M' * ((2 * M_lo - s_lo) * P) + M' * (24 * P) := by ring
    omega
  have hCS : s_lo * S ≤ (2 * M_lo - s_lo + 24) * P := Nat.le_of_mul_le_mul_left hCS_M' hM'_pos
  have ham : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_sq (q1 * q2 * q3) (q1 * q2 * q4) (q1 * q3 * q4) (q2 * q3 * q4)
    have hp3 : (q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4) = P ^ 3 := by
      dsimp [P]; ring
    calc 256 * P ^ 3 = 256 * ((q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4)) := by rw [hp3]
      _ = 256 * (q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4) := by ring
      _ ≤ S ^ 4 := h
  have hpow4 : s_lo ^ 4 * S ^ 4 ≤ (2 * M_lo - s_lo + 24) ^ 4 * P ^ 4 := by
    calc s_lo ^ 4 * S ^ 4 = (s_lo * S) ^ 4 := by ring
      _ ≤ ((2 * M_lo - s_lo + 24) * P) ^ 4 := Nat.pow_le_pow_left hCS 4
      _ = (2 * M_lo - s_lo + 24) ^ 4 * P ^ 4 := by ring
  have hmul : (256 * s_lo ^ 4) * P ^ 3 ≤ ((2 * M_lo - s_lo + 24) ^ 4 * Pmax) * P ^ 3 := by
    calc (256 * s_lo ^ 4) * P ^ 3 = s_lo ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ s_lo ^ 4 * S ^ 4 := Nat.mul_le_mul_left _ ham
      _ ≤ (2 * M_lo - s_lo + 24) ^ 4 * P ^ 4 := hpow4
      _ = (2 * M_lo - s_lo + 24) ^ 4 * P * P ^ 3 := by ring
      _ ≤ (2 * M_lo - s_lo + 24) ^ 4 * Pmax * P ^ 3 := by gcongr
  have hfin : 256 * s_lo ^ 4 ≤ (2 * M_lo - s_lo + 24) ^ 4 * Pmax :=
    Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hP_pos)
  omega

-- Divisor extraction helpers
private lemma dvd_prime_pow_mul {p a b d : ℕ} (hp : p.Prime) (hpb : p.Coprime b)
    (hd : d ∣ p ^ a * b) : ∃ i ≤ a, ∃ d', d' ∣ b ∧ d = p ^ i * d' := by
  have hg : Nat.gcd d (p ^ a) ∣ p ^ a := Nat.gcd_dvd_right _ _
  obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow hp).mp hg
  have hd_eq : d = p ^ i * (d / p ^ i) := by
    have hdvd : p ^ i ∣ d := heq ▸ Nat.gcd_dvd_left d (p ^ a)
    exact (Nat.mul_div_cancel' hdvd).symm
  have hcop_rem : Nat.Coprime (d / p ^ i) (p ^ (a - i)) := by
    have : Nat.gcd (d / p ^ i) (p ^ (a - i)) = 1 := by
      have hm := Nat.gcd_mul_left (p ^ i) (d / p ^ i) (p ^ (a - i))
      rw [← hd_eq, ← pow_add, show i + (a - i) = a by omega, heq] at hm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (by simpa using hm.symm)
    exact this
  have hd'_dvd : d / p ^ i ∣ b := by
    have h1 : p ^ i * (d / p ^ i) ∣ p ^ i * (p ^ (a - i) * b) := by
      rw [← hd_eq, ← mul_assoc, ← pow_add, show i + (a - i) = a by omega]
      exact hd
    have h2 : d / p ^ i ∣ p ^ (a - i) * b := (mul_dvd_mul_iff_left (Nat.pow_pos hp.pos).ne').mp h1
    exact hcop_rem.dvd_of_dvd_mul_left h2
  exact ⟨i, hi, d / p ^ i, hd'_dvd, hd_eq⟩

private lemma dvd_three_primes {p1 p2 p3 a b c d : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hd : d ∣ p1 ^ a * p2 ^ b * p3 ^ c) :
    ∃ i j k, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ d = p1 ^ i * p2 ^ j * p3 ^ k := by
  have hc1 : p1.Coprime (p2 ^ b * p3 ^ c) :=
    (((Nat.coprime_primes hp1 hp2).mpr h12).pow_right b).mul_right
      (((Nat.coprime_primes hp1 hp3).mpr h13).pow_right c)
  obtain ⟨i, hi, d1, hd1, rfl⟩ := dvd_prime_pow_mul hp1 hc1 (by simpa [mul_assoc] using hd)
  have hc2 : p2.Coprime (p3 ^ c) := ((Nat.coprime_primes hp2 hp3).mpr h23).pow_right c
  obtain ⟨j, hj, d2, hd2, rfl⟩ := dvd_prime_pow_mul hp2 hc2 hd1
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp3).mp hd2
  exact ⟨i, j, k, hi, hj, hk, by ring⟩

-- Subset-sum interval coverage
private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private def checkBitsRange (mask start len : ℕ) : Bool :=
  (List.range (len + 1)).all (fun i => mask.testBit (start + i))

private def checkGreedy (lo cur : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (lo + d ≤ cur + 1) && checkGreedy lo (cur + d) ds

private def checkGapList (scale rhs cur : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (scale * d ≤ rhs + scale * cur) && checkGapList scale rhs (cur + d) ds

private lemma mem_of_strictlyInc_tail : ∀ {a : ℕ} {l : List ℕ},
    strictlyInc (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by cases hx
  | a, b :: rest, h, x, hx => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (mem_of_strictlyInc_tail h.2 x hx')

private lemma nodup_of_strictlyInc : ∀ {l : List ℕ}, strictlyInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have hlt := mem_of_strictlyInc_tail h
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun ha => (hlt a ha).false, nodup_of_strictlyInc h.2⟩

private lemma exists_subset_of_testBit : ∀ {l : List ℕ} {s : ℕ},
    l.Nodup → (subsetMask l).testBit s = true → ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = s
  | [], s, _, h => by
    simp only [subsetMask] at h
    have hs : s = 0 := by
      by_contra hne
      have : Nat.testBit 1 s = false := by
        cases s with
        | zero => contradiction
        | succ k =>
          have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by have : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (by omega) (by decide); exact this)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rw [this] at h; cases h
    exact ⟨∅, Finset.empty_subset _, by simp [hs]⟩
  | d :: ds, s, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨t, ht, hs⟩ := exists_subset_of_testBit hnd.2 h1
      exact ⟨t, ht.trans (by simp [List.toFinset_cons]), hs⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨t, ht, hs⟩ := exists_subset_of_testBit hnd.2 h2.2
      have hdt : d ∉ t := fun hm => hnd.1 (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp [List.toFinset_cons]
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (ht hx')))
      · rw [Finset.sum_insert hdt, hs]; omega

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
    rw [Finset.sum_insert hvt, hs]; omega

private lemma covered_greedy : ∀ {D : Finset ℕ} {lo cur : ℕ} {rest : List ℕ},
    rest.Nodup → (∀ x ∈ rest, x ∉ D) → Covered D lo cur →
    checkGreedy lo cur rest = true →
    Covered (D ∪ rest.toFinset) lo (cur + rest.sum)
  | D, lo, cur, [], _, _, hcov, _ => by simpa using hcov
  | D, lo, cur, d :: ds, hnd, hdisj, hcov, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov' : Covered (insert d D) lo (cur + d) := subsetSumIntervalInsert hd_not hcov hchk.1
    have hdisj' : ∀ x ∈ ds, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hxD
    have hres := covered_greedy hnd.2 hdisj' hcov' hchk.2
    have hset : insert d D ∪ ds.toFinset = D ∪ (d :: ds).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hset] at hres
    simpa [List.sum_cons, Nat.add_assoc] using hres

private lemma covered_of_check_cur {lo cur hi : ℕ} {pref rest : List ℕ}
    (hinc : strictlyInc (pref ++ rest) = true)
    (hlo_cur : lo ≤ cur)
    (hbits : checkBitsRange (subsetMask pref) lo (cur - lo) = true)
    (hgreedy : checkGreedy lo cur rest = true)
    (hhi : hi ≤ cur + rest.sum) :
    Covered (pref ++ rest).toFinset lo hi := by
  have hnd : (pref ++ rest).Nodup := nodup_of_strictlyInc hinc
  rw [List.nodup_append] at hnd
  have hcov0 : Covered pref.toFinset lo cur := by
    intro s hs1 hs2
    simp only [checkBitsRange, List.all_eq_true, List.mem_range] at hbits
    have hb := hbits (s - lo) (by omega)
    rw [show lo + (s - lo) = s by omega] at hb
    exact exists_subset_of_testBit hnd.1 hb
  have hdisj : ∀ x ∈ rest, x ∉ pref.toFinset := fun x hx hmem =>
    hnd.2.2 x (List.mem_toFinset.mp hmem) x hx rfl
  have hres := covered_greedy hnd.2.1 hdisj hcov0 hgreedy
  have hset : pref.toFinset ∪ rest.toFinset = (pref ++ rest).toFinset := by
    ext x; simp [List.toFinset_append]
  rw [hset] at hres
  intro x hx1 hx2
  exact hres x hx1 (by omega)

private lemma list_eq_properDivisors (L : List ℕ) (R : ℕ) (hR_pos : 0 < R)
    (hinc : strictlyInc L = true)
    (hall : L.all (fun d => R % d == 0 && decide (d < R)) = true)
    (hsum : L.sum + R = ∑ d ∈ R.divisors, d) :
    L.toFinset = R.properDivisors := by
  have hsub : L.toFinset ⊆ R.properDivisors := by
    intro d hd
    have hmem := List.mem_toFinset.mp hd
    have ha := (List.all_eq_true.mp hall) d hmem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero ha.1, ha.2⟩
  have hnd := nodup_of_strictlyInc hinc
  have hsum_eq : ∑ d ∈ L.toFinset, d = ∑ d ∈ R.properDivisors, d := by
    have hsL : ∑ d ∈ L.toFinset, d = L.sum := by simpa using List.sum_toFinset id hnd
    rw [hsL]; have := propsum hR_pos; omega
  by_contra hne
  have hss : L.toFinset ⊂ R.properDivisors := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨x, hxR, hxL⟩ := Finset.exists_of_ssubset hss
  have hlt : ∑ d ∈ L.toFinset, d < ∑ d ∈ R.properDivisors, d :=
    Finset.sum_lt_sum_of_subset hsub hxR hxL (Nat.pos_of_mem_properDivisors hxR) (fun _ _ _ => Nat.zero_le _)
  omega

private lemma sum_prop_of_list (L : List ℕ) (R : ℕ) (hR_pos : 0 < R)
    (hinc : strictlyInc L = true)
    (hall : L.all (fun d => R % d == 0 && decide (d < R)) = true)
    (hsum : L.sum + R = ∑ d ∈ R.divisors, d) :
    ∑ x ∈ R.properDivisors, x = L.sum := by
  have heq := list_eq_properDivisors L R hR_pos hinc hall hsum
  rw [← heq]; simpa using List.sum_toFinset id (nodup_of_strictlyInc hinc)

private lemma gap_list_sound : ∀ {S : Finset ℕ} {scale rhs : ℕ} {done rest : List ℕ},
    done.Nodup → strictlyInc rest = true →
    (∀ x ∈ done, ∀ y ∈ rest, x < y) →
    (∀ x ∈ done, x ∈ S) → (∀ x ∈ rest, x ∈ S) →
    checkGapList scale rhs done.sum rest = true →
    ∀ d ∈ rest, scale * d ≤ rhs + scale * ∑ x ∈ S.filter (· < d), x
  | _, _, _, _, [], _, _, _, _, _, _, d, hd => by cases hd
  | S, scale, rhs, done, d0 :: ds, hnd, hinc, hord, hsub1, hsub2, hchk, d, hd => by
    simp only [checkGapList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have htail := mem_of_strictlyInc_tail hinc
    by_cases hdeq : d = d0
    · subst hdeq
      have hfs : done.toFinset ⊆ S.filter (· < d) := by
        intro x hx
        have hxd := List.mem_toFinset.mp hx
        exact Finset.mem_filter.mpr ⟨hsub1 x hxd, hord x hxd d (List.mem_cons_self ..)⟩
      have hsle : done.sum ≤ ∑ x ∈ S.filter (· < d), x := by
        calc done.sum = ∑ x ∈ done.toFinset, x := by simpa using (List.sum_toFinset id hnd).symm
          _ ≤ ∑ x ∈ S.filter (· < d), x := Finset.sum_le_sum_of_subset hfs
      exact le_trans hchk.1 (Nat.add_le_add_left (Nat.mul_le_mul_left scale hsle) rhs)
    · have hds : d ∈ ds := (List.mem_cons.mp hd).resolve_left hdeq
      have hnd' : (done ++ [d0]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton d0, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; rw [hy]
        exact (hord x hx d0 (List.mem_cons_self ..)).ne
      have hinc' : strictlyInc ds = true := by
        cases ds with
        | nil => rfl
        | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hinc).2
      have hord' : ∀ x ∈ done ++ [d0], ∀ y ∈ ds, x < y := by
        intro x hx y hy
        rcases List.mem_append.mp hx with hxd | hx0
        · exact hord x hxd y (List.mem_cons_of_mem d0 hy)
        · simp only [List.mem_singleton] at hx0; rw [hx0]
          exact htail y hy
      have hsub1' : ∀ x ∈ done ++ [d0], x ∈ S := by
        intro x hx
        rcases List.mem_append.mp hx with hxd | hx0
        · exact hsub1 x hxd
        · simp only [List.mem_singleton] at hx0; rw [hx0]
          exact hsub2 d0 (List.mem_cons_self ..)
      have hsub2' : ∀ x ∈ ds, x ∈ S := fun x hx => hsub2 x (List.mem_cons_of_mem d0 hx)
      exact gap_list_sound hnd' hinc' hord' hsub1' hsub2' (by simpa [List.sum_append] using hchk.2) d hds

private lemma gap_of_list (L : List ℕ) (R scale rhs : ℕ) (hR_pos : 0 < R)
    (hinc : strictlyInc L = true)
    (hall : L.all (fun d => R % d == 0 && decide (d < R)) = true)
    (hsum : L.sum + R = ∑ d ∈ R.divisors, d)
    (hchk : checkGapList scale rhs 0 L = true) :
    ∀ d ∈ R.properDivisors, scale * d ≤ rhs + scale * ∑ x ∈ R.properDivisors.filter (· < d), x := by
  have heq := list_eq_properDivisors L R hR_pos hinc hall hsum
  have hmem : ∀ x ∈ L, x ∈ R.properDivisors := fun x hx => heq ▸ List.mem_toFinset.mpr hx
  have hs := gap_list_sound (S := R.properDivisors) (done := []) (rest := L)
    List.nodup_nil hinc (by simp) (by simp) hmem (by simpa using hchk)
  intro d hd
  exact hs d (List.mem_toFinset.mp (heq ▸ hd))

private lemma prev_sum_mul_ge {m Q N d0 : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hd0 : d0 ∣ Q) (hmQ : m * Q ∣ N) :
    m * ∑ x ∈ Q.properDivisors.filter (· < d0), x ≤
      ∑ x ∈ N.properDivisors.filter (· < m * d0), x := by
  have hQ_pos : 0 < Q := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left Q m) hmQ) hN
  have hd0_le : d0 ≤ Q := Nat.le_of_dvd hQ_pos hd0
  have hsub : (Q.properDivisors.filter (· < d0)).image (m * ·) ⊆ N.properDivisors.filter (· < m * d0) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hxP, hxlt⟩ := Finset.mem_filter.mp hx
    have ⟨hx1, _⟩ := Nat.mem_properDivisors.mp hxP
    have hlt_N : m * x < N := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hxlt hd0_le) hm) (Nat.le_of_dvd hN hmQ)
    exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_left m hx1) hmQ, hlt_N⟩, Nat.mul_lt_mul_of_pos_left hxlt hm⟩
  calc m * ∑ x ∈ Q.properDivisors.filter (· < d0), x
      = ∑ x ∈ Q.properDivisors.filter (· < d0), m * x := Finset.mul_sum ..
    _ = ∑ y ∈ (Q.properDivisors.filter (· < d0)).image (m * ·), y := by
        rw [Finset.sum_image]; intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hm h
    _ ≤ ∑ y ∈ N.properDivisors.filter (· < m * d0), y := Finset.sum_le_sum_of_subset hsub

private lemma prev_sum_mul_ge_all {m Q N : ℕ} (hm : 0 < m) (hmQ : m * Q ∣ N) (hlt : m * Q < N) :
    m * ∑ x ∈ Q.properDivisors, x ≤ ∑ x ∈ N.properDivisors.filter (· < m * Q), x := by
  have hsub : Q.properDivisors.image (m * ·) ⊆ N.properDivisors.filter (· < m * Q) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hx1, hx2⟩ := Nat.mem_properDivisors.mp hx
    refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_left m hx1) hmQ, lt_trans (Nat.mul_lt_mul_of_pos_left hx2 hm) hlt⟩, Nat.mul_lt_mul_of_pos_left hx2 hm⟩
  calc m * ∑ x ∈ Q.properDivisors, x
      = ∑ x ∈ Q.properDivisors, m * x := Finset.mul_sum ..
    _ = ∑ y ∈ Q.properDivisors.image (m * ·), y := by
        rw [Finset.sum_image]; intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hm h
    _ ≤ ∑ y ∈ N.properDivisors.filter (· < m * Q), y := Finset.sum_le_sum_of_subset hsub


-- Base M0 = 26272125
private def divs_M0 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 165, 193, 225, 275, 363, 375, 495, 579, 605, 825, 965, 1089, 1125, 1375, 1737, 1815, 2123, 2475, 2895, 3025, 4125, 4825, 5445, 6369, 8685, 9075, 10615, 12375, 14475, 15125, 19107, 23353, 24125, 27225, 31845, 43425, 45375, 53075, 70059, 72375, 95535, 116765, 136125, 159225, 210177, 217125, 265375, 350295, 477675, 583825, 796125, 1050885, 1751475, 2388375, 2919125, 5254425, 8757375]
private def chk_M0 : Bool :=
  strictlyInc divs_M0 &&
  divs_M0.all (fun d => 26272125 % d == 0 && decide (d < 26272125)) &&
  checkBitsRange (subsetMask (divs_M0.take 10)) 24 (179 - 24) &&
  checkGreedy 24 179 (divs_M0.drop 10) &&
  decide (divs_M0.sum = 26054331)

private lemma cov_M0 : Covered (26272125 : ℕ).properDivisors 24 26054307 := by
  have hchk : chk_M0 = true := by decide +kernel
  unfold chk_M0 at hchk
  set pref := divs_M0.take 10 with hpref
  set rest := divs_M0.drop 10 with hrest
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsp : pref ++ rest = divs_M0 := List.take_append_drop 10 divs_M0
  have hsum_rest : rest.sum = 26054129 := by decide +kernel
  have hcov_lo := covered_of_check_cur (hi := 26054284) (hsp.symm ▸ hchk.1.1.1.1) (by decide) hchk.1.1.2 hchk.1.2 (by rw [hsum_rest]; decide)
  rw [hsp] at hcov_lo
  have hsub : divs_M0.toFinset ⊆ (26272125 : ℕ).properDivisors := by
    intro d hd
    have hmem := List.mem_toFinset.mp hd
    have hall := (List.all_eq_true.mp hchk.1.1.1.2) d hmem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hall.1, hall.2⟩
  have hsum_all : ∑ d ∈ divs_M0.toFinset, d = 26054331 := by
    simpa [hchk.2] using List.sum_toFinset id (nodup_of_strictlyInc hchk.1.1.1.1)
  intro x hx1 hx2
  by_cases hle : x ≤ 26054284
  · obtain ⟨t, ht, hts⟩ := hcov_lo x hx1 hle
    exact ⟨t, ht.trans hsub, hts⟩
  · have hy1 : 24 ≤ 26054331 - x := by omega
    have hy2 : 26054331 - x ≤ 26054284 := by omega
    obtain ⟨t, ht, hts⟩ := hcov_lo (26054331 - x) hy1 hy2
    refine ⟨divs_M0.toFinset \ t, Finset.sdiff_subset.trans hsub, ?_⟩
    have hd := Finset.sum_sdiff (f := fun d : ℕ => d) ht
    omega



private lemma gbase_5_0_0_prop :
    ∀ d0 ∈ (9 : ℕ).properDivisors,
      5000 * d0 ≤ 208075230 + 5000 * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3] 9 5000 208075230 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_0_0_full :
    45000 ≤ 208075230 + 5000 * ∑ x ∈ (9 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (9 : ℕ).properDivisors, x = 4 := by
    have h := sum_prop_of_list [1, 3] 9 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3] : List ℕ).sum = 4 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_0_1_prop :
    ∀ d0 ∈ (1737 : ℕ).properDivisors,
      5000 * d0 ≤ 208075230 + 5000 * ∑ x ∈ (1737 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 193, 579] 1737 5000 208075230 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (193, 1)]).prod = 1737 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (193, 1)]).prod = 2522 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_0_1_full :
    8685000 ≤ 208075230 + 5000 * ∑ x ∈ (1737 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1737 : ℕ).properDivisors, x = 785 := by
    have h := sum_prop_of_list [1, 3, 9, 193, 579] 1737 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (193, 1)]).prod = 1737 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (193, 1)]).prod = 2522 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 193, 579] : List ℕ).sum = 785 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_1_0_prop :
    ∀ d0 ∈ (99 : ℕ).properDivisors,
      5000 * d0 ≤ 208075230 + 5000 * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33] 99 5000 208075230 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_1_0_full :
    495000 ≤ 208075230 + 5000 * ∑ x ∈ (99 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (99 : ℕ).properDivisors, x = 57 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33] 99 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33] : List ℕ).sum = 57 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_1_1_prop :
    ∀ d0 ∈ (19107 : ℕ).properDivisors,
      5000 * d0 ≤ 208075230 + 5000 * ∑ x ∈ (19107 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 193, 579, 1737, 2123, 6369] 19107 5000 208075230 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1), (193, 1)]).prod = 19107 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1), (193, 1)]).prod = 30264 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_1_1_full :
    95535000 ≤ 208075230 + 5000 * ∑ x ∈ (19107 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (19107 : ℕ).properDivisors, x = 11157 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 193, 579, 1737, 2123, 6369] 19107 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1), (193, 1)]).prod = 19107 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1), (193, 1)]).prod = 30264 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 193, 579, 1737, 2123, 6369] : List ℕ).sum = 11157 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_2_0_prop :
    ∀ d0 ∈ (1089 : ℕ).properDivisors,
      5000 * d0 ≤ 208075230 + 5000 * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 5000 208075230 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_2_0_full :
    5445000 ≤ 208075230 + 5000 * ∑ x ∈ (1089 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1089 : ℕ).properDivisors, x = 640 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 121, 363] : List ℕ).sum = 640 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_5_2_1_prop :
    ∀ d0 ∈ (210177 : ℕ).properDivisors,
      5000 * d0 ≤ 208075230 + 5000 * ∑ x ∈ (210177 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 121, 193, 363, 579, 1089, 1737, 2123, 6369, 19107, 23353, 70059] 210177 5000 208075230 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2), (193, 1)]).prod = 210177 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2), (193, 1)]).prod = 335426 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_5_2_1_full :
    1050885000 ≤ 2288827530 + 5000 * ∑ x ∈ (210177 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (210177 : ℕ).properDivisors, x = 125249 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 121, 193, 363, 579, 1089, 1737, 2123, 6369, 19107, 23353, 70059] 210177 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2), (193, 1)]).prod = 210177 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2), (193, 1)]).prod = 335426 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 121, 193, 363, 579, 1089, 1737, 2123, 6369, 19107, 23353, 70059] : List ℕ).sum = 125249 by decide +kernel] using h
  rw [hs]; decide

private lemma gap_Q_5 (A B : ℕ) (hA : 2 ≤ A) (hB : 1 ≤ B) :
    ∀ d ∈ (3 ^ 2 * 11 ^ A * 193 ^ B).properDivisors,
      5000 * d ≤ 990 * (3 ^ 2 * 11 ^ A * 193 ^ B) +
        5000 * ∑ x ∈ (3 ^ 2 * 11 ^ A * 193 ^ B).properDivisors.filter (· < d), x := by
  set Q := 3 ^ 2 * 11 ^ A * 193 ^ B
  have hQ_pos : 0 < Q := by dsimp [Q]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  intro d hd
  have hd_dvd : d ∣ Q := (Nat.mem_properDivisors.mp hd).1
  obtain ⟨i, j, k, hi, hj, hk, hd_fac⟩ := dvd_three_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd_dvd
  generalize hj0_def : min j 2 = j0
  generalize hk0_def : min k 1 = k0
  set m := 11 ^ (j - j0) * 193 ^ (k - k0)
  set Q0 := 3 ^ 2 * 11 ^ j0 * 193 ^ k0
  set d0 := 3 ^ i * 11 ^ j0 * 193 ^ k0
  have hm_pos : 0 < m := by dsimp [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hQ0_pos : 0 < Q0 := by dsimp [Q0]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hd_eq : d = m * d0 := by
    dsimp [m, d0]
    rw [hd_fac]
    have hq1_e : 11 ^ (j - j0) * 11 ^ j0 = 11 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 193 ^ (k - k0) * 193 ^ k0 = 193 ^ k := by rw [← pow_add]; congr 1; omega
    calc 3 ^ i * 11 ^ j * 193 ^ k
        = 3 ^ i * (11 ^ (j - j0) * 11 ^ j0) * (193 ^ (k - k0) * 193 ^ k0) := by rw [hq1_e, hq2_e]
      _ = _ := by ring
  have hd0_dvd : d0 ∣ Q0 := by
    dsimp [d0, Q0]
    exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 hi) (dvd_refl _)) (dvd_refl _)
  have hj0_le : j0 ≤ 2 := hj0_def ▸ min_le_right j 2
  have hk0_le : k0 ≤ 1 := hk0_def ▸ min_le_right k 1
  have hj0_lj : j0 ≤ j := hj0_def ▸ min_le_left j 2
  have hk0_lk : k0 ≤ k := hk0_def ▸ min_le_left k 1
  have hmQ0_dvd : m * Q0 ∣ Q := by
    have hq1_e : 11 ^ (j - j0) * 11 ^ j0 = 11 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 193 ^ (k - k0) * 193 ^ k0 = 193 ^ k := by rw [← pow_add]; congr 1; omega
    have hmQ0_eq : 11 ^ (j - j0) * 193 ^ (k - k0) * (3 ^ 2 * 11 ^ j0 * 193 ^ k0) = 3 ^ 2 * 11 ^ j * 193 ^ k := by
      calc 11 ^ (j - j0) * 193 ^ (k - k0) * (3 ^ 2 * 11 ^ j0 * 193 ^ k0)
          = 3 ^ 2 * (11 ^ (j - j0) * 11 ^ j0) * (193 ^ (k - k0) * 193 ^ k0) := by ring
        _ = 3 ^ 2 * 11 ^ j * 193 ^ k := by rw [hq1_e, hq2_e]
    change 11 ^ (j - j0) * 193 ^ (k - k0) * (3 ^ 2 * 11 ^ j0 * 193 ^ k0) ∣ 3 ^ 2 * 11 ^ A * 193 ^ B
    rw [hmQ0_eq]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 11 hj)) (Nat.pow_dvd_pow 193 hk)
  interval_cases hjj : j0 <;> interval_cases hkk : k0
  · have hQ0 : Q0 = 9 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 23353 * (m * Q0) ≤ Q := by
      have h1 : Q = (23353 * (m * Q0)) * (11 ^ (A - max j 2) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 23353 = 11 ^ (2 - 0) * 193 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 193 ^ B
            = 3 ^ 2 * (11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2)) * (193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (9 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_0_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 9) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 208075230 = 990 * (23353 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 23353 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 9) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_0_0_full
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 208075230 = 990 * (23353 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 9 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 45000 := by rw [hdeq2]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (9 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1737 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 121 * (m * Q0) ≤ Q := by
      have h1 : Q = (121 * (m * Q0)) * (11 ^ (A - max j 2) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 121 = 11 ^ (2 - 0) * 193 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 193 ^ B
            = 3 ^ 2 * (11 ^ (2 - 0) * 11 ^ (j - 0) * 11 ^ 0 * 11 ^ (A - max j 2)) * (193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1737 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_0_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1737) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 208075230 = 990 * (121 * (m * 1737)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (1737 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 121 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1737) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_0_1_full
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 208075230 = 990 * (121 * (m * 1737)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1737 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 8685000 := by rw [hdeq2]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (1737 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 99 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 2123 * (m * Q0) ≤ Q := by
      have h1 : Q = (2123 * (m * Q0)) * (11 ^ (A - max j 2) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 2123 = 11 ^ (2 - 1) * 193 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 193 ^ B
            = 3 ^ 2 * (11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2)) * (193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (99 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_1_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 99) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 208075230 = 990 * (2123 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 2123 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 99) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_1_0_full
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 208075230 = 990 * (2123 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 99 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 495000 := by rw [hdeq2]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (99 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 19107 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 11 * (m * Q0) ≤ Q := by
      have h1 : Q = (11 * (m * Q0)) * (11 ^ (A - max j 2) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 11 = 11 ^ (2 - 1) * 193 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 193 ^ B
            = 3 ^ 2 * (11 ^ (2 - 1) * 11 ^ (j - 1) * 11 ^ 1 * 11 ^ (A - max j 2)) * (193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (19107 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_1_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 19107) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 208075230 = 990 * (11 * (m * 19107)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (19107 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 11 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 19107) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_1_1_full
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 208075230 = 990 * (11 * (m * 19107)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 19107 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 95535000 := by rw [hdeq2]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (19107 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1089 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 193 * (m * Q0) ≤ Q := by
      have h1 : Q = (193 * (m * Q0)) * (11 ^ (A - max j 2) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 193 = 11 ^ (2 - 2) * 193 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 193 ^ B
            = 3 ^ 2 * (11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2)) * (193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1089 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_2_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1089) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 208075230 = 990 * (193 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 193 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1089) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_2_0_full
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 208075230 = 990 * (193 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1089 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 5445000 := by rw [hdeq2]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 210177 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1 * (m * Q0) ≤ Q := by
      have h1 : Q = (1 * (m * Q0)) * (11 ^ (A - max j 2) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2) = 11 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1 = 11 ^ (2 - 2) * 193 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 11 ^ A * 193 ^ B
            = 3 ^ 2 * (11 ^ (2 - 2) * 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - max j 2)) * (193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (210177 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_5_2_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 210177) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 208075230 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 208075230 = 990 * (1 * (m * 210177)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 5000 * d = m * (5000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 208075230 + 5000 * (m * ∑ x ∈ (210177 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 11 * (m * Q0) ≤ Q := by
        obtain ⟨t, ht⟩ := hmQ0_dvd
        have ht_gt : 1 < t := by
          by_contra hle; have ht1 : t ≤ 1 := by omega
          have : m * Q0 * t ≤ m * Q0 := by simpa using Nat.mul_le_mul_left (m * Q0) ht1
          omega
        have h1 : Q = (m * Q0) * (11 ^ (A - j) * 193 ^ (B - k)) := by
          dsimp only [Q, m, Q0]; rw [hjj, hkk]
          have hq1_eq : 11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - j) = 11 ^ A := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hq2_eq : 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - k) = 193 ^ B := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc 3 ^ 2 * 11 ^ A * 193 ^ B
              = 3 ^ 2 * (11 ^ (j - 2) * 11 ^ 2 * 11 ^ (A - j)) * (193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - k)) := by rw [hq1_eq, hq2_eq]
            _ = _ := by ring
        have hteq : t = 11 ^ (A - j) * 193 ^ (B - k) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm_pos hQ0_pos) (ht.symm.trans h1)
        have hge : 11 ≤ t := by
          rw [hteq]
          by_cases hAj : j < A
          · have ha1 : 11 ≤ 11 ^ (A - j) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ A - j by omega)
            have hb1 : 1 ≤ 193 ^ (B - k) := Nat.one_le_pow _ _ (by decide)
            calc 11 ≤ 11 := by decide
              _ = 11 * 1 := by ring
              _ ≤ 11 ^ (A - j) * 193 ^ (B - k) := Nat.mul_le_mul ha1 hb1
          · have hBk : k < B := by
              by_contra hnb
              have hAeq : A - j = 0 := by omega
              have hBeq : B - k = 0 := by omega
              rw [hteq, hAeq, hBeq] at ht_gt; simp at ht_gt
            have ha1 : 1 ≤ 11 ^ (A - j) := Nat.one_le_pow _ _ (by decide)
            have hb1 : 193 ≤ 193 ^ (B - k) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ B - k by omega)
            calc 11 ≤ 193 := by decide
              _ = 1 * 193 := by ring
              _ ≤ 11 ^ (A - j) * 193 ^ (B - k) := Nat.mul_le_mul ha1 hb1
        rw [ht]; exact le_trans (Nat.mul_le_mul_right _ hge) (by rw [mul_comm])
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 210177) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_5_2_1_full
      have h990 : m * 2288827530 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 2288827530 = 990 * (11 * (m * 210177)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 210177 := by rw [hd_eq, hd0eq, hQ0]
      calc 5000 * d = m * 1050885000 := by rw [hdeq2]; ring
        _ ≤ m * 2288827530 + 5000 * (m * ∑ x ∈ (210177 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 5000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 5000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))

private lemma gbase_11_0_0_prop :
    ∀ d0 ∈ (9 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3] 9 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_0_0_full :
    99000 ≤ 214953750 + 11000 * ∑ x ∈ (9 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (9 : ℕ).properDivisors, x = 4 := by
    have h := sum_prop_of_list [1, 3] 9 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3] : List ℕ).sum = 4 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_0_1_prop :
    ∀ d0 ∈ (1737 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (1737 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 193, 579] 1737 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (193, 1)]).prod = 1737 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (193, 1)]).prod = 2522 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_0_1_full :
    19107000 ≤ 214953750 + 11000 * ∑ x ∈ (1737 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1737 : ℕ).properDivisors, x = 785 := by
    have h := sum_prop_of_list [1, 3, 9, 193, 579] 1737 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (193, 1)]).prod = 1737 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (193, 1)]).prod = 2522 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 193, 579] : List ℕ).sum = 785 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_1_0_prop :
    ∀ d0 ∈ (45 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15] 45 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_1_0_full :
    495000 ≤ 214953750 + 11000 * ∑ x ∈ (45 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (45 : ℕ).properDivisors, x = 33 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15] 45 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15] : List ℕ).sum = 33 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_1_1_prop :
    ∀ d0 ∈ (8685 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (8685 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 45, 193, 579, 965, 1737, 2895] 8685 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (193, 1)]).prod = 8685 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (193, 1)]).prod = 15132 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_1_1_full :
    95535000 ≤ 214953750 + 11000 * ∑ x ∈ (8685 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (8685 : ℕ).properDivisors, x = 6447 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 45, 193, 579, 965, 1737, 2895] 8685 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (193, 1)]).prod = 8685 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (193, 1)]).prod = 15132 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 45, 193, 579, 965, 1737, 2895] : List ℕ).sum = 6447 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_2_0_prop :
    ∀ d0 ∈ (225 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_2_0_full :
    2475000 ≤ 214953750 + 11000 * ∑ x ∈ (225 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (225 : ℕ).properDivisors, x = 178 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75] : List ℕ).sum = 178 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_2_1_prop :
    ∀ d0 ∈ (43425 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (43425 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 193, 225, 579, 965, 1737, 2895, 4825, 8685, 14475] 43425 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (193, 1)]).prod = 43425 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (193, 1)]).prod = 78182 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_2_1_full :
    477675000 ≤ 214953750 + 11000 * ∑ x ∈ (43425 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (43425 : ℕ).properDivisors, x = 34757 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 193, 225, 579, 965, 1737, 2895, 4825, 8685, 14475] 43425 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (193, 1)]).prod = 43425 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (193, 1)]).prod = 78182 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 193, 225, 579, 965, 1737, 2895, 4825, 8685, 14475] : List ℕ).sum = 34757 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_3_0_prop :
    ∀ d0 ∈ (1125 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_3_0_full :
    12375000 ≤ 214953750 + 11000 * ∑ x ∈ (1125 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1125 : ℕ).properDivisors, x = 903 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] : List ℕ).sum = 903 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_11_3_1_prop :
    ∀ d0 ∈ (217125 : ℕ).properDivisors,
      11000 * d0 ≤ 214953750 + 11000 * ∑ x ∈ (217125 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 193, 225, 375, 579, 965, 1125, 1737, 2895, 4825, 8685, 14475, 24125, 43425, 72375] 217125 11000 214953750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (193, 1)]).prod = 217125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (193, 1)]).prod = 393432 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_11_3_1_full :
    2388375000 ≤ 1074768750 + 11000 * ∑ x ∈ (217125 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (217125 : ℕ).properDivisors, x = 176307 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 193, 225, 375, 579, 965, 1125, 1737, 2895, 4825, 8685, 14475, 24125, 43425, 72375] 217125 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (193, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (193, 1)]).prod = 217125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (193, 1)]).prod = 393432 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 125, 193, 225, 375, 579, 965, 1125, 1737, 2895, 4825, 8685, 14475, 24125, 43425, 72375] : List ℕ).sum = 176307 by decide +kernel] using h
  rw [hs]; decide

private lemma gap_Q_11 (A B : ℕ) (hA : 3 ≤ A) (hB : 1 ≤ B) :
    ∀ d ∈ (3 ^ 2 * 5 ^ A * 193 ^ B).properDivisors,
      11000 * d ≤ 990 * (3 ^ 2 * 5 ^ A * 193 ^ B) +
        11000 * ∑ x ∈ (3 ^ 2 * 5 ^ A * 193 ^ B).properDivisors.filter (· < d), x := by
  set Q := 3 ^ 2 * 5 ^ A * 193 ^ B
  have hQ_pos : 0 < Q := by dsimp [Q]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  intro d hd
  have hd_dvd : d ∣ Q := (Nat.mem_properDivisors.mp hd).1
  obtain ⟨i, j, k, hi, hj, hk, hd_fac⟩ := dvd_three_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd_dvd
  generalize hj0_def : min j 3 = j0
  generalize hk0_def : min k 1 = k0
  set m := 5 ^ (j - j0) * 193 ^ (k - k0)
  set Q0 := 3 ^ 2 * 5 ^ j0 * 193 ^ k0
  set d0 := 3 ^ i * 5 ^ j0 * 193 ^ k0
  have hm_pos : 0 < m := by dsimp [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hQ0_pos : 0 < Q0 := by dsimp [Q0]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hd_eq : d = m * d0 := by
    dsimp [m, d0]
    rw [hd_fac]
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 193 ^ (k - k0) * 193 ^ k0 = 193 ^ k := by rw [← pow_add]; congr 1; omega
    calc 3 ^ i * 5 ^ j * 193 ^ k
        = 3 ^ i * (5 ^ (j - j0) * 5 ^ j0) * (193 ^ (k - k0) * 193 ^ k0) := by rw [hq1_e, hq2_e]
      _ = _ := by ring
  have hd0_dvd : d0 ∣ Q0 := by
    dsimp [d0, Q0]
    exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 hi) (dvd_refl _)) (dvd_refl _)
  have hj0_le : j0 ≤ 3 := hj0_def ▸ min_le_right j 3
  have hk0_le : k0 ≤ 1 := hk0_def ▸ min_le_right k 1
  have hj0_lj : j0 ≤ j := hj0_def ▸ min_le_left j 3
  have hk0_lk : k0 ≤ k := hk0_def ▸ min_le_left k 1
  have hmQ0_dvd : m * Q0 ∣ Q := by
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 193 ^ (k - k0) * 193 ^ k0 = 193 ^ k := by rw [← pow_add]; congr 1; omega
    have hmQ0_eq : 5 ^ (j - j0) * 193 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 193 ^ k0) = 3 ^ 2 * 5 ^ j * 193 ^ k := by
      calc 5 ^ (j - j0) * 193 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 193 ^ k0)
          = 3 ^ 2 * (5 ^ (j - j0) * 5 ^ j0) * (193 ^ (k - k0) * 193 ^ k0) := by ring
        _ = 3 ^ 2 * 5 ^ j * 193 ^ k := by rw [hq1_e, hq2_e]
    change 5 ^ (j - j0) * 193 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 193 ^ k0) ∣ 3 ^ 2 * 5 ^ A * 193 ^ B
    rw [hmQ0_eq]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 5 hj)) (Nat.pow_dvd_pow 193 hk)
  interval_cases hjj : j0 <;> interval_cases hkk : k0
  · have hQ0 : Q0 = 9 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 24125 * (m * Q0) ≤ Q := by
      have h1 : Q = (24125 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 24125 = 5 ^ (3 - 0) * 193 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (9 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_0_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 9) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (24125 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 24125 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 9) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_0_0_full
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 214953750 = 990 * (24125 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 9 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 99000 := by rw [hdeq2]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (9 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1737 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 125 * (m * Q0) ≤ Q := by
      have h1 : Q = (125 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 125 = 5 ^ (3 - 0) * 193 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1737 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_0_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1737) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (125 * (m * 1737)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (1737 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 125 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1737) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_0_1_full
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 214953750 = 990 * (125 * (m * 1737)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1737 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 19107000 := by rw [hdeq2]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (1737 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 45 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 4825 * (m * Q0) ≤ Q := by
      have h1 : Q = (4825 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 4825 = 5 ^ (3 - 1) * 193 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (45 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_1_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 45) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (4825 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 4825 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 45) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_1_0_full
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 214953750 = 990 * (4825 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 45 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 495000 := by rw [hdeq2]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (45 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 8685 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 25 * (m * Q0) ≤ Q := by
      have h1 : Q = (25 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 25 = 5 ^ (3 - 1) * 193 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (8685 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_1_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 8685) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (25 * (m * 8685)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (8685 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 25 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 8685) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_1_1_full
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 214953750 = 990 * (25 * (m * 8685)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 8685 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 95535000 := by rw [hdeq2]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (8685 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 225 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 965 * (m * Q0) ≤ Q := by
      have h1 : Q = (965 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 965 = 5 ^ (3 - 2) * 193 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (225 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_2_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 225) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (965 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 965 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 225) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_2_0_full
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 214953750 = 990 * (965 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 225 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 2475000 := by rw [hdeq2]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (225 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 43425 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 5 * (m * Q0) ≤ Q := by
      have h1 : Q = (5 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 5 = 5 ^ (3 - 2) * 193 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (43425 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_2_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 43425) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (5 * (m * 43425)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (43425 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 43425) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_2_1_full
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 214953750 = 990 * (5 * (m * 43425)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 43425 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 477675000 := by rw [hdeq2]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (43425 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1125 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 193 * (m * Q0) ≤ Q := by
      have h1 : Q = (193 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 193 = 5 ^ (3 - 3) * 193 ^ (1 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (193 ^ (1 - 0) * 193 ^ (k - 0) * 193 ^ 0 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1125 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_3_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1125) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (193 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 193 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1125) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_3_0_full
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 214953750 = 990 * (193 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1125 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 12375000 := by rw [hdeq2]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 217125 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1 * (m * Q0) ≤ Q := by
      have h1 : Q = (1 * (m * Q0)) * (5 ^ (A - max j 3) * 193 ^ (B - max k 1)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1) = 193 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1 = 5 ^ (3 - 3) * 193 ^ (1 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 193 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (193 ^ (1 - 1) * 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - max k 1)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (217125 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_11_3_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 217125) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 214953750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 214953750 = 990 * (1 * (m * 217125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 11000 * d = m * (11000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 214953750 + 11000 * (m * ∑ x ∈ (217125 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := by
        obtain ⟨t, ht⟩ := hmQ0_dvd
        have ht_gt : 1 < t := by
          by_contra hle; have ht1 : t ≤ 1 := by omega
          have : m * Q0 * t ≤ m * Q0 := by simpa using Nat.mul_le_mul_left (m * Q0) ht1
          omega
        have h1 : Q = (m * Q0) * (5 ^ (A - j) * 193 ^ (B - k)) := by
          dsimp only [Q, m, Q0]; rw [hjj, hkk]
          have hq1_eq : 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j) = 5 ^ A := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hq2_eq : 193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - k) = 193 ^ B := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc 3 ^ 2 * 5 ^ A * 193 ^ B
              = 3 ^ 2 * (5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j)) * (193 ^ (k - 1) * 193 ^ 1 * 193 ^ (B - k)) := by rw [hq1_eq, hq2_eq]
            _ = _ := by ring
        have hteq : t = 5 ^ (A - j) * 193 ^ (B - k) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm_pos hQ0_pos) (ht.symm.trans h1)
        have hge : 5 ≤ t := by
          rw [hteq]
          by_cases hAj : j < A
          · have ha1 : 5 ≤ 5 ^ (A - j) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ A - j by omega)
            have hb1 : 1 ≤ 193 ^ (B - k) := Nat.one_le_pow _ _ (by decide)
            calc 5 ≤ 5 := by decide
              _ = 5 * 1 := by ring
              _ ≤ 5 ^ (A - j) * 193 ^ (B - k) := Nat.mul_le_mul ha1 hb1
          · have hBk : k < B := by
              by_contra hnb
              have hAeq : A - j = 0 := by omega
              have hBeq : B - k = 0 := by omega
              rw [hteq, hAeq, hBeq] at ht_gt; simp at ht_gt
            have ha1 : 1 ≤ 5 ^ (A - j) := Nat.one_le_pow _ _ (by decide)
            have hb1 : 193 ≤ 193 ^ (B - k) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ B - k by omega)
            calc 5 ≤ 193 := by decide
              _ = 1 * 193 := by ring
              _ ≤ 5 ^ (A - j) * 193 ^ (B - k) := Nat.mul_le_mul ha1 hb1
        rw [ht]; exact le_trans (Nat.mul_le_mul_right _ hge) (by rw [mul_comm])
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 217125) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_11_3_1_full
      have h990 : m * 1074768750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 1074768750 = 990 * (5 * (m * 217125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 217125 := by rw [hd_eq, hd0eq, hQ0]
      calc 11000 * d = m * 2388375000 := by rw [hdeq2]; ring
        _ ≤ m * 1074768750 + 11000 * (m * ∑ x ∈ (217125 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 11000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 11000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))

private lemma gbase_193_0_0_prop :
    ∀ d0 ∈ (9 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3] 9 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_0_0_full :
    1737000 ≤ 134763750 + 193000 * ∑ x ∈ (9 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (9 : ℕ).properDivisors, x = 4 := by
    have h := sum_prop_of_list [1, 3] 9 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2)] (by intro x hx; simp at hx; rcases hx with rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2)]).prod = 9 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2)]).prod = 13 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3] : List ℕ).sum = 4 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_0_1_prop :
    ∀ d0 ∈ (99 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33] 99 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_0_1_full :
    19107000 ≤ 134763750 + 193000 * ∑ x ∈ (99 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (99 : ℕ).properDivisors, x = 57 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33] 99 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 1)]).prod = 99 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 1)]).prod = 156 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33] : List ℕ).sum = 57 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_0_2_prop :
    ∀ d0 ∈ (1089 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_0_2_full :
    210177000 ≤ 134763750 + 193000 * ∑ x ∈ (1089 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1089 : ℕ).properDivisors, x = 640 := by
    have h := sum_prop_of_list [1, 3, 9, 11, 33, 99, 121, 363] 1089 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (11, 2)]).prod = 1089 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (11, 2)]).prod = 1729 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 9, 11, 33, 99, 121, 363] : List ℕ).sum = 640 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_1_0_prop :
    ∀ d0 ∈ (45 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15] 45 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_1_0_full :
    8685000 ≤ 134763750 + 193000 * ∑ x ∈ (45 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (45 : ℕ).properDivisors, x = 33 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15] 45 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1)]).prod = 45 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1)]).prod = 78 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15] : List ℕ).sum = 33 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_1_1_prop :
    ∀ d0 ∈ (495 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (495 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165] 495 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 1)]).prod = 495 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 1)]).prod = 936 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_1_1_full :
    95535000 ≤ 134763750 + 193000 * ∑ x ∈ (495 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (495 : ℕ).properDivisors, x = 441 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165] 495 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 1)]).prod = 495 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 1)]).prod = 936 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165] : List ℕ).sum = 441 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_1_2_prop :
    ∀ d0 ∈ (5445 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (5445 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 121, 165, 363, 495, 605, 1089, 1815] 5445 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 2)]).prod = 5445 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 2)]).prod = 10374 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_1_2_full :
    1050885000 ≤ 134763750 + 193000 * ∑ x ∈ (5445 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (5445 : ℕ).properDivisors, x = 4929 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 121, 165, 363, 495, 605, 1089, 1815] 5445 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 1), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (11, 2)]).prod = 5445 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 1), (11, 2)]).prod = 10374 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 121, 165, 363, 495, 605, 1089, 1815] : List ℕ).sum = 4929 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_2_0_prop :
    ∀ d0 ∈ (225 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_2_0_full :
    43425000 ≤ 134763750 + 193000 * ∑ x ∈ (225 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (225 : ℕ).properDivisors, x = 178 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75] 225 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2)]).prod = 225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2)]).prod = 403 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75] : List ℕ).sum = 178 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_2_1_prop :
    ∀ d0 ∈ (2475 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (2475 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825] 2475 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 1)]).prod = 2475 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 1)]).prod = 4836 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_2_1_full :
    477675000 ≤ 134763750 + 193000 * ∑ x ∈ (2475 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (2475 : ℕ).properDivisors, x = 2361 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825] 2475 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 1)]).prod = 2475 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 1)]).prod = 4836 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825] : List ℕ).sum = 2361 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_2_2_prop :
    ∀ d0 ∈ (27225 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (27225 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075] 27225 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 2)]).prod = 27225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 2)]).prod = 53599 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_2_2_full :
    5254425000 ≤ 134763750 + 2919125000 + 193000 * ∑ x ∈ (27225 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (27225 : ℕ).properDivisors, x = 26374 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075] 27225 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 2), (11, 2)]).prod = 27225 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 2), (11, 2)]).prod = 53599 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075] : List ℕ).sum = 26374 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_3_0_prop :
    ∀ d0 ∈ (1125 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_3_0_full :
    217125000 ≤ 134763750 + 193000 * ∑ x ∈ (1125 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (1125 : ℕ).properDivisors, x = 903 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] 1125 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3)] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3)]).prod = 1125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3)]).prod = 2028 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 15, 25, 45, 75, 125, 225, 375] : List ℕ).sum = 903 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_3_1_prop :
    ∀ d0 ∈ (12375 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (12375 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 125, 165, 225, 275, 375, 495, 825, 1125, 1375, 2475, 4125] 12375 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 1)]).prod = 12375 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 1)]).prod = 24336 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_3_1_full :
    2388375000 ≤ 134763750 + 193000 * ∑ x ∈ (12375 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (12375 : ℕ).properDivisors, x = 11961 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 125, 165, 225, 275, 375, 495, 825, 1125, 1375, 2475, 4125] 12375 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 1)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 1)]).prod = 12375 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 1)]).prod = 24336 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 125, 165, 225, 275, 375, 495, 825, 1125, 1375, 2475, 4125] : List ℕ).sum = 11961 by decide +kernel] using h
  rw [hs]; decide

private lemma gbase_193_3_2_prop :
    ∀ d0 ∈ (136125 : ℕ).properDivisors,
      193000 * d0 ≤ 134763750 + 193000 * ∑ x ∈ (136125 : ℕ).properDivisors.filter (· < d0), x :=
  gap_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 165, 225, 275, 363, 375, 495, 605, 825, 1089, 1125, 1375, 1815, 2475, 3025, 4125, 5445, 9075, 12375, 15125, 27225, 45375] 136125 193000 134763750 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 2)]).prod = 136125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 2)]).prod = 269724 := by decide
    rw [hp, hs] at heq; rw [heq]; decide) (by decide +kernel)

private lemma gbase_193_3_2_full :
    26272125000 ≤ 673818750 + 193000 * ∑ x ∈ (136125 : ℕ).properDivisors, x := by
  have hs : ∑ x ∈ (136125 : ℕ).properDivisors, x = 133599 := by
    have h := sum_prop_of_list [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 165, 225, 275, 363, 375, 495, 605, 825, 1089, 1125, 1375, 1815, 2475, 3025, 4125, 5445, 9075, 12375, 15125, 27225, 45375] 136125 (by decide) (by decide +kernel) (by decide +kernel) (by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 2)] (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by simp)
    have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 2)]).prod = 136125 := by decide
    have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 2)]).prod = 269724 := by decide
    rw [hp, hs] at heq; rw [heq]; decide)
    simpa [show ([1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 121, 125, 165, 225, 275, 363, 375, 495, 605, 825, 1089, 1125, 1375, 1815, 2475, 3025, 4125, 5445, 9075, 12375, 15125, 27225, 45375] : List ℕ).sum = 133599 by decide +kernel] using h
  rw [hs]; decide

private lemma gap_Q_193 (A B : ℕ) (hA : 3 ≤ A) (hB : 2 ≤ B) :
    ∀ d ∈ (3 ^ 2 * 5 ^ A * 11 ^ B).properDivisors,
      193000 * d ≤ 990 * (3 ^ 2 * 5 ^ A * 11 ^ B) +
        193000 * ∑ x ∈ (3 ^ 2 * 5 ^ A * 11 ^ B).properDivisors.filter (· < d), x := by
  set Q := 3 ^ 2 * 5 ^ A * 11 ^ B
  have hQ_pos : 0 < Q := by dsimp [Q]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  intro d hd
  have hd_dvd : d ∣ Q := (Nat.mem_properDivisors.mp hd).1
  obtain ⟨i, j, k, hi, hj, hk, hd_fac⟩ := dvd_three_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd_dvd
  generalize hj0_def : min j 3 = j0
  generalize hk0_def : min k 2 = k0
  set m := 5 ^ (j - j0) * 11 ^ (k - k0)
  set Q0 := 3 ^ 2 * 5 ^ j0 * 11 ^ k0
  set d0 := 3 ^ i * 5 ^ j0 * 11 ^ k0
  have hm_pos : 0 < m := by dsimp [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hQ0_pos : 0 < Q0 := by dsimp [Q0]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hd_eq : d = m * d0 := by
    dsimp [m, d0]
    rw [hd_fac]
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 11 ^ (k - k0) * 11 ^ k0 = 11 ^ k := by rw [← pow_add]; congr 1; omega
    calc 3 ^ i * 5 ^ j * 11 ^ k
        = 3 ^ i * (5 ^ (j - j0) * 5 ^ j0) * (11 ^ (k - k0) * 11 ^ k0) := by rw [hq1_e, hq2_e]
      _ = _ := by ring
  have hd0_dvd : d0 ∣ Q0 := by
    dsimp [d0, Q0]
    exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 hi) (dvd_refl _)) (dvd_refl _)
  have hj0_le : j0 ≤ 3 := hj0_def ▸ min_le_right j 3
  have hk0_le : k0 ≤ 2 := hk0_def ▸ min_le_right k 2
  have hj0_lj : j0 ≤ j := hj0_def ▸ min_le_left j 3
  have hk0_lk : k0 ≤ k := hk0_def ▸ min_le_left k 2
  have hmQ0_dvd : m * Q0 ∣ Q := by
    have hq1_e : 5 ^ (j - j0) * 5 ^ j0 = 5 ^ j := by rw [← pow_add]; congr 1; omega
    have hq2_e : 11 ^ (k - k0) * 11 ^ k0 = 11 ^ k := by rw [← pow_add]; congr 1; omega
    have hmQ0_eq : 5 ^ (j - j0) * 11 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 11 ^ k0) = 3 ^ 2 * 5 ^ j * 11 ^ k := by
      calc 5 ^ (j - j0) * 11 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 11 ^ k0)
          = 3 ^ 2 * (5 ^ (j - j0) * 5 ^ j0) * (11 ^ (k - k0) * 11 ^ k0) := by ring
        _ = 3 ^ 2 * 5 ^ j * 11 ^ k := by rw [hq1_e, hq2_e]
    change 5 ^ (j - j0) * 11 ^ (k - k0) * (3 ^ 2 * 5 ^ j0 * 11 ^ k0) ∣ 3 ^ 2 * 5 ^ A * 11 ^ B
    rw [hmQ0_eq]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 5 hj)) (Nat.pow_dvd_pow 11 hk)
  interval_cases hjj : j0 <;> interval_cases hkk : k0
  · have hQ0 : Q0 = 9 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 15125 * (m * Q0) ≤ Q := by
      have h1 : Q = (15125 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 15125 = 5 ^ (3 - 0) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (9 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_0_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 9) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (15125 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (9 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 15125 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 9) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_0_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (15125 * (m * 9)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 9 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 1737000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (9 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 99 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1375 * (m * Q0) ≤ Q := by
      have h1 : Q = (1375 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1375 = 5 ^ (3 - 0) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (99 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_0_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 99) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (1375 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (99 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 1375 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 99) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_0_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (1375 * (m * 99)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 99 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 19107000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (99 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 1089 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 125 * (m * Q0) ≤ Q := by
      have h1 : Q = (125 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 125 = 5 ^ (3 - 0) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 0) * 5 ^ (j - 0) * 5 ^ 0 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1089 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_0_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1089) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (125 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 125 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1089) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_0_2_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (125 * (m * 1089)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1089 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 210177000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (1089 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 45 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 3025 * (m * Q0) ≤ Q := by
      have h1 : Q = (3025 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 3025 = 5 ^ (3 - 1) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (45 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_1_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 45) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (3025 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (45 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 3025 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 45) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_1_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (3025 * (m * 45)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 45 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 8685000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (45 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 495 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 275 * (m * Q0) ≤ Q := by
      have h1 : Q = (275 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 275 = 5 ^ (3 - 1) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (495 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_1_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 495) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (275 * (m * 495)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (495 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 275 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 495) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_1_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (275 * (m * 495)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 495 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 95535000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (495 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 5445 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 25 * (m * Q0) ≤ Q := by
      have h1 : Q = (25 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 25 = 5 ^ (3 - 1) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 1) * 5 ^ (j - 1) * 5 ^ 1 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (5445 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_1_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 5445) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (25 * (m * 5445)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (5445 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 25 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 5445) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_1_2_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (25 * (m * 5445)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 5445 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 1050885000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (5445 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 225 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 605 * (m * Q0) ≤ Q := by
      have h1 : Q = (605 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 605 = 5 ^ (3 - 2) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (225 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_2_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 225) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (605 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (225 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 605 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 225) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_2_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (605 * (m * 225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 225 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 43425000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (225 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 2475 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 55 * (m * Q0) ≤ Q := by
      have h1 : Q = (55 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 55 = 5 ^ (3 - 2) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (2475 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_2_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 2475) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (55 * (m * 2475)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (2475 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 55 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 2475) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_2_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (55 * (m * 2475)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 2475 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 477675000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (2475 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 27225 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 5 * (m * Q0) ≤ Q := by
      have h1 : Q = (5 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 5 = 5 ^ (3 - 2) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 2) * 5 ^ (j - 2) * 5 ^ 2 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (27225 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_2_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 27225) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (5 * (m * 27225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (27225 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 27225) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hj_eq2 : j = 2 := by omega
      have hm15125_dvd : m * 15125 ∣ Q := by
        dsimp only [Q, m]; rw [hjj, hkk, hj_eq2]
        have h5 : 5 ^ (2 - 2) * 5 ^ 3 = 5 ^ 3 := by decide
        have h11 : 11 ^ (k - 2) * 11 ^ 2 = 11 ^ k := by rw [← pow_add]; congr 1; omega
        have heq1 : 5 ^ (2 - 2) * 11 ^ (k - 2) * 15125 = 5 ^ 3 * 11 ^ k := by
          have : 15125 = 5 ^ 3 * 11 ^ 2 := by decide
          rw [this]
          calc 5 ^ (2 - 2) * 11 ^ (k - 2) * (5 ^ 3 * 11 ^ 2)
              = (5 ^ (2 - 2) * 5 ^ 3) * (11 ^ (k - 2) * 11 ^ 2) := by ring
            _ = 5 ^ 3 * 11 ^ k := by rw [h5, h11]
        rw [heq1]
        exact mul_dvd_mul (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 hA) (3 ^ 2)) (Nat.pow_dvd_pow 11 hk)
      have hm15125_mem : m * 15125 ∈ Q.properDivisors.filter (· < d) := by
        rw [Finset.mem_filter, Nat.mem_properDivisors]
        have hlt1 : m * 15125 < d := by
          rw [hd_eq, hd0eq, hQ0]; exact Nat.mul_lt_mul_of_pos_left (by decide) hm_pos
        exact ⟨⟨hm15125_dvd, lt_trans hlt1 (Nat.mem_properDivisors.mp hd).2⟩, hlt1⟩
      have hm15125_not : m * 15125 ∉ (27225 : ℕ).properDivisors.image (m * ·) := by
        intro hmem
        obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
        have hx15125 : x = 15125 := Nat.eq_of_mul_eq_mul_left hm_pos hxeq
        rw [hx15125, Nat.mem_properDivisors] at hx
        exact absurd hx.1 (by decide)
      have hsub_ext : insert (m * 15125) ((27225 : ℕ).properDivisors.image (m * ·)) ⊆ Q.properDivisors.filter (· < d) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · exact hm15125_mem
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy2
          rw [Finset.mem_filter, Nat.mem_properDivisors]
          have hxp := Nat.mem_properDivisors.mp hx
          have hlt2 : m * x < d := by rw [hd_eq, hd0eq, hQ0]; exact Nat.mul_lt_mul_of_pos_left hxp.2 hm_pos
          exact ⟨⟨dvd_trans (mul_dvd_mul_left m hxp.1) (hQ0 ▸ hmQ0_dvd), lt_trans hlt2 (Nat.mem_properDivisors.mp hd).2⟩, hlt2⟩
      have hprev_ext : m * 15125 + m * ∑ x ∈ (27225 : ℕ).properDivisors, x ≤ ∑ x ∈ Q.properDivisors.filter (· < d), x := by
        have hsum_ins := Finset.sum_insert (f := fun y : ℕ => y) hm15125_not
        have hsum_im : ∑ y ∈ (27225 : ℕ).properDivisors.image (m * ·), y = m * ∑ x ∈ (27225 : ℕ).properDivisors, x := by
          rw [Finset.sum_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hm_pos h), Finset.mul_sum]
        have hle := Finset.sum_le_sum_of_subset (f := fun y : ℕ => y) hsub_ext
        rw [hsum_ins, hsum_im] at hle; exact hle
      have hm1 := Nat.mul_le_mul_left m gbase_193_2_2_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (5 * (m * 27225)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 27225 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 5254425000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * 15125 + m * ∑ x ∈ (27225 : ℕ).properDivisors, x) := by
          have := hm1; ring_nf at this ⊢; exact this
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev_ext)
  · have hQ0 : Q0 = 1125 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 121 * (m * Q0) ≤ Q := by
      have h1 : Q = (121 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 121 = 5 ^ (3 - 3) * 11 ^ (2 - 0) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (11 ^ (2 - 0) * 11 ^ (k - 0) * 11 ^ 0 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (1125 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_3_0_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 1125) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (121 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 121 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 1125) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_3_0_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (121 * (m * 1125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 1125 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 217125000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (1125 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 12375 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 11 * (m * Q0) ≤ Q := by
      have h1 : Q = (11 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 11 = 5 ^ (3 - 3) * 11 ^ (2 - 1) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (11 ^ (2 - 1) * 11 ^ (k - 1) * 11 ^ 1 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (12375 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_3_1_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 12375) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (11 * (m * 12375)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (12375 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 11 * (m * Q0) ≤ Q := hdiv_le
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 12375) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_3_1_full
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 134763750 = 990 * (11 * (m * 12375)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 12375 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 2388375000 := by rw [hdeq2]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (12375 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))
  · have hQ0 : Q0 = 136125 := by dsimp only [Q0]; rw [hjj, hkk]; norm_num
    have hdiv_le : 1 * (m * Q0) ≤ Q := by
      have h1 : Q = (1 * (m * Q0)) * (5 ^ (A - max j 3) * 11 ^ (B - max k 2)) := by
        dsimp only [Q, m, Q0]; rw [hjj, hkk]
        have hq1p : 5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3) = 5 ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hq2p : 11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2) = 11 ^ B := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hdv : 1 = 5 ^ (3 - 3) * 11 ^ (2 - 2) := by norm_num
        rw [hdv]
        calc 3 ^ 2 * 5 ^ A * 11 ^ B
            = 3 ^ 2 * (5 ^ (3 - 3) * 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - max j 3)) * (11 ^ (2 - 2) * 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - max k 2)) := by rw [hq1p, hq2p]
          _ = _ := by ring
      exact Nat.le_of_dvd hQ_pos ⟨_, h1⟩
    by_cases hd0lt : d0 < Q0
    · have hd0p : d0 ∈ (136125 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨hQ0 ▸ hd0_dvd, hQ0 ▸ hd0lt⟩
      have hb := gbase_193_3_2_prop d0 hd0p
      have hprev := prev_sum_mul_ge (m := m) (Q := 136125) (N := Q) (d0 := d0) hm_pos hQ_pos (hQ0 ▸ hd0_dvd) (hQ0 ▸ hmQ0_dvd)
      have hm1 := Nat.mul_le_mul_left m hb
      have h990 : m * 134763750 ≤ 990 * Q := by
        have := hdiv_le; rw [hQ0] at this
        calc m * 134763750 = 990 * (1 * (m * 136125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      calc 193000 * d = m * (193000 * d0) := by rw [hd_eq]; ring
        _ ≤ m * 134763750 + 193000 * (m * ∑ x ∈ (136125 : ℕ).properDivisors.filter (· < d0), x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          rw [hd_eq]; exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 hprev)
    · have hd0eq : d0 = Q0 := le_antisymm (Nat.le_of_dvd hQ0_pos hd0_dvd) (by omega)
      have hmQ0_lt : m * Q0 < Q := by rw [← hd0eq, ← hd_eq]; exact (Nat.mem_properDivisors.mp hd).2
      have hdiv_full : 5 * (m * Q0) ≤ Q := by
        obtain ⟨t, ht⟩ := hmQ0_dvd
        have ht_gt : 1 < t := by
          by_contra hle; have ht1 : t ≤ 1 := by omega
          have : m * Q0 * t ≤ m * Q0 := by simpa using Nat.mul_le_mul_left (m * Q0) ht1
          omega
        have h1 : Q = (m * Q0) * (5 ^ (A - j) * 11 ^ (B - k)) := by
          dsimp only [Q, m, Q0]; rw [hjj, hkk]
          have hq1_eq : 5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j) = 5 ^ A := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hq2_eq : 11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - k) = 11 ^ B := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc 3 ^ 2 * 5 ^ A * 11 ^ B
              = 3 ^ 2 * (5 ^ (j - 3) * 5 ^ 3 * 5 ^ (A - j)) * (11 ^ (k - 2) * 11 ^ 2 * 11 ^ (B - k)) := by rw [hq1_eq, hq2_eq]
            _ = _ := by ring
        have hteq : t = 5 ^ (A - j) * 11 ^ (B - k) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm_pos hQ0_pos) (ht.symm.trans h1)
        have hge : 5 ≤ t := by
          rw [hteq]
          by_cases hAj : j < A
          · have ha1 : 5 ≤ 5 ^ (A - j) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ A - j by omega)
            have hb1 : 1 ≤ 11 ^ (B - k) := Nat.one_le_pow _ _ (by decide)
            calc 5 ≤ 5 := by decide
              _ = 5 * 1 := by ring
              _ ≤ 5 ^ (A - j) * 11 ^ (B - k) := Nat.mul_le_mul ha1 hb1
          · have hBk : k < B := by
              by_contra hnb
              have hAeq : A - j = 0 := by omega
              have hBeq : B - k = 0 := by omega
              rw [hteq, hAeq, hBeq] at ht_gt; simp at ht_gt
            have ha1 : 1 ≤ 5 ^ (A - j) := Nat.one_le_pow _ _ (by decide)
            have hb1 : 11 ≤ 11 ^ (B - k) := by simpa using Nat.pow_le_pow_right (by decide) (show 1 ≤ B - k by omega)
            calc 5 ≤ 11 := by decide
              _ = 1 * 11 := by ring
              _ ≤ 5 ^ (A - j) * 11 ^ (B - k) := Nat.mul_le_mul ha1 hb1
        rw [ht]; exact le_trans (Nat.mul_le_mul_right _ hge) (by rw [mul_comm])
      have hprev := prev_sum_mul_ge_all (m := m) (Q := 136125) (N := Q) hm_pos (hQ0 ▸ hmQ0_dvd) (hQ0 ▸ hmQ0_lt)
      have hm1 := Nat.mul_le_mul_left m gbase_193_3_2_full
      have h990 : m * 673818750 ≤ 990 * Q := by
        have := hdiv_full; rw [hQ0] at this
        calc m * 673818750 = 990 * (5 * (m * 136125)) := by ring
          _ ≤ 990 * Q := Nat.mul_le_mul_left 990 this
      have hdeq2 : d = m * 136125 := by rw [hd_eq, hd0eq, hQ0]
      calc 193000 * d = m * 26272125000 := by rw [hdeq2]; ring
        _ ≤ m * 673818750 + 193000 * (m * ∑ x ∈ (136125 : ℕ).properDivisors, x) := by linarith
        _ ≤ 990 * Q + 193000 * ∑ x ∈ Q.properDivisors.filter (· < d), x := by
          exact Nat.add_le_add h990 (Nat.mul_le_mul_left 193000 (by have hpr := hprev; rw [← hdeq2] at hpr; exact hpr))

private def Good24 (M : ℕ) : Prop :=
  26272125 ≤ M ∧
  Covered M.properDivisors 24 (∑ d ∈ M.properDivisors, d - 24) ∧
  991 * M ≤ 1000 * (∑ d ∈ M.properDivisors, d)

private lemma insert_finset_sorted {D : Finset ℕ} {lo hi : ℕ} (S : Finset ℕ)
    (hdisj : Disjoint D S) (hcov : Covered D lo hi)
    (hstep : ∀ v ∈ S, lo + v ≤ hi + (∑ x ∈ S.filter (· < v), x) + 1) :
    Covered (D ∪ S) lo (hi + ∑ x ∈ S, x) := by
  induction hn : S.card generalizing D hi S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS; simpa using hcov
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let v := S.min' hne
    have hv : v ∈ S := Finset.min'_mem S hne
    have hmin : ∀ x ∈ S, v ≤ x := fun x hx => Finset.min'_le S x hx
    have hfilt_v : S.filter (· < v) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      exact hmin x
    have hv_step : lo + v ≤ hi + 1 := by
      have := hstep v hv; rw [hfilt_v] at this; simpa using this
    have hv_notD : v ∉ D := fun hmem => Finset.disjoint_left.mp hdisj hmem hv
    have hcov1 : Covered (insert v D) lo (hi + v) := subsetSumIntervalInsert hv_notD hcov hv_step
    let S' := S.erase v
    have hcard : S'.card = k := by
      change (S.erase v).card = k; rw [Finset.card_erase_of_mem hv, hn]; simp
    have hdisj' : Disjoint (insert v D) S' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxv : x ≠ v := (Finset.mem_erase.mp hx2).1
      have hxS : x ∈ S := (Finset.mem_erase.mp hx2).2
      rcases Finset.mem_insert.mp hx1 with rfl | hxD
      · exact hxv rfl
      · exact Finset.disjoint_left.mp hdisj hxD hxS
    have hstep' : ∀ w ∈ S', lo + w ≤ (hi + v) + (∑ x ∈ S'.filter (· < w), x) + 1 := by
      intro w hw
      have hwv : v < w := lt_of_le_of_ne (hmin w (Finset.mem_erase.mp hw).2) (Finset.mem_erase.mp hw).1.symm
      have hsum_split : ∑ x ∈ S.filter (· < w), x = v + ∑ x ∈ S'.filter (· < w), x := by
        have heq : S.filter (· < w) = insert v (S'.filter (· < w)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, S']
          constructor
          · rintro ⟨hxS, hxw⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨⟨hxv, hxS⟩, hxw⟩
          · rintro (rfl | ⟨⟨_, hxS⟩, hxw⟩)
            · exact ⟨hv, hwv⟩
            · exact ⟨hxS, hxw⟩
        have hvn : v ∉ S'.filter (· < w) := by simp [S']
        rw [heq, Finset.sum_insert hvn]
      have hw_orig := hstep w (Finset.mem_erase.mp hw).2
      rw [hsum_split] at hw_orig; omega
    have hres := ih S' hdisj' hcov1 hstep' hcard
    have hunion : insert v D ∪ S' = D ∪ S := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, S']
      constructor
      · rintro ((rfl | hxD) | ⟨_, hxS⟩)
        · exact Or.inr hv
        · exact Or.inl hxD
        · exact Or.inr hxS
      · rintro (hxD | hxS)
        · exact Or.inl (Or.inr hxD)
        · by_cases hxv : x = v
          · exact Or.inl (Or.inl hxv)
          · exact Or.inr ⟨hxv, hxS⟩
    have hsum_all : (hi + v) + ∑ x ∈ S', x = hi + ∑ x ∈ S, x := by
      have := Finset.add_sum_erase S id hv
      change v + ∑ x ∈ S', x = ∑ x ∈ S, x at this
      omega
    rw [hunion, hsum_all] at hres
    exact hres

private lemma good24_mul_prime {p e Q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hcop : p.Coprime Q) (hQ_pos : 0 < Q)
    (hG : Good24 (p ^ e * Q))
    (hgap : ∀ d ∈ Q.properDivisors, 1000 * p * d ≤ 990 * Q + 1000 * p * ∑ x ∈ Q.properDivisors.filter (· < d), x) :
    Good24 (p ^ (e + 1) * Q) := by
  set M := p ^ e * Q
  set M' := p ^ (e + 1) * Q
  have hM_eq : M' = M * p := by dsimp [M, M']; ring
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) hG.1
  have hM'_pos : 0 < M' := Nat.mul_pos (Nat.pow_pos hp.pos) hQ_pos
  have hM_ge : 26272125 ≤ M' := le_trans hG.1 (by nlinarith)
  have hp_pos : 0 < p := hp.pos
  have hpe1_pos : 0 < p ^ (e + 1) := Nat.pow_pos hp_pos
  let S_new := Q.properDivisors.image (p ^ (e + 1) * ·)
  have hpart : M'.properDivisors = (M.properDivisors ∪ S_new) ∪ {M} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_properDivisors, Finset.mem_image, S_new]
    constructor
    · rintro ⟨hx_dvd, hx_lt⟩
      obtain ⟨i, hi, d', hd', rfl⟩ := dvd_prime_pow_mul hp hcop hx_dvd
      by_cases hi_le : i ≤ e
      · have hdvdM : p ^ i * d' ∣ M := mul_dvd_mul (Nat.pow_dvd_pow p hi_le) hd'
        have hleM : p ^ i * d' ≤ M := Nat.le_of_dvd hM_pos hdvdM
        by_cases hltM : p ^ i * d' < M
        · exact Or.inl (Or.inl ⟨hdvdM, hltM⟩)
        · exact Or.inr (le_antisymm hleM (by omega))
      · have hi_eq : i = e + 1 := by omega
        subst hi_eq
        have hd'_lt : d' < Q := by
          by_contra hnb
          have : d' = Q := le_antisymm (Nat.le_of_dvd hQ_pos hd') (by omega)
          subst this; omega
        exact Or.inl (Or.inr ⟨d', ⟨hd', hd'_lt⟩, rfl⟩)
    · rintro ((⟨h1, h2⟩ | ⟨d', ⟨hd1, hd2⟩, rfl⟩) | rfl)
      · exact ⟨dvd_trans h1 (by rw [hM_eq]; exact dvd_mul_right M p), lt_of_lt_of_le h2 (by nlinarith)⟩
      · exact ⟨mul_dvd_mul_left _ hd1, Nat.mul_lt_mul_of_pos_left hd2 hpe1_pos⟩
      · exact ⟨by rw [hM_eq]; exact dvd_mul_right M p, by nlinarith⟩
  have hdisj1 : Disjoint M.properDivisors S_new := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hx2
    have hxM : p ^ (e + 1) * d' ∣ p ^ e * Q := (Nat.mem_properDivisors.mp hx1).1
    have hd'_pos : 0 < d' := Nat.pos_of_mem_properDivisors hd'
    have hpe1_dvd : p ^ (e + 1) ∣ p ^ e * Q := dvd_trans (dvd_mul_right _ _) hxM
    have hp_dvd_Q : p ∣ Q := by
      have : p ^ e * p ∣ p ^ e * Q := by simpa [pow_succ] using hpe1_dvd
      exact (mul_dvd_mul_iff_left (Nat.pow_pos hp_pos).ne').mp this
    have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd_Q)
    omega
  have hM_not_in : M ∉ M.properDivisors ∪ S_new := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Nat.self_notMem_properDivisors h1
    · obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp h2
      have hpe1_dvd : p ^ (e + 1) ∣ p ^ e * Q := by rw [show p ^ e * Q = M from rfl, ← heq]; exact dvd_mul_right (p ^ (e + 1)) d'
      have hp_dvd_Q : p ∣ Q := by
        have : p ^ e * p ∣ p ^ e * Q := by simpa [pow_succ] using hpe1_dvd
        exact (mul_dvd_mul_iff_left (Nat.pow_pos hp_pos).ne').mp this
      have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd_Q)
      omega
  set HM := ∑ d ∈ M.properDivisors, d
  have hstep1 : ∀ v ∈ S_new, 24 + v ≤ (HM - 24) + (∑ x ∈ S_new.filter (· < v), x) + 1 := by
    intro v hv
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hv
    have hg := hgap d' hd'
    have hfilt_eq : S_new.filter (· < p ^ (e + 1) * d') = (Q.properDivisors.filter (· < d')).image (p ^ (e + 1) * ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, S_new]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
        exact ⟨a, ⟨ha, (Nat.mul_lt_mul_left hpe1_pos).mp hlt⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, Nat.mul_lt_mul_of_pos_left hlt hpe1_pos⟩
    have hsum_f : ∑ x ∈ S_new.filter (· < p ^ (e + 1) * d'), x = p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x := by
      rw [hfilt_eq, Finset.sum_image]
      · exact (Finset.mul_sum ..).symm
      · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hpe1_pos h
    have hmul_g := Nat.mul_le_mul_left (p ^ e) hg
    have hpe1_Q : p ^ e * (990 * Q) = 990 * M := by dsimp [M]; ring
    have hpe1_d : p ^ e * (1000 * p * d') = 1000 * (p ^ (e + 1) * d') := by ring
    have hpe1_s : p ^ e * (1000 * p * ∑ x ∈ Q.properDivisors.filter (· < d'), x) = 1000 * (p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := by ring
    have h994 := hG.2.2
    have hM_big : 26272125 ≤ M := hG.1
    have h1000 : 1000 * (p ^ (e + 1) * d') ≤ 990 * M + 1000 * (p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := by
      calc 1000 * (p ^ (e + 1) * d') = p ^ e * (1000 * p * d') := hpe1_d.symm
        _ ≤ p ^ e * (990 * Q + 1000 * p * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := hmul_g
        _ = 990 * M + 1000 * (p ^ (e + 1) * ∑ x ∈ Q.properDivisors.filter (· < d'), x) := by rw [mul_add, hpe1_Q, hpe1_s]
    rw [hsum_f]; omega
  have hcov1 : Covered (M.properDivisors ∪ S_new) 24 ((HM - 24) + ∑ x ∈ S_new, x) :=
    insert_finset_sorted S_new hdisj1 hG.2.1 hstep1
  have hsum_part : ∑ d ∈ M'.properDivisors, d = HM + ∑ x ∈ S_new, x + M := by
    rw [hpart, show (M.properDivisors ∪ S_new) ∪ {M} = insert M (M.properDivisors ∪ S_new) by ext x; simp [or_comm],
      Finset.sum_insert hM_not_in, Finset.sum_union hdisj1]
    ring
  have hsum_Snew : ∑ x ∈ S_new, x = p ^ (e + 1) * ∑ d ∈ Q.properDivisors, d := by
    dsimp [S_new]
    rw [Finset.sum_image]
    · exact (Finset.mul_sum ..).symm
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hpe1_pos h
  have hM_step : 24 + M ≤ ((HM - 24) + ∑ x ∈ S_new, x) + 1 := by
    have hsig_M : ∑ d ∈ M.divisors, d = sigmaPE p e * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left e), sum_divisors_prime_pow_eq_sigmaPE hp e]
    have hsig_M' : ∑ d ∈ M'.divisors, d = sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left (e + 1)), sum_divisors_prime_pow_eq_sigmaPE hp (e + 1)]
    have hratio : sigmaPE p e * p ≤ sigmaPE p (e + 1) := by
      have := sigmaPE_mono_ratio p e (e + 1) (by omega)
      have h1 : sigmaPE p e * p ^ (e + 1) = (sigmaPE p e * p) * p ^ e := by ring
      rw [h1] at this
      exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos hp_pos)
    have hsig_ge : p * ∑ d ∈ M.divisors, d ≤ ∑ d ∈ M'.divisors, d := by
      rw [hsig_M, hsig_M']
      calc p * (sigmaPE p e * ∑ d ∈ Q.divisors, d) = (sigmaPE p e * p) * ∑ d ∈ Q.divisors, d := by ring
        _ ≤ sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := Nat.mul_le_mul_right _ hratio
    have hHM_eq : HM + M = ∑ d ∈ M.divisors, d := propsum hM_pos
    have hHM'_eq : ∑ d ∈ M'.properDivisors, d + M' = ∑ d ∈ M'.divisors, d := propsum hM'_pos
    have h994 := hG.2.2
    have hM_big : 26272125 ≤ M := hG.1
    have hpHM_le : p * HM ≤ ∑ d ∈ M'.properDivisors, d := by
      have h1 : p * HM + M' = p * ∑ d ∈ M.divisors, d := by rw [← hHM_eq, hM_eq]; ring
      omega
    have h5HM : 5 * HM ≤ ∑ d ∈ M'.properDivisors, d := le_trans (Nat.mul_le_mul_right HM hp5) hpHM_le
    omega
  have hcov2 := subsetSumIntervalInsert hM_not_in hcov1 hM_step
  have hcov_final : Covered M'.properDivisors 24 (∑ d ∈ M'.properDivisors, d - 24) := by
    have htop : ∑ d ∈ M'.properDivisors, d - 24 = (HM - 24) + ∑ x ∈ S_new, x + M := by
      have h994 := hG.2.2; have hM_big : 26272125 ≤ M := hG.1; omega
    rw [htop, hpart, show (M.properDivisors ∪ S_new) ∪ {M} = insert M (M.properDivisors ∪ S_new) by ext x; simp [or_comm]]
    exact hcov2
  have h994_new : 991 * M' ≤ 1000 * ∑ d ∈ M'.properDivisors, d := by
    have hsig_M : ∑ d ∈ M.divisors, d = sigmaPE p e * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left e), sum_divisors_prime_pow_eq_sigmaPE hp e]
    have hsig_M' : ∑ d ∈ M'.divisors, d = sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := by
      rw [sum_divisors_mul_coprime (hcop.pow_left (e + 1)), sum_divisors_prime_pow_eq_sigmaPE hp (e + 1)]
    have hratio : sigmaPE p e * p ≤ sigmaPE p (e + 1) := by
      have := sigmaPE_mono_ratio p e (e + 1) (by omega)
      have h1 : sigmaPE p e * p ^ (e + 1) = (sigmaPE p e * p) * p ^ e := by ring
      rw [h1] at this
      exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos hp_pos)
    have hsig_ge : p * ∑ d ∈ M.divisors, d ≤ ∑ d ∈ M'.divisors, d := by
      rw [hsig_M, hsig_M']
      calc p * (sigmaPE p e * ∑ d ∈ Q.divisors, d) = (sigmaPE p e * p) * ∑ d ∈ Q.divisors, d := by ring
        _ ≤ sigmaPE p (e + 1) * ∑ d ∈ Q.divisors, d := Nat.mul_le_mul_right _ hratio
    have hHM_eq : HM + M = ∑ d ∈ M.divisors, d := propsum hM_pos
    have hHM'_eq : ∑ d ∈ M'.properDivisors, d + M' = ∑ d ∈ M'.divisors, d := propsum hM'_pos
    have h994 := hG.2.2
    have hpHM_le : p * HM ≤ ∑ d ∈ M'.properDivisors, d := by
      have h1 : p * HM + M' = p * ∑ d ∈ M.divisors, d := by rw [← hHM_eq, hM_eq]; ring
      omega
    calc 991 * M' = p * (991 * M) := by rw [hM_eq]; ring
      _ ≤ p * (1000 * HM) := Nat.mul_le_mul_left p h994
      _ = 1000 * (p * HM) := by ring
      _ ≤ 1000 * ∑ d ∈ M'.properDivisors, d := Nat.mul_le_mul_left 1000 hpHM_le
  exact ⟨hM_ge, hcov_final, h994_new⟩



private lemma good24_all (e5 e11 ep : ℕ) (h5 : 3 ≤ e5) (h11 : 2 ≤ e11) (hp_ge : 1 ≤ ep) :
    Good24 (3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 193 ^ ep) := by
  have hbase : Good24 (3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 193 ^ 1) := by
    have heq : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 193 ^ 1 = 26272125 := by decide
    rw [heq]
    have hsig : ∑ d ∈ (26272125 : ℕ).divisors, d = 52326456 := by
      have h := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 3), (11, 2), (193, 1)]
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num) (by simp)
      have hp : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 3), (11, 2), (193, 1)]).prod = 26272125 := by decide
      have hs : (List.map (fun x : ℕ × ℕ => sigmaPE x.1 x.2) [(3, 2), (5, 3), (11, 2), (193, 1)]).prod = 52326456 := by decide
      rw [hp, hs] at h; exact h
    have hps : ∑ d ∈ (26272125 : ℕ).properDivisors, d = 26054331 := by
      have hp0 := propsum (N := 26272125) (by decide); rw [hsig] at hp0
      exact Nat.add_right_cancel (hp0.trans (by decide : 52326456 = 26054331 + 26272125))
    refine ⟨le_refl _, ?_, ?_⟩
    · rw [hps]; exact cov_M0
    · rw [hps]; decide
  have step5 : ∀ a, 3 ≤ a → Good24 (3 ^ 2 * 5 ^ a * 11 ^ 2 * 193 ^ 1) := by
    intro a ha
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases h : a + 1 = 3
      · rw [h]; exact hbase
      · have ih' := ih (by omega)
        have hcop : Nat.Coprime 5 (3 ^ 2 * 11 ^ 2 * 193 ^ 1) := by decide
        have hG' : Good24 (5 ^ a * (3 ^ 2 * 11 ^ 2 * 193 ^ 1)) := by
          convert ih' using 1; ring
        have hres := good24_mul_prime (p := 5) (e := a) (Q := 3 ^ 2 * 11 ^ 2 * 193 ^ 1)
          (by norm_num) (by decide) (by omega) hcop (by decide) hG' (gap_Q_5 2 1 (le_refl _) (le_refl _))
        convert hres using 1; ring
  have step11 : ∀ b, 2 ≤ b → Good24 (3 ^ 2 * 5 ^ e5 * 11 ^ b * 193 ^ 1) := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : b + 1 = 2
      · rw [h]; exact step5 e5 h5
      · have ih' := ih (by omega)
        have hcop : Nat.Coprime 11 (3 ^ 2 * 5 ^ e5 * 193 ^ 1) := by
          have c3 : Nat.Coprime 11 (3 ^ 2) := (by decide : Nat.Coprime 11 3).pow_right 2
          have c5 : Nat.Coprime 11 (5 ^ e5) := (by decide : Nat.Coprime 11 5).pow_right e5
          have cp : Nat.Coprime 11 (193 ^ 1) := (by decide : Nat.Coprime 11 193).pow_right 1
          exact (c3.mul_right c5).mul_right cp
        have hG' : Good24 (11 ^ b * (3 ^ 2 * 5 ^ e5 * 193 ^ 1)) := by
          convert ih' using 1; ring
        have hres := good24_mul_prime (p := 11) (e := b) (Q := 3 ^ 2 * 5 ^ e5 * 193 ^ 1)
          (by norm_num) (by decide) (by omega) hcop (by positivity) hG' (gap_Q_11 e5 1 h5 (le_refl _))
        convert hres using 1; ring
  induction ep with
  | zero => omega
  | succ c ih =>
    by_cases h : c + 1 = 1
    · rw [h]; exact step11 e11 h11
    · have ih' := ih (by omega)
      have hcop : Nat.Coprime 193 (3 ^ 2 * 5 ^ e5 * 11 ^ e11) := by
        have c3 : Nat.Coprime 193 (3 ^ 2) := (by decide : Nat.Coprime 193 3).pow_right 2
        have c5 : Nat.Coprime 193 (5 ^ e5) := (by decide : Nat.Coprime 193 5).pow_right e5
        have c11 : Nat.Coprime 193 (11 ^ e11) := (by decide : Nat.Coprime 193 11).pow_right e11
        exact (c3.mul_right c5).mul_right c11
      have hG' : Good24 (193 ^ c * (3 ^ 2 * 5 ^ e5 * 11 ^ e11)) := by
        convert ih' using 1; ring
      have hres := good24_mul_prime (p := 193) (e := c) (Q := 3 ^ 2 * 5 ^ e5 * 11 ^ e11)
        (by norm_num) (by decide) (by omega) hcop (by positivity) hG' (gap_Q_193 e5 e11 h5 h11)
      convert hres using 1; ring


-- Scaling by a coprime prime q^f (f ∈ (1, 2))
private lemma covered_scale_q {P : Finset ℕ} {S q hi : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hq : 1 < q) (hcop : q.Coprime S)
    (hcov : Covered P 24 hi)
    (hstep : 24 * q + 24 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ∧ x < S * q) ∧ Covered P' 24 (hi * (q + 1)) := by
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
  · intro s hs24 hshi
    by_cases hle : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs24 hle
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi ((s - 24) / q)
      let r := s - q * k
      have hdiv_mod := Nat.div_add_mod (s - 24) q
      have hmod_lt := Nat.mod_lt (s - 24) hq0
      have hk_lo : 24 ≤ k := by dsimp [k]; apply le_min (by omega); exact (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      have hk_hi : k ≤ hi := min_le_left _ _
      have hqk_le : q * k ≤ s - 24 := (Nat.mul_le_mul_left q (min_le_right _ _)).trans (Nat.mul_div_le (s - 24) q)
      have hr_lo : 24 ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : (s - 24) / q ≤ hi
        · rw [min_eq_right hcmp]
          have hmod : (s - 24) - q * ((s - 24) / q) < q := by omega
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

private lemma covered_scale_pow {P : Finset ℕ} {S q f hi : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hq : 1 < q) (hf : 1 ≤ f) (hcop : q.Coprime S)
    (hcov : Covered P 24 hi)
    (hstep : 24 * q + 24 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ^ f ∧ x < S * q ^ f) ∧ Covered P' 24 (hi * q ^ f) := by
  have hq0 : 0 < q := by omega
  have hgen : ∀ k : ℕ, ∃ Pk : Finset ℕ,
      (∀ x ∈ Pk, x ∣ S * q ^ k ∧ x < S * q ^ k) ∧ Covered Pk 24 (hi * q ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨P, by simpa using hS, by simpa using hcov⟩
    | succ k ih =>
      obtain ⟨Pk, hPk, hcovk⟩ := ih
      have hdisj : Disjoint Pk (P.image (q ^ (k + 1) * ·)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
        have hdv : q ^ (k + 1) ∣ S * q ^ k := dvd_trans (dvd_mul_right _ _) (hPk (q ^ (k + 1) * y) hx1).1
        have hdv2 : q ∣ S := by
          have : q ^ k * q ∣ q ^ k * S := by rw [← pow_succ, mul_comm (q ^ k) S]; exact hdv
          exact (mul_dvd_mul_iff_left (Nat.pow_pos hq0).ne').mp this
        have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdv2)
        omega
      have hqk_pos : 0 < q ^ (k + 1) := Nat.pow_pos hq0
      have hstepk : 24 * q ^ (k + 1) + 24 ≤ hi * q ^ k + 1 := by
        have h1 := Nat.mul_le_mul_right (q ^ k) hstep
        have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq0
        have h2 : 24 * q ^ (k + 1) = (24 * q) * q ^ k := by rw [pow_succ]; ring
        nlinarith
      have hcov_new : Covered (Pk ∪ P.image (q ^ (k + 1) * ·)) 24 (hi * q ^ k + q ^ (k + 1) * hi) := by
        intro s hs24 hshi
        by_cases hle : s ≤ hi * q ^ k
        · obtain ⟨t, ht, hsum⟩ := hcovk s hs24 hle
          exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
        · let a := min hi ((s - 24) / q ^ (k + 1))
          let r := s - q ^ (k + 1) * a
          have hdiv_mod := Nat.div_add_mod (s - 24) (q ^ (k + 1))
          have hmod_lt := Nat.mod_lt (s - 24) hqk_pos
          have ha_lo : 24 ≤ a := by
            dsimp [a]; apply le_min (by omega)
            exact (Nat.le_div_iff_mul_le hqk_pos).mpr (by omega)
          have ha_hi : a ≤ hi := min_le_left _ _
          have hqa_le : q ^ (k + 1) * a ≤ s - 24 :=
            (Nat.mul_le_mul_left (q ^ (k + 1)) (min_le_right _ _)).trans (Nat.mul_div_le (s - 24) (q ^ (k + 1)))
          have hr_lo : 24 ≤ r := by dsimp [r]; omega
          have hr_hi : r ≤ hi * q ^ k := by
            dsimp [a, r]
            by_cases hcmp : (s - 24) / q ^ (k + 1) ≤ hi
            · rw [min_eq_right hcmp]
              have hmod : (s - 24) - q ^ (k + 1) * ((s - 24) / q ^ (k + 1)) < q ^ (k + 1) := by omega
              omega
            · rw [min_eq_left (by omega)]
              omega
          obtain ⟨t1, ht1, hsum1⟩ := hcovk r hr_lo hr_hi
          obtain ⟨t2, ht2, hsum2⟩ := hcov a ha_lo ha_hi
          have hdt : Disjoint t1 (t2.image (q ^ (k + 1) * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
          refine ⟨t1 ∪ t2.image (q ^ (k + 1) * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
          rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
          · have hqsum : ∑ x ∈ t2, q ^ (k + 1) * x = q ^ (k + 1) * ∑ x ∈ t2, x := (Finset.mul_sum t2 id (q ^ (k + 1))).symm
            rw [hqsum, hsum2]; dsimp [r]; omega
          · intro u _ v _ huv; exact Nat.eq_of_mul_eq_mul_left hqk_pos huv
      refine ⟨Pk ∪ P.image (q ^ (k + 1) * ·), ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_image] at hx
        rcases hx with hx1 | ⟨y, hyP, rfl⟩
        · have ⟨hd1, hlt1⟩ := hPk x hx1
          exact ⟨dvd_trans hd1 (by rw [pow_succ, ← mul_assoc]; exact dvd_mul_right _ q),
            lt_of_lt_of_le hlt1 (by rw [pow_succ, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hq0)⟩
        · have ⟨hd1, hlt1⟩ := hS y hyP
          exact ⟨(mul_dvd_mul_left (q ^ (k + 1)) hd1).trans (by rw [mul_comm]),
            by rw [mul_comm S (q ^ (k + 1))]; exact Nat.mul_lt_mul_of_pos_left hlt1 hqk_pos⟩
      · exact fun x hx1 hx2 => hcov_new x hx1 (by
          have : hi * q ^ (k + 1) = q ^ (k + 1) * hi := mul_comm _ _
          omega)
  exact hgen f

private lemma cop_M {q e5 e11 ep : ℕ} (hq : q.Prime) (hmin : 195 ≤ q) :
    q.Coprime (3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 193 ^ ep) := by
  have c3 : q.Coprime (3 ^ 2) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right 2
  have c5 : q.Coprime (5 ^ e5) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right e5
  have c11 : q.Coprime (11 ^ e11) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right e11
  have cp : q.Coprime (193 ^ ep) := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).pow_right ep
  exact ((c3.mul_right c5).mul_right c11).mul_right cp

set_option maxHeartbeats 800000 in
private lemma close_main :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 3, false), (11, 2, false), (193, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 195) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, ep⟩, xs4, hp_slot, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  obtain ⟨_, hp3, _, he3b⟩ := h3
  obtain ⟨_, hp5, he5, _⟩ := h5
  obtain ⟨_, hp11, he11, _⟩ := h11
  obtain ⟨_, hpp, hep, _⟩ := hp_slot
  have he3_eq : e3 = 2 := (he3b rfl).symm
  subst he3_eq
  dsimp only at hp3 hp5 hp11 hpp
  subst hp3 hp5 hp11 hpp
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  dsimp [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1, ho1, hf1, h12, _, hq2, ho2, hf2, h23, _, hq3, ho3, hf3, h34, _, hq4, ho4, hf4, _⟩
  set M := 3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 193 ^ ep
  set n := M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
  have hn_eq : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) ([(3, 2), (5, e5), (11, e11), (193, ep)] ++ [(q1, f1), (q2, f2), (q3, f3), (q4, f4)])).prod = n := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, n, M]
    ring
  rw [hn_eq] at hn hweird hdef
  have hq2m : 197 ≤ q2 := by omega
  have hq3m : 199 ≤ q3 := by omega
  have hq4m : 201 ≤ q4 := by omega
  have h5_ge : 5 ^ 3 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 5) he5
  have h11_ge : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11
  have hp_ge_pow : 193 ^ 1 ≤ 193 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 193) hep
  have hM_ge_M0 : 26272125 ≤ M := by
    dsimp [M]; have : 26272125 = 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 193 ^ 1 := by decide
    rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) h5_ge) h11_ge) hp_ge_pow
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) hM_ge_M0
  have gq1 : 195 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
  have gq2 : 197 ≤ q2 ^ f2 := le_trans hq2m (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
  have gq3 : 199 ≤ q3 ^ f3 := le_trans hq3m (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
  have gq4 : 201 ≤ q4 ^ f4 := le_trans hq4m (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
  have hsn : ∑ d ∈ n.divisors, d =
      sigmaPE 3 2 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 193 ep *
      sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 := by
    let ln : List (ℕ × ℕ) := [(3, 2), (5, e5), (11, e11), (193, ep), (q1, f1), (q2, f2), (q3, f3), (q4, f4)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n, M]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | exact hq4 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  set sM := sigmaPE 3 2 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 193 ep
  set M' := M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)
  have hsig_lb : sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤ ∑ d ∈ n.divisors, d := by
    rw [hsn]
    have t1 := sigmaPE_ge_two_terms q1 f1 hf1
    have t2 := sigmaPE_ge_two_terms q2 f2 hf2
    have t3 := sigmaPE_ge_two_terms q3 f3 hf3
    have t4 := sigmaPE_ge_two_terms q4 f4 hf4
    have hprod : (q1 ^ (f1 - 1) * (q1 + 1)) * (q2 ^ (f2 - 1) * (q2 + 1)) * (q3 ^ (f3 - 1) * (q3 + 1)) * (q4 ^ (f4 - 1) * (q4 + 1)) ≤
        sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 := by gcongr
    have hlhs : sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
        sM * ((q1 ^ (f1 - 1) * (q1 + 1)) * (q2 ^ (f2 - 1) * (q2 + 1)) * (q3 ^ (f3 - 1) * (q3 + 1)) * (q4 ^ (f4 - 1) * (q4 + 1))) := by ring
    rw [hlhs, show sM * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 = sM * (sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4) by ring]
    exact Nat.mul_le_mul_left sM hprod
  have hn_M' : n = M' * (q1 * q2 * q3 * q4) := by
    dsimp [n, M']
    have e1' : q1 ^ (f1 - 1) * q1 = q1 ^ f1 := by rw [← pow_succ]; congr 1; omega
    have e2' : q2 ^ (f2 - 1) * q2 = q2 ^ f2 := by rw [← pow_succ]; congr 1; omega
    have e3' : q3 ^ (f3 - 1) * q3 = q3 ^ f3 := by rw [← pow_succ]; congr 1; omega
    have e4' : q4 ^ (f4 - 1) * q4 = q4 ^ f4 := by rw [← pow_succ]; congr 1; omega
    calc M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
        = M * (q1 ^ (f1 - 1) * q1) * (q2 ^ (f2 - 1) * q2) * (q3 ^ (f3 - 1) * q3) * (q4 ^ (f4 - 1) * q4) := by rw [e1', e2', e3', e4']
      _ = _ := by ring
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * M' * (q1 * q2 * q3 * q4) + e := by
    have : 2 * M' * (q1 * q2 * q3 * q4) = 2 * n := by rw [hn_M']; ring
    rw [this]; omega
  have hsM_ge : ∀ a0 b0 c0 : ℕ, a0 ≤ e5 → b0 ≤ e11 → c0 ≤ ep →
      (sigmaPE 3 2 * sigmaPE 5 a0 * sigmaPE 11 b0 * sigmaPE 193 c0) * M ≤
      sM * (3 ^ 2 * 5 ^ a0 * 11 ^ b0 * 193 ^ c0) := by
    intro a0 b0 c0 ha hb hc
    have m5 := sigmaPE_mono_ratio 5 a0 e5 ha
    have m11 := sigmaPE_mono_ratio 11 b0 e11 hb
    have mp := sigmaPE_mono_ratio 193 c0 ep hc
    have hmul : (sigmaPE 3 2 * 3 ^ 2) * (sigmaPE 5 a0 * 5 ^ e5) * (sigmaPE 11 b0 * 11 ^ e11) * (sigmaPE 193 c0 * 193 ^ ep) ≤
        (sigmaPE 3 2 * 3 ^ 2) * (sigmaPE 5 e5 * 5 ^ a0) * (sigmaPE 11 e11 * 11 ^ b0) * (sigmaPE 193 ep * 193 ^ c0) := by gcongr
    dsimp [sM, M]; linarith
  have amgm_case : ∀ M_lo s_lo Pmax : ℕ, 0 < M_lo → 0 < s_lo → s_lo ≤ 2 * M_lo →
      M_lo ≤ M' → M_lo * (q1 * q2 * q3 * q4) < 10 ^ 21 →
      10 ^ 21 ≤ M_lo * (Pmax + 1) →
      (2 * M_lo - s_lo + 24) ^ 4 * Pmax < 256 * s_lo ^ 4 →
      s_lo * M ≤ sM * M_lo →
      24 ≤ e := by
    intro M_lo s_lo Pmax hMlo_p hslo_p hs2M hM'_ge hprod_lt hPmax_ub hbd hsM_c
    have hP_hi : q1 * q2 * q3 * q4 ≤ Pmax :=
      Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hMlo_p).mp (lt_of_lt_of_le hprod_lt hPmax_ub))
    have hineq : s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤ M_lo * (2 * M' * (q1 * q2 * q3 * q4) + e) := by
      have h1 : s_lo * M' ≤ sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * M_lo := by
        dsimp [M']
        calc s_lo * (M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1))
            = (s_lo * M) * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := by ring
          _ ≤ (sM * M_lo) * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := Nat.mul_le_mul_right _ hsM_c
          _ = _ := by ring
      calc s_lo * M' * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))
          ≤ (sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * M_lo) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := Nat.mul_le_mul_right _ h1
        _ = M_lo * (sM * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by ring
        _ ≤ M_lo * (∑ d ∈ n.divisors, d) := Nat.mul_le_mul_left M_lo hsig_lb
        _ = M_lo * (2 * M' * (q1 * q2 * q3 * q4) + e) := by rw [hsig_eq]
    exact e_ge24_scaled_amgm4 hMlo_p hslo_p (by omega) (by omega) (by omega) (by omega) hM'_ge hP_hi hs2M hbd hineq
  have h24_or_small : e = 6 ∨ e = 18 ∨ 24 ≤ e := by
    by_cases hbase_case : e5 = 3 ∧ e11 = 2 ∧ ep = 1 ∧ f1 = 1 ∧ f2 = 1 ∧ f3 = 1 ∧ f4 = 1
    · rcases hbase_case with ⟨he5e, he11e, hepe, hf1e, hf2e, hf3e, hf4e⟩
      have hM_eq : M = 26272125 := by dsimp [M]; rw [he5e, he11e, hepe]; decide
      have hsM_eq : sM = 52326456 := by dsimp [sM]; rw [he5e, he11e, hepe]; decide
      have hsn_val : ∑ d ∈ n.divisors, d = 52326456 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
        rw [hsn, hf1e, hf2e, hf3e, hf4e]
        have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
        rw [hs1 q1, hs1 q2, hs1 q3, hs1 q4]
        change sM * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = _
        rw [hsM_eq]
      have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsn_val]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
      have h3_n : 3 ∣ n := by dsimp [n]; rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
      have hn_odd : Odd n := by
        dsimp [n]; rw [hM_eq, hf1e, hf2e, hf3e, hf4e]; simp only [pow_one]
        exact ((((by decide : Odd 26272125).mul ho1).mul ho2).mul ho3).mul ho4
      have hmod12_2n : (2 * n) % 12 = 6 := by obtain ⟨k, hk⟩ := h3_n; obtain ⟨m, hm⟩ := hn_odd; omega
      have he_mod : e % 12 = 6 := by
        have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
        obtain ⟨t, ht⟩ := h12_sig
        omega
      by_cases he6 : e = 6
      · exact Or.inl he6
      · by_cases he18 : e = 18
        · exact Or.inr (Or.inl he18)
        · exact Or.inr (Or.inr (by omega))
    · by_cases h331 : e5 = 3 ∧ e11 = 3 ∧ ep = 1 ∧ f1 = 1 ∧ f2 = 1 ∧ f3 = 1 ∧ f4 = 1
      · rcases h331 with ⟨he5e, he11e, hepe, hf1e, hf2e, hf3e, hf4e⟩
        have hM_eq : M = 288993375 := by dsimp [M]; rw [he5e, he11e, hepe]; decide
        have hsM_eq : sM = 575984448 := by dsimp [sM]; rw [he5e, he11e, hepe]; decide
        have hsn_val : ∑ d ∈ n.divisors, d = 575984448 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
          rw [hsn, hf1e, hf2e, hf3e, hf4e]
          have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
          rw [hs1 q1, hs1 q2, hs1 q3, hs1 q4]
          change sM * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = _
          rw [hsM_eq]
        have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
          rw [hsn_val]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        have h3_n : 3 ∣ n := by dsimp [n]; rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
        have hn_odd : Odd n := by
          dsimp [n]; rw [hM_eq, hf1e, hf2e, hf3e, hf4e]; simp only [pow_one]
          exact ((((by decide : Odd 288993375).mul ho1).mul ho2).mul ho3).mul ho4
        have hmod12_2n : (2 * n) % 12 = 6 := by obtain ⟨k, hk⟩ := h3_n; obtain ⟨m, hm⟩ := hn_odd; omega
        have he_mod : e % 12 = 6 := by
          have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
          obtain ⟨t, ht⟩ := h12_sig
          omega
        by_cases he6 : e = 6
        · exact Or.inl he6
        · by_cases he18 : e = 18
          · exact Or.inr (Or.inl he18)
          · exact Or.inr (Or.inr (by omega))
      · by_cases h421 : e5 = 4 ∧ e11 = 2 ∧ ep = 1 ∧ f1 = 1 ∧ f2 = 1 ∧ f3 = 1 ∧ f4 = 1
        · right; right
          rcases h421 with ⟨he5e, he11e, hepe, hf1e, hf2e, hf3e, hf4e⟩
          have hM_eq : M = 131360625 := by dsimp [M]; rw [he5e, he11e, hepe]; decide
          have hsM_eq : sM = 261967706 := by dsimp [sM]; rw [he5e, he11e, hepe]; decide
          have hsn_val : ∑ d ∈ n.divisors, d = 261967706 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
            rw [hsn, hf1e, hf2e, hf3e, hf4e]
            have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
            rw [hs1 q1, hs1 q2, hs1 q3, hs1 q4]
            change sM * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = _
            rw [hsM_eq]
          have h11_sig : 11 ∣ ∑ d ∈ n.divisors, d := by
            rw [hsn_val]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
          have h11_n : 11 ∣ n := by dsimp [n]; rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
          have h11_e : 11 ∣ e := by
            obtain ⟨a, ha⟩ := h11_sig; obtain ⟨b, hb⟩ := h11_n
            exact ⟨a - 2 * b, by omega⟩
          have h3_n : 3 ∣ n := by dsimp [n]; rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
          have hq_not3 : ∀ q : ℕ, q.Prime → 195 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
            intro q hq hql
            have hnd : ¬ 3 ∣ q := by
              intro hd
              rcases hq.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
            omega
          have hmod3_sig : (∑ d ∈ n.divisors, d) % 3 = 0 ∨ (∑ d ∈ n.divisors, d) % 3 = 2 := by
            rw [hsn_val]
            have h1 := hq_not3 q1 hq1 hq1_lo
            have h2 := hq_not3 q2 hq2 (by omega)
            have h3 := hq_not3 q3 hq3 (by omega)
            have h4 := hq_not3 q4 hq4 (by omega)
            have hm : (261967706 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 =
                (2 * ((q1 % 3 + 1) % 3) * ((q2 % 3 + 1) % 3) * ((q3 % 3 + 1) % 3) * ((q4 % 3 + 1) % 3)) % 3 := by
              simp [Nat.mul_mod, Nat.add_mod]
            rw [hm]
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
              simp [h1, h2, h3, h4]
          have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
          have he_pos : 0 < e := by omega
          have he_ne22 : e ≠ 22 := by
            intro he22
            obtain ⟨b, hb⟩ := h3_n
            have hs_mod : (∑ d ∈ n.divisors, d) % 3 = 1 := by rw [hse, he22, hb]; omega
            rcases hmod3_sig with h | h <;> omega
          have h2_sig : 2 ∣ ∑ d ∈ n.divisors, d := by
            rw [hsn_val]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
          obtain ⟨t2, ht2⟩ := h2_sig
          obtain ⟨k, hk⟩ := h11_e
          have hk_ge : 2 ≤ k := by omega
          by_cases hk2 : k = 2
          · exact absurd (by rw [hk, hk2]) he_ne22
          · have hk3 : 3 ≤ k := by omega
            rw [hk]; exact le_trans (by decide : 24 ≤ 11 * 3) (Nat.mul_le_mul_left 11 hk3)
        · right; right
          by_cases hpg : 2 ≤ ep
          ·
            have hM'_ge : 5070520125 ≤ M' := by
              have : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 193 ^ 2 ≤ M := by
                dsimp [M]
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) (Nat.pow_le_pow_right (by decide : 0 < 5) he5)) (Nat.pow_le_pow_right (by decide : 0 < 11) he11)) (Nat.pow_le_pow_right (by decide : 0 < 193) hpg)
              have heq0 : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 193 ^ 2 = 5070520125 := by decide
              rw [heq0] at this
              exact le_trans this (by dsimp [M']; have p1 := Nat.one_le_pow (f1 - 1) q1 hq1.pos; have p2 := Nat.one_le_pow (f2 - 1) q2 hq2.pos; have p3 := Nat.one_le_pow (f3 - 1) q3 hq3.pos; have p4 := Nat.one_le_pow (f4 - 1) q4 hq4.pos; calc M = M * 1 * 1 * 1 * 1 := by ring
                _ ≤ M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by gcongr)
            have hsM_c : 10099275732 * M ≤ sM * 5070520125 := by
              have := hsM_ge 3 2 2 he5 he11 hpg
              have h1 : sigmaPE 3 2 * sigmaPE 5 3 * sigmaPE 11 2 * sigmaPE 193 2 = 10099275732 := by decide
              have h2 : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 193 ^ 2 = 5070520125 := by decide
              rwa [h1, h2] at this
            have hlt : 5070520125 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
              calc 5070520125 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                _ = n := hn_M'.symm
                _ < 10 ^ 21 := hn
            exact amgm_case 5070520125 10099275732 197218426383 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
          · by_cases h5g5 : 5 ≤ e5
            ·
              have hM'_ge : 656803125 ≤ M' := by
                have : 3 ^ 2 * 5 ^ 5 * 11 ^ 2 * 193 ^ 1 ≤ M := by
                  dsimp [M]
                  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) (Nat.pow_le_pow_right (by decide : 0 < 5) h5g5)) (Nat.pow_le_pow_right (by decide : 0 < 11) he11)) (Nat.pow_le_pow_right (by decide : 0 < 193) hep)
                have heq0 : 3 ^ 2 * 5 ^ 5 * 11 ^ 2 * 193 ^ 1 = 656803125 := by decide
                rw [heq0] at this
                exact le_trans this (by dsimp [M']; have p1 := Nat.one_le_pow (f1 - 1) q1 hq1.pos; have p2 := Nat.one_le_pow (f2 - 1) q2 hq2.pos; have p3 := Nat.one_le_pow (f3 - 1) q3 hq3.pos; have p4 := Nat.one_le_pow (f4 - 1) q4 hq4.pos; calc M = M * 1 * 1 * 1 * 1 := by ring
                _ ≤ M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by gcongr)
              have hsM_c : 1310173956 * M ≤ sM * 656803125 := by
                have := hsM_ge 5 2 1 h5g5 he11 hep
                have h1 : sigmaPE 3 2 * sigmaPE 5 5 * sigmaPE 11 2 * sigmaPE 193 1 = 1310173956 := by decide
                have h2 : 3 ^ 2 * 5 ^ 5 * 11 ^ 2 * 193 ^ 1 = 656803125 := by decide
                rwa [h1, h2] at this
              have hlt : 656803125 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
                calc 656803125 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                  _ = n := hn_M'.symm
                  _ < 10 ^ 21 := hn
              exact amgm_case 656803125 1310173956 1522526251683 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
            · by_cases h11g4 : 4 ≤ e11
              ·
                have hM'_ge : 3178927125 ≤ M' := by
                  have : 3 ^ 2 * 5 ^ 3 * 11 ^ 4 * 193 ^ 1 ≤ M := by
                    dsimp [M]
                    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) (Nat.pow_le_pow_right (by decide : 0 < 5) he5)) (Nat.pow_le_pow_right (by decide : 0 < 11) h11g4)) (Nat.pow_le_pow_right (by decide : 0 < 193) hep)
                  have heq0 : 3 ^ 2 * 5 ^ 3 * 11 ^ 4 * 193 ^ 1 = 3178927125 := by decide
                  rw [heq0] at this
                  exact le_trans this (by dsimp [M']; have p1 := Nat.one_le_pow (f1 - 1) q1 hq1.pos; have p2 := Nat.one_le_pow (f2 - 1) q2 hq2.pos; have p3 := Nat.one_le_pow (f3 - 1) q3 hq3.pos; have p4 := Nat.one_le_pow (f4 - 1) q4 hq4.pos; calc M = M * 1 * 1 * 1 * 1 := by ring
                _ ≤ M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by gcongr)
                have hsM_c : 6336222360 * M ≤ sM * 3178927125 := by
                  have := hsM_ge 3 4 1 he5 h11g4 hep
                  have h1 : sigmaPE 3 2 * sigmaPE 5 3 * sigmaPE 11 4 * sigmaPE 193 1 = 6336222360 := by decide
                  have h2 : 3 ^ 2 * 5 ^ 3 * 11 ^ 4 * 193 ^ 1 = 3178927125 := by decide
                  rwa [h1, h2] at this
                have hlt : 3178927125 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
                  calc 3178927125 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                    _ = n := hn_M'.symm
                    _ < 10 ^ 21 := hn
                exact amgm_case 3178927125 6336222360 314571539603 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
              · by_cases h54_113 : 4 ≤ e5 ∧ 3 ≤ e11
                · rcases h54_113 with ⟨h54, h113⟩
                  have hM'_ge : 1444966875 ≤ M' := by
                    have : 3 ^ 2 * 5 ^ 4 * 11 ^ 3 * 193 ^ 1 ≤ M := by
                      dsimp [M]
                      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) (Nat.pow_le_pow_right (by decide : 0 < 5) h54)) (Nat.pow_le_pow_right (by decide : 0 < 11) h113)) (Nat.pow_le_pow_right (by decide : 0 < 193) hep)
                    have heq0 : 3 ^ 2 * 5 ^ 4 * 11 ^ 3 * 193 ^ 1 = 1444966875 := by decide
                    rw [heq0] at this
                    exact le_trans this (by dsimp [M']; have p1 := Nat.one_le_pow (f1 - 1) q1 hq1.pos; have p2 := Nat.one_le_pow (f2 - 1) q2 hq2.pos; have p3 := Nat.one_le_pow (f3 - 1) q3 hq3.pos; have p4 := Nat.one_le_pow (f4 - 1) q4 hq4.pos; calc M = M * 1 * 1 * 1 * 1 := by ring
                _ ≤ M * q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by gcongr)
                  have hsM_c : 2883614448 * M ≤ sM * 1444966875 := by
                    have := hsM_ge 4 3 1 h54 h113 hep
                    have h1 : sigmaPE 3 2 * sigmaPE 5 4 * sigmaPE 11 3 * sigmaPE 193 1 = 2883614448 := by decide
                    have h2 : 3 ^ 2 * 5 ^ 4 * 11 ^ 3 * 193 ^ 1 = 1444966875 := by decide
                    rwa [h1, h2] at this
                  have hlt : 1444966875 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
                    calc 1444966875 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                      _ = n := hn_M'.symm
                      _ < 10 ^ 21 := hn
                  exact amgm_case 1444966875 2883614448 692057387128 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
                · -- Now (e5, e11, ep) ∈ {(3,2,1), (3,3,1), (4,2,1)}, so some f_i ≥ 2!
                  have hsome : 2 ≤ f1 ∨ 2 ≤ f2 ∨ 2 ≤ f3 ∨ 2 ≤ f4 := by
                    by_contra hnone; push Not at hnone
                    have hf1e : f1 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.1) hf1
                    have hf2e : f2 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.2.1) hf2
                    have hf3e : f3 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.2.2.1) hf3
                    have hf4e : f4 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hnone.2.2.2) hf4
                    have hepe : ep = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hpg)) hep
                    have he5_le : e5 ≤ 4 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h5g5)
                    have he11_le : e11 ≤ 3 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h11g4)
                    interval_cases e5 <;> interval_cases e11
                    · exact hbase_case ⟨rfl, rfl, hepe, hf1e, hf2e, hf3e, hf4e⟩
                    · exact h331 ⟨rfl, rfl, hepe, hf1e, hf2e, hf3e, hf4e⟩
                    · exact h421 ⟨rfl, rfl, hepe, hf1e, hf2e, hf3e, hf4e⟩
                    · exact h54_113 ⟨by omega, by omega⟩
                  by_cases h54 : 4 ≤ e5
                  · have hM_421 : 131360625 ≤ M := by
                      dsimp [M]
                      have : 131360625 = 3 ^ 2 * 5 ^ 4 * 11 ^ 2 * 193 ^ 1 := by decide
                      rw [this]
                      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_right (by decide : 0 < 5) h54)) h11_ge) hp_ge_pow
                    have hfg : 195 ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by
                      rcases hsome with h | h | h | h
                      · have a1 : 195 ≤ q1 ^ (f1 - 1) := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) (show 1 ≤ f1 - 1 by omega))
                        calc 195 ≤ q1 ^ (f1 - 1) := a1
                          _ = q1 ^ (f1 - 1) * 1 * 1 * 1 := by ring
                          _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
                      · have a2 : 195 ≤ q2 ^ (f2 - 1) := le_trans (by omega : 195 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) (show 1 ≤ f2 - 1 by omega))
                        calc 195 ≤ q2 ^ (f2 - 1) := a2
                          _ = 1 * q2 ^ (f2 - 1) * 1 * 1 := by ring
                          _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hq1.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
                      · have a3 : 195 ≤ q3 ^ (f3 - 1) := le_trans (by omega : 195 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) (show 1 ≤ f3 - 1 by omega))
                        calc 195 ≤ q3 ^ (f3 - 1) := a3
                          _ = 1 * 1 * q3 ^ (f3 - 1) * 1 := by ring
                          _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (le_refl _)) (Nat.one_le_pow _ _ hq4.pos)
                      · have a4 : 195 ≤ q4 ^ (f4 - 1) := le_trans (by omega : 195 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) (show 1 ≤ f4 - 1 by omega))
                        calc 195 ≤ q4 ^ (f4 - 1) := a4
                          _ = 1 * 1 * 1 * q4 ^ (f4 - 1) := by ring
                          _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (le_refl _)
                    have hM'_ge : 25615321875 ≤ M' := by
                      calc 25615321875 = 131360625 * 195 := by decide
                        _ ≤ M * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := Nat.mul_le_mul hM_421 hfg
                        _ = M' := by dsimp [M']; ring
                    have hsM_c : 51083702670 * M ≤ sM * 25615321875 := by
                      have := hsM_ge 4 2 1 h54 he11 hep
                      have h1 : sigmaPE 3 2 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 193 1 = 261967706 := by decide
                      have h2 : 3 ^ 2 * 5 ^ 4 * 11 ^ 2 * 193 ^ 1 = 131360625 := by decide
                      rw [h1, h2] at this
                      calc 51083702670 * M = 195 * (261967706 * M) := by ring
                        _ ≤ 195 * (sM * 131360625) := Nat.mul_le_mul_left 195 this
                        _ = sM * 25615321875 := by ring
                    have hlt : 25615321875 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
                      calc 25615321875 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                        _ = n := hn_M'.symm
                        _ < 10 ^ 21 := hn
                    exact amgm_case 25615321875 51083702670 39039134658 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
                  · by_cases h113 : 3 ≤ e11
                    · have hM_331 : 288993375 ≤ M := by
                        dsimp [M]
                        have : 288993375 = 3 ^ 2 * 5 ^ 3 * 11 ^ 3 * 193 ^ 1 := by decide
                        rw [this]
                        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) h5_ge) (Nat.pow_le_pow_right (by decide : 0 < 11) h113)) hp_ge_pow
                      have hfg : 195 ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by
                        rcases hsome with h | h | h | h
                        · have a1 : 195 ≤ q1 ^ (f1 - 1) := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) (show 1 ≤ f1 - 1 by omega))
                          calc 195 ≤ q1 ^ (f1 - 1) := a1
                            _ = q1 ^ (f1 - 1) * 1 * 1 * 1 := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
                        · have a2 : 195 ≤ q2 ^ (f2 - 1) := le_trans (by omega : 195 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) (show 1 ≤ f2 - 1 by omega))
                          calc 195 ≤ q2 ^ (f2 - 1) := a2
                            _ = 1 * q2 ^ (f2 - 1) * 1 * 1 := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hq1.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
                        · have a3 : 195 ≤ q3 ^ (f3 - 1) := le_trans (by omega : 195 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) (show 1 ≤ f3 - 1 by omega))
                          calc 195 ≤ q3 ^ (f3 - 1) := a3
                            _ = 1 * 1 * q3 ^ (f3 - 1) * 1 := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (le_refl _)) (Nat.one_le_pow _ _ hq4.pos)
                        · have a4 : 195 ≤ q4 ^ (f4 - 1) := le_trans (by omega : 195 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) (show 1 ≤ f4 - 1 by omega))
                          calc 195 ≤ q4 ^ (f4 - 1) := a4
                            _ = 1 * 1 * 1 * q4 ^ (f4 - 1) := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (le_refl _)
                      have hM'_ge : 56353708125 ≤ M' := by
                        calc 56353708125 = 288993375 * 195 := by decide
                          _ ≤ M * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := Nat.mul_le_mul hM_331 hfg
                          _ = M' := by dsimp [M']; ring
                      have hsM_c : 112316967360 * M ≤ sM * 56353708125 := by
                        have := hsM_ge 3 3 1 he5 h113 hep
                        have h1 : sigmaPE 3 2 * sigmaPE 5 3 * sigmaPE 11 3 * sigmaPE 193 1 = 575984448 := by decide
                        have h2 : 3 ^ 2 * 5 ^ 3 * 11 ^ 3 * 193 ^ 1 = 288993375 := by decide
                        rw [h1, h2] at this
                        calc 112316967360 * M = 195 * (575984448 * M) := by ring
                          _ ≤ 195 * (sM * 288993375) := Nat.mul_le_mul_left 195 this
                          _ = sM * 56353708125 := by ring
                      have hlt : 56353708125 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
                        calc 56353708125 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                          _ = n := hn_M'.symm
                          _ < 10 ^ 21 := hn
                      exact amgm_case 56353708125 112316967360 17745061208 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
                    ·
                      have hfg : 195 ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) := by
                        rcases hsome with h | h | h | h
                        · have a1 : 195 ≤ q1 ^ (f1 - 1) := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) (show 1 ≤ f1 - 1 by omega))
                          calc 195 ≤ q1 ^ (f1 - 1) := a1
                            _ = q1 ^ (f1 - 1) * 1 * 1 * 1 := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
                        · have a2 : 195 ≤ q2 ^ (f2 - 1) := le_trans (by omega : 195 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) (show 1 ≤ f2 - 1 by omega))
                          calc 195 ≤ q2 ^ (f2 - 1) := a2
                            _ = 1 * q2 ^ (f2 - 1) * 1 * 1 := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hq1.pos)) (Nat.one_le_pow _ _ hq3.pos)) (Nat.one_le_pow _ _ hq4.pos)
                        · have a3 : 195 ≤ q3 ^ (f3 - 1) := le_trans (by omega : 195 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) (show 1 ≤ f3 - 1 by omega))
                          calc 195 ≤ q3 ^ (f3 - 1) := a3
                            _ = 1 * 1 * q3 ^ (f3 - 1) * 1 := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (le_refl _)) (Nat.one_le_pow _ _ hq4.pos)
                        · have a4 : 195 ≤ q4 ^ (f4 - 1) := le_trans (by omega : 195 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) (show 1 ≤ f4 - 1 by omega))
                          calc 195 ≤ q4 ^ (f4 - 1) := a4
                            _ = 1 * 1 * 1 * q4 ^ (f4 - 1) := by ring
                            _ ≤ q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1) :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hq1.pos) (Nat.one_le_pow _ _ hq2.pos)) (Nat.one_le_pow _ _ hq3.pos)) (le_refl _)
                      have hM'_ge : 5123064375 ≤ M' := by
                        calc 5123064375 = 26272125 * 195 := by decide
                          _ ≤ M * (q1 ^ (f1 - 1) * q2 ^ (f2 - 1) * q3 ^ (f3 - 1) * q4 ^ (f4 - 1)) := Nat.mul_le_mul hM_ge_M0 hfg
                          _ = M' := by dsimp [M']; ring
                      have hsM_c : 10203658920 * M ≤ sM * 5123064375 := by
                        have := hsM_ge 3 2 1 he5 he11 hep
                        have h1 : sigmaPE 3 2 * sigmaPE 5 3 * sigmaPE 11 2 * sigmaPE 193 1 = 52326456 := by decide
                        have h2 : 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 193 ^ 1 = 26272125 := by decide
                        rw [h1, h2] at this
                        calc 10203658920 * M = 195 * (52326456 * M) := by ring
                          _ ≤ 195 * (sM * 26272125) := Nat.mul_le_mul_left 195 this
                          _ = sM * 5123064375 := by ring
                      have hlt : 5123064375 * (q1 * q2 * q3 * q4) < 10 ^ 21 := by
                        calc 5123064375 * (q1 * q2 * q3 * q4) ≤ M' * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hM'_ge
                          _ = n := hn_M'.symm
                          _ < 10 ^ 21 := hn
                      exact amgm_case 5123064375 10203658920 195195673292 (by decide) (by decide) (by decide) hM'_ge hlt (by decide) (by decide) hsM_c
  rcases h24_or_small with he6 | he18 | he24
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {1, 5}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, lt_of_lt_of_le (by decide : 1 < 26272125) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
      · have h5M : 5 ∣ M := by
          dsimp [M]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (by decide : 5 ∣ 5 ^ 3) (Nat.pow_dvd_pow 5 he5)) _) _) _
        have h5n : 5 ∣ n := by dsimp [n]; exact dvd_trans h5M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _)
        exact Nat.mem_properDivisors.mpr ⟨h5n, lt_of_lt_of_le (by decide : 5 < 26272125) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; omega
  · refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 (t := {3, 15}) ?_ ?_)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have h3M : 3 ∣ M := by dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 3 ^ 2) _) _) _
        have h3n : 3 ∣ n := by dsimp [n]; exact dvd_trans h3M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _)
        exact Nat.mem_properDivisors.mpr ⟨h3n, lt_of_lt_of_le (by decide : 3 < 26272125) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
      · have h15M : 15 ∣ M := by
          dsimp [M]
          have h3d : 3 ∣ 3 ^ 2 := by decide
          have h5d : 5 ∣ 5 ^ e5 := dvd_trans (by decide : 5 ∣ 5 ^ 3) (Nat.pow_dvd_pow 5 he5)
          have h15d : 15 ∣ 3 ^ 2 * 5 ^ e5 := by simpa using mul_dvd_mul h3d h5d
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h15d _) _
        have h15n : 15 ∣ n := by dsimp [n]; exact dvd_trans h15M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _)
        exact Nat.mem_properDivisors.mpr ⟨h15n, lt_of_lt_of_le (by decide : 15 < 26272125) (le_trans hM_ge_M0 (by dsimp [n]; exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2.pos)) (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3.pos)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4.pos))))))⟩
    · rw [Finset.sum_pair (by decide : (3 : ℕ) ≠ 15)]; omega
  · have hG := good24_all e5 e11 ep he5 he11 hep
    set HM := ∑ d ∈ M.properDivisors, d - 24
    have hHM_lb : 26035651 ≤ HM := by
      have h1 : 991 * M ≤ 1000 * ∑ d ∈ M.properDivisors, d := hG.2.2
      have h2 : 26272125 ≤ M := hG.1
      dsimp [HM]; omega
    have hHM_rat : 990 * M ≤ 1000 * HM := by
      have h1 : 991 * M ≤ 1000 * ∑ d ∈ M.properDivisors, d := hG.2.2
      have h2 : 26272125 ≤ M := hG.1
      dsimp [HM]; omega
    have c1 : q1.Coprime M := cop_M hq1 hq1_lo
    have c2 : q2.Coprime (M * q1 ^ f1) := (cop_M hq2 (by omega)).mul_right (((hq2.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1.pos hd) (by omega))).pow_right f1)
    have c3 : q3.Coprime (M * q1 ^ f1 * q2 ^ f2) := ((cop_M hq3 (by omega)).mul_right (((hq3.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1.pos hd) (by omega))).pow_right f1)).mul_right (((hq3.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2.pos hd) (by omega))).pow_right f2)
    have c4 : q4.Coprime (M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := (((cop_M hq4 (by omega)).mul_right (((hq4.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1.pos hd) (by omega))).pow_right f1)).mul_right (((hq4.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2.pos hd) (by omega))).pow_right f2)).mul_right (((hq4.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3.pos hd) (by omega))).pow_right f3)
    have hq1_ub : q1 ≤ 2480 := by
      by_contra hnot
      have hm : 26272125 * 2481 * 2483 * 2485 * 2487 ≤ n := by
        dsimp [n]
        have a1 : 2481 ≤ q1 ^ f1 := le_trans (by omega : 2481 ≤ q1) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
        have a2 : 2483 ≤ q2 ^ f2 := le_trans (by omega : 2483 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
        have a3 : 2485 ≤ q3 ^ f3 := le_trans (by omega : 2485 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
        have a4 : 2487 ≤ q4 ^ f4 := le_trans (by omega : 2487 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 a1) a2) a3) a4
      have hb : 10 ^ 21 ≤ 26272125 * 2481 * 2483 * 2485 * 2487 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hq2_ub : q2 ≤ 5798 := by
      by_contra hnot
      have hm : 26272125 * 195 * 5799 * 5801 * 5803 ≤ n := by
        dsimp [n]
        have a2 : 5799 ≤ q2 ^ f2 := le_trans (by omega : 5799 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
        have a3 : 5801 ≤ q3 ^ f3 := le_trans (by omega : 5801 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
        have a4 : 5803 ≤ q4 ^ f4 := le_trans (by omega : 5803 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 gq1) a2) a3) a4
      have hb : 10 ^ 21 ≤ 26272125 * 195 * 5799 * 5801 * 5803 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hq3_ub : q3 ≤ 31476 := by
      by_contra hnot
      have hm : 26272125 * 195 * 197 * 31477 * 31479 ≤ n := by
        dsimp [n]
        have a3 : 31477 ≤ q3 ^ f3 := le_trans (by omega : 31477 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
        have a4 : 31479 ≤ q4 ^ f4 := le_trans (by omega : 31479 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 gq1) gq2) a3) a4
      have hb : 10 ^ 21 ≤ 26272125 * 195 * 197 * 31477 * 31479 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hq4_ub : q4 ≤ 4979100 := by
      by_contra hnot
      have hm : 26272125 * 195 * 197 * 199 * 4979101 ≤ n := by
        dsimp [n]
        have a4 : 4979101 ≤ q4 ^ f4 := le_trans (by omega : 4979101 ≤ q4) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q4) hf4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_M0 gq1) gq2) gq3) a4
      have hb : 10 ^ 21 ≤ 26272125 * 195 * 197 * 199 * 4979101 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn
    have hP0_spec : ∀ x ∈ M.properDivisors, x ∣ M ∧ x < M := fun x hx => Nat.mem_properDivisors.mp hx
    obtain ⟨P1, hP1, hcov1⟩ := covered_scale_pow hP0_spec (by omega) hf1 c1 hG.2.1 (by
      exact le_trans (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hq1_ub) 24) (by decide)) (Nat.add_le_add_right hHM_lb 1))
    have hP1_hi : 26035651 * 195 ≤ HM * q1 ^ f1 := Nat.mul_le_mul hHM_lb gq1
    obtain ⟨P2, hP2, hcov2⟩ := covered_scale_pow hP1 (by omega) hf2 c2 hcov1 (by
      exact le_trans (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hq2_ub) 24) (by decide)) (Nat.add_le_add_right hP1_hi 1))
    have hP2_hi : 26035651 * 195 * 197 ≤ HM * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul hP1_hi gq2
    obtain ⟨P3, hP3, hcov3⟩ := covered_scale_pow hP2 (by omega) hf3 c3 hcov2 (by
      exact le_trans (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hq3_ub) 24) (by decide)) (Nat.add_le_add_right hP2_hi 1))
    have hP3_hi : 26035651 * 195 * 197 * 199 ≤ HM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul hP2_hi gq3
    obtain ⟨P4, hP4, hcov4⟩ := covered_scale_pow hP3 (by omega) hf4 c4 hcov3 (by
      exact le_trans (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hq4_ub) 24) (by decide)) (Nat.add_le_add_right hP3_hi 1))
    have hhi_lb : 990 * n ≤ 1000 * (HM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      have := Nat.mul_le_mul_right (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) hHM_rat
      dsimp [n]; linarith
    set m := M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3
    have hm_pos : 0 < m := by
      dsimp [m]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos (Nat.pow_pos hq1.pos)) (Nat.pow_pos hq2.pos)) (Nat.pow_pos hq3.pos)
    have hm_mem : m ∈ n.properDivisors := by
      have : n = m * q4 ^ f4 := by dsimp [n, m]
      rw [this]; exact mem_prop_mul hm_pos (by omega)
    have hsig_m := def_sig hm_pos (hdef _ hm_mem)
    have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q4 f4 := by
      have : n = m * q4 ^ f4 := by dsimp [n, m]
      rw [this, sum_divisors_mul_coprime (c4.symm.pow_right f4), sum_divisors_prime_pow_eq_sigmaPE hq4 f4]
    have hsig_q4_tight : sigmaPE q4 f4 * q4 ≤ q4 ^ f4 * (q4 + 2) := by
      have hgen : ∀ k, 1 ≤ k → sigmaPE q4 k * q4 ≤ q4 ^ k * (q4 + 2) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero =>
            simp only [sigmaPE, Nat.zero_add, pow_one]
            calc (1 + q4) * q4 = q4 * q4 + q4 := by ring
              _ ≤ q4 * q4 + 2 * q4 := Nat.add_le_add_left (by omega) _
              _ = q4 * (q4 + 2) := by ring
          | succ k' =>
            have ihk := ih (by omega)
            rw [sigmaPE]
            have h2k : 2 * q4 ^ (k' + 1) ≤ q4 * q4 ^ (k' + 1) :=
              Nat.mul_le_mul_right _ (by omega : 2 ≤ q4)
            have hpk2 : q4 ^ (k' + 2) = q4 ^ (k' + 1) * q4 := by rw [pow_succ]
            have hmul_eq : q4 * q4 ^ (k' + 1) = q4 ^ (k' + 2) := by rw [hpk2, mul_comm]
            calc (sigmaPE q4 (k' + 1) + q4 ^ (k' + 2)) * q4
                = sigmaPE q4 (k' + 1) * q4 + q4 ^ (k' + 2) * q4 := by rw [add_mul]
              _ ≤ q4 ^ (k' + 1) * (q4 + 2) + q4 ^ (k' + 2) * q4 := Nat.add_le_add_right ihk _
              _ = q4 ^ (k' + 2) * q4 + q4 ^ (k' + 2) + 2 * q4 ^ (k' + 1) := by rw [hpk2]; ring
              _ ≤ q4 ^ (k' + 2) * q4 + q4 ^ (k' + 2) + q4 ^ (k' + 2) := Nat.add_le_add_left (hmul_eq ▸ h2k) _
              _ = q4 ^ (k' + 2) * (q4 + 2) := by ring
      exact hgen f4 hf4
    have he_ub : 1000 * e ≤ 990 * n := by
      have h1 : (∑ d ∈ n.divisors, d) * q4 ≤ (2 * m) * (q4 ^ f4 * (q4 + 2)) := by
        rw [hsig_n_eq]
        calc (∑ d ∈ m.divisors, d) * sigmaPE q4 f4 * q4
            = (∑ d ∈ m.divisors, d) * (sigmaPE q4 f4 * q4) := by ring
          _ ≤ (2 * m) * (q4 ^ f4 * (q4 + 2)) := Nat.mul_le_mul (le_of_lt hsig_m) hsig_q4_tight
      have h2 : (2 * m) * (q4 ^ f4 * (q4 + 2)) = 2 * n * q4 + 4 * n := by
        have : m * q4 ^ f4 = n := by dsimp [n, m]
        calc (2 * m) * (q4 ^ f4 * (q4 + 2)) = 2 * (m * q4 ^ f4) * q4 + 4 * (m * q4 ^ f4) := by ring
          _ = 2 * n * q4 + 4 * n := by rw [this]
      have h3 : e * q4 ≤ 4 * n := by
        have hsum_e : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
        have heq_q4 : (∑ d ∈ n.divisors, d) * q4 = 2 * n * q4 + e * q4 := by rw [hsum_e]; ring
        exact Nat.le_of_add_le_add_left (le_trans (le_of_eq heq_q4.symm) (le_trans h1 (le_of_eq h2)))
      have h4 : e * 201 ≤ 4 * n := le_trans (Nat.mul_le_mul_left e hq4m) h3
      have h5 : 1000 * e ≤ 5 * (e * 201) := by
        calc 1000 * e = e * 1000 := by ring
          _ ≤ e * 1005 := Nat.mul_le_mul_left e (by decide)
          _ = 5 * (e * 201) := by ring
      have h6 : 5 * (4 * n) ≤ 990 * n := by
        calc 5 * (4 * n) = 20 * n := by ring
          _ ≤ 990 * n := Nat.mul_le_mul_right n (by decide)
      exact le_trans h5 (le_trans (Nat.mul_le_mul_left 5 h4) h6)
    have he_hi : e ≤ HM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.le_of_mul_le_mul_left (le_trans he_ub hhi_lb) (by decide : 0 < 1000)
    obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he24 he_hi
    refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
    intro x hx
    have ⟨hx1, hx2⟩ := hP4 x (ht_sub hx)
    exact Nat.mem_properDivisors.mpr ⟨by dsimp [n]; exact hx1, by dsimp [n]; exact hx2⟩

end Erdos470_193

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3]
  exact ⟨Erdos470_163.close_main, Erdos470_193.close_main⟩

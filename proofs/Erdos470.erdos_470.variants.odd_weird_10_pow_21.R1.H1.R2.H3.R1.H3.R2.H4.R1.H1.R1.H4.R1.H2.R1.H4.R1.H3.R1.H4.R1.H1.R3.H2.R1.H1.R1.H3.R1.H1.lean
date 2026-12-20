import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H3_R1
import Mathlib

namespace Erdos470_1303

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

private def Covered (D : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ t ⊆ D, ∑ d ∈ t, d = s

private lemma subsetSumIntervalInsert {D : Finset ℕ} {lo hi v : ℕ}
    (hv : v ∉ D) (hcov : Covered D lo hi) (hstep : v ≤ hi - lo + 1) (hle : lo ≤ hi := by omega) :
    Covered (insert v D) lo (hi + v) := by
  intro s hlo hhi
  by_cases h1 : s ≤ hi
  · obtain ⟨t, ht, hsum⟩ := hcov s hlo h1
    exact ⟨t, ht.trans (Finset.subset_insert v D), hsum⟩
  · have hsv_lo : lo ≤ s - v := by omega
    have hsv_hi : s - v ≤ hi := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (s - v) hsv_lo hsv_hi
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hsum]; omega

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

private def findSub : List ℕ → ℕ → Option (List ℕ)
  | [], 0 => some []
  | [], _ + 1 => none
  | x :: xs, s =>
    if x ≤ s then
      match findSub xs (s - x) with
      | some t => some (x :: t)
      | none => findSub xs s
    else findSub xs s

private lemma findSub_sound : ∀ (l : List ℕ) (s : ℕ) (t : List ℕ),
    findSub l s = some t → t.Sublist l ∧ t.sum = s
  | [], 0, t, h => by simp [findSub] at h; subst h; simp
  | [], _ + 1, _, h => by simp [findSub] at h
  | x :: xs, s, t, h => by
    unfold findSub at h
    split_ifs at h with hxs
    · cases hf : findSub xs (s - x) with
      | some t' =>
        rw [hf] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hs, hsum⟩ := findSub_sound xs (s - x) t' hf
        exact ⟨List.Sublist.cons_cons x hs, by simp [hsum]; omega⟩
      | none =>
        rw [hf] at h
        obtain ⟨hs, hsum⟩ := findSub_sound xs s t h
        exact ⟨List.Sublist.cons x hs, hsum⟩
    · obtain ⟨hs, hsum⟩ := findSub_sound xs s t h
      exact ⟨List.Sublist.cons x hs, hsum⟩

private lemma covered_B0_init :
    Covered ({1, 3, 5, 9, 11, 15, 25, 33} : Finset ℕ) 24 79 := by
  have hall : ∀ s ∈ Finset.Icc 24 79, (findSub [1, 3, 5, 9, 11, 15, 25, 33] s).isSome := by
    decide +kernel
  have hnd : ([1, 3, 5, 9, 11, 15, 25, 33] : List ℕ).Nodup := by decide
  intro s hlo hhi
  have his := hall s (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  cases hf : findSub [1, 3, 5, 9, 11, 15, 25, 33] s with
  | none => rw [hf] at his; simp at his
  | some t =>
    obtain ⟨hsub, hsum⟩ := findSub_sound _ _ _ hf
    refine ⟨t.toFinset, ?_, ?_⟩
    · intro x hx
      have hxl : x ∈ ([1, 3, 5, 9, 11, 15, 25, 33] : List ℕ) := hsub.subset (List.mem_toFinset.mp hx)
      simpa using hxl
    · simp [List.sum_toFinset _ (hsub.nodup hnd), hsum]

private lemma covered_B0 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 27225 ∧ x < 27225) ∧ Covered P 24 26351 := by
  have h := covered_B0_init
  have h := subsetSumIntervalInsert (v := 45) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 55) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 75) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 99) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 121) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 165) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 225) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 275) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 363) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 495) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 605) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 825) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 1089) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 1815) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 2475) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 3025) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 5445) (by decide) h (by decide)
  have h := subsetSumIntervalInsert (v := 9075) (by decide) h (by decide)
  refine ⟨_, ?_, fun s h1 h2 => h s h1 (by omega)⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide


private lemma covered_add_qmul {P_prev P0 : Finset ℕ} {S_prev S0 qm hi_prev hi0 : ℕ}
    (hP_prev : ∀ x ∈ P_prev, x ∣ S_prev ∧ x < S_prev)
    (hP0 : ∀ x ∈ P0, x ∣ S0 ∧ x < S0)
    (hqm : 1 < qm) (hndvd : ¬ qm ∣ S_prev)
    (hcov_prev : Covered P_prev 24 hi_prev)
    (hcov0 : Covered P0 24 hi0)
    (hhi0_lo : 24 ≤ hi0)
    (hstep : 24 * qm + 24 ≤ hi_prev + 1)
    {S_new : ℕ} (hS_prev_dvd : S_prev ∣ S_new) (hS_prev_lt : S_prev ≤ S_new)
    (hS0_mul : S0 * qm = S_new) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S_new ∧ x < S_new) ∧ Covered P' 24 (hi_prev + qm * hi0) := by
  have hqm0 : 0 < qm := by omega
  have hdisj : Disjoint P_prev (P0.image (qm * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
    exact hndvd (dvd_trans (dvd_mul_right qm y) (hP_prev (qm * y) hxP).1)
  refine ⟨P_prev ∪ P0.image (qm * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hy0, rfl⟩
    · exact ⟨dvd_trans (hP_prev x hxP).1 hS_prev_dvd, lt_of_lt_of_le (hP_prev x hxP).2 hS_prev_lt⟩
    · refine ⟨?_, ?_⟩
      · rw [← hS0_mul, mul_comm S0 qm]; exact mul_dvd_mul_left qm (hP0 y hy0).1
      · rw [← hS0_mul, mul_comm S0 qm]; exact Nat.mul_lt_mul_of_pos_left (hP0 y hy0).2 hqm0
  · intro s hs24 hshi
    by_cases hle : s ≤ hi_prev
    · obtain ⟨t, ht, hsum⟩ := hcov_prev s hs24 hle
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi0 ((s - 24) / qm)
      let r := s - qm * k
      have hdiv_mod := Nat.div_add_mod (s - 24) qm
      have hmod_lt := Nat.mod_lt (s - 24) hqm0
      have hk_lo : 24 ≤ k := by
        dsimp [k]; apply le_min hhi0_lo
        exact (Nat.le_div_iff_mul_le hqm0).mpr (by omega)
      have hk_hi : k ≤ hi0 := min_le_left _ _
      have hqk_le : qm * k ≤ s - 24 :=
        (Nat.mul_le_mul_left qm (min_le_right _ _)).trans (Nat.mul_div_le (s - 24) qm)
      have hr_lo : 24 ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi_prev := by
        dsimp [k, r]
        by_cases hcmp : (s - 24) / qm ≤ hi0
        · rw [min_eq_right hcmp]
          have hmod : (s - 24) - qm * ((s - 24) / qm) < qm := by omega
          omega
        · rw [min_eq_left (by omega)]
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov_prev r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov0 k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (qm * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (qm * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, qm * x = qm * ∑ x ∈ t2, x := (Finset.mul_sum t2 id qm).symm
        rw [hqsum, hsum2]; dsimp [r]; omega
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hqm0 hab

private lemma covered_B0_67 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1824075 ∧ x < 1824075) ∧ Covered P 24 (26351 * 68) := by
  obtain ⟨P0, hP0, hcov0⟩ := covered_B0
  have hc : Nat.Coprime 67 27225 := by decide
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hP0 (by decide) hc hcov0 (by decide)
  exact ⟨P1, by simpa using hP1, by simpa using hcov1⟩

private lemma covered_B0_67sq :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 122213025 ∧ x < 122213025) ∧ Covered P 24 (26351 * 68 + 4489 * 26351) := by
  obtain ⟨P0, hP0, hcov0⟩ := covered_B0
  obtain ⟨P1, hP1, hcov1⟩ := covered_B0_67
  obtain ⟨P2, hP2, hcov2⟩ := covered_add_qmul hP1 hP0 (qm := 4489) (by decide) (by decide)
    hcov1 hcov0 (by decide) (by decide) (S_new := 122213025) (by decide) (by decide) (by decide)
  exact ⟨P2, hP2, hcov2⟩

private lemma covered_B0_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 299475 ∧ x < 299475) ∧ Covered P 24 290494 := by
  obtain ⟨P0, hP0, hcov0⟩ := covered_B0
  have hnot : ∀ v, (¬ v ∣ 27225 ∨ ¬ v < 27225) → v ∉ P0 := fun v hv hm => by
    rcases hv with h | h
    · exact h (hP0 v hm).1
    · exact h (hP0 v hm).2
  have hcov_1 := subsetSumIntervalInsert (v := 1331) (hnot 1331 (by decide)) hcov0 (by decide)
  have hcov_2 := subsetSumIntervalInsert (v := 3993) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, hnot 3993 (by decide)⟩) hcov_1 (by decide)
  have hcov_3 := subsetSumIntervalInsert (v := 6655) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, hnot 6655 (by decide)⟩) hcov_2 (by decide)
  have hcov_4 := subsetSumIntervalInsert (v := 11979) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, hnot 11979 (by decide)⟩) hcov_3 (by decide)
  have hcov_5 := subsetSumIntervalInsert (v := 19965) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, hnot 19965 (by decide)⟩) hcov_4 (by decide)
  have hcov_6 := subsetSumIntervalInsert (v := 27225) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, hnot 27225 (by decide)⟩) hcov_5 (by decide)
  have hcov_7 := subsetSumIntervalInsert (v := 33275) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, hnot 33275 (by decide)⟩) hcov_6 (by decide)
  have hcov_8 := subsetSumIntervalInsert (v := 59895) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hnot 59895 (by decide)⟩) hcov_7 (by decide)
  have hcov_9 := subsetSumIntervalInsert (v := 99825) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hnot 99825 (by decide)⟩) hcov_8 (by decide)
  refine ⟨_, ?_, by simpa using hcov_9⟩
  intro x hx
  simp only [Finset.mem_insert] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx0
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ⟨dvd_trans (hP0 x hx0).1 (by decide), lt_trans (hP0 x hx0).2 (by decide)⟩

private lemma covered_B0_3_67 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 20064825 ∧ x < 20064825) ∧ Covered P 24 (290494 * 68) := by
  obtain ⟨P0, hP0, hcov0⟩ := covered_B0_3
  have hc : Nat.Coprime 67 299475 := by decide
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hP0 (by decide) hc hcov0 (by decide)
  exact ⟨P1, by simpa using hP1, by simpa using hcov1⟩

private lemma covered_B0_4 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3294225 ∧ x < 3294225) ∧ Covered P 24 3196067 := by
  obtain ⟨P0, hP0, hcov0⟩ := covered_B0_3
  have hnot : ∀ v, (¬ v ∣ 299475 ∨ ¬ v < 299475) → v ∉ P0 := fun v hv hm => by
    rcases hv with h | h
    · exact h (hP0 v hm).1
    · exact h (hP0 v hm).2
  have hcov_1 := subsetSumIntervalInsert (v := 14641) (hnot 14641 (by decide)) hcov0 (by decide)
  have hcov_2 := subsetSumIntervalInsert (v := 43923) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, hnot 43923 (by decide)⟩) hcov_1 (by decide)
  have hcov_3 := subsetSumIntervalInsert (v := 73205) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, hnot 73205 (by decide)⟩) hcov_2 (by decide)
  have hcov_4 := subsetSumIntervalInsert (v := 131769) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, hnot 131769 (by decide)⟩) hcov_3 (by decide)
  have hcov_5 := subsetSumIntervalInsert (v := 219615) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, hnot 219615 (by decide)⟩) hcov_4 (by decide)
  have hcov_6 := subsetSumIntervalInsert (v := 299475) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, hnot 299475 (by decide)⟩) hcov_5 (by decide)
  have hcov_7 := subsetSumIntervalInsert (v := 366025) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, hnot 366025 (by decide)⟩) hcov_6 (by decide)
  have hcov_8 := subsetSumIntervalInsert (v := 658845) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hnot 658845 (by decide)⟩) hcov_7 (by decide)
  have hcov_9 := subsetSumIntervalInsert (v := 1098075) (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hnot 1098075 (by decide)⟩) hcov_8 (by decide)
  refine ⟨_, ?_, by simpa using hcov_9⟩
  intro x hx
  simp only [Finset.mem_insert] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx0
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ⟨dvd_trans (hP0 x hx0).1 (by decide), lt_trans (hP0 x hx0).2 (by decide)⟩

private lemma covered_B0_4_67 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 220713075 ∧ x < 220713075) ∧ Covered P 24 (3196067 * 68) := by
  obtain ⟨P0, hP0, hcov0⟩ := covered_B0_4
  have hc : Nat.Coprime 67 3294225 := by decide
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hP0 (by decide) hc hcov0 (by decide)
  exact ⟨P1, by simpa using hP1, by simpa using hcov1⟩


private lemma amgm3_nat (a b c : ℕ) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  suffices h : (27 * ((a : ℤ) * b * c)) ≤ ((a : ℤ) + b + c) ^ 3 by exact_mod_cast h
  have hid : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + 7 * c) * (a - b) ^ 2 + (b + c + 7 * a) * (b - c) ^ 2 + (c + a + 7 * b) * (c - a) ^ 2 := by
    ring
  have hnn : 0 ≤ (a + b + 7 * c : ℤ) * (a - b) ^ 2 + (b + c + 7 * a) * (b - c) ^ 2 + (c + a + 7 * b) * (c - a) ^ 2 := by
    positivity
  linarith

private lemma e_ge24_amgm3 {M_lo s_lo Pmax q1 q2 q3 e : ℕ}
    (_hMlo_p : 0 < M_lo) (_hslo_p : 0 < s_lo)
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (hP_hi : q1 * q2 * q3 ≤ Pmax)
    (hs2M : s_lo ≤ 2 * M_lo)
    (hbd : (2 * M_lo - s_lo + 24) ^ 3 * Pmax < 27 * s_lo ^ 3)
    (hineq : s_lo * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * M_lo * (q1 * q2 * q3) + e) :
    24 ≤ e := by
  by_contra hlt
  have he24 : e ≤ 24 := by omega
  set P := q1 * q2 * q3
  set s := q2 * q3 + q1 * q3 + q1 * q2
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos hq1 hq2) hq3
  have hexp : P + s ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by dsimp [P, s]; nlinarith
  have hlin : s_lo * (P + s) ≤ 2 * M_lo * P + 24 * P := by
    have h1 : s_lo * (P + s) ≤ 2 * M_lo * P + e := le_trans (Nat.mul_le_mul_left s_lo hexp) hineq
    have h2 : e ≤ 24 * P := by nlinarith
    omega
  have hss : s_lo * s ≤ (2 * M_lo - s_lo + 24) * P := by
    have hsplit : s_lo * (P + s) = s_lo * P + s_lo * s := by ring
    have hrhs : 2 * M_lo * P + 24 * P = s_lo * P + (2 * M_lo - s_lo + 24) * P := by
      rw [← add_mul, ← add_mul]; congr 1; omega
    omega
  have ham : 27 * P ^ 2 ≤ s ^ 3 := by
    have h := amgm3_nat (q2 * q3) (q1 * q3) (q1 * q2)
    have hprod : (q2 * q3) * (q1 * q3) * (q1 * q2) = P ^ 2 := by dsimp [P]; ring
    rw [hprod] at h
    exact h
  have hcube : s_lo ^ 3 * s ^ 3 ≤ (2 * M_lo - s_lo + 24) ^ 3 * P ^ 3 := by
    have := Nat.pow_le_pow_left hss 3
    simpa [mul_pow] using this
  have hchain : 27 * s_lo ^ 3 * P ^ 2 ≤ (2 * M_lo - s_lo + 24) ^ 3 * P ^ 3 := by
    calc 27 * s_lo ^ 3 * P ^ 2 = s_lo ^ 3 * (27 * P ^ 2) := by ring
      _ ≤ s_lo ^ 3 * s ^ 3 := Nat.mul_le_mul_left _ ham
      _ ≤ (2 * M_lo - s_lo + 24) ^ 3 * P ^ 3 := hcube
  have hP2_pos : 0 < P ^ 2 := pow_pos hP_pos 2
  have hcancel : 27 * s_lo ^ 3 ≤ (2 * M_lo - s_lo + 24) ^ 3 * P := by
    have hmul : 27 * s_lo ^ 3 * P ^ 2 ≤ ((2 * M_lo - s_lo + 24) ^ 3 * P) * P ^ 2 := by
      calc 27 * s_lo ^ 3 * P ^ 2 ≤ (2 * M_lo - s_lo + 24) ^ 3 * P ^ 3 := hchain
        _ = ((2 * M_lo - s_lo + 24) ^ 3 * P) * P ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul hP2_pos
  have hfin : 27 * s_lo ^ 3 ≤ (2 * M_lo - s_lo + 24) ^ 3 * Pmax :=
    le_trans hcancel (Nat.mul_le_mul_left _ hP_hi)
  omega

private lemma close_case_2_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1m : 1305 ≤ q1) (hq2m : q1 + 2 ≤ q2) (hq3m : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1)))))) < 10 ^ 21)
    (hweird : (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).properDivisors, d.Deficient) :
    False := by
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))
  have hq1_lo : 1305 ≤ q1 := hq1m
  have hq2_lo : 1307 ≤ q2 := by omega
  have hq3_lo : 1309 ≤ q3 := by omega
  have hM0_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1303 ^ 1 = 2376769725 := by norm_num
  have hB_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 = 1824075 := by norm_num
  have hn_eq : n = 2376769725 * (q1 * q2 * q3) := by dsimp [n]; ring
  have hP_lt : 2376769725 * (q1 * q2 * q3) < 10 ^ 21 := hn_eq ▸ hn
  have hP_hi : q1 * q2 * q3 ≤ 420739118931 := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by norm_num : 0 < 2376769725)).mp (lt_of_lt_of_le hP_lt (by norm_num : 10 ^ 21 ≤ 2376769725 * (420739118931 + 1))))
  have hsig_eq : ∑ d ∈ n.divisors, d = 4752730528 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hq1 | exact hq2 | exact hq3 | norm_num)
      (by simp [List.pairwise_cons]; refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega)
    have hprod_eq : (List.map (fun ((p, e) : ℕ × ℕ) => p ^ e) [(3, 2), (5, 2), (11, 2), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]).prod = n := by
      rw [hn_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      have hcM : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1303 = 2376769725 := by norm_num
      linarith [congrArg (· * (q1 * q2 * q3)) hcM]
    rw [hprod_eq] at heq; rw [heq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    have hc : sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 1 * sigmaPE 1303 1 = 4752730528 := by norm_num [sigmaPE]
    rw [hs1 q1, hs1 q2, hs1 q3]; linarith [congrArg (· * ((q1 + 1) * (q2 + 1) * (q3 + 1))) hc]
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have hineq : 4752730528 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 2376769725 * (q1 * q2 * q3) + e := by
    rw [← hsig_eq, hse, hn_eq]; ring_nf; omega
  have he24 : 24 ≤ e := e_ge24_amgm3 (M_lo := 2376769725) (s_lo := 4752730528) (Pmax := 420739118931) (by norm_num) (by norm_num) hq1.pos hq2.pos hq3.pos hP_hi (by norm_num) (by norm_num) hineq
  have hq1_ub : q1 ≤ 7491 := by
    by_contra hnot
    have h1 : 7492 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h2 : 7494 ≤ q2 := le_trans (Nat.add_le_add_right h1 2) hq2m
    have h3 : 7496 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 2376769725 * (7492 * 7494 * 7496) ≤ 2376769725 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 2376769725 * (7492 * 7494 * 7496)) hm) hP_lt
  have hq2_ub : q2 ≤ 17954 := by
    by_contra hnot
    have h2 : 17955 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h3 : 17957 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 2376769725 * (1305 * 17955 * 17957) ≤ 2376769725 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 2376769725 * (1305 * 17955 * 17957)) hm) hP_lt
  have hq3_ub : q3 ≤ 246675 := by
    by_contra hnot
    have h3 : 246676 ≤ q3 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hm : 2376769725 * (1305 * 1307 * 246676) ≤ 2376769725 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo hq2_lo) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 2376769725 * (1305 * 1307 * 246676)) hm) hP_lt
  obtain ⟨PB, hPB, hcovB⟩ := covered_B0_67
  have hc_p5 : Nat.Coprime 1303 1824075 := by
    have hp1 : Nat.Coprime 1303 3 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp2 : Nat.Coprime 1303 5 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp3 : Nat.Coprime 1303 11 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp4 : Nat.Coprime 1303 67 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    rw [← hB_eq]
    exact (((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)
  obtain ⟨PM, hPM, hcovM⟩ := covered_scale_q hPB (by norm_num) hc_p5 hcovB (by norm_num)
  have hM_mul : 1824075 * 1303 = 2376769725 := by norm_num
  rw [hM_mul] at hPM
  have hc_q1 : q1.Coprime 2376769725 := by
    have hp1 : q1.Coprime 3 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp2 : q1.Coprime 5 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp3 : q1.Coprime 11 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp4 : q1.Coprime 67 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp5 : q1.Coprime 1303 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hPM (by omega) hc_q1 hcovM (by omega)
  have hc_q2 : q2.Coprime (2376769725 * q1) := by
    have hp1 : q2.Coprime 3 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp2 : q2.Coprime 5 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp3 : q2.Coprime 11 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp4 : q2.Coprime 67 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp5 : q2.Coprime 1303 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hqq : q2.Coprime q1 := (Nat.coprime_primes hq2 hq1).mpr (by omega)
    refine Nat.Coprime.mul_right ?_ hqq
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_q hP1 (by omega) hc_q2 hcov1 (by
    calc 24 * q2 + 24 ≤ 24 * 17954 + 24 := by omega
      _ ≤ 2336595872 * (1305 + 1) + 1 := by norm_num
      _ ≤ 2336595872 * (q1 + 1) + 1 := by gcongr)
  have hc_q3 : q3.Coprime (2376769725 * q1 * q2) := by
    have hp1 : q3.Coprime 3 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp2 : q3.Coprime 5 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp3 : q3.Coprime 11 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp4 : q3.Coprime 67 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp5 : q3.Coprime 1303 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hqq1 : q3.Coprime q1 := (Nat.coprime_primes hq3 hq1).mpr (by omega)
    have hqq2 : q3.Coprime q2 := (Nat.coprime_primes hq3 hq2).mpr (by omega)
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ hqq1) hqq2
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_q hP2 (by omega) hc_q3 hcov2 (by
    calc 24 * q3 + 24 ≤ 24 * 246675 + 24 := by omega
      _ ≤ 2336595872 * (1305 + 1) * (1307 + 1) + 1 := by norm_num
      _ ≤ 2336595872 * (q1 + 1) * (q2 + 1) + 1 := by gcongr)
  set m := 2376769725 * q1 * q2
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_mem : m ∈ n.properDivisors := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m : ∑ d ∈ m.divisors, d < 2 * m := def_sig hm_pos (hdef m hm_mem)
  have hsig_n_m : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * (q3 + 1) := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this, sum_divisors_mul_coprime (by dsimp [m]; exact hc_q3.symm), hq3.divisors, Finset.sum_pair hq3.ne_one.symm]; ring
  have he_ub : e < 2 * m := by
    have hn_mq : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    have : 2 * m * q3 + e < 2 * m * q3 + 2 * m := by
      calc 2 * m * q3 + e = 2 * n + e := by rw [hn_mq]; ring
        _ = ∑ d ∈ n.divisors, d := hse.symm
        _ = (∑ d ∈ m.divisors, d) * (q3 + 1) := hsig_n_m
        _ < (2 * m) * (q3 + 1) := Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
        _ = 2 * m * q3 + 2 * m := by ring
    exact Nat.lt_of_add_lt_add_left this
  have he_hi : e ≤ 2336595872 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have h2M : 2 * 2376769725 ≤ 2336595872 * (q3 + 1) := le_trans (by norm_num : 2 * 2376769725 ≤ 2336595872 * (1309 + 1)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq3_lo 1))
    have hm_bd : 2 * m ≤ 2336595872 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      dsimp [m]
      calc 2 * (2376769725 * q1 * q2) = (2 * 2376769725) * q1 * q2 := by ring
        _ ≤ (2336595872 * (q3 + 1)) * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.mul_le_mul_right q1 h2M)
        _ ≤ (2336595872 * (q3 + 1)) * (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ q1)) (Nat.le_succ q2)
        _ = 2336595872 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
    exact le_trans (le_of_lt he_ub) hm_bd
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov3 e he24 he_hi
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
  intro x hx
  have ⟨hx1, hx2⟩ := hP3 x (ht_sub hx)
  have hneq : 2376769725 * q1 * q2 * q3 = n := by rw [hn_eq]; ring
  exact Nat.mem_properDivisors.mpr ⟨hneq ▸ hx1, hneq ▸ hx2⟩
private lemma close_case_2_2 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1m : 1305 ≤ q1) (hq2m : q1 + 2 ≤ q2) (hq3m : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1)))))) < 10 ^ 21)
    (hweird : (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).properDivisors, d.Deficient) :
    False := by
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))
  have hq1_lo : 1305 ≤ q1 := hq1m
  have hq2_lo : 1307 ≤ q2 := by omega
  have hq3_lo : 1309 ≤ q3 := by omega
  have hM0_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 * 1303 ^ 1 = 159243571575 := by norm_num
  have hB_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 = 122213025 := by norm_num
  have hn_eq : n = 159243571575 * (q1 * q2 * q3) := by dsimp [n]; ring
  have hP_lt : 159243571575 * (q1 * q2 * q3) < 10 ^ 21 := hn_eq ▸ hn
  have hP_hi : q1 * q2 * q3 ≤ 6279688342 := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by norm_num : 0 < 159243571575)).mp (lt_of_lt_of_le hP_lt (by norm_num : 10 ^ 21 ≤ 159243571575 * (6279688342 + 1))))
  have hsig_eq : ∑ d ∈ n.divisors, d = 318502838472 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2), (67, 2), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hq1 | exact hq2 | exact hq3 | norm_num)
      (by simp [List.pairwise_cons]; refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega)
    have hprod_eq : (List.map (fun ((p, e) : ℕ × ℕ) => p ^ e) [(3, 2), (5, 2), (11, 2), (67, 2), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]).prod = n := by
      rw [hn_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      have hcM : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 * 1303 = 159243571575 := by norm_num
      linarith [congrArg (· * (q1 * q2 * q3)) hcM]
    rw [hprod_eq] at heq; rw [heq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    have hc : sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 2 * sigmaPE 1303 1 = 318502838472 := by norm_num [sigmaPE]
    rw [hs1 q1, hs1 q2, hs1 q3]; linarith [congrArg (· * ((q1 + 1) * (q2 + 1) * (q3 + 1))) hc]
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have hineq : 318502838472 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 159243571575 * (q1 * q2 * q3) + e := by
    rw [← hsig_eq, hse, hn_eq]; ring_nf; omega
  have he24 : 24 ≤ e := by
    have hP1 : q1 * q2 * q3 + 1 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by nlinarith
    have hP_pos : 1 ≤ q1 * q2 * q3 := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos)
    have : 318502838472 * (q1 * q2 * q3 + 1) ≤ 2 * 159243571575 * (q1 * q2 * q3) + e := le_trans (Nat.mul_le_mul_left _ hP1) hineq
    have hdiff : 24 ≤ (318502838472 - 2 * 159243571575) * (q1 * q2 * q3) + 318502838472 := by omega
    nlinarith
  have hq1_ub : q1 ≤ 1842 := by
    by_contra hnot
    have h1 : 1843 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h2 : 1845 ≤ q2 := le_trans (Nat.add_le_add_right h1 2) hq2m
    have h3 : 1847 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 159243571575 * (1843 * 1845 * 1847) ≤ 159243571575 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 159243571575 * (1843 * 1845 * 1847)) hm) hP_lt
  have hq2_ub : q2 ≤ 2192 := by
    by_contra hnot
    have h2 : 2193 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h3 : 2195 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 159243571575 * (1305 * 2193 * 2195) ≤ 159243571575 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 159243571575 * (1305 * 2193 * 2195)) hm) hP_lt
  have hq3_ub : q3 ≤ 3681 := by
    by_contra hnot
    have h3 : 3682 ≤ q3 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hm : 159243571575 * (1305 * 1307 * 3682) ≤ 159243571575 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo hq2_lo) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 159243571575 * (1305 * 1307 * 3682)) hm) hP_lt
  obtain ⟨PB, hPB, hcovB⟩ := covered_B0_67sq
  have hc_p5 : Nat.Coprime 1303 122213025 := by
    have hp1 : Nat.Coprime 1303 3 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp2 : Nat.Coprime 1303 5 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp3 : Nat.Coprime 1303 11 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp4 : Nat.Coprime 1303 67 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    rw [← hB_eq]
    exact (((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 2)
  obtain ⟨PM, hPM, hcovM⟩ := covered_scale_q hPB (by norm_num) hc_p5 hcovB (by norm_num)
  have hM_mul : 122213025 * 1303 = 159243571575 := by norm_num
  rw [hM_mul] at hPM
  have hc_q1 : q1.Coprime 159243571575 := by
    have hp1 : q1.Coprime 3 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp2 : q1.Coprime 5 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp3 : q1.Coprime 11 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp4 : q1.Coprime 67 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp5 : q1.Coprime 1303 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 2)).mul_right hp5
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hPM (by omega) hc_q1 hcovM (by omega)
  have hc_q2 : q2.Coprime (159243571575 * q1) := by
    have hp1 : q2.Coprime 3 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp2 : q2.Coprime 5 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp3 : q2.Coprime 11 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp4 : q2.Coprime 67 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp5 : q2.Coprime 1303 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hqq : q2.Coprime q1 := (Nat.coprime_primes hq2 hq1).mpr (by omega)
    refine Nat.Coprime.mul_right ?_ hqq
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 2)).mul_right hp5
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_q hP1 (by omega) hc_q2 hcov1 (by
    calc 24 * q2 + 24 ≤ 24 * 2192 + 24 := by omega
      _ ≤ 156586285128 * (1305 + 1) + 1 := by norm_num
      _ ≤ 156586285128 * (q1 + 1) + 1 := by gcongr)
  have hc_q3 : q3.Coprime (159243571575 * q1 * q2) := by
    have hp1 : q3.Coprime 3 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp2 : q3.Coprime 5 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp3 : q3.Coprime 11 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp4 : q3.Coprime 67 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp5 : q3.Coprime 1303 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hqq1 : q3.Coprime q1 := (Nat.coprime_primes hq3 hq1).mpr (by omega)
    have hqq2 : q3.Coprime q2 := (Nat.coprime_primes hq3 hq2).mpr (by omega)
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ hqq1) hqq2
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 2)).mul_right hp5
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_q hP2 (by omega) hc_q3 hcov2 (by
    calc 24 * q3 + 24 ≤ 24 * 3681 + 24 := by omega
      _ ≤ 156586285128 * (1305 + 1) * (1307 + 1) + 1 := by norm_num
      _ ≤ 156586285128 * (q1 + 1) * (q2 + 1) + 1 := by gcongr)
  set m := 159243571575 * q1 * q2
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_mem : m ∈ n.properDivisors := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m : ∑ d ∈ m.divisors, d < 2 * m := def_sig hm_pos (hdef m hm_mem)
  have hsig_n_m : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * (q3 + 1) := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this, sum_divisors_mul_coprime (by dsimp [m]; exact hc_q3.symm), hq3.divisors, Finset.sum_pair hq3.ne_one.symm]; ring
  have he_ub : e < 2 * m := by
    have hn_mq : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    have : 2 * m * q3 + e < 2 * m * q3 + 2 * m := by
      calc 2 * m * q3 + e = 2 * n + e := by rw [hn_mq]; ring
        _ = ∑ d ∈ n.divisors, d := hse.symm
        _ = (∑ d ∈ m.divisors, d) * (q3 + 1) := hsig_n_m
        _ < (2 * m) * (q3 + 1) := Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
        _ = 2 * m * q3 + 2 * m := by ring
    exact Nat.lt_of_add_lt_add_left this
  have he_hi : e ≤ 156586285128 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have h2M : 2 * 159243571575 ≤ 156586285128 * (q3 + 1) := le_trans (by norm_num : 2 * 159243571575 ≤ 156586285128 * (1309 + 1)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq3_lo 1))
    have hm_bd : 2 * m ≤ 156586285128 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      dsimp [m]
      calc 2 * (159243571575 * q1 * q2) = (2 * 159243571575) * q1 * q2 := by ring
        _ ≤ (156586285128 * (q3 + 1)) * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.mul_le_mul_right q1 h2M)
        _ ≤ (156586285128 * (q3 + 1)) * (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ q1)) (Nat.le_succ q2)
        _ = 156586285128 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
    exact le_trans (le_of_lt he_ub) hm_bd
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov3 e he24 he_hi
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
  intro x hx
  have ⟨hx1, hx2⟩ := hP3 x (ht_sub hx)
  have hneq : 159243571575 * q1 * q2 * q3 = n := by rw [hn_eq]; ring
  exact Nat.mem_properDivisors.mpr ⟨hneq ▸ hx1, hneq ▸ hx2⟩
private lemma close_case_3_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1m : 1305 ≤ q1) (hq2m : q1 + 2 ≤ q2) (hq3m : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * (5 ^ 2 * (11 ^ 3 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1)))))) < 10 ^ 21)
    (hweird : (3 ^ 2 * (5 ^ 2 * (11 ^ 3 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * (5 ^ 2 * (11 ^ 3 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).properDivisors, d.Deficient) :
    False := by
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 3 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))
  have hq1_lo : 1305 ≤ q1 := hq1m
  have hq2_lo : 1307 ≤ q2 := by omega
  have hq3_lo : 1309 ≤ q3 := by omega
  have hM0_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 1 * 1303 ^ 1 = 26144466975 := by norm_num
  have hB_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 1 = 20064825 := by norm_num
  have hn_eq : n = 26144466975 * (q1 * q2 * q3) := by dsimp [n]; ring
  have hP_lt : 26144466975 * (q1 * q2 * q3) < 10 ^ 21 := hn_eq ▸ hn
  have hP_hi : q1 * q2 * q3 ≤ 38249010811 := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by norm_num : 0 < 26144466975)).mp (lt_of_lt_of_le hP_lt (by norm_num : 10 ^ 21 ≤ 26144466975 * (38249010811 + 1))))
  have hsig_eq : ∑ d ∈ n.divisors, d = 52315770624 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 3), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hq1 | exact hq2 | exact hq3 | norm_num)
      (by simp [List.pairwise_cons]; refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega)
    have hprod_eq : (List.map (fun ((p, e) : ℕ × ℕ) => p ^ e) [(3, 2), (5, 2), (11, 3), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]).prod = n := by
      rw [hn_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      have hcM : 3 ^ 2 * 5 ^ 2 * 11 ^ 3 * 67 ^ 1 * 1303 = 26144466975 := by norm_num
      linarith [congrArg (· * (q1 * q2 * q3)) hcM]
    rw [hprod_eq] at heq; rw [heq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    have hc : sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 3 * sigmaPE 67 1 * sigmaPE 1303 1 = 52315770624 := by norm_num [sigmaPE]
    rw [hs1 q1, hs1 q2, hs1 q3]; linarith [congrArg (· * ((q1 + 1) * (q2 + 1) * (q3 + 1))) hc]
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have hineq : 52315770624 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 26144466975 * (q1 * q2 * q3) + e := by
    rw [← hsig_eq, hse, hn_eq]; ring_nf; omega
  have he24 : 24 ≤ e := by
    have hP1 : q1 * q2 * q3 + 1 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by nlinarith
    have hP_pos : 1 ≤ q1 * q2 * q3 := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos)
    have : 52315770624 * (q1 * q2 * q3 + 1) ≤ 2 * 26144466975 * (q1 * q2 * q3) + e := le_trans (Nat.mul_le_mul_left _ hP1) hineq
    have hdiff : 24 ≤ (52315770624 - 2 * 26144466975) * (q1 * q2 * q3) + 52315770624 := by omega
    nlinarith
  have hq1_ub : q1 ≤ 3367 := by
    by_contra hnot
    have h1 : 3368 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h2 : 3370 ≤ q2 := le_trans (Nat.add_le_add_right h1 2) hq2m
    have h3 : 3372 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 26144466975 * (3368 * 3370 * 3372) ≤ 26144466975 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 26144466975 * (3368 * 3370 * 3372)) hm) hP_lt
  have hq2_ub : q2 ≤ 5412 := by
    by_contra hnot
    have h2 : 5413 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h3 : 5415 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 26144466975 * (1305 * 5413 * 5415) ≤ 26144466975 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 26144466975 * (1305 * 5413 * 5415)) hm) hP_lt
  have hq3_ub : q3 ≤ 22425 := by
    by_contra hnot
    have h3 : 22426 ≤ q3 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hm : 26144466975 * (1305 * 1307 * 22426) ≤ 26144466975 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo hq2_lo) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 26144466975 * (1305 * 1307 * 22426)) hm) hP_lt
  obtain ⟨PB, hPB, hcovB⟩ := covered_B0_3_67
  have hc_p5 : Nat.Coprime 1303 20064825 := by
    have hp1 : Nat.Coprime 1303 3 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp2 : Nat.Coprime 1303 5 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp3 : Nat.Coprime 1303 11 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp4 : Nat.Coprime 1303 67 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    rw [← hB_eq]
    exact (((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 3)).mul_right (hp4.pow_right 1)
  obtain ⟨PM, hPM, hcovM⟩ := covered_scale_q hPB (by norm_num) hc_p5 hcovB (by norm_num)
  have hM_mul : 20064825 * 1303 = 26144466975 := by norm_num
  rw [hM_mul] at hPM
  have hc_q1 : q1.Coprime 26144466975 := by
    have hp1 : q1.Coprime 3 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp2 : q1.Coprime 5 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp3 : q1.Coprime 11 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp4 : q1.Coprime 67 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp5 : q1.Coprime 1303 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 3)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hPM (by omega) hc_q1 hcovM (by omega)
  have hc_q2 : q2.Coprime (26144466975 * q1) := by
    have hp1 : q2.Coprime 3 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp2 : q2.Coprime 5 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp3 : q2.Coprime 11 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp4 : q2.Coprime 67 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp5 : q2.Coprime 1303 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hqq : q2.Coprime q1 := (Nat.coprime_primes hq2 hq1).mpr (by omega)
    refine Nat.Coprime.mul_right ?_ hqq
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 3)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_q hP1 (by omega) hc_q2 hcov1 (by
    calc 24 * q2 + 24 ≤ 24 * 5412 + 24 := by omega
      _ ≤ 25758683968 * (1305 + 1) + 1 := by norm_num
      _ ≤ 25758683968 * (q1 + 1) + 1 := by gcongr)
  have hc_q3 : q3.Coprime (26144466975 * q1 * q2) := by
    have hp1 : q3.Coprime 3 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp2 : q3.Coprime 5 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp3 : q3.Coprime 11 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp4 : q3.Coprime 67 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp5 : q3.Coprime 1303 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hqq1 : q3.Coprime q1 := (Nat.coprime_primes hq3 hq1).mpr (by omega)
    have hqq2 : q3.Coprime q2 := (Nat.coprime_primes hq3 hq2).mpr (by omega)
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ hqq1) hqq2
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 3)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_q hP2 (by omega) hc_q3 hcov2 (by
    calc 24 * q3 + 24 ≤ 24 * 22425 + 24 := by omega
      _ ≤ 25758683968 * (1305 + 1) * (1307 + 1) + 1 := by norm_num
      _ ≤ 25758683968 * (q1 + 1) * (q2 + 1) + 1 := by gcongr)
  set m := 26144466975 * q1 * q2
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_mem : m ∈ n.properDivisors := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m : ∑ d ∈ m.divisors, d < 2 * m := def_sig hm_pos (hdef m hm_mem)
  have hsig_n_m : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * (q3 + 1) := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this, sum_divisors_mul_coprime (by dsimp [m]; exact hc_q3.symm), hq3.divisors, Finset.sum_pair hq3.ne_one.symm]; ring
  have he_ub : e < 2 * m := by
    have hn_mq : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    have : 2 * m * q3 + e < 2 * m * q3 + 2 * m := by
      calc 2 * m * q3 + e = 2 * n + e := by rw [hn_mq]; ring
        _ = ∑ d ∈ n.divisors, d := hse.symm
        _ = (∑ d ∈ m.divisors, d) * (q3 + 1) := hsig_n_m
        _ < (2 * m) * (q3 + 1) := Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
        _ = 2 * m * q3 + 2 * m := by ring
    exact Nat.lt_of_add_lt_add_left this
  have he_hi : e ≤ 25758683968 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have h2M : 2 * 26144466975 ≤ 25758683968 * (q3 + 1) := le_trans (by norm_num : 2 * 26144466975 ≤ 25758683968 * (1309 + 1)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq3_lo 1))
    have hm_bd : 2 * m ≤ 25758683968 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      dsimp [m]
      calc 2 * (26144466975 * q1 * q2) = (2 * 26144466975) * q1 * q2 := by ring
        _ ≤ (25758683968 * (q3 + 1)) * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.mul_le_mul_right q1 h2M)
        _ ≤ (25758683968 * (q3 + 1)) * (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ q1)) (Nat.le_succ q2)
        _ = 25758683968 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
    exact le_trans (le_of_lt he_ub) hm_bd
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov3 e he24 he_hi
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
  intro x hx
  have ⟨hx1, hx2⟩ := hP3 x (ht_sub hx)
  have hneq : 26144466975 * q1 * q2 * q3 = n := by rw [hn_eq]; ring
  exact Nat.mem_properDivisors.mpr ⟨hneq ▸ hx1, hneq ▸ hx2⟩
private lemma close_case_4_1 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1m : 1305 ≤ q1) (hq2m : q1 + 2 ≤ q2) (hq3m : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * (5 ^ 2 * (11 ^ 4 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1)))))) < 10 ^ 21)
    (hweird : (3 ^ 2 * (5 ^ 2 * (11 ^ 4 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * (5 ^ 2 * (11 ^ 4 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).properDivisors, d.Deficient) :
    False := by
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 4 * (67 ^ 1 * (1303 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))
  have hq1_lo : 1305 ≤ q1 := hq1m
  have hq2_lo : 1307 ≤ q2 := by omega
  have hq3_lo : 1309 ≤ q3 := by omega
  have hM0_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 1 * 1303 ^ 1 = 287589136725 := by norm_num
  have hB_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 1 = 220713075 := by norm_num
  have hn_eq : n = 287589136725 * (q1 * q2 * q3) := by dsimp [n]; ring
  have hP_lt : 287589136725 * (q1 * q2 * q3) < 10 ^ 21 := hn_eq ▸ hn
  have hP_hi : q1 * q2 * q3 ≤ 3477182801 := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by norm_num : 0 < 287589136725)).mp (lt_of_lt_of_le hP_lt (by norm_num : 10 ^ 21 ≤ 287589136725 * (3477182801 + 1))))
  have hsig_eq : ∑ d ∈ n.divisors, d = 575509211680 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 4), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]
      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hq1 | exact hq2 | exact hq3 | norm_num)
      (by simp [List.pairwise_cons]; refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega)
    have hprod_eq : (List.map (fun ((p, e) : ℕ × ℕ) => p ^ e) [(3, 2), (5, 2), (11, 4), (67, 1), (1303, 1), (q1, 1), (q2, 1), (q3, 1)]).prod = n := by
      rw [hn_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      have hcM : 3 ^ 2 * 5 ^ 2 * 11 ^ 4 * 67 ^ 1 * 1303 = 287589136725 := by norm_num
      linarith [congrArg (· * (q1 * q2 * q3)) hcM]
    rw [hprod_eq] at heq; rw [heq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    have hc : sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 4 * sigmaPE 67 1 * sigmaPE 1303 1 = 575509211680 := by norm_num [sigmaPE]
    rw [hs1 q1, hs1 q2, hs1 q3]; linarith [congrArg (· * ((q1 + 1) * (q2 + 1) * (q3 + 1))) hc]
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have hineq : 575509211680 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 287589136725 * (q1 * q2 * q3) + e := by
    rw [← hsig_eq, hse, hn_eq]; ring_nf; omega
  have he24 : 24 ≤ e := by
    have hP1 : q1 * q2 * q3 + 1 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by nlinarith
    have hP_pos : 1 ≤ q1 * q2 * q3 := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos)
    have : 575509211680 * (q1 * q2 * q3 + 1) ≤ 2 * 287589136725 * (q1 * q2 * q3) + e := le_trans (Nat.mul_le_mul_left _ hP1) hineq
    have hdiff : 24 ≤ (575509211680 - 2 * 287589136725) * (q1 * q2 * q3) + 575509211680 := by omega
    nlinarith
  have hq1_ub : q1 ≤ 1512 := by
    by_contra hnot
    have h1 : 1513 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h2 : 1515 ≤ q2 := le_trans (Nat.add_le_add_right h1 2) hq2m
    have h3 : 1517 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 287589136725 * (1513 * 1515 * 1517) ≤ 287589136725 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 287589136725 * (1513 * 1515 * 1517)) hm) hP_lt
  have hq2_ub : q2 ≤ 1631 := by
    by_contra hnot
    have h2 : 1632 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h3 : 1634 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 287589136725 * (1305 * 1632 * 1634) ≤ 287589136725 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 287589136725 * (1305 * 1632 * 1634)) hm) hP_lt
  have hq3_ub : q3 ≤ 2038 := by
    by_contra hnot
    have h3 : 2039 ≤ q3 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hm : 287589136725 * (1305 * 1307 * 2039) ≤ 287589136725 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo hq2_lo) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 287589136725 * (1305 * 1307 * 2039)) hm) hP_lt
  obtain ⟨PB, hPB, hcovB⟩ := covered_B0_4_67
  have hc_p5 : Nat.Coprime 1303 220713075 := by
    have hp1 : Nat.Coprime 1303 3 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp2 : Nat.Coprime 1303 5 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp3 : Nat.Coprime 1303 11 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp4 : Nat.Coprime 1303 67 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    rw [← hB_eq]
    exact (((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 4)).mul_right (hp4.pow_right 1)
  obtain ⟨PM, hPM, hcovM⟩ := covered_scale_q hPB (by norm_num) hc_p5 hcovB (by norm_num)
  have hM_mul : 220713075 * 1303 = 287589136725 := by norm_num
  rw [hM_mul] at hPM
  have hc_q1 : q1.Coprime 287589136725 := by
    have hp1 : q1.Coprime 3 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp2 : q1.Coprime 5 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp3 : q1.Coprime 11 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp4 : q1.Coprime 67 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp5 : q1.Coprime 1303 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 4)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hPM (by omega) hc_q1 hcovM (by omega)
  have hc_q2 : q2.Coprime (287589136725 * q1) := by
    have hp1 : q2.Coprime 3 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp2 : q2.Coprime 5 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp3 : q2.Coprime 11 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp4 : q2.Coprime 67 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp5 : q2.Coprime 1303 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hqq : q2.Coprime q1 := (Nat.coprime_primes hq2 hq1).mpr (by omega)
    refine Nat.Coprime.mul_right ?_ hqq
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 4)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_q hP1 (by omega) hc_q2 hcov1 (by
    calc 24 * q2 + 24 ≤ 24 * 1631 + 24 := by omega
      _ ≤ 283401653024 * (1305 + 1) + 1 := by norm_num
      _ ≤ 283401653024 * (q1 + 1) + 1 := by gcongr)
  have hc_q3 : q3.Coprime (287589136725 * q1 * q2) := by
    have hp1 : q3.Coprime 3 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp2 : q3.Coprime 5 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp3 : q3.Coprime 11 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp4 : q3.Coprime 67 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp5 : q3.Coprime 1303 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hqq1 : q3.Coprime q1 := (Nat.coprime_primes hq3 hq1).mpr (by omega)
    have hqq2 : q3.Coprime q2 := (Nat.coprime_primes hq3 hq2).mpr (by omega)
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ hqq1) hqq2
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 4)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_q hP2 (by omega) hc_q3 hcov2 (by
    calc 24 * q3 + 24 ≤ 24 * 2038 + 24 := by omega
      _ ≤ 283401653024 * (1305 + 1) * (1307 + 1) + 1 := by norm_num
      _ ≤ 283401653024 * (q1 + 1) * (q2 + 1) + 1 := by gcongr)
  set m := 287589136725 * q1 * q2
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_mem : m ∈ n.properDivisors := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m : ∑ d ∈ m.divisors, d < 2 * m := def_sig hm_pos (hdef m hm_mem)
  have hsig_n_m : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * (q3 + 1) := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this, sum_divisors_mul_coprime (by dsimp [m]; exact hc_q3.symm), hq3.divisors, Finset.sum_pair hq3.ne_one.symm]; ring
  have he_ub : e < 2 * m := by
    have hn_mq : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    have : 2 * m * q3 + e < 2 * m * q3 + 2 * m := by
      calc 2 * m * q3 + e = 2 * n + e := by rw [hn_mq]; ring
        _ = ∑ d ∈ n.divisors, d := hse.symm
        _ = (∑ d ∈ m.divisors, d) * (q3 + 1) := hsig_n_m
        _ < (2 * m) * (q3 + 1) := Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
        _ = 2 * m * q3 + 2 * m := by ring
    exact Nat.lt_of_add_lt_add_left this
  have he_hi : e ≤ 283401653024 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have h2M : 2 * 287589136725 ≤ 283401653024 * (q3 + 1) := le_trans (by norm_num : 2 * 287589136725 ≤ 283401653024 * (1309 + 1)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq3_lo 1))
    have hm_bd : 2 * m ≤ 283401653024 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      dsimp [m]
      calc 2 * (287589136725 * q1 * q2) = (2 * 287589136725) * q1 * q2 := by ring
        _ ≤ (283401653024 * (q3 + 1)) * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.mul_le_mul_right q1 h2M)
        _ ≤ (283401653024 * (q3 + 1)) * (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ q1)) (Nat.le_succ q2)
        _ = 283401653024 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
    exact le_trans (le_of_lt he_ub) hm_bd
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov3 e he24 he_hi
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
  intro x hx
  have ⟨hx1, hx2⟩ := hP3 x (ht_sub hx)
  have hneq : 287589136725 * q1 * q2 * q3 = n := by rw [hn_eq]; ring
  exact Nat.mem_properDivisors.mpr ⟨hneq ▸ hx1, hneq ▸ hx2⟩

private lemma close_main :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 2, true), (11, 2, false), (67, 1, false), (1303, 1, false)] 1305 3 (10 ^ 21) := by
  intro closes xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ n hn hweird hdef
  have hxsl : xs.length = 5 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5', e5⟩, _ | ⟨⟨p11, e11⟩, _ | ⟨⟨p67, e67⟩, _ | ⟨⟨pp, ep⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at hxsl)
  rcases hxs with _ | ⟨⟨_, h3a, h3b, h3c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h5a, h5b, h5c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h11a, h11b, h11c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h67a, h67b, h67c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, hpa, hpb, _⟩, hxs⟩
  dsimp at h3a h3b h3c h5a h5b h5c h11a h11b h11c h67a h67b h67c hpa hpb
  subst h3a; subst h5a; subst h11a; subst h67a; subst hpa
  have he3e : e3 = 2 := (h3c rfl).symm
  have he5e : e5 = 2 := (h5c rfl).symm
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try (exfalso; simp at hlen)
  rcases hys with ⟨hq1m, _, hq1, _, hf1, hq2m, _, hq2, _, hf2, hq3m, _, hq3, _, hf3, _⟩
  have hndef : n = 3 ^ e3 * (5 ^ e5 * (11 ^ e11 * (67 ^ e67 * (1303 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3)))))) := by dsimp [n]; simp
  rw [hndef] at hn hweird hdef; clear hndef n
  set n := 3 ^ e3 * (5 ^ e5 * (11 ^ e11 * (67 ^ e67 * (1303 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))))
  clear hxs
  have hq1_lo : 1305 ≤ q1 := hq1m
  have hq2_lo : 1307 ≤ q2 := by omega
  have hq3_lo : 1309 ≤ q3 := by omega
  have hlb_q1 : 1305 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
  have hlb_q2 : 1307 ≤ q2 ^ f2 := le_trans hq2_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
  have hlb_q3 : 1309 ≤ q3 ^ f3 := le_trans hq3_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
  have hlb_11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) h11b
  have hlb_67 : 67 ^ 1 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide : 0 < 67) h67b
  have hlb_p : 1303 ^ 1 ≤ 1303 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 1303) hpb
  have hf1e : f1 = 1 := by
    by_contra hne; have h2 : 2 ≤ f1 := by omega
    have hq12 : 1305 * 1305 ≤ q1 ^ f1 := by calc 1305 * 1305 ≤ q1 ^ 2 := by nlinarith
      _ ≤ q1 ^ f1 := Nat.pow_le_pow_right (by omega : 1 ≤ q1) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 1 * ((1305 * 1305) * (1307 * 1309)))))) ≤ n := by
      dsimp [n]; rw [he3e, he5e]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul hlb_11 (Nat.mul_le_mul hlb_67 (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hq12 (Nat.mul_le_mul hlb_q2 hlb_q3)))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have hf2e : f2 = 1 := by
    by_contra hne; have h2 : 2 ≤ f2 := by omega
    have hq22 : 1307 * 1307 ≤ q2 ^ f2 := by calc 1307 * 1307 ≤ q2 ^ 2 := by nlinarith
      _ ≤ q2 ^ f2 := Nat.pow_le_pow_right (by omega : 1 ≤ q2) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 1 * (1305 * ((1307 * 1307) * 1309)))))) ≤ n := by
      dsimp [n]; rw [he3e, he5e]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul hlb_11 (Nat.mul_le_mul hlb_67 (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hq22 hlb_q3)))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have hf3e : f3 = 1 := by
    by_contra hne; have h2 : 2 ≤ f3 := by omega
    have hq32 : 1309 * 1309 ≤ q3 ^ f3 := by calc 1309 * 1309 ≤ q3 ^ 2 := by nlinarith
      _ ≤ q3 ^ f3 := Nat.pow_le_pow_right (by omega : 1 ≤ q3) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 1 * (1305 * (1307 * (1309 * 1309))))))) ≤ n := by
      dsimp [n]; rw [he3e, he5e]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul hlb_11 (Nat.mul_le_mul hlb_67 (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hlb_q2 hq32)))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have hepe : ep = 1 := by
    by_contra hne; have h2 : 2 ≤ ep := by omega
    have hp2 : 1303 ^ 2 ≤ 1303 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 1303) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (1303 ^ 2 * (1305 * (1307 * 1309)))))) ≤ n := by
      dsimp [n]; rw [he3e, he5e]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul hlb_11 (Nat.mul_le_mul hlb_67 (Nat.mul_le_mul hp2 (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hlb_q2 hlb_q3)))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have he67_le : e67 ≤ 2 := by
    by_contra hnot; have h3 : 3 ≤ e67 := by omega
    have h673 : 67 ^ 3 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide : 0 < 67) h3
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 3 * (1303 ^ 1 * (1305 * (1307 * 1309)))))) ≤ n := by
      dsimp [n]; rw [he3e, he5e]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul hlb_11 (Nat.mul_le_mul h673 (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hlb_q2 hlb_q3)))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have he11_le : e11 ≤ 4 := by
    by_contra hnot; have h5 : 5 ≤ e11 := by omega
    have h115 : 11 ^ 5 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) h5
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 5 * (67 ^ 1 * (1303 ^ 1 * (1305 * (1307 * 1309)))))) ≤ n := by
      dsimp [n]; rw [he3e, he5e]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul h115 (Nat.mul_le_mul hlb_67 (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hlb_q2 hlb_q3)))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have hnot_both : ¬ (3 ≤ e11 ∧ 2 ≤ e67) := by
    rintro ⟨h113, h672⟩
    have h1 : 11 ^ 3 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) h113
    have h2 : 67 ^ 2 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide : 0 < 67) h672
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 3 * (67 ^ 2 * (1303 ^ 1 * (1305 * (1307 * 1309)))))) ≤ n := by
      dsimp [n]; rw [he3e, he5e]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hlb_q2 hlb_q3)))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  subst he3e; subst he5e; subst hepe; subst hf1e; subst hf2e; subst hf3e
  by_cases he11e : e11 = 2
  · subst he11e
    by_cases he67e : e67 = 1
    · subst he67e; exact close_case_2_1 hq1 hq2 hq3 hq1m hq2m hq3m hn hweird hdef
    · have he67e : e67 = 2 := by omega
      subst he67e; exact close_case_2_2 hq1 hq2 hq3 hq1m hq2m hq3m hn hweird hdef
  · have he67e : e67 = 1 := by omega
    subst he67e
    by_cases he11e : e11 = 3
    · subst he11e; exact close_case_3_1 hq1 hq2 hq3 hq1m hq2m hq3m hn hweird hdef
    · have he11e : e11 = 4 := by omega
      subst he11e; exact close_case_4_1 hq1 hq2 hq3 hq1m hq2m hq3m hn hweird hdef

end Erdos470_1303

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H3_R1.H1 :=
  Erdos470_1303.close_main

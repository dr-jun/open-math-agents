import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

namespace E470_67_C2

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

private lemma close_p5_range {p5 ep q1 f1 q2 f2 q3 f3 : ℕ}
    (hp5 : p5.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hp5_lo : 1659 ≤ p5) (hp5_hi : p5 ≤ 2018)
    (hq1m : p5 + 2 ≤ q1) (hq2m : q1 + 2 ≤ q2) (hq3m : q2 + 2 ≤ q3)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hn : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3)))))) < 10 ^ 21)
    (hweird : (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))))).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))))).properDivisors, d.Deficient) :
    False := by
  have hq1_lo : 1661 ≤ q1 := by omega
  have hq2_lo : 1663 ≤ q2 := by omega
  have hq3_lo : 1665 ≤ q3 := by omega
  have hlb_p : p5 ≤ p5 ^ ep := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p5) hep
  have hlb_q1 : q1 ≤ q1 ^ f1 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1
  have hlb_q2 : q2 ≤ q2 ^ f2 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2
  have hlb_q3 : q3 ≤ q3 ^ f3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3
  have hB_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 = 1824075 := by norm_num
  have hrew_n : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3)))))) =
      1824075 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))) := by rw [← hB_eq]; ring
  have hne_ge2 : ∀ a b c d : ℕ, 1659 ≤ a → 1661 ≤ b → 1663 ≤ c → 1665 ≤ d →
      a ≤ p5 ^ ep → b ≤ q1 ^ f1 → c ≤ q2 ^ f2 → d ≤ q3 ^ f3 →
      10 ^ 21 ≤ 1824075 * (a * (b * (c * d))) → False := fun a b c d _ _ _ _ ha hb hc hd hbig => by
    have hle : 1824075 * (a * (b * (c * d))) ≤ 1824075 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hd)))
    rw [hrew_n] at hn; omega
  have hep1 : ep = 1 := by
    by_contra h; have h2 : 2 ≤ ep := by omega
    exact hne_ge2 (1659 * 1659) 1661 1663 1665 (by decide) (by decide) (by decide) (by decide)
      (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 1 ≤ p5) h2)) (by omega) (by omega) (by omega) (by norm_num)
  have hf1_1 : f1 = 1 := by
    by_contra h; have h2 : 2 ≤ f1 := by omega
    exact hne_ge2 1659 (1661 * 1661) 1663 1665 (by decide) (by decide) (by decide) (by decide)
      (by omega) (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 1 ≤ q1) h2)) (by omega) (by omega) (by norm_num)
  have hf2_1 : f2 = 1 := by
    by_contra h; have h2 : 2 ≤ f2 := by omega
    exact hne_ge2 1659 1661 (1663 * 1663) 1665 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 1 ≤ q2) h2)) (by omega) (by norm_num)
  have hf3_1 : f3 = 1 := by
    by_contra h; have h2 : 2 ≤ f3 := by omega
    exact hne_ge2 1659 1661 1663 (1665 * 1665) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 1 ≤ q3) h2)) (by norm_num)
  subst hep1; subst hf1_1; subst hf2_1; subst hf3_1
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (p5 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))
  set M := 1824075 * p5
  set sM := 3644732 * (p5 + 1)
  set hiM := 1791868 * (p5 + 1)
  have hn_eq : n = M * (q1 * q2 * q3) := by dsimp [n, M]; rw [← hB_eq]; ring
  have hP_lt : M * (q1 * q2 * q3) < 10 ^ 21 := hn_eq ▸ hn
  set Pmax := (10 ^ 21 - 1) / M
  have hP_hi : q1 * q2 * q3 ≤ Pmax := (Nat.le_div_iff_mul_le (by dsimp [M]; positivity)).mpr (by rw [mul_comm]; omega)
  have hsig_eq : ∑ d ∈ n.divisors, d = sM * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2), (67, 1), (p5, 1), (q1, 1), (q2, 1), (q3, 1)]
      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hp5 | exact hq1 | exact hq2 | exact hq3 | norm_num)
      (by simp [List.pairwise_cons]; refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega)
    have hprod_eq : (List.map (fun ((p, e) : ℕ × ℕ) => p ^ e) [(3, 2), (5, 2), (11, 2), (67, 1), (p5, 1), (q1, 1), (q2, 1), (q3, 1)]).prod = n := by
      dsimp [n]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
    rw [hprod_eq] at heq; rw [heq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    have hc : sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 1 = 3644732 := by norm_num [sigmaPE]
    rw [hs1 p5, hs1 q1, hs1 q2, hs1 q3]; dsimp [sM]; linarith [congrArg (· * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1))) hc]
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have hineq : sM * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * M * (q1 * q2 * q3) + e := by
    rw [← hsig_eq, hse, hn_eq]; ring_nf; omega
  have h2M_ge : sM ≤ 2 * M := by
    dsimp [sM, M]
    have hmul : 3644732 ≤ 3418 * p5 := le_trans (by norm_num) (Nat.mul_le_mul_left 3418 hp5_lo)
    have heq : 3644732 * (p5 + 1) + 3418 * p5 = 2 * (1824075 * p5) + 3644732 := by ring
    exact Nat.le_of_add_le_add_right (by rw [heq]; exact Nat.add_le_add_left hmul _)
  have hPmax_safe : (2 * M - sM + 24) ^ 3 * Pmax < 27 * sM ^ 3 := by
    have hsub_eq : 2 * M - sM = 3418 * p5 - 3644732 := by dsimp [M, sM]; omega
    have hPM_ub : Pmax * M ≤ 10 ^ 21 := le_trans (Nat.div_mul_le_self _ _) (by omega)
    have hrange : ∀ lo hi C : ℕ, lo ≤ p5 → p5 ≤ hi →
        C = 2 * (1824075 * hi) - 3644732 * (hi + 1) + 24 →
        C ^ 3 * 10 ^ 21 < 27 * (3644732 * (hi + 1)) ^ 3 * (1824075 * lo) →
        (2 * M - sM + 24) * (hi + 1) ≤ C * (p5 + 1) →
        (2 * M - sM + 24) ^ 3 * Pmax < 27 * sM ^ 3 := by
      intro lo hi C hlo hhi _ hCbd hnum_le
      have hM_ge : 1824075 * lo ≤ M := Nat.mul_le_mul_left _ hlo
      have h3 : (2 * M - sM + 24) ^ 3 * (hi + 1) ^ 3 ≤ C ^ 3 * (p5 + 1) ^ 3 := by
        have := Nat.pow_le_pow_left hnum_le 3; simpa [mul_pow] using this
      have hmul_p := Nat.mul_le_mul_right Pmax h3
      have hmul_s : (C ^ 3 * Pmax) * M ≤ C ^ 3 * 10 ^ 21 := by
        calc _ = C ^ 3 * (Pmax * M) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hPM_ub
      have hlt_s := lt_of_le_of_lt hmul_s (lt_of_lt_of_le hCbd (Nat.mul_le_mul_left _ hM_ge))
      have hlt_p : C ^ 3 * Pmax < 27 * (3644732 * (hi + 1)) ^ 3 :=
        Nat.lt_of_mul_lt_mul_right hlt_s
      have hfin := lt_of_le_of_lt (by
        calc (2 * M - sM + 24) ^ 3 * Pmax * (hi + 1) ^ 3 = (2 * M - sM + 24) ^ 3 * (hi + 1) ^ 3 * Pmax := by ring
          _ ≤ C ^ 3 * (p5 + 1) ^ 3 * Pmax := hmul_p
          _ = (C ^ 3 * Pmax) * (p5 + 1) ^ 3 := by ring)
        (Nat.mul_lt_mul_of_pos_right hlt_p (by positivity : 0 < (p5 + 1) ^ 3))
      have hR : 27 * (3644732 * (hi + 1)) ^ 3 * (p5 + 1) ^ 3 = 27 * sM ^ 3 * (hi + 1) ^ 3 := by dsimp [sM]; ring
      rw [hR] at hfin
      exact Nat.lt_of_mul_lt_mul_right hfin
    by_cases hmid : p5 ≤ 1850
    · exact hrange 1659 1850 2678592 hp5_lo hmid (by norm_num) (by norm_num) (by rw [hsub_eq]; omega)
    · exact hrange 1851 2018 3252816 (Nat.lt_of_not_ge hmid) hp5_hi (by norm_num) (by norm_num) (by rw [hsub_eq]; omega)
  have he24 : 24 ≤ e :=
    e_ge24_amgm3 (by dsimp [M]; positivity) (by dsimp [sM]; positivity)
      (by omega) (by omega) (by omega) hP_hi h2M_ge hPmax_safe hineq
  have hM_min : 1824075 * 1659 ≤ M := Nat.mul_le_mul_left _ hp5_lo
  have hq1_ub : q1 ≤ 6911 := by
    by_contra hnot
    have h1 : 6912 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h2 : 6914 ≤ q2 := le_trans (Nat.add_le_add_right h1 2) hq2m
    have h3 : 6916 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : (1824075 * 1659) * (6912 * 6914 * 6916) ≤ M * (q1 * q2 * q3) :=
      Nat.mul_le_mul hM_min (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ (1824075 * 1659) * (6912 * 6914 * 6916)) hm) hP_lt
  have hq2_ub : q2 ≤ 14103 := by
    by_contra hnot
    have h2 : 14104 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h3 : 14106 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : (1824075 * 1659) * (1661 * 14104 * 14106) ≤ M * (q1 * q2 * q3) :=
      Nat.mul_le_mul hM_min (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ (1824075 * 1659) * (1661 * 14104 * 14106)) hm) hP_lt
  have hq3_ub : q3 ≤ 119632 := by
    by_contra hnot
    have h3 : 119633 ≤ q3 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hm : (1824075 * 1659) * (1661 * 1663 * 119633) ≤ M * (q1 * q2 * q3) :=
      Nat.mul_le_mul hM_min (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo hq2_lo) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ (1824075 * 1659) * (1661 * 1663 * 119633)) hm) hP_lt
  obtain ⟨PB, hPB, hcovB⟩ := covered_B0_67
  have hcopB : ∀ r : ℕ, r.Prime → 68 ≤ r → r.Coprime 1824075 := fun r hr hr68 => by
    have hp1 : r.Coprime 3 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    have hp2 : r.Coprime 5 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    have hp3 : r.Coprime 11 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    have hp4 : r.Coprime 67 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    rw [← hB_eq]
    exact (((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)
  have hc_p5 : p5.Coprime 1824075 := hcopB p5 hp5 (by omega)
  obtain ⟨PM, hPM, hcovM⟩ := covered_scale_q hPB (by omega) hc_p5 hcovB (by omega)
  have hc_q1 : q1.Coprime M := (hcopB q1 hq1 (by omega)).mul_right ((Nat.coprime_primes hq1 hp5).mpr (by omega))
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hPM (by omega) hc_q1 hcovM (by
    calc 24 * q1 + 24 ≤ 24 * 6911 + 24 := by omega
      _ ≤ 1791868 * 1660 + 1 := by norm_num
      _ ≤ hiM + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 1791868 (Nat.succ_le_succ hp5_lo)) 1)
  have hc_q2 : q2.Coprime (M * q1) := ((hcopB q2 hq2 (by omega)).mul_right ((Nat.coprime_primes hq2 hp5).mpr (by omega))).mul_right ((Nat.coprime_primes hq2 hq1).mpr (by omega))
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_q hP1 (by omega) hc_q2 hcov1 (by
    calc 24 * q2 + 24 ≤ 24 * 14103 + 24 := by omega
      _ ≤ 1791868 * 1660 * 1662 + 1 := by norm_num
      _ ≤ hiM * (q1 + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 1791868 (Nat.succ_le_succ hp5_lo)) (Nat.succ_le_succ hq1_lo)) 1)
  have hc_q3 : q3.Coprime (M * q1 * q2) := (((hcopB q3 hq3 (by omega)).mul_right ((Nat.coprime_primes hq3 hp5).mpr (by omega))).mul_right ((Nat.coprime_primes hq3 hq1).mpr (by omega))).mul_right ((Nat.coprime_primes hq3 hq2).mpr (by omega))
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_q hP2 (by omega) hc_q3 hcov2 (by
    calc 24 * q3 + 24 ≤ 24 * 119632 + 24 := by omega
      _ ≤ 1791868 * 1660 * 1662 * 1664 + 1 := by norm_num
      _ ≤ hiM * (q1 + 1) * (q2 + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1791868 (Nat.succ_le_succ hp5_lo)) (Nat.succ_le_succ hq1_lo)) (Nat.succ_le_succ hq2_lo)) 1)
  set m := M * q1 * q2
  have hm_pos : 0 < m := by dsimp [m, M]; positivity
  have hm_mem : m ∈ n.properDivisors := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this]; exact mem_prop_mul hm_pos (by omega)
  have hsig_m : ∑ d ∈ m.divisors, d < 2 * m := def_sig hm_pos (hdef m hm_mem)
  have hsig_n_m : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * (q3 + 1) := by
    have : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    rw [this, sum_divisors_mul_coprime hc_q3.symm, hq3.divisors, Finset.sum_pair hq3.ne_one.symm]; ring
  have he_ub : e < 2 * m := by
    have hn_mq : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
    have : 2 * m * q3 + e < 2 * m * q3 + 2 * m := by
      calc 2 * m * q3 + e = 2 * n + e := by rw [hn_mq]; ring
        _ = ∑ d ∈ n.divisors, d := hse.symm
        _ = (∑ d ∈ m.divisors, d) * (q3 + 1) := hsig_n_m
        _ < (2 * m) * (q3 + 1) := Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
        _ = 2 * m * q3 + 2 * m := by ring
    exact Nat.lt_of_add_lt_add_left this
  have he_hi : e ≤ hiM * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have h2M : 2 * M ≤ hiM * (q3 + 1) := by
      dsimp [M, hiM]
      calc 2 * (1824075 * p5) = (2 * 1824075) * p5 := by ring
        _ ≤ (1791868 * 1666) * (p5 + 1) := Nat.mul_le_mul (by norm_num) (Nat.le_succ p5)
        _ ≤ (1791868 * (q3 + 1)) * (p5 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hq3_lo))
        _ = 1791868 * (p5 + 1) * (q3 + 1) := by ring
    have hm_bd : 2 * m ≤ hiM * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      dsimp [m]
      calc 2 * (M * q1 * q2) = (2 * M) * q1 * q2 := by ring
        _ ≤ (hiM * (q3 + 1)) * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.mul_le_mul_right q1 h2M)
        _ ≤ (hiM * (q3 + 1)) * (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ q1)) (Nat.le_succ q2)
        _ = hiM * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
    exact le_trans (le_of_lt he_ub) hm_bd
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov3 e he24 he_hi
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
  intro x hx
  have ⟨hx1, hx2⟩ := hP3 x (ht_sub hx)
  have hneq : M * q1 * q2 * q3 = n := by rw [hn_eq]; ring
  exact Nat.mem_properDivisors.mpr ⟨hneq ▸ hx1, hneq ▸ hx2⟩



private lemma close_e67_eq2 {p5 ep q1 f1 q2 f2 q3 f3 : ℕ}
    (hp5 : p5.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hp5_lo : 1665 ≤ p5)
    (hq1m : p5 + 2 ≤ q1) (hq2m : q1 + 2 ≤ q2) (hq3m : q2 + 2 ≤ q3)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hn : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3)))))) < 10 ^ 21)
    (hweird : (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))))).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))))).properDivisors, d.Deficient) :
    False := by
  have hq1_lo : 1667 ≤ q1 := by omega
  have hq2_lo : 1669 ≤ q2 := by omega
  have hq3_lo : 1671 ≤ q3 := by omega
  have hB2_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 2 = 122213025 := by norm_num
  have hrew_n : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3)))))) =
      122213025 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))) := by rw [← hB2_eq]; ring
  have hlb_p : p5 ≤ p5 ^ ep := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p5) hep
  have hlb_q1 : q1 ≤ q1 ^ f1 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1
  have hlb_q2 : q2 ≤ q2 ^ f2 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2
  have hlb_q3 : q3 ≤ q3 ^ f3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3
  have hne_ge2 : ∀ a b c d : ℕ, a ≤ p5 ^ ep → b ≤ q1 ^ f1 → c ≤ q2 ^ f2 → d ≤ q3 ^ f3 →
      10 ^ 21 ≤ 122213025 * (a * (b * (c * d))) → False := fun a b c d ha hb hc hd hbig => by
    have hle : 122213025 * (a * (b * (c * d))) ≤ 122213025 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hd)))
    rw [hrew_n] at hn; omega
  have hep1 : ep = 1 := by
    by_contra h; have h2 : 2 ≤ ep := by omega
    exact hne_ge2 (1665 * 1665) 1667 1669 1671
      (le_trans (by simpa [sq] using Nat.mul_le_mul hp5_lo hp5_lo) (Nat.pow_le_pow_right (by omega : 1 ≤ p5) h2)) (by omega) (by omega) (by omega) (by norm_num)
  have hf1_1 : f1 = 1 := by
    by_contra h; have h2 : 2 ≤ f1 := by omega
    exact hne_ge2 1665 (1667 * 1667) 1669 1671
      (by omega) (le_trans (by simpa [sq] using Nat.mul_le_mul hq1_lo hq1_lo) (Nat.pow_le_pow_right (by omega : 1 ≤ q1) h2)) (by omega) (by omega) (by norm_num)
  have hf2_1 : f2 = 1 := by
    by_contra h; have h2 : 2 ≤ f2 := by omega
    exact hne_ge2 1665 1667 (1669 * 1669) 1671
      (by omega) (by omega) (le_trans (by simpa [sq] using Nat.mul_le_mul hq2_lo hq2_lo) (Nat.pow_le_pow_right (by omega : 1 ≤ q2) h2)) (by omega) (by norm_num)
  have hf3_1 : f3 = 1 := by
    by_contra h; have h2 : 2 ≤ f3 := by omega
    exact hne_ge2 1665 1667 1669 (1671 * 1671)
      (by omega) (by omega) (by omega) (le_trans (by simpa [sq] using Nat.mul_le_mul hq3_lo hq3_lo) (Nat.pow_le_pow_right (by omega : 1 ≤ q3) h2)) (by norm_num)
  subst hep1; subst hf1_1; subst hf2_1; subst hf3_1
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 2 * (p5 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))
  have hn_eq : n = 122213025 * (p5 * q1 * q2 * q3) := by dsimp [n]; rw [← hB2_eq]; ring
  have hq3_ub : q3 ≤ 1766 := by
    by_contra hnot
    have hm : 122213025 * (1665 * 1667 * 1669 * 1767) ≤ 122213025 * (p5 * q1 * q2 * q3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp5_lo hq1_lo) hq2_lo) (by omega))
    rw [← hn_eq] at hm
    exact not_lt_of_ge (le_trans (by norm_num) hm) hn
  have hsig_eq : ∑ d ∈ n.divisors, d = 244250643 * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2), (67, 2), (p5, 1), (q1, 1), (q2, 1), (q3, 1)]
      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hp5 | exact hq1 | exact hq2 | exact hq3 | norm_num)
      (by simp [List.pairwise_cons]; refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega)
    have hprod_eq : (List.map (fun ((p, e) : ℕ × ℕ) => p ^ e) [(3, 2), (5, 2), (11, 2), (67, 2), (p5, 1), (q1, 1), (q2, 1), (q3, 1)]).prod = n := by
      dsimp [n]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
    rw [hprod_eq] at heq; rw [heq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    have hc : sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 2 = 244250643 := by norm_num [sigmaPE]
    rw [hs1 p5, hs1 q1, hs1 q2, hs1 q3]; linarith [congrArg (· * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1))) hc]
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have he24 : 24 ≤ e := by
    have hrat : ∀ r : ℕ, r ≤ 1766 → 1767 * r ≤ 1766 * (r + 1) := fun r hr => by omega
    have hmul4 : 1767 ^ 4 * (p5 * q1 * q2 * q3) ≤ 1766 ^ 4 * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1)) := by
      have h1 := hrat p5 (by omega)
      have h2 := hrat q1 (by omega)
      have h3 := hrat q2 (by omega)
      have h4 := hrat q3 hq3_ub
      calc 1767 ^ 4 * (p5 * q1 * q2 * q3) = (1767 * p5) * (1767 * q1) * (1767 * q2) * (1767 * q3) := by ring
        _ ≤ (1766 * (p5 + 1)) * (1766 * (q1 + 1)) * (1766 * (q2 + 1)) * (1766 * (q3 + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        _ = 1766 ^ 4 * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1)) := by ring
    have hcoef : (2 * 122213025 + 24) * 1766 ^ 4 ≤ 244250643 * 1767 ^ 4 := by norm_num
    have hbd : (2 * 122213025 + 24) * (p5 * q1 * q2 * q3) ≤ 244250643 * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1)) := by
      have hpos : 0 < 1766 ^ 4 := by positivity
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc 1766 ^ 4 * ((2 * 122213025 + 24) * (p5 * q1 * q2 * q3))
          = ((2 * 122213025 + 24) * 1766 ^ 4) * (p5 * q1 * q2 * q3) := by ring
        _ ≤ (244250643 * 1767 ^ 4) * (p5 * q1 * q2 * q3) := Nat.mul_le_mul_right _ hcoef
        _ = 244250643 * (1767 ^ 4 * (p5 * q1 * q2 * q3)) := by ring
        _ ≤ 244250643 * (1766 ^ 4 * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1))) := Nat.mul_le_mul_left _ hmul4
        _ = 1766 ^ 4 * (244250643 * ((p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1))) := by ring
    have h1P : 1 ≤ p5 * q1 * q2 * q3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h24P : 24 ≤ 24 * (p5 * q1 * q2 * q3) := Nat.le_mul_of_pos_right 24 h1P
    rw [← hsig_eq, hse, hn_eq] at hbd
    have hadd : 2 * (122213025 * (p5 * q1 * q2 * q3)) + 24 * (p5 * q1 * q2 * q3) = (2 * 122213025 + 24) * (p5 * q1 * q2 * q3) := by ring
    omega
  obtain ⟨PB, hPB, hcovB⟩ := covered_B0_67sq
  have hcovB' : Covered PB 24 120081507 := by
    have : 26351 * 68 + 4489 * 26351 = 120081507 := by norm_num
    exact this ▸ hcovB
  have hcopB2 : ∀ r : ℕ, r.Prime → 68 ≤ r → r.Coprime 122213025 := fun r hr hr68 => by
    have hp1 : r.Coprime 3 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    have hp2 : r.Coprime 5 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    have hp3 : r.Coprime 11 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    have hp4 : r.Coprime 67 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
    rw [← hB2_eq]
    exact (((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 2)
  have hc_p5 : p5.Coprime 122213025 := hcopB2 p5 hp5 (by omega)
  obtain ⟨PM, hPM, hcovM⟩ := covered_scale_q hPB (by omega) hc_p5 hcovB' (by
    calc 24 * p5 + 24 ≤ 24 * 1766 + 24 := by omega
      _ ≤ 120081507 + 1 := by norm_num)
  have hc_q1 : q1.Coprime (122213025 * p5) := (hcopB2 q1 hq1 (by omega)).mul_right ((Nat.coprime_primes hq1 hp5).mpr (by omega))
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hPM (by omega) hc_q1 hcovM (by
    calc 24 * q1 + 24 ≤ 24 * 1766 + 24 := by omega
      _ ≤ 120081507 + 1 := by norm_num
      _ ≤ 120081507 * (p5 + 1) + 1 := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) 1)
  have hc_q2 : q2.Coprime (122213025 * p5 * q1) :=
    ((hcopB2 q2 hq2 (by omega)).mul_right ((Nat.coprime_primes hq2 hp5).mpr (by omega))).mul_right ((Nat.coprime_primes hq2 hq1).mpr (by omega))
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_q hP1 (by omega) hc_q2 hcov1 (by
    calc 24 * q2 + 24 ≤ 24 * 1766 + 24 := by omega
      _ ≤ 120081507 + 1 := by norm_num
      _ ≤ 120081507 * (p5 + 1) * (q1 + 1) + 1 := Nat.add_le_add_right (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) 1)
  have hc_q3 : q3.Coprime (122213025 * p5 * q1 * q2) :=
    (((hcopB2 q3 hq3 (by omega)).mul_right ((Nat.coprime_primes hq3 hp5).mpr (by omega))).mul_right ((Nat.coprime_primes hq3 hq1).mpr (by omega))).mul_right ((Nat.coprime_primes hq3 hq2).mpr (by omega))
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_q hP2 (by omega) hc_q3 hcov2 (by
    calc 24 * q3 + 24 ≤ 24 * 1766 + 24 := by omega
      _ ≤ 120081507 + 1 := by norm_num
      _ ≤ 120081507 * (p5 + 1) * (q1 + 1) * (q2 + 1) + 1 := Nat.add_le_add_right (le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))) 1)
  set m := 122213025 * p5 * q1 * q2
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hn_mq : n = m * q3 := by rw [hn_eq]; dsimp [m]; ring
  have hsig_m : ∑ d ∈ m.divisors, d < 2 * m := def_sig hm_pos (hdef m (hn_mq ▸ mem_prop_mul hm_pos (by omega)))
  have hsig_n_m : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * (q3 + 1) := by
    rw [hn_mq, sum_divisors_mul_coprime hc_q3.symm, hq3.divisors, Finset.sum_pair hq3.ne_one.symm]; ring
  have he_ub : e < 2 * m := by
    have : 2 * m * q3 + e < 2 * m * q3 + 2 * m := by
      calc 2 * m * q3 + e = 2 * n + e := by rw [hn_mq]; ring
        _ = ∑ d ∈ n.divisors, d := hse.symm
        _ = (∑ d ∈ m.divisors, d) * (q3 + 1) := hsig_n_m
        _ < (2 * m) * (q3 + 1) := Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
        _ = 2 * m * q3 + 2 * m := by ring
    exact Nat.lt_of_add_lt_add_left this
  have he_hi : e ≤ 120081507 * (p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have h2B : 2 * 122213025 ≤ 120081507 * (q3 + 1) := by
      calc 2 * 122213025 ≤ 120081507 * 1666 := by norm_num
        _ ≤ 120081507 * (q3 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hm_bd : 2 * m ≤ 120081507 * (p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      dsimp [m]
      calc 2 * (122213025 * p5 * q1 * q2) = (2 * 122213025) * p5 * q1 * q2 := by ring
        _ ≤ (120081507 * (q3 + 1)) * (p5 + 1) * (q1 + 1) * (q2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2B (Nat.le_succ p5)) (Nat.le_succ q1)) (Nat.le_succ q2)
        _ = 120081507 * (p5 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
    exact le_trans (le_of_lt he_ub) hm_bd
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov3 e he24 he_hi
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
  intro x hx
  have ⟨hx1, hx2⟩ := hP3 x (ht_sub hx)
  have hneq : 122213025 * p5 * q1 * q2 * q3 = n := by rw [hn_eq]; ring
  exact Nat.mem_properDivisors.mpr ⟨hneq ▸ hx1, hneq ▸ hx2⟩


theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1.H1
  dsimp only
  intro ⟨h1663, _, _, _, _, _, _, h2019⟩ xs ys ⟨hxs, hys, hlen⟩ ⟨hall, hpw⟩ hn hweird hdef
  have hxsl : xs.length = 4 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5', e5⟩, _ | ⟨⟨p11, e11⟩, _ | ⟨⟨p67, e67⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at hxsl)
  rcases hxs with _ | ⟨⟨_, h3a, _, h3c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h5a, _, h5c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h11a, _, h11c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h67a, h67b, _⟩, _⟩
  dsimp at h3a h3c h5a h5c h11a h11c h67a h67b
  subst h3a; subst h5a; subst h11a; subst h67a
  have he3e : e3 = 2 := (h3c rfl).symm; have he5e : e5 = 2 := (h5c rfl).symm; have he11e : e11 = 2 := (h11c rfl).symm
  subst he3e; subst he5e; subst he11e
  rcases ys with _ | ⟨⟨p5, ep⟩, _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at hlen)
  rcases hys with ⟨hp5_lo, _, hp5, _, hep, hq1m, _, hq1, _, hf1, hq2m, _, hq2, _, hf2, hq3m, _, hq3, _, hf3, _⟩
  have hxs4_ok : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, false)]
      [(3, 2), (5, 2), (11, 2), (67, e67)] := by
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
    exact List.Forall₂.cons ⟨by norm_num, rfl, h67b, fun h => by cases h⟩ List.Forall₂.nil
  by_cases hp1663 : p5 = 1663
  · subst hp1663
    have hxs5_ok : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, false), (1663, 1, false)]
        [(3, 2), (5, 2), (11, 2), (67, e67), (1663, ep)] := by
      refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
      refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
      refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
      refine List.Forall₂.cons ⟨by norm_num, rfl, h67b, fun h => by cases h⟩ ?_
      exact List.Forall₂.cons ⟨by norm_num, rfl, hep, fun h => by cases h⟩ List.Forall₂.nil
    exact h1663 [(3, 2), (5, 2), (11, 2), (67, e67), (1663, ep)] [(q1, f1), (q2, f2), (q3, f3)]
      ⟨hxs5_ok,
       ⟨hq1m, by omega, hq1, hq1.odd_of_ne_two (by omega), hf1, hq2m, by omega, hq2, hq2.odd_of_ne_two (by omega), hf2, hq3m, by omega, hq3, hq3.odd_of_ne_two (by omega), hf3, trivial⟩, rfl⟩
      ⟨by simpa using hall, by simpa using hpw⟩ (by simpa using hn) (by simpa using hweird) (by simpa using hdef)
  have hp5_ge : 1665 ≤ p5 := by
    by_cases h1659 : p5 = 1659
    · exfalso; subst h1659; exact (by norm_num : ¬ Nat.Prime 1659) hp5
    by_cases h1661 : p5 = 1661
    · exfalso; subst h1661; exact (by norm_num : ¬ Nat.Prime 1661) hp5
    rcases hp5.eq_two_or_odd with rfl | hodd <;> omega
  by_cases he67_ge3 : 3 ≤ e67
  · exfalso
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 3 * (1665 * (1667 * (1669 * 1671)))))) ≤
        3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ e67 * (p5 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3)))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 67) he67_ge3)
        (Nat.mul_le_mul (le_trans hp5_ge (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p5) hep))
          (Nat.mul_le_mul (le_trans (by omega : 1667 ≤ q1) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1))
            (Nat.mul_le_mul (le_trans (by omega : 1669 ≤ q2) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2))
              (le_trans (by omega : 1671 ≤ q3) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3))))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  by_cases he67_eq2 : e67 = 2
  · subst he67_eq2
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn hweird hdef
    exact close_e67_eq2 hp5 hq1 hq2 hq3 hp5_ge hq1m hq2m hq3m hep hf1 hf2 hf3 hn hweird hdef
  have he67e : e67 = 1 := by omega
  subst he67e
  by_cases hge2019 : 2019 ≤ p5
  · have hxs4_t : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true)]
        [(3, 2), (5, 2), (11, 2), (67, 1)] := by
      refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
      refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
      refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 2, fun _ => rfl⟩ ?_
      exact List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ List.Forall₂.nil
    exact h2019 [(3, 2), (5, 2), (11, 2), (67, 1)] [(p5, ep), (q1, f1), (q2, f2), (q3, f3)]
      ⟨hxs4_t, ⟨hge2019, by omega, hp5, hp5.odd_of_ne_two (by omega), hep, hq1m, by omega, hq1, hq1.odd_of_ne_two (by omega), hf1, hq2m, by omega, hq2, hq2.odd_of_ne_two (by omega), hf2, hq3m, by omega, hq3, hq3.odd_of_ne_two (by omega), hf3, trivial⟩, rfl⟩
      ⟨hall, hpw⟩ hn hweird hdef
  · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn hweird hdef
    exact close_p5_range hp5 hq1 hq2 hq3 hp5_lo (by omega) hq1m hq2m hq3m hep hf1 hf2 hf3 hn hweird hdef

end E470_67_C2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1.H1 := E470_67_C2.main_proof

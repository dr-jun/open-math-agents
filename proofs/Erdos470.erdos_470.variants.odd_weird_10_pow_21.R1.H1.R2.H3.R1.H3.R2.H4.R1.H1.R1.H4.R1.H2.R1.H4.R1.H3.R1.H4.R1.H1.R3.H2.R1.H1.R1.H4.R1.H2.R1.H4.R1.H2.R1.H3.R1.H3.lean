import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

namespace E470_L2_67_2161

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

private lemma e_ge24_amgm3_safe {M0 sM0 Pmax0 q1 q2 q3 e : ℕ}
    (hsM0 : 0 < sM0) (hPmax : (2 * M0 - sM0 + 24) ^ 3 * Pmax0 < 27 * sM0 ^ 3)
    (h2M : sM0 ≤ 2 * M0) (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (hP : q1 * q2 * q3 ≤ Pmax0)
    (hineq : sM0 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * M0 * (q1 * q2 * q3) + e) :
    24 ≤ e := by
  by_contra hlt
  push Not at hlt
  have h1 : sM0 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) < (2 * M0 + 24) * (q1 * q2 * q3) := by
    have : 1 ≤ q1 * q2 * q3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have h2 : sM0 * (q1 * q2 + q1 * q3 + q2 * q3 + q1 + q2 + q3 + 1) <
      (2 * M0 - sM0 + 24) * (q1 * q2 * q3) := by
    zify [h2M] at h1 ⊢; linarith
  have ham : 27 * (q1 * q2 * q3) ^ 2 ≤ (q1 * q2 + q1 * q3 + q2 * q3) ^ 3 := by
    set a : ℤ := q1 * q2
    set b : ℤ := q1 * q3
    set c : ℤ := q2 * q3
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hc : 0 ≤ c := by positivity
    have h1z : 9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
      nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]
    have h2z : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hz : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h2z (by linarith : 0 ≤ a + b + c)]
    have hcast : ((27 * (q1 * q2 * q3) ^ 2 : ℕ) : ℤ) ≤ (((q1 * q2 + q1 * q3 + q2 * q3) ^ 3 : ℕ) : ℤ) := by
      dsimp [a, b, c] at hz; push_cast; linarith
    exact_mod_cast hcast
  have h4 : sM0 * (q1 * q2 + q1 * q3 + q2 * q3) < (2 * M0 - sM0 + 24) * (q1 * q2 * q3) := by nlinarith
  have h5 : sM0 ^ 3 * (q1 * q2 + q1 * q3 + q2 * q3) ^ 3 < (2 * M0 - sM0 + 24) ^ 3 * (q1 * q2 * q3) ^ 3 := by
    have := Nat.pow_lt_pow_left h4 (by decide : 3 ≠ 0)
    simpa [mul_pow] using this
  have h6 : 27 * sM0 ^ 3 * (q1 * q2 * q3) ^ 2 < (2 * M0 - sM0 + 24) ^ 3 * (q1 * q2 * q3) ^ 3 := by
    have := Nat.mul_le_mul_left (sM0 ^ 3) ham
    nlinarith
  have h7 : 27 * sM0 ^ 3 < (2 * M0 - sM0 + 24) ^ 3 * (q1 * q2 * q3) := by
    have hpos : 0 < (q1 * q2 * q3) ^ 2 := by positivity
    exact (Nat.mul_lt_mul_right hpos).mp (by ring_nf at h6 ⊢; linarith)
  have h8 : (2 * M0 - sM0 + 24) ^ 3 * (q1 * q2 * q3) ≤ (2 * M0 - sM0 + 24) ^ 3 * Pmax0 :=
    Nat.mul_le_mul_left _ hP
  omega

private lemma e_ge24_amgm2_interval {lo hi u q1 q2 q3 e : ℕ}
    (hhi_pos : 0 < hi) (hlo : lo ≤ q1) (hhi : q1 ≤ hi) (hu : u * u ≤ lo * 253689528906)
    (hcond : hi * (2 * 3941826075 * 253689528906 + 48) < 7879910584 * (hi + 1) * (253689528906 + lo + 2 * u))
    (hP_lo : 252208107842 < q1 * q2 * q3) (hP : q1 * q2 * q3 ≤ 253689528906)
    (hq2 : 0 < q2) (hq3 : 0 < q3)
    (hineq : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (q1 * q2 * q3) + e) :
    24 ≤ e := by
  by_contra hlt
  push Not at hlt
  have hP_pos : 0 < q1 * (q2 * q3) := by nlinarith
  have hstep1 : 7879910584 * (q1 + 1) * (q2 * q3 + q2 + q3 + 1) < (2 * 3941826075 * q1) * (q2 * q3) + 24 := by
    have h1 : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) = 7879910584 * (q1 + 1) * (q2 * q3 + q2 + q3 + 1) := by ring
    have h2 : 2 * 3941826075 * (q1 * q2 * q3) = (2 * 3941826075 * q1) * (q2 * q3) := by ring
    linarith
  have huK : 2 * u * (q2 * q3) ≤ 253689528906 * (q2 + q3) := by
    have h1 : (2 * u * (q2 * q3)) ^ 2 ≤ (253689528906 * (q2 + q3)) ^ 2 := by
      have hsq : u * u * (q2 * q3) ≤ 253689528906 * 253689528906 := by
        calc u * u * (q2 * q3) ≤ lo * 253689528906 * (q2 * q3) := Nat.mul_le_mul_right _ hu
          _ = 253689528906 * (lo * (q2 * q3)) := by ring
          _ ≤ 253689528906 * (q1 * (q2 * q3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlo)
          _ ≤ 253689528906 * 253689528906 := Nat.mul_le_mul_left _ (by linarith)
      have hsq2 : 4 * (q2 * q3) ≤ (q2 + q3) ^ 2 := by zify; nlinarith [sq_nonneg ((q2 : ℤ) - q3)]
      calc (2 * u * (q2 * q3)) ^ 2 = (u * u * (q2 * q3)) * (4 * (q2 * q3)) := by ring
        _ ≤ (253689528906 * 253689528906) * ((q2 + q3) ^ 2) := Nat.mul_le_mul hsq hsq2
        _ = (253689528906 * (q2 + q3)) ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
  have hfrac : (hi + 1) * q1 ≤ (q1 + 1) * hi := by nlinarith
  have hA : 7879910584 * (q1 + 1) * (253689528906 * (q2 * q3) + 2 * u * (q2 * q3) + lo * (q2 * q3)) ≤
      7879910584 * (q1 + 1) * (253689528906 * (q2 * q3 + q2 + q3 + 1)) := by
    apply Nat.mul_le_mul_left
    have hloK : lo * (q2 * q3) ≤ 253689528906 := by
      calc lo * (q2 * q3) ≤ q1 * (q2 * q3) := Nat.mul_le_mul_right _ hlo
        _ ≤ 253689528906 := by linarith
    nlinarith
  have hB : 7879910584 * (hi + 1) * (253689528906 + lo + 2 * u) * (q1 * (q2 * q3)) ≤
      hi * (253689528906 * (7879910584 * (q1 + 1) * (q2 * q3 + q2 + q3 + 1))) := by
    calc 7879910584 * (hi + 1) * (253689528906 + lo + 2 * u) * (q1 * (q2 * q3))
        = 7879910584 * ((hi + 1) * q1) * ((253689528906 + lo + 2 * u) * (q2 * q3)) := by ring
      _ ≤ 7879910584 * ((q1 + 1) * hi) * ((253689528906 + lo + 2 * u) * (q2 * q3)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfrac)
      _ = hi * (7879910584 * (q1 + 1) * (253689528906 * (q2 * q3) + 2 * u * (q2 * q3) + lo * (q2 * q3))) := by ring
      _ ≤ hi * (7879910584 * (q1 + 1) * (253689528906 * (q2 * q3 + q2 + q3 + 1))) := Nat.mul_le_mul_left _ hA
      _ = hi * (253689528906 * (7879910584 * (q1 + 1) * (q2 * q3 + q2 + q3 + 1))) := by ring
  have hC : hi * (253689528906 * (7879910584 * (q1 + 1) * (q2 * q3 + q2 + q3 + 1))) <
      hi * (253689528906 * ((2 * 3941826075 * q1) * (q2 * q3) + 24)) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hstep1 (by norm_num)) (by omega)
  have hD : hi * (253689528906 * ((2 * 3941826075 * q1) * (q2 * q3) + 24)) ≤
      hi * (2 * 3941826075 * 253689528906 + 48) * (q1 * (q2 * q3)) := by
    have h24 : 24 * 253689528906 ≤ 48 * (q1 * (q2 * q3)) := by
      have : 253689528906 ≤ 2 * 252208107842 := by norm_num
      linarith
    have hinner : 253689528906 * ((2 * 3941826075 * q1) * (q2 * q3) + 24) ≤ (2 * 3941826075 * 253689528906 + 48) * (q1 * (q2 * q3)) := by
      linarith
    calc hi * (253689528906 * ((2 * 3941826075 * q1) * (q2 * q3) + 24))
        ≤ hi * ((2 * 3941826075 * 253689528906 + 48) * (q1 * (q2 * q3))) := Nat.mul_le_mul_left _ hinner
      _ = hi * (2 * 3941826075 * 253689528906 + 48) * (q1 * (q2 * q3)) := by ring
  have hE : hi * (2 * 3941826075 * 253689528906 + 48) * (q1 * (q2 * q3)) <
      7879910584 * (hi + 1) * (253689528906 + lo + 2 * u) * (q1 * (q2 * q3)) :=
    Nat.mul_lt_mul_of_pos_right hcond hP_pos
  exact lt_irrefl _ (lt_of_le_of_lt hB (lt_of_lt_of_le hC (le_trans hD (le_of_lt hE))))


private def primes5821_6317 : List ℕ := [5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317]
private def primes5821_6599 : List ℕ := [5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599]

private def oddComps_c0 : List (ℕ × ℕ) := [(5823, 3), (5825, 5), (5829, 3), (5831, 7), (5833, 19), (5835, 3), (5837, 13), (5841, 3), (5845, 5), (5847, 3), (5853, 3), (5855, 5), (5859, 3), (5863, 11), (5865, 3), (5871, 3), (5873, 7), (5875, 5), (5877, 3), (5883, 3), (5885, 5), (5887, 7), (5889, 3), (5891, 43), (5893, 71), (5895, 3), (5899, 17), (5901, 3), (5905, 5), (5907, 3), (5909, 19), (5911, 23), (5913, 3), (5915, 5), (5917, 61), (5919, 3)]
private def primes_c0 : List ℕ := [5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903]
private lemma oddComps_c0_ok :
    oddComps_c0.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c0_sub :
    primes_c0.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c0 {q : ℕ} (hq : q.Prime) (hlo : 5821 ≤ q) (hhi : q ≤ 5919) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 50).all (fun k =>
      let m := 5821 + 2 * k
      primes_c0.contains m || oddComps_c0.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 5821 + 2 * ((q - 5821) / 2) := by omega
  have hlt : (q - 5821) / 2 < 50 := by omega
  have h := List.all_eq_true.mp hchk ((q - 5821) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c0_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c0_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private def oddComps_c1 : List (ℕ × ℕ) := [(5921, 31), (5925, 3), (5929, 7), (5931, 3), (5933, 17), (5935, 5), (5937, 3), (5941, 13), (5943, 3), (5945, 5), (5947, 19), (5949, 3), (5951, 11), (5955, 3), (5957, 7), (5959, 59), (5961, 3), (5963, 67), (5965, 5), (5967, 3), (5969, 47), (5971, 7), (5973, 3), (5975, 5), (5977, 43), (5979, 3), (5983, 31), (5985, 3), (5989, 53), (5991, 3), (5993, 13), (5995, 5), (5997, 3), (5999, 7), (6001, 17), (6003, 3), (6005, 5), (6009, 3), (6013, 7), (6015, 3), (6017, 11), (6019, 13)]
private def primes_c1 : List ℕ := [5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011]
private lemma oddComps_c1_ok :
    oddComps_c1.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c1_sub :
    primes_c1.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c1 {q : ℕ} (hq : q.Prime) (hlo : 5921 ≤ q) (hhi : q ≤ 6019) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 50).all (fun k =>
      let m := 5921 + 2 * k
      primes_c1.contains m || oddComps_c1.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 5921 + 2 * ((q - 5921) / 2) := by omega
  have hlt : (q - 5921) / 2 < 50 := by omega
  have h := List.all_eq_true.mp hchk ((q - 5921) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c1_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c1_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private def oddComps_c2 : List (ℕ × ℕ) := [(6021, 3), (6023, 19), (6025, 5), (6027, 3), (6031, 37), (6033, 3), (6035, 5), (6039, 3), (6041, 7), (6045, 3), (6049, 23), (6051, 3), (6055, 5), (6057, 3), (6059, 73), (6061, 11), (6063, 3), (6065, 5), (6069, 3), (6071, 13), (6075, 3), (6077, 59), (6081, 3), (6083, 7), (6085, 5), (6087, 3), (6093, 3), (6095, 5), (6097, 7), (6099, 3), (6103, 17), (6105, 3), (6107, 31), (6109, 41), (6111, 3), (6115, 5), (6117, 3), (6119, 29)]
private def primes_c2 : List ℕ := [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113]
private lemma oddComps_c2_ok :
    oddComps_c2.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c2_sub :
    primes_c2.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c2 {q : ℕ} (hq : q.Prime) (hlo : 6021 ≤ q) (hhi : q ≤ 6119) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 50).all (fun k =>
      let m := 6021 + 2 * k
      primes_c2.contains m || oddComps_c2.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 6021 + 2 * ((q - 6021) / 2) := by omega
  have hlt : (q - 6021) / 2 < 50 := by omega
  have h := List.all_eq_true.mp hchk ((q - 6021) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c2_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c2_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private def oddComps_c3 : List (ℕ × ℕ) := [(6123, 3), (6125, 5), (6127, 11), (6129, 3), (6135, 3), (6137, 17), (6139, 7), (6141, 3), (6145, 5), (6147, 3), (6149, 11), (6153, 3), (6155, 5), (6157, 47), (6159, 3), (6161, 61), (6165, 3), (6167, 7), (6169, 31), (6171, 3), (6175, 5), (6177, 3), (6179, 37), (6181, 7), (6183, 3), (6185, 5), (6187, 23), (6189, 3), (6191, 41), (6193, 11), (6195, 3), (6201, 3), (6205, 5), (6207, 3), (6209, 7), (6213, 3), (6215, 5), (6219, 3)]
private def primes_c3 : List ℕ := [6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217]
private lemma oddComps_c3_ok :
    oddComps_c3.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c3_sub :
    primes_c3.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c3 {q : ℕ} (hq : q.Prime) (hlo : 6121 ≤ q) (hhi : q ≤ 6219) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 50).all (fun k =>
      let m := 6121 + 2 * k
      primes_c3.contains m || oddComps_c3.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 6121 + 2 * ((q - 6121) / 2) := by omega
  have hlt : (q - 6121) / 2 < 50 := by omega
  have h := List.all_eq_true.mp hchk ((q - 6121) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c3_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c3_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private def oddComps_c4 : List (ℕ × ℕ) := [(6223, 7), (6225, 3), (6227, 13), (6231, 3), (6233, 23), (6235, 5), (6237, 3), (6239, 17), (6241, 79), (6243, 3), (6245, 5), (6249, 3), (6251, 7), (6253, 13), (6255, 3), (6259, 11), (6261, 3), (6265, 5), (6267, 3), (6273, 3), (6275, 5), (6279, 3), (6281, 11), (6283, 61), (6285, 3), (6289, 19), (6291, 3), (6293, 7), (6295, 5), (6297, 3), (6303, 3), (6305, 5), (6307, 7), (6309, 3), (6313, 59), (6315, 3), (6319, 71)]
private def primes_c4 : List ℕ := [6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317]
private lemma oddComps_c4_ok :
    oddComps_c4.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c4_sub :
    primes_c4.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c4 {q : ℕ} (hq : q.Prime) (hlo : 6221 ≤ q) (hhi : q ≤ 6319) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 50).all (fun k =>
      let m := 6221 + 2 * k
      primes_c4.contains m || oddComps_c4.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 6221 + 2 * ((q - 6221) / 2) := by omega
  have hlt : (q - 6221) / 2 < 50 := by omega
  have h := List.all_eq_true.mp hchk ((q - 6221) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c4_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c4_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private def oddComps_c5 : List (ℕ × ℕ) := [(6321, 3), (6325, 5), (6327, 3), (6331, 13), (6333, 3), (6335, 5), (6339, 3), (6341, 17), (6345, 3), (6347, 11), (6349, 7), (6351, 3), (6355, 5), (6357, 3), (6363, 3), (6365, 5), (6369, 3), (6371, 23), (6375, 3), (6377, 7), (6381, 3), (6383, 13), (6385, 5), (6387, 3), (6391, 7), (6393, 3), (6395, 5), (6399, 3), (6401, 37), (6403, 19), (6405, 3), (6407, 43), (6409, 13), (6411, 3), (6413, 11), (6415, 5), (6417, 3), (6419, 7)]
private def primes_c5 : List ℕ := [6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397]
private lemma oddComps_c5_ok :
    oddComps_c5.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c5_sub :
    primes_c5.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c5 {q : ℕ} (hq : q.Prime) (hlo : 6321 ≤ q) (hhi : q ≤ 6419) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 50).all (fun k =>
      let m := 6321 + 2 * k
      primes_c5.contains m || oddComps_c5.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 6321 + 2 * ((q - 6321) / 2) := by omega
  have hlt : (q - 6321) / 2 < 50 := by omega
  have h := List.all_eq_true.mp hchk ((q - 6321) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c5_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c5_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private def oddComps_c6 : List (ℕ × ℕ) := [(6423, 3), (6425, 5), (6429, 3), (6431, 59), (6433, 7), (6435, 3), (6437, 41), (6439, 47), (6441, 3), (6443, 17), (6445, 5), (6447, 3), (6453, 3), (6455, 5), (6457, 11), (6459, 3), (6461, 7), (6463, 23), (6465, 3), (6467, 29), (6471, 3), (6475, 5), (6477, 3), (6479, 11), (6483, 3), (6485, 5), (6487, 13), (6489, 3), (6493, 43), (6495, 3), (6497, 73), (6499, 67), (6501, 3), (6503, 7), (6505, 5), (6507, 3), (6509, 23), (6511, 17), (6513, 3), (6515, 5), (6517, 7), (6519, 3)]
private def primes_c6 : List ℕ := [6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491]
private lemma oddComps_c6_ok :
    oddComps_c6.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c6_sub :
    primes_c6.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c6 {q : ℕ} (hq : q.Prime) (hlo : 6421 ≤ q) (hhi : q ≤ 6519) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 50).all (fun k =>
      let m := 6421 + 2 * k
      primes_c6.contains m || oddComps_c6.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 6421 + 2 * ((q - 6421) / 2) := by omega
  have hlt : (q - 6421) / 2 < 50 := by omega
  have h := List.all_eq_true.mp hchk ((q - 6421) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c6_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c6_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private def oddComps_c7 : List (ℕ × ℕ) := [(6523, 11), (6525, 3), (6527, 61), (6531, 3), (6533, 47), (6535, 5), (6537, 3), (6539, 13), (6541, 31), (6543, 3), (6545, 5), (6549, 3), (6555, 3), (6557, 79), (6559, 7), (6561, 3), (6565, 5), (6567, 3), (6573, 3), (6575, 5), (6579, 3), (6583, 29), (6585, 3), (6587, 7), (6589, 11), (6591, 3), (6593, 19), (6595, 5), (6597, 3)]
private def primes_c7 : List ℕ := [6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599]
private lemma oddComps_c7_ok :
    oddComps_c7.all (fun p => decide (1 < p.2 ∧ p.2 < p.1 ∧ p.2 ∣ p.1)) = true := by decide
private lemma primes_c7_sub :
    primes_c7.all (fun p => decide (p ∈ primes5821_6599)) = true := by decide
private lemma odd_prime_mem_c7 {q : ℕ} (hq : q.Prime) (hlo : 6521 ≤ q) (hhi : q ≤ 6599) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hchk : (List.range 40).all (fun k =>
      let m := 6521 + 2 * k
      primes_c7.contains m || oddComps_c7.any (fun p => p.1 == m)) = true := by decide
  have hkn : q = 6521 + 2 * ((q - 6521) / 2) := by omega
  have hlt : (q - 6521) / 2 < 40 := by omega
  have h := List.all_eq_true.mp hchk ((q - 6521) / 2) (List.mem_range.mpr hlt)
  rw [← hkn] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Prod.exists] at h
  rcases h with hm | ⟨a, d, hmemc, ha⟩
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp primes_c7_sub q hm)
  · exfalso
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp oddComps_c7_ok (a, d) hmemc)
    rw [ha] at hok
    have := hq.eq_one_or_self_of_dvd d hok.2.2
    omega

private lemma odd_prime_mem_list {q : ℕ} (hq : q.Prime) (hlo : 5821 ≤ q) (hhi : q ≤ 6599) :
    q ∈ primes5821_6599 := by
  have hodd : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | h <;> omega
  by_cases hc0 : q ≤ 5919
  · exact odd_prime_mem_c0 hq (by omega) hc0
  have : 5921 ≤ q := by omega
  by_cases hc1 : q ≤ 6019
  · exact odd_prime_mem_c1 hq (by omega) hc1
  have : 6021 ≤ q := by omega
  by_cases hc2 : q ≤ 6119
  · exact odd_prime_mem_c2 hq (by omega) hc2
  have : 6121 ≤ q := by omega
  by_cases hc3 : q ≤ 6219
  · exact odd_prime_mem_c3 hq (by omega) hc3
  have : 6221 ≤ q := by omega
  by_cases hc4 : q ≤ 6319
  · exact odd_prime_mem_c4 hq (by omega) hc4
  have : 6321 ≤ q := by omega
  by_cases hc5 : q ≤ 6419
  · exact odd_prime_mem_c5 hq (by omega) hc5
  have : 6421 ≤ q := by omega
  by_cases hc6 : q ≤ 6519
  · exact odd_prime_mem_c6 hq (by omega) hc6
  have : 6521 ≤ q := by omega
  exact odd_prime_mem_c7 hq (by omega) hhi

private lemma odd_prime_mem_q1 {q : ℕ} (hq : q.Prime) (hlo : 5821 ≤ q) (hhi : q ≤ 6317) :
    q ∈ primes5821_6317 := by
  have hm := odd_prime_mem_list hq hlo (by omega)
  have hsub : primes5821_6599.all (fun p => decide (p ≤ 6317 → p ∈ primes5821_6317)) = true := by
    decide
  exact (decide_eq_true_eq.mp (List.all_eq_true.mp hsub q hm)) hhi

private lemma e_ge24_of_witness {q1 q2 q3 t e : ℕ}
    (hB : 7879910584 * (q1 + 1) * (q2 + 1) < 2 * 3941826075 * q1 * q2)
    (ht_lo : (2 * 3941826075 * q1 * q2 - 7879910584 * (q1 + 1) * (q2 + 1)) * t + 24 ≤ 7879910584 * (q1 + 1) * (q2 + 1))
    (ht_hi : 7879910584 * (q1 + 1) * (q2 + 1) ≤ (2 * 3941826075 * q1 * q2 - 7879910584 * (q1 + 1) * (q2 + 1)) * (t + 1))
    (hab : 2 * 3941826075 * (q1 * q2 * q3) < 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (q1 * q2 * q3) + e) :
    24 ≤ e := by
  set C := 7879910584 * (q1 + 1) * (q2 + 1)
  set B := 2 * 3941826075 * q1 * q2 - C
  have hBC : B + C = 2 * 3941826075 * q1 * q2 := Nat.sub_add_cancel (le_of_lt hB)
  have hlin : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) = C * q3 + C := by dsimp [C]; ring
  have hlin2 : 2 * 3941826075 * (q1 * q2 * q3) = B * q3 + C * q3 := by
    have := congrArg (· * q3) hBC; linarith
  rw [hlin, hlin2] at hab hineq
  have hq3_lt : B * q3 < C := by omega
  have hq3_le : q3 ≤ t := by
    by_contra hgt
    have : t + 1 ≤ q3 := by omega
    have := Nat.mul_le_mul_left B this
    omega
  have : B * q3 + 24 ≤ C := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left B hq3_le) 24) ht_lo
  omega

private def witnessOk (q1 q2 t : ℕ) : Bool :=
  let C := 7879910584 * (q1 + 1) * (q2 + 1)
  let B := 2 * 3941826075 * q1 * q2 - C
  decide (C < 2 * 3941826075 * q1 * q2 ∧ B * t + 24 ≤ C ∧ C ≤ B * (t + 1))


private def wQ_5821 : List (ℕ × ℕ) := [(5827, 7613), (5839, 7593), (5843, 7586), (5849, 7576), (5851, 7573), (5857, 7563), (5861, 7556), (5867, 7546), (5869, 7543), (5879, 7526), (5881, 7523), (5897, 7497), (5903, 7487), (5923, 7455), (5927, 7449), (5939, 7430), (5953, 7408), (5981, 7365), (5987, 7356), (6007, 7326), (6011, 7320), (6029, 7294), (6037, 7282), (6043, 7273), (6047, 7268), (6053, 7259), (6067, 7239), (6073, 7230), (6079, 7222), (6089, 7208), (6091, 7205), (6101, 7191), (6113, 7175), (6121, 7164), (6131, 7150), (6133, 7147), (6143, 7134), (6151, 7123), (6163, 7107), (6173, 7094), (6197, 7062), (6199, 7060), (6203, 7054), (6211, 7044), (6217, 7036), (6221, 7031), (6229, 7021), (6247, 6998), (6257, 6986), (6263, 6978), (6269, 6971), (6271, 6969), (6277, 6961), (6287, 6949), (6299, 6934), (6301, 6932), (6311, 6920), (6317, 6913), (6323, 6905), (6329, 6898), (6337, 6889), (6343, 6882), (6353, 6870), (6359, 6863), (6361, 6861), (6367, 6854), (6373, 6847), (6379, 6840), (6389, 6828), (6397, 6819), (6421, 6792), (6427, 6785), (6449, 6761), (6451, 6759), (6469, 6739), (6473, 6735), (6481, 6726), (6491, 6716), (6521, 6684), (6529, 6675), (6547, 6657), (6551, 6652), (6553, 6650), (6563, 6640), (6569, 6634), (6571, 6632), (6577, 6626), (6581, 6622), (6599, 6604)]
private lemma wQ_5821_ok : wQ_5821.all (fun p => witnessOk 5821 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5821 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5821 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5821 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5821 * q2 * q3) < 7879910584 * ((5821 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5821 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5821 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5821 + 2 ≤ q2 → 5821 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5821.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5821 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5821_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5827 : List (ℕ × ℕ) := [(5839, 7583), (5843, 7576), (5849, 7566), (5851, 7562), (5857, 7552), (5861, 7546), (5867, 7536), (5869, 7533), (5879, 7516), (5881, 7513), (5897, 7487), (5903, 7477), (5923, 7445), (5927, 7439), (5939, 7420), (5953, 7399), (5981, 7356), (5987, 7347), (6007, 7317), (6011, 7311), (6029, 7284), (6037, 7273), (6043, 7264), (6047, 7258), (6053, 7250), (6067, 7230), (6073, 7221), (6079, 7213), (6089, 7199), (6091, 7196), (6101, 7182), (6113, 7166), (6121, 7155), (6131, 7141), (6133, 7138), (6143, 7125), (6151, 7114), (6163, 7098), (6173, 7085), (6197, 7053), (6199, 7051), (6203, 7046), (6211, 7035), (6217, 7028), (6221, 7023), (6229, 7012), (6247, 6990), (6257, 6977), (6263, 6970), (6269, 6962), (6271, 6960), (6277, 6953), (6287, 6940), (6299, 6926), (6301, 6923), (6311, 6911), (6317, 6904), (6323, 6897), (6329, 6890), (6337, 6880), (6343, 6873), (6353, 6862), (6359, 6855), (6361, 6852), (6367, 6845), (6373, 6838), (6379, 6832), (6389, 6820), (6397, 6811), (6421, 6784), (6427, 6777), (6449, 6753), (6451, 6751), (6469, 6731), (6473, 6727), (6481, 6718), (6491, 6708), (6521, 6676), (6529, 6667), (6547, 6649), (6551, 6645), (6553, 6643), (6563, 6632), (6569, 6626), (6571, 6624), (6577, 6618), (6581, 6614)]
private lemma wQ_5827_ok : wQ_5827.all (fun p => witnessOk 5827 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5827 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5827 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5827 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5827 * q2 * q3) < 7879910584 * ((5827 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5827 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5827 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5827 + 2 ≤ q2 → 5827 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5827.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5827 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5827_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5839 : List (ℕ × ℕ) := [(5843, 7556), (5849, 7546), (5851, 7542), (5857, 7532), (5861, 7526), (5867, 7516), (5869, 7513), (5879, 7496), (5881, 7493), (5897, 7467), (5903, 7458), (5923, 7426), (5927, 7420), (5939, 7401), (5953, 7379), (5981, 7337), (5987, 7328), (6007, 7298), (6011, 7292), (6029, 7266), (6037, 7254), (6043, 7246), (6047, 7240), (6053, 7231), (6067, 7211), (6073, 7203), (6079, 7194), (6089, 7181), (6091, 7178), (6101, 7164), (6113, 7147), (6121, 7137), (6131, 7123), (6133, 7120), (6143, 7107), (6151, 7096), (6163, 7080), (6173, 7067), (6197, 7036), (6199, 7033), (6203, 7028), (6211, 7018), (6217, 7010), (6221, 7005), (6229, 6995), (6247, 6973), (6257, 6960), (6263, 6953), (6269, 6945), (6271, 6943), (6277, 6936), (6287, 6923), (6299, 6909), (6301, 6906), (6311, 6894), (6317, 6887), (6323, 6880), (6329, 6873), (6337, 6864), (6343, 6857), (6353, 6845), (6359, 6838), (6361, 6836), (6367, 6829), (6373, 6822), (6379, 6815), (6389, 6804), (6397, 6795), (6421, 6768), (6427, 6761), (6449, 6737), (6451, 6735), (6469, 6715), (6473, 6711), (6481, 6702), (6491, 6692), (6521, 6660), (6529, 6652), (6547, 6633), (6551, 6629), (6553, 6627), (6563, 6617), (6569, 6611), (6571, 6609), (6577, 6603), (6581, 6599)]
private lemma wQ_5839_ok : wQ_5839.all (fun p => witnessOk 5839 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5839 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5839 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5839 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5839 * q2 * q3) < 7879910584 * ((5839 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5839 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5839 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5839 + 2 ≤ q2 → 5839 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5839.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5839 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5839_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5843 : List (ℕ × ℕ) := [(5849, 7539), (5851, 7536), (5857, 7526), (5861, 7519), (5867, 7509), (5869, 7506), (5879, 7490), (5881, 7487), (5897, 7461), (5903, 7451), (5923, 7420), (5927, 7413), (5939, 7395), (5953, 7373), (5981, 7330), (5987, 7321), (6007, 7292), (6011, 7286), (6029, 7260), (6037, 7248), (6043, 7239), (6047, 7234), (6053, 7225), (6067, 7205), (6073, 7197), (6079, 7188), (6089, 7174), (6091, 7172), (6101, 7158), (6113, 7141), (6121, 7131), (6131, 7117), (6133, 7114), (6143, 7101), (6151, 7090), (6163, 7074), (6173, 7061), (6197, 7030), (6199, 7028), (6203, 7022), (6211, 7012), (6217, 7005), (6221, 6999), (6229, 6989), (6247, 6967), (6257, 6954), (6263, 6947), (6269, 6940), (6271, 6937), (6277, 6930), (6287, 6918), (6299, 6903), (6301, 6901), (6311, 6889), (6317, 6882), (6323, 6875), (6329, 6868), (6337, 6858), (6343, 6851), (6353, 6840), (6359, 6833), (6361, 6830), (6367, 6823), (6373, 6817), (6379, 6810), (6389, 6798), (6397, 6789), (6421, 6762), (6427, 6756), (6449, 6732), (6451, 6729), (6469, 6710), (6473, 6706), (6481, 6697), (6491, 6686), (6521, 6655), (6529, 6647), (6547, 6628), (6551, 6624), (6553, 6622), (6563, 6612), (6569, 6606), (6571, 6604), (6577, 6598), (6581, 6594)]
private lemma wQ_5843_ok : wQ_5843.all (fun p => witnessOk 5843 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5843 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5843 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5843 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5843 * q2 * q3) < 7879910584 * ((5843 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5843 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5843 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5843 + 2 ≤ q2 → 5843 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5843.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5843 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5843_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5849 : List (ℕ × ℕ) := [(5851, 7526), (5857, 7516), (5861, 7509), (5867, 7499), (5869, 7496), (5879, 7480), (5881, 7477), (5897, 7451), (5903, 7441), (5923, 7410), (5927, 7404), (5939, 7385), (5953, 7363), (5981, 7321), (5987, 7312), (6007, 7282), (6011, 7277), (6029, 7250), (6037, 7239), (6043, 7230), (6047, 7225), (6053, 7216), (6067, 7196), (6073, 7188), (6079, 7179), (6089, 7165), (6091, 7163), (6101, 7149), (6113, 7133), (6121, 7122), (6131, 7108), (6133, 7105), (6143, 7092), (6151, 7081), (6163, 7066), (6173, 7053), (6197, 7021), (6199, 7019), (6203, 7014), (6211, 7004), (6217, 6996), (6221, 6991), (6229, 6981), (6247, 6958), (6257, 6946), (6263, 6939), (6269, 6931), (6271, 6929), (6277, 6921), (6287, 6909), (6299, 6895), (6301, 6893), (6311, 6881), (6317, 6873), (6323, 6866), (6329, 6859), (6337, 6850), (6343, 6843), (6353, 6831), (6359, 6824), (6361, 6822), (6367, 6815), (6373, 6808), (6379, 6802), (6389, 6790), (6397, 6781), (6421, 6754), (6427, 6748), (6449, 6724), (6451, 6722), (6469, 6702), (6473, 6698), (6481, 6689), (6491, 6679), (6521, 6647), (6529, 6639), (6547, 6620), (6551, 6616), (6553, 6614), (6563, 6604), (6569, 6598), (6571, 6596), (6577, 6590), (6581, 6586)]
private lemma wQ_5849_ok : wQ_5849.all (fun p => witnessOk 5849 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5849 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5849 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5849 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5849 * q2 * q3) < 7879910584 * ((5849 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5849 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5849 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5849 + 2 ≤ q2 → 5849 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5849.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5849 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5849_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5851 : List (ℕ × ℕ) := [(5857, 7513), (5861, 7506), (5867, 7496), (5869, 7493), (5879, 7477), (5881, 7473), (5897, 7448), (5903, 7438), (5923, 7407), (5927, 7400), (5939, 7382), (5953, 7360), (5981, 7318), (5987, 7309), (6007, 7279), (6011, 7273), (6029, 7247), (6037, 7236), (6043, 7227), (6047, 7221), (6053, 7213), (6067, 7193), (6073, 7185), (6079, 7176), (6089, 7162), (6091, 7160), (6101, 7146), (6113, 7130), (6121, 7119), (6131, 7105), (6133, 7103), (6143, 7089), (6151, 7079), (6163, 7063), (6173, 7050), (6197, 7019), (6199, 7016), (6203, 7011), (6211, 7001), (6217, 6993), (6221, 6988), (6229, 6978), (6247, 6956), (6257, 6943), (6263, 6936), (6269, 6928), (6271, 6926), (6277, 6919), (6287, 6907), (6299, 6892), (6301, 6890), (6311, 6878), (6317, 6871), (6323, 6864), (6329, 6857), (6337, 6847), (6343, 6840), (6353, 6829), (6359, 6822), (6361, 6819), (6367, 6813), (6373, 6806), (6379, 6799), (6389, 6788), (6397, 6779), (6421, 6752), (6427, 6745), (6449, 6721), (6451, 6719), (6469, 6699), (6473, 6695), (6481, 6687), (6491, 6676), (6521, 6645), (6529, 6636), (6547, 6618), (6551, 6614), (6553, 6612), (6563, 6602), (6569, 6595), (6571, 6593), (6577, 6587), (6581, 6583)]
private lemma wQ_5851_ok : wQ_5851.all (fun p => witnessOk 5851 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5851 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5851 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5851 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5851 * q2 * q3) < 7879910584 * ((5851 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5851 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5851 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5851 + 2 ≤ q2 → 5851 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5851.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5851 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5851_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5857 : List (ℕ × ℕ) := [(5861, 7496), (5867, 7486), (5869, 7483), (5879, 7467), (5881, 7464), (5897, 7438), (5903, 7429), (5923, 7397), (5927, 7391), (5939, 7372), (5953, 7351), (5981, 7309), (5987, 7300), (6007, 7270), (6011, 7264), (6029, 7238), (6037, 7227), (6043, 7218), (6047, 7212), (6053, 7204), (6067, 7184), (6073, 7176), (6079, 7167), (6089, 7153), (6091, 7151), (6101, 7137), (6113, 7121), (6121, 7110), (6131, 7096), (6133, 7094), (6143, 7080), (6151, 7070), (6163, 7054), (6173, 7041), (6197, 7010), (6199, 7007), (6203, 7002), (6211, 6992), (6217, 6985), (6221, 6979), (6229, 6969), (6247, 6947), (6257, 6935), (6263, 6927), (6269, 6920), (6271, 6918), (6277, 6910), (6287, 6898), (6299, 6884), (6301, 6881), (6311, 6870), (6317, 6862), (6323, 6855), (6329, 6848), (6337, 6839), (6343, 6832), (6353, 6820), (6359, 6814), (6361, 6811), (6367, 6804), (6373, 6798), (6379, 6791), (6389, 6779), (6397, 6770), (6421, 6744), (6427, 6737), (6449, 6713), (6451, 6711), (6469, 6692), (6473, 6687), (6481, 6679), (6491, 6668), (6521, 6637), (6529, 6629), (6547, 6610), (6551, 6606), (6553, 6604), (6563, 6594), (6569, 6588), (6571, 6586), (6577, 6580)]
private lemma wQ_5857_ok : wQ_5857.all (fun p => witnessOk 5857 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5857 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5857 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5857 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5857 * q2 * q3) < 7879910584 * ((5857 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5857 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5857 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5857 + 2 ≤ q2 → 5857 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5857.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5857 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5857_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5861 : List (ℕ × ℕ) := [(5867, 7480), (5869, 7477), (5879, 7460), (5881, 7457), (5897, 7432), (5903, 7422), (5923, 7391), (5927, 7384), (5939, 7366), (5953, 7345), (5981, 7302), (5987, 7293), (6007, 7264), (6011, 7258), (6029, 7232), (6037, 7221), (6043, 7212), (6047, 7206), (6053, 7198), (6067, 7178), (6073, 7170), (6079, 7161), (6089, 7148), (6091, 7145), (6101, 7131), (6113, 7115), (6121, 7104), (6131, 7091), (6133, 7088), (6143, 7075), (6151, 7064), (6163, 7048), (6173, 7035), (6197, 7004), (6199, 7002), (6203, 6997), (6211, 6986), (6217, 6979), (6221, 6974), (6229, 6964), (6247, 6941), (6257, 6929), (6263, 6922), (6269, 6914), (6271, 6912), (6277, 6905), (6287, 6893), (6299, 6878), (6301, 6876), (6311, 6864), (6317, 6857), (6323, 6850), (6329, 6843), (6337, 6834), (6343, 6827), (6353, 6815), (6359, 6808), (6361, 6806), (6367, 6799), (6373, 6792), (6379, 6785), (6389, 6774), (6397, 6765), (6421, 6738), (6427, 6732), (6449, 6708), (6451, 6706), (6469, 6686), (6473, 6682), (6481, 6674), (6491, 6663), (6521, 6632), (6529, 6623), (6547, 6605), (6551, 6601), (6553, 6599), (6563, 6589), (6569, 6583), (6571, 6581), (6577, 6575)]
private lemma wQ_5861_ok : wQ_5861.all (fun p => witnessOk 5861 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5861 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5861 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5861 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5861 * q2 * q3) < 7879910584 * ((5861 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5861 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5861 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5861 + 2 ≤ q2 → 5861 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5861.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5861 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5861_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5867 : List (ℕ × ℕ) := [(5869, 7467), (5879, 7451), (5881, 7447), (5897, 7422), (5903, 7412), (5923, 7381), (5927, 7375), (5939, 7356), (5953, 7335), (5981, 7293), (5987, 7284), (6007, 7255), (6011, 7249), (6029, 7223), (6037, 7211), (6043, 7203), (6047, 7197), (6053, 7189), (6067, 7169), (6073, 7161), (6079, 7152), (6089, 7139), (6091, 7136), (6101, 7122), (6113, 7106), (6121, 7095), (6131, 7082), (6133, 7079), (6143, 7066), (6151, 7055), (6163, 7040), (6173, 7027), (6197, 6996), (6199, 6993), (6203, 6988), (6211, 6978), (6217, 6970), (6221, 6965), (6229, 6955), (6247, 6933), (6257, 6921), (6263, 6913), (6269, 6906), (6271, 6904), (6277, 6896), (6287, 6884), (6299, 6870), (6301, 6868), (6311, 6856), (6317, 6849), (6323, 6842), (6329, 6835), (6337, 6825), (6343, 6818), (6353, 6807), (6359, 6800), (6361, 6798), (6367, 6791), (6373, 6784), (6379, 6777), (6389, 6766), (6397, 6757), (6421, 6731), (6427, 6724), (6449, 6700), (6451, 6698), (6469, 6679), (6473, 6674), (6481, 6666), (6491, 6655), (6521, 6624), (6529, 6616), (6547, 6597), (6551, 6593), (6553, 6591), (6563, 6581), (6569, 6575), (6571, 6573)]
private lemma wQ_5867_ok : wQ_5867.all (fun p => witnessOk 5867 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5867 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5867 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5867 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5867 * q2 * q3) < 7879910584 * ((5867 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5867 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5867 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5867 + 2 ≤ q2 → 5867 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5867.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5867 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5867_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5869 : List (ℕ × ℕ) := [(5879, 7447), (5881, 7444), (5897, 7419), (5903, 7409), (5923, 7378), (5927, 7372), (5939, 7353), (5953, 7332), (5981, 7290), (5987, 7281), (6007, 7252), (6011, 7246), (6029, 7220), (6037, 7208), (6043, 7200), (6047, 7194), (6053, 7186), (6067, 7166), (6073, 7158), (6079, 7149), (6089, 7136), (6091, 7133), (6101, 7119), (6113, 7103), (6121, 7092), (6131, 7079), (6133, 7076), (6143, 7063), (6151, 7052), (6163, 7037), (6173, 7024), (6197, 6993), (6199, 6990), (6203, 6985), (6211, 6975), (6217, 6968), (6221, 6963), (6229, 6953), (6247, 6930), (6257, 6918), (6263, 6911), (6269, 6903), (6271, 6901), (6277, 6894), (6287, 6882), (6299, 6867), (6301, 6865), (6311, 6853), (6317, 6846), (6323, 6839), (6329, 6832), (6337, 6823), (6343, 6816), (6353, 6804), (6359, 6797), (6361, 6795), (6367, 6788), (6373, 6781), (6379, 6775), (6389, 6763), (6397, 6755), (6421, 6728), (6427, 6721), (6449, 6697), (6451, 6695), (6469, 6676), (6473, 6672), (6481, 6663), (6491, 6653), (6521, 6622), (6529, 6613), (6547, 6595), (6551, 6591), (6553, 6589), (6563, 6579), (6569, 6573), (6571, 6571)]
private lemma wQ_5869_ok : wQ_5869.all (fun p => witnessOk 5869 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5869 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5869 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5869 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5869 * q2 * q3) < 7879910584 * ((5869 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5869 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5869 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5869 + 2 ≤ q2 → 5869 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5869.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5869 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5869_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5879 : List (ℕ × ℕ) := [(5881, 7428), (5897, 7403), (5903, 7393), (5923, 7362), (5927, 7356), (5939, 7338), (5953, 7316), (5981, 7275), (5987, 7266), (6007, 7236), (6011, 7231), (6029, 7205), (6037, 7193), (6043, 7185), (6047, 7179), (6053, 7171), (6067, 7151), (6073, 7143), (6079, 7135), (6089, 7121), (6091, 7118), (6101, 7105), (6113, 7088), (6121, 7078), (6131, 7064), (6133, 7062), (6143, 7048), (6151, 7038), (6163, 7022), (6173, 7009), (6197, 6979), (6199, 6976), (6203, 6971), (6211, 6961), (6217, 6953), (6221, 6948), (6229, 6939), (6247, 6916), (6257, 6904), (6263, 6897), (6269, 6890), (6271, 6887), (6277, 6880), (6287, 6868), (6299, 6854), (6301, 6851), (6311, 6840), (6317, 6833), (6323, 6825), (6329, 6819), (6337, 6809), (6343, 6802), (6353, 6791), (6359, 6784), (6361, 6782), (6367, 6775), (6373, 6768), (6379, 6761), (6389, 6750), (6397, 6741), (6421, 6715), (6427, 6708), (6449, 6684), (6451, 6682), (6469, 6663), (6473, 6659), (6481, 6650), (6491, 6640), (6521, 6609), (6529, 6601), (6547, 6582), (6551, 6578), (6553, 6576), (6563, 6566)]
private lemma wQ_5879_ok : wQ_5879.all (fun p => witnessOk 5879 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5879 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5879 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5879 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5879 * q2 * q3) < 7879910584 * ((5879 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5879 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5879 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5879 + 2 ≤ q2 → 5879 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5879.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5879 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5879_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5881 : List (ℕ × ℕ) := [(5897, 7400), (5903, 7390), (5923, 7359), (5927, 7353), (5939, 7335), (5953, 7313), (5981, 7272), (5987, 7263), (6007, 7233), (6011, 7228), (6029, 7202), (6037, 7190), (6043, 7182), (6047, 7176), (6053, 7168), (6067, 7148), (6073, 7140), (6079, 7132), (6089, 7118), (6091, 7115), (6101, 7102), (6113, 7085), (6121, 7075), (6131, 7061), (6133, 7059), (6143, 7046), (6151, 7035), (6163, 7019), (6173, 7007), (6197, 6976), (6199, 6973), (6203, 6968), (6211, 6958), (6217, 6951), (6221, 6946), (6229, 6936), (6247, 6914), (6257, 6901), (6263, 6894), (6269, 6887), (6271, 6884), (6277, 6877), (6287, 6865), (6299, 6851), (6301, 6849), (6311, 6837), (6317, 6830), (6323, 6823), (6329, 6816), (6337, 6807), (6343, 6800), (6353, 6788), (6359, 6781), (6361, 6779), (6367, 6772), (6373, 6766), (6379, 6759), (6389, 6748), (6397, 6739), (6421, 6712), (6427, 6706), (6449, 6682), (6451, 6680), (6469, 6661), (6473, 6656), (6481, 6648), (6491, 6637), (6521, 6606), (6529, 6598), (6547, 6580), (6551, 6576), (6553, 6574), (6563, 6564)]
private lemma wQ_5881_ok : wQ_5881.all (fun p => witnessOk 5881 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5881 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5881 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5881 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5881 * q2 * q3) < 7879910584 * ((5881 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5881 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5881 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5881 + 2 ≤ q2 → 5881 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5881.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5881 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5881_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5897 : List (ℕ × ℕ) := [(5903, 7365), (5923, 7334), (5927, 7328), (5939, 7310), (5953, 7289), (5981, 7247), (5987, 7238), (6007, 7209), (6011, 7204), (6029, 7178), (6037, 7167), (6043, 7158), (6047, 7153), (6053, 7144), (6067, 7125), (6073, 7117), (6079, 7108), (6089, 7095), (6091, 7092), (6101, 7078), (6113, 7062), (6121, 7052), (6131, 7039), (6133, 7036), (6143, 7023), (6151, 7012), (6163, 6997), (6173, 6984), (6197, 6953), (6199, 6951), (6203, 6946), (6211, 6936), (6217, 6928), (6221, 6924), (6229, 6914), (6247, 6892), (6257, 6879), (6263, 6872), (6269, 6865), (6271, 6863), (6277, 6855), (6287, 6844), (6299, 6829), (6301, 6827), (6311, 6815), (6317, 6808), (6323, 6801), (6329, 6794), (6337, 6785), (6343, 6778), (6353, 6767), (6359, 6760), (6361, 6758), (6367, 6751), (6373, 6744), (6379, 6738), (6389, 6727), (6397, 6718), (6421, 6692), (6427, 6685), (6449, 6661), (6451, 6659), (6469, 6640), (6473, 6636), (6481, 6628), (6491, 6617), (6521, 6586), (6529, 6578), (6547, 6560), (6551, 6556), (6553, 6554)]
private lemma wQ_5897_ok : wQ_5897.all (fun p => witnessOk 5897 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5897 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5897 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5897 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5897 * q2 * q3) < 7879910584 * ((5897 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5897 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5897 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5897 + 2 ≤ q2 → 5897 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5897.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5897 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5897_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5903 : List (ℕ × ℕ) := [(5923, 7325), (5927, 7319), (5939, 7301), (5953, 7280), (5981, 7238), (5987, 7229), (6007, 7200), (6011, 7195), (6029, 7169), (6037, 7158), (6043, 7149), (6047, 7144), (6053, 7135), (6067, 7116), (6073, 7108), (6079, 7100), (6089, 7086), (6091, 7083), (6101, 7070), (6113, 7054), (6121, 7043), (6131, 7030), (6133, 7027), (6143, 7014), (6151, 7004), (6163, 6988), (6173, 6976), (6197, 6945), (6199, 6943), (6203, 6938), (6211, 6928), (6217, 6920), (6221, 6915), (6229, 6905), (6247, 6883), (6257, 6871), (6263, 6864), (6269, 6857), (6271, 6855), (6277, 6847), (6287, 6835), (6299, 6821), (6301, 6819), (6311, 6807), (6317, 6800), (6323, 6793), (6329, 6787), (6337, 6777), (6343, 6770), (6353, 6759), (6359, 6752), (6361, 6750), (6367, 6743), (6373, 6737), (6379, 6730), (6389, 6719), (6397, 6710), (6421, 6684), (6427, 6677), (6449, 6654), (6451, 6652), (6469, 6633), (6473, 6628), (6481, 6620), (6491, 6610), (6521, 6579), (6529, 6571), (6547, 6553), (6551, 6549), (6553, 6547)]
private lemma wQ_5903_ok : wQ_5903.all (fun p => witnessOk 5903 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5903 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5903 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5903 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5903 * q2 * q3) < 7879910584 * ((5903 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5903 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5903 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5903 + 2 ≤ q2 → 5903 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5903.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5903 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5903_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5923 : List (ℕ × ℕ) := [(5927, 7288), (5939, 7270), (5953, 7249), (5981, 7208), (5987, 7200), (6007, 7171), (6011, 7165), (6029, 7140), (6037, 7129), (6043, 7120), (6047, 7115), (6053, 7106), (6067, 7087), (6073, 7079), (6079, 7071), (6089, 7057), (6091, 7055), (6101, 7041), (6113, 7025), (6121, 7015), (6131, 7002), (6133, 6999), (6143, 6986), (6151, 6976), (6163, 6961), (6173, 6948), (6197, 6918), (6199, 6915), (6203, 6910), (6211, 6900), (6217, 6893), (6221, 6888), (6229, 6878), (6247, 6856), (6257, 6844), (6263, 6837), (6269, 6830), (6271, 6828), (6277, 6821), (6287, 6809), (6299, 6795), (6301, 6793), (6311, 6781), (6317, 6774), (6323, 6767), (6329, 6760), (6337, 6751), (6343, 6744), (6353, 6733), (6359, 6726), (6361, 6724), (6367, 6717), (6373, 6711), (6379, 6704), (6389, 6693), (6397, 6684), (6421, 6658), (6427, 6652), (6449, 6629), (6451, 6626), (6469, 6608), (6473, 6603), (6481, 6595), (6491, 6585), (6521, 6554), (6529, 6546)]
private lemma wQ_5923_ok : wQ_5923.all (fun p => witnessOk 5923 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5923 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5923 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5923 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5923 * q2 * q3) < 7879910584 * ((5923 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5923 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5923 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5923 + 2 ≤ q2 → 5923 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5923.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5923 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5923_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5927 : List (ℕ × ℕ) := [(5939, 7264), (5953, 7243), (5981, 7202), (5987, 7194), (6007, 7165), (6011, 7159), (6029, 7134), (6037, 7123), (6043, 7114), (6047, 7109), (6053, 7101), (6067, 7082), (6073, 7073), (6079, 7065), (6089, 7052), (6091, 7049), (6101, 7036), (6113, 7020), (6121, 7009), (6131, 6996), (6133, 6994), (6143, 6981), (6151, 6970), (6163, 6955), (6173, 6942), (6197, 6912), (6199, 6910), (6203, 6905), (6211, 6895), (6217, 6888), (6221, 6883), (6229, 6873), (6247, 6851), (6257, 6839), (6263, 6832), (6269, 6825), (6271, 6822), (6277, 6815), (6287, 6804), (6299, 6790), (6301, 6787), (6311, 6776), (6317, 6769), (6323, 6762), (6329, 6755), (6337, 6746), (6343, 6739), (6353, 6728), (6359, 6721), (6361, 6719), (6367, 6712), (6373, 6706), (6379, 6699), (6389, 6688), (6397, 6679), (6421, 6653), (6427, 6647), (6449, 6624), (6451, 6621), (6469, 6603), (6473, 6598), (6481, 6590), (6491, 6580), (6521, 6549), (6529, 6541)]
private lemma wQ_5927_ok : wQ_5927.all (fun p => witnessOk 5927 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5927 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5927 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5927 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5927 * q2 * q3) < 7879910584 * ((5927 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5927 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5927 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5927 + 2 ≤ q2 → 5927 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5927.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5927 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5927_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5939 : List (ℕ × ℕ) := [(5953, 7226), (5981, 7185), (5987, 7176), (6007, 7148), (6011, 7142), (6029, 7117), (6037, 7106), (6043, 7097), (6047, 7092), (6053, 7084), (6067, 7064), (6073, 7056), (6079, 7048), (6089, 7035), (6091, 7032), (6101, 7019), (6113, 7003), (6121, 6993), (6131, 6980), (6133, 6977), (6143, 6964), (6151, 6954), (6163, 6939), (6173, 6926), (6197, 6896), (6199, 6894), (6203, 6889), (6211, 6879), (6217, 6871), (6221, 6866), (6229, 6857), (6247, 6835), (6257, 6823), (6263, 6816), (6269, 6809), (6271, 6807), (6277, 6800), (6287, 6788), (6299, 6774), (6301, 6772), (6311, 6760), (6317, 6753), (6323, 6746), (6329, 6740), (6337, 6730), (6343, 6724), (6353, 6713), (6359, 6706), (6361, 6704), (6367, 6697), (6373, 6690), (6379, 6684), (6389, 6673), (6397, 6664), (6421, 6638), (6427, 6632), (6449, 6609), (6451, 6606), (6469, 6588), (6473, 6584), (6481, 6575), (6491, 6565), (6521, 6535), (6529, 6527)]
private lemma wQ_5939_ok : wQ_5939.all (fun p => witnessOk 5939 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5939 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5939 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5939 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5939 * q2 * q3) < 7879910584 * ((5939 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5939 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5939 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5939 + 2 ≤ q2 → 5939 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5939.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5939 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5939_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5953 : List (ℕ × ℕ) := [(5981, 7164), (5987, 7156), (6007, 7127), (6011, 7122), (6029, 7097), (6037, 7086), (6043, 7077), (6047, 7072), (6053, 7064), (6067, 7045), (6073, 7037), (6079, 7029), (6089, 7015), (6091, 7013), (6101, 6999), (6113, 6984), (6121, 6973), (6131, 6960), (6133, 6958), (6143, 6945), (6151, 6935), (6163, 6920), (6173, 6907), (6197, 6877), (6199, 6875), (6203, 6870), (6211, 6860), (6217, 6853), (6221, 6848), (6229, 6838), (6247, 6817), (6257, 6805), (6263, 6798), (6269, 6791), (6271, 6788), (6277, 6781), (6287, 6770), (6299, 6756), (6301, 6753), (6311, 6742), (6317, 6735), (6323, 6728), (6329, 6722), (6337, 6713), (6343, 6706), (6353, 6695), (6359, 6688), (6361, 6686), (6367, 6679), (6373, 6673), (6379, 6666), (6389, 6655), (6397, 6647), (6421, 6621), (6427, 6614), (6449, 6591), (6451, 6589), (6469, 6571), (6473, 6566), (6481, 6558), (6491, 6548), (6521, 6518)]
private lemma wQ_5953_ok : wQ_5953.all (fun p => witnessOk 5953 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5953 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5953 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5953 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5953 * q2 * q3) < 7879910584 * ((5953 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5953 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5953 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5953 + 2 ≤ q2 → 5953 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5953.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5953 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5953_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5981 : List (ℕ × ℕ) := [(5987, 7116), (6007, 7088), (6011, 7082), (6029, 7057), (6037, 7046), (6043, 7038), (6047, 7033), (6053, 7025), (6067, 7006), (6073, 6998), (6079, 6990), (6089, 6977), (6091, 6974), (6101, 6961), (6113, 6946), (6121, 6935), (6131, 6922), (6133, 6920), (6143, 6907), (6151, 6897), (6163, 6882), (6173, 6870), (6197, 6840), (6199, 6838), (6203, 6833), (6211, 6823), (6217, 6816), (6221, 6811), (6229, 6802), (6247, 6780), (6257, 6769), (6263, 6762), (6269, 6755), (6271, 6752), (6277, 6745), (6287, 6734), (6299, 6720), (6301, 6718), (6311, 6706), (6317, 6700), (6323, 6693), (6329, 6686), (6337, 6677), (6343, 6671), (6353, 6660), (6359, 6653), (6361, 6651), (6367, 6644), (6373, 6638), (6379, 6631), (6389, 6621), (6397, 6612), (6421, 6587), (6427, 6580), (6449, 6557), (6451, 6555), (6469, 6537), (6473, 6533), (6481, 6525), (6491, 6514)]
private lemma wQ_5981_ok : wQ_5981.all (fun p => witnessOk 5981 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5981 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5981 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5981 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5981 * q2 * q3) < 7879910584 * ((5981 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5981 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5981 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5981 + 2 ≤ q2 → 5981 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5981.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5981 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5981_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_5987 : List (ℕ × ℕ) := [(6007, 7079), (6011, 7074), (6029, 7049), (6037, 7038), (6043, 7030), (6047, 7025), (6053, 7016), (6067, 6998), (6073, 6990), (6079, 6982), (6089, 6969), (6091, 6966), (6101, 6953), (6113, 6937), (6121, 6927), (6131, 6914), (6133, 6912), (6143, 6899), (6151, 6889), (6163, 6874), (6173, 6862), (6197, 6832), (6199, 6830), (6203, 6825), (6211, 6815), (6217, 6808), (6221, 6803), (6229, 6794), (6247, 6773), (6257, 6761), (6263, 6754), (6269, 6747), (6271, 6745), (6277, 6738), (6287, 6726), (6299, 6713), (6301, 6710), (6311, 6699), (6317, 6692), (6323, 6685), (6329, 6679), (6337, 6670), (6343, 6663), (6353, 6652), (6359, 6646), (6361, 6643), (6367, 6637), (6373, 6630), (6379, 6624), (6389, 6613), (6397, 6605), (6421, 6579), (6427, 6573), (6449, 6550), (6451, 6548), (6469, 6530), (6473, 6526), (6481, 6517), (6491, 6507)]
private lemma wQ_5987_ok : wQ_5987.all (fun p => witnessOk 5987 p.1 p.2) = true := by decide
private lemma e_ge24_q1_5987 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 5987 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 5987 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (5987 * q2 * q3) < 7879910584 * ((5987 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((5987 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (5987 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (5987 + 2 ≤ q2 → 5987 * q2 * (q2 + 2) ≤ 253689528906 → wQ_5987.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_5987 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_5987_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6007 : List (ℕ × ℕ) := [(6011, 7046), (6029, 7021), (6037, 7011), (6043, 7003), (6047, 6997), (6053, 6989), (6067, 6971), (6073, 6963), (6079, 6955), (6089, 6942), (6091, 6939), (6101, 6926), (6113, 6911), (6121, 6901), (6131, 6888), (6133, 6885), (6143, 6873), (6151, 6863), (6163, 6848), (6173, 6836), (6197, 6807), (6199, 6804), (6203, 6799), (6211, 6790), (6217, 6783), (6221, 6778), (6229, 6768), (6247, 6747), (6257, 6736), (6263, 6729), (6269, 6722), (6271, 6719), (6277, 6713), (6287, 6701), (6299, 6688), (6301, 6685), (6311, 6674), (6317, 6667), (6323, 6661), (6329, 6654), (6337, 6645), (6343, 6639), (6353, 6628), (6359, 6621), (6361, 6619), (6367, 6613), (6373, 6606), (6379, 6600), (6389, 6589), (6397, 6580), (6421, 6555), (6427, 6549), (6449, 6526), (6451, 6524), (6469, 6506), (6473, 6502), (6481, 6494), (6491, 6484)]
private lemma wQ_6007_ok : wQ_6007.all (fun p => witnessOk 6007 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6007 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6007 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6007 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6007 * q2 * q3) < 7879910584 * ((6007 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6007 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6007 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6007 + 2 ≤ q2 → 6007 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6007.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6007 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6007_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6011 : List (ℕ × ℕ) := [(6029, 7016), (6037, 7005), (6043, 6997), (6047, 6992), (6053, 6984), (6067, 6965), (6073, 6957), (6079, 6949), (6089, 6936), (6091, 6934), (6101, 6921), (6113, 6906), (6121, 6895), (6131, 6883), (6133, 6880), (6143, 6868), (6151, 6858), (6163, 6843), (6173, 6831), (6197, 6801), (6199, 6799), (6203, 6794), (6211, 6785), (6217, 6777), (6221, 6773), (6229, 6763), (6247, 6742), (6257, 6731), (6263, 6724), (6269, 6717), (6271, 6714), (6277, 6708), (6287, 6696), (6299, 6683), (6301, 6680), (6311, 6669), (6317, 6662), (6323, 6656), (6329, 6649), (6337, 6640), (6343, 6634), (6353, 6623), (6359, 6616), (6361, 6614), (6367, 6608), (6373, 6601), (6379, 6595), (6389, 6584), (6397, 6576), (6421, 6551), (6427, 6544), (6449, 6522), (6451, 6520), (6469, 6501), (6473, 6497), (6481, 6489), (6491, 6479)]
private lemma wQ_6011_ok : wQ_6011.all (fun p => witnessOk 6011 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6011 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6011 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6011 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6011 * q2 * q3) < 7879910584 * ((6011 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6011 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6011 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6011 + 2 ≤ q2 → 6011 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6011.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6011 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6011_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6029 : List (ℕ × ℕ) := [(6037, 6981), (6043, 6973), (6047, 6968), (6053, 6960), (6067, 6941), (6073, 6933), (6079, 6926), (6089, 6913), (6091, 6910), (6101, 6897), (6113, 6882), (6121, 6872), (6131, 6859), (6133, 6857), (6143, 6844), (6151, 6834), (6163, 6820), (6173, 6807), (6197, 6778), (6199, 6776), (6203, 6771), (6211, 6762), (6217, 6755), (6221, 6750), (6229, 6741), (6247, 6720), (6257, 6708), (6263, 6701), (6269, 6694), (6271, 6692), (6277, 6685), (6287, 6674), (6299, 6660), (6301, 6658), (6311, 6647), (6317, 6640), (6323, 6634), (6329, 6627), (6337, 6619), (6343, 6612), (6353, 6601), (6359, 6595), (6361, 6593), (6367, 6586), (6373, 6580), (6379, 6573), (6389, 6563), (6397, 6554), (6421, 6529), (6427, 6523), (6449, 6501), (6451, 6499), (6469, 6480), (6473, 6476), (6481, 6468)]
private lemma wQ_6029_ok : wQ_6029.all (fun p => witnessOk 6029 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6029 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6029 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6029 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6029 * q2 * q3) < 7879910584 * ((6029 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6029 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6029 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6029 + 2 ≤ q2 → 6029 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6029.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6029 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6029_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6037 : List (ℕ × ℕ) := [(6043, 6962), (6047, 6957), (6053, 6949), (6067, 6931), (6073, 6923), (6079, 6915), (6089, 6902), (6091, 6900), (6101, 6887), (6113, 6872), (6121, 6861), (6131, 6849), (6133, 6846), (6143, 6834), (6151, 6824), (6163, 6809), (6173, 6797), (6197, 6768), (6199, 6766), (6203, 6761), (6211, 6752), (6217, 6745), (6221, 6740), (6229, 6731), (6247, 6710), (6257, 6698), (6263, 6691), (6269, 6685), (6271, 6682), (6277, 6675), (6287, 6664), (6299, 6651), (6301, 6649), (6311, 6637), (6317, 6631), (6323, 6624), (6329, 6618), (6337, 6609), (6343, 6602), (6353, 6592), (6359, 6585), (6361, 6583), (6367, 6577), (6373, 6570), (6379, 6564), (6389, 6553), (6397, 6545), (6421, 6520), (6427, 6514), (6449, 6491), (6451, 6489), (6469, 6471), (6473, 6467), (6481, 6459)]
private lemma wQ_6037_ok : wQ_6037.all (fun p => witnessOk 6037 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6037 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6037 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6037 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6037 * q2 * q3) < 7879910584 * ((6037 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6037 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6037 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6037 + 2 ≤ q2 → 6037 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6037.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6037 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6037_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6043 : List (ℕ × ℕ) := [(6047, 6949), (6053, 6941), (6067, 6923), (6073, 6915), (6079, 6907), (6089, 6894), (6091, 6892), (6101, 6879), (6113, 6864), (6121, 6854), (6131, 6841), (6133, 6839), (6143, 6826), (6151, 6816), (6163, 6802), (6173, 6790), (6197, 6761), (6199, 6758), (6203, 6754), (6211, 6744), (6217, 6737), (6221, 6733), (6229, 6723), (6247, 6702), (6257, 6691), (6263, 6684), (6269, 6677), (6271, 6675), (6277, 6668), (6287, 6657), (6299, 6643), (6301, 6641), (6311, 6630), (6317, 6624), (6323, 6617), (6329, 6610), (6337, 6602), (6343, 6595), (6353, 6584), (6359, 6578), (6361, 6576), (6367, 6569), (6373, 6563), (6379, 6557), (6389, 6546), (6397, 6538), (6421, 6513), (6427, 6507), (6449, 6484), (6451, 6482), (6469, 6464), (6473, 6460)]
private lemma wQ_6043_ok : wQ_6043.all (fun p => witnessOk 6043 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6043 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6043 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6043 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6043 * q2 * q3) < 7879910584 * ((6043 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6043 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6043 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6043 + 2 ≤ q2 → 6043 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6043.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6043 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6043_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6047 : List (ℕ × ℕ) := [(6053, 6936), (6067, 6917), (6073, 6910), (6079, 6902), (6089, 6889), (6091, 6887), (6101, 6874), (6113, 6859), (6121, 6849), (6131, 6836), (6133, 6834), (6143, 6821), (6151, 6811), (6163, 6797), (6173, 6785), (6197, 6756), (6199, 6753), (6203, 6749), (6211, 6739), (6217, 6732), (6221, 6728), (6229, 6718), (6247, 6697), (6257, 6686), (6263, 6679), (6269, 6672), (6271, 6670), (6277, 6663), (6287, 6652), (6299, 6639), (6301, 6636), (6311, 6625), (6317, 6619), (6323, 6612), (6329, 6606), (6337, 6597), (6343, 6590), (6353, 6580), (6359, 6573), (6361, 6571), (6367, 6565), (6373, 6558), (6379, 6552), (6389, 6542), (6397, 6533), (6421, 6508), (6427, 6502), (6449, 6480), (6451, 6478), (6469, 6460), (6473, 6456)]
private lemma wQ_6047_ok : wQ_6047.all (fun p => witnessOk 6047 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6047 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6047 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6047 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6047 * q2 * q3) < 7879910584 * ((6047 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6047 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6047 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6047 + 2 ≤ q2 → 6047 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6047.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6047 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6047_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6053 : List (ℕ × ℕ) := [(6067, 6910), (6073, 6902), (6079, 6894), (6089, 6881), (6091, 6879), (6101, 6866), (6113, 6851), (6121, 6841), (6131, 6828), (6133, 6826), (6143, 6814), (6151, 6804), (6163, 6789), (6173, 6777), (6197, 6748), (6199, 6746), (6203, 6741), (6211, 6732), (6217, 6725), (6221, 6720), (6229, 6711), (6247, 6690), (6257, 6679), (6263, 6672), (6269, 6665), (6271, 6663), (6277, 6656), (6287, 6645), (6299, 6631), (6301, 6629), (6311, 6618), (6317, 6612), (6323, 6605), (6329, 6598), (6337, 6590), (6343, 6583), (6353, 6573), (6359, 6566), (6361, 6564), (6367, 6558), (6373, 6551), (6379, 6545), (6389, 6535), (6397, 6526), (6421, 6501), (6427, 6495), (6449, 6473), (6451, 6471), (6469, 6453)]
private lemma wQ_6053_ok : wQ_6053.all (fun p => witnessOk 6053 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6053 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6053 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6053 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6053 * q2 * q3) < 7879910584 * ((6053 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6053 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6053 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6053 + 2 ≤ q2 → 6053 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6053.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6053 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6053_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6067 : List (ℕ × ℕ) := [(6073, 6884), (6079, 6876), (6089, 6863), (6091, 6861), (6101, 6848), (6113, 6833), (6121, 6823), (6131, 6811), (6133, 6808), (6143, 6796), (6151, 6786), (6163, 6772), (6173, 6760), (6197, 6731), (6199, 6729), (6203, 6724), (6211, 6715), (6217, 6708), (6221, 6703), (6229, 6694), (6247, 6673), (6257, 6662), (6263, 6655), (6269, 6648), (6271, 6646), (6277, 6639), (6287, 6628), (6299, 6615), (6301, 6613), (6311, 6602), (6317, 6595), (6323, 6588), (6329, 6582), (6337, 6573), (6343, 6567), (6353, 6556), (6359, 6550), (6361, 6548), (6367, 6541), (6373, 6535), (6379, 6529), (6389, 6518), (6397, 6510), (6421, 6485), (6427, 6479), (6449, 6457), (6451, 6455)]
private lemma wQ_6067_ok : wQ_6067.all (fun p => witnessOk 6067 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6067 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6067 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6067 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6067 * q2 * q3) < 7879910584 * ((6067 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6067 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6067 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6067 + 2 ≤ q2 → 6067 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6067.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6067 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6067_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6073 : List (ℕ × ℕ) := [(6079, 6868), (6089, 6856), (6091, 6853), (6101, 6840), (6113, 6825), (6121, 6816), (6131, 6803), (6133, 6801), (6143, 6788), (6151, 6779), (6163, 6764), (6173, 6752), (6197, 6724), (6199, 6721), (6203, 6717), (6211, 6707), (6217, 6700), (6221, 6696), (6229, 6686), (6247, 6666), (6257, 6654), (6263, 6648), (6269, 6641), (6271, 6639), (6277, 6632), (6287, 6621), (6299, 6608), (6301, 6605), (6311, 6594), (6317, 6588), (6323, 6581), (6329, 6575), (6337, 6566), (6343, 6560), (6353, 6549), (6359, 6543), (6361, 6541), (6367, 6534), (6373, 6528), (6379, 6522), (6389, 6511), (6397, 6503), (6421, 6478), (6427, 6472), (6449, 6450), (6451, 6448)]
private lemma wQ_6073_ok : wQ_6073.all (fun p => witnessOk 6073 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6073 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6073 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6073 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6073 * q2 * q3) < 7879910584 * ((6073 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6073 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6073 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6073 + 2 ≤ q2 → 6073 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6073.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6073 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6073_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6079 : List (ℕ × ℕ) := [(6089, 6848), (6091, 6845), (6101, 6833), (6113, 6818), (6121, 6808), (6131, 6796), (6133, 6793), (6143, 6781), (6151, 6771), (6163, 6757), (6173, 6745), (6197, 6716), (6199, 6714), (6203, 6709), (6211, 6700), (6217, 6693), (6221, 6688), (6229, 6679), (6247, 6659), (6257, 6647), (6263, 6641), (6269, 6634), (6271, 6632), (6277, 6625), (6287, 6614), (6299, 6600), (6301, 6598), (6311, 6587), (6317, 6581), (6323, 6574), (6329, 6568), (6337, 6559), (6343, 6553), (6353, 6542), (6359, 6536), (6361, 6534), (6367, 6527), (6373, 6521), (6379, 6515), (6389, 6504), (6397, 6496), (6421, 6472), (6427, 6466), (6449, 6443), (6451, 6441)]
private lemma wQ_6079_ok : wQ_6079.all (fun p => witnessOk 6079 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6079 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6079 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6079 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6079 * q2 * q3) < 7879910584 * ((6079 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6079 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6079 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6079 + 2 ≤ q2 → 6079 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6079.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6079 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6079_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6089 : List (ℕ × ℕ) := [(6091, 6833), (6101, 6820), (6113, 6805), (6121, 6795), (6131, 6783), (6133, 6781), (6143, 6769), (6151, 6759), (6163, 6744), (6173, 6733), (6197, 6704), (6199, 6702), (6203, 6697), (6211, 6688), (6217, 6681), (6221, 6676), (6229, 6667), (6247, 6647), (6257, 6635), (6263, 6629), (6269, 6622), (6271, 6620), (6277, 6613), (6287, 6602), (6299, 6589), (6301, 6587), (6311, 6576), (6317, 6569), (6323, 6563), (6329, 6556), (6337, 6548), (6343, 6541), (6353, 6531), (6359, 6524), (6361, 6522), (6367, 6516), (6373, 6510), (6379, 6503), (6389, 6493), (6397, 6485), (6421, 6460), (6427, 6454), (6449, 6432), (6451, 6430)]
private lemma wQ_6089_ok : wQ_6089.all (fun p => witnessOk 6089 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6089 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6089 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6089 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6089 * q2 * q3) < 7879910584 * ((6089 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6089 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6089 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6089 + 2 ≤ q2 → 6089 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6089.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6089 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6089_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6091 : List (ℕ × ℕ) := [(6101, 6818), (6113, 6803), (6121, 6793), (6131, 6781), (6133, 6778), (6143, 6766), (6151, 6756), (6163, 6742), (6173, 6730), (6197, 6702), (6199, 6699), (6203, 6695), (6211, 6685), (6217, 6679), (6221, 6674), (6229, 6665), (6247, 6644), (6257, 6633), (6263, 6626), (6269, 6620), (6271, 6617), (6277, 6611), (6287, 6600), (6299, 6586), (6301, 6584), (6311, 6573), (6317, 6567), (6323, 6560), (6329, 6554), (6337, 6545), (6343, 6539), (6353, 6528), (6359, 6522), (6361, 6520), (6367, 6514), (6373, 6507), (6379, 6501), (6389, 6491), (6397, 6483), (6421, 6458), (6427, 6452), (6449, 6430), (6451, 6428)]
private lemma wQ_6091_ok : wQ_6091.all (fun p => witnessOk 6091 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6091 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6091 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6091 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6091 * q2 * q3) < 7879910584 * ((6091 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6091 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6091 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6091 + 2 ≤ q2 → 6091 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6091.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6091 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6091_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6101 : List (ℕ × ℕ) := [(6113, 6790), (6121, 6781), (6131, 6768), (6133, 6766), (6143, 6754), (6151, 6744), (6163, 6730), (6173, 6718), (6197, 6690), (6199, 6687), (6203, 6683), (6211, 6673), (6217, 6667), (6221, 6662), (6229, 6653), (6247, 6632), (6257, 6621), (6263, 6614), (6269, 6608), (6271, 6606), (6277, 6599), (6287, 6588), (6299, 6575), (6301, 6573), (6311, 6562), (6317, 6555), (6323, 6549), (6329, 6542), (6337, 6534), (6343, 6527), (6353, 6517), (6359, 6511), (6361, 6509), (6367, 6502), (6373, 6496), (6379, 6490), (6389, 6479), (6397, 6471), (6421, 6447), (6427, 6441)]
private lemma wQ_6101_ok : wQ_6101.all (fun p => witnessOk 6101 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6101 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6101 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6101 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6101 * q2 * q3) < 7879910584 * ((6101 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6101 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6101 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6101 + 2 ≤ q2 → 6101 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6101.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6101 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6101_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6113 : List (ℕ × ℕ) := [(6121, 6766), (6131, 6754), (6133, 6751), (6143, 6739), (6151, 6730), (6163, 6715), (6173, 6703), (6197, 6675), (6199, 6673), (6203, 6668), (6211, 6659), (6217, 6652), (6221, 6648), (6229, 6639), (6247, 6618), (6257, 6607), (6263, 6600), (6269, 6594), (6271, 6592), (6277, 6585), (6287, 6574), (6299, 6561), (6301, 6559), (6311, 6548), (6317, 6541), (6323, 6535), (6329, 6529), (6337, 6520), (6343, 6514), (6353, 6503), (6359, 6497), (6361, 6495), (6367, 6489), (6373, 6482), (6379, 6476), (6389, 6466), (6397, 6458), (6421, 6434), (6427, 6428)]
private lemma wQ_6113_ok : wQ_6113.all (fun p => witnessOk 6113 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6113 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6113 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6113 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6113 * q2 * q3) < 7879910584 * ((6113 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6113 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6113 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6113 + 2 ≤ q2 → 6113 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6113.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6113 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6113_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6121 : List (ℕ × ℕ) := [(6131, 6744), (6133, 6741), (6143, 6729), (6151, 6720), (6163, 6706), (6173, 6694), (6197, 6666), (6199, 6664), (6203, 6659), (6211, 6650), (6217, 6643), (6221, 6638), (6229, 6629), (6247, 6609), (6257, 6598), (6263, 6591), (6269, 6584), (6271, 6582), (6277, 6576), (6287, 6565), (6299, 6552), (6301, 6550), (6311, 6539), (6317, 6532), (6323, 6526), (6329, 6520), (6337, 6511), (6343, 6505), (6353, 6494), (6359, 6488), (6361, 6486), (6367, 6480), (6373, 6473), (6379, 6467), (6389, 6457), (6397, 6449), (6421, 6425), (6427, 6419)]
private lemma wQ_6121_ok : wQ_6121.all (fun p => witnessOk 6121 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6121 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6121 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6121 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6121 * q2 * q3) < 7879910584 * ((6121 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6121 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6121 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6121 + 2 ≤ q2 → 6121 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6121.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6121 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6121_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6131 : List (ℕ × ℕ) := [(6133, 6729), (6143, 6717), (6151, 6708), (6163, 6694), (6173, 6682), (6197, 6654), (6199, 6652), (6203, 6647), (6211, 6638), (6217, 6631), (6221, 6627), (6229, 6617), (6247, 6597), (6257, 6586), (6263, 6580), (6269, 6573), (6271, 6571), (6277, 6564), (6287, 6553), (6299, 6540), (6301, 6538), (6311, 6527), (6317, 6521), (6323, 6515), (6329, 6508), (6337, 6500), (6343, 6493), (6353, 6483), (6359, 6477), (6361, 6475), (6367, 6469), (6373, 6462), (6379, 6456), (6389, 6446), (6397, 6438), (6421, 6414), (6427, 6408)]
private lemma wQ_6131_ok : wQ_6131.all (fun p => witnessOk 6131 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6131 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6131 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6131 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6131 * q2 * q3) < 7879910584 * ((6131 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6131 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6131 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6131 + 2 ≤ q2 → 6131 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6131.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6131 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6131_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6133 : List (ℕ × ℕ) := [(6143, 6715), (6151, 6705), (6163, 6691), (6173, 6680), (6197, 6652), (6199, 6649), (6203, 6645), (6211, 6636), (6217, 6629), (6221, 6624), (6229, 6615), (6247, 6595), (6257, 6584), (6263, 6577), (6269, 6571), (6271, 6568), (6277, 6562), (6287, 6551), (6299, 6538), (6301, 6536), (6311, 6525), (6317, 6519), (6323, 6512), (6329, 6506), (6337, 6498), (6343, 6491), (6353, 6481), (6359, 6475), (6361, 6472), (6367, 6466), (6373, 6460), (6379, 6454), (6389, 6444), (6397, 6436), (6421, 6412), (6427, 6406)]
private lemma wQ_6133_ok : wQ_6133.all (fun p => witnessOk 6133 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6133 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6133 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6133 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6133 * q2 * q3) < 7879910584 * ((6133 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6133 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6133 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6133 + 2 ≤ q2 → 6133 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6133.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6133 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6133_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6143 : List (ℕ × ℕ) := [(6151, 6694), (6163, 6679), (6173, 6668), (6197, 6640), (6199, 6638), (6203, 6633), (6211, 6624), (6217, 6617), (6221, 6613), (6229, 6604), (6247, 6583), (6257, 6572), (6263, 6566), (6269, 6559), (6271, 6557), (6277, 6550), (6287, 6540), (6299, 6527), (6301, 6525), (6311, 6514), (6317, 6507), (6323, 6501), (6329, 6495), (6337, 6486), (6343, 6480), (6353, 6470), (6359, 6463), (6361, 6461), (6367, 6455), (6373, 6449), (6379, 6443), (6389, 6433), (6397, 6425), (6421, 6401)]
private lemma wQ_6143_ok : wQ_6143.all (fun p => witnessOk 6143 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6143 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6143 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6143 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6143 * q2 * q3) < 7879910584 * ((6143 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6143 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6143 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6143 + 2 ≤ q2 → 6143 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6143.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6143 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6143_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6151 : List (ℕ × ℕ) := [(6163, 6670), (6173, 6658), (6197, 6631), (6199, 6628), (6203, 6624), (6211, 6615), (6217, 6608), (6221, 6603), (6229, 6594), (6247, 6574), (6257, 6563), (6263, 6557), (6269, 6550), (6271, 6548), (6277, 6541), (6287, 6531), (6299, 6518), (6301, 6516), (6311, 6505), (6317, 6498), (6323, 6492), (6329, 6486), (6337, 6477), (6343, 6471), (6353, 6461), (6359, 6455), (6361, 6453), (6367, 6446), (6373, 6440), (6379, 6434), (6389, 6424), (6397, 6416), (6421, 6392)]
private lemma wQ_6151_ok : wQ_6151.all (fun p => witnessOk 6151 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6151 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6151 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6151 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6151 * q2 * q3) < 7879910584 * ((6151 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6151 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6151 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6151 + 2 ≤ q2 → 6151 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6151.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6151 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6151_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6163 : List (ℕ × ℕ) := [(6173, 6644), (6197, 6617), (6199, 6614), (6203, 6610), (6211, 6601), (6217, 6594), (6221, 6590), (6229, 6581), (6247, 6561), (6257, 6550), (6263, 6543), (6269, 6537), (6271, 6534), (6277, 6528), (6287, 6517), (6299, 6504), (6301, 6502), (6311, 6491), (6317, 6485), (6323, 6479), (6329, 6473), (6337, 6464), (6343, 6458), (6353, 6448), (6359, 6441), (6361, 6439), (6367, 6433), (6373, 6427), (6379, 6421), (6389, 6411), (6397, 6403)]
private lemma wQ_6163_ok : wQ_6163.all (fun p => witnessOk 6163 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6163 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6163 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6163 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6163 * q2 * q3) < 7879910584 * ((6163 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6163 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6163 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6163 + 2 ≤ q2 → 6163 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6163.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6163 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6163_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6173 : List (ℕ × ℕ) := [(6197, 6605), (6199, 6603), (6203, 6598), (6211, 6589), (6217, 6583), (6221, 6578), (6229, 6569), (6247, 6549), (6257, 6538), (6263, 6532), (6269, 6525), (6271, 6523), (6277, 6517), (6287, 6506), (6299, 6493), (6301, 6491), (6311, 6480), (6317, 6474), (6323, 6468), (6329, 6462), (6337, 6453), (6343, 6447), (6353, 6437), (6359, 6431), (6361, 6429), (6367, 6422), (6373, 6416), (6379, 6410), (6389, 6400), (6397, 6392)]
private lemma wQ_6173_ok : wQ_6173.all (fun p => witnessOk 6173 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6173 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6173 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6173 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6173 * q2 * q3) < 7879910584 * ((6173 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6173 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6173 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6173 + 2 ≤ q2 → 6173 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6173.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6173 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6173_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6197 : List (ℕ × ℕ) := [(6199, 6576), (6203, 6571), (6211, 6562), (6217, 6556), (6221, 6551), (6229, 6542), (6247, 6523), (6257, 6512), (6263, 6505), (6269, 6499), (6271, 6497), (6277, 6490), (6287, 6479), (6299, 6467), (6301, 6465), (6311, 6454), (6317, 6448), (6323, 6442), (6329, 6435), (6337, 6427), (6343, 6421), (6353, 6411), (6359, 6405), (6361, 6403), (6367, 6397), (6373, 6391), (6379, 6385), (6389, 6375), (6397, 6367)]
private lemma wQ_6197_ok : wQ_6197.all (fun p => witnessOk 6197 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6197 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6197 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6197 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6197 * q2 * q3) < 7879910584 * ((6197 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6197 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6197 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6197 + 2 ≤ q2 → 6197 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6197.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6197 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6197_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6199 : List (ℕ × ℕ) := [(6203, 6569), (6211, 6560), (6217, 6553), (6221, 6549), (6229, 6540), (6247, 6520), (6257, 6509), (6263, 6503), (6269, 6497), (6271, 6494), (6277, 6488), (6287, 6477), (6299, 6465), (6301, 6462), (6311, 6452), (6317, 6446), (6323, 6440), (6329, 6433), (6337, 6425), (6343, 6419), (6353, 6409), (6359, 6403), (6361, 6401), (6367, 6395), (6373, 6388), (6379, 6382), (6389, 6372)]
private lemma wQ_6199_ok : wQ_6199.all (fun p => witnessOk 6199 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6199 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6199 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6199 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6199 * q2 * q3) < 7879910584 * ((6199 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6199 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6199 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6199 + 2 ≤ q2 → 6199 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6199.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6199 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6199_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6203 : List (ℕ × ℕ) := [(6211, 6556), (6217, 6549), (6221, 6544), (6229, 6536), (6247, 6516), (6257, 6505), (6263, 6499), (6269, 6492), (6271, 6490), (6277, 6484), (6287, 6473), (6299, 6460), (6301, 6458), (6311, 6448), (6317, 6441), (6323, 6435), (6329, 6429), (6337, 6421), (6343, 6415), (6353, 6404), (6359, 6398), (6361, 6396), (6367, 6390), (6373, 6384), (6379, 6378), (6389, 6368)]
private lemma wQ_6203_ok : wQ_6203.all (fun p => witnessOk 6203 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6203 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6203 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6203 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6203 * q2 * q3) < 7879910584 * ((6203 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6203 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6203 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6203 + 2 ≤ q2 → 6203 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6203.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6203 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6203_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6211 : List (ℕ × ℕ) := [(6217, 6540), (6221, 6536), (6229, 6527), (6247, 6507), (6257, 6496), (6263, 6490), (6269, 6483), (6271, 6481), (6277, 6475), (6287, 6464), (6299, 6452), (6301, 6450), (6311, 6439), (6317, 6433), (6323, 6427), (6329, 6420), (6337, 6412), (6343, 6406), (6353, 6396), (6359, 6390), (6361, 6388), (6367, 6382), (6373, 6376), (6379, 6370), (6389, 6360)]
private lemma wQ_6211_ok : wQ_6211.all (fun p => witnessOk 6211 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6211 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6211 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6211 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6211 * q2 * q3) < 7879910584 * ((6211 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6211 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6211 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6211 + 2 ≤ q2 → 6211 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6211.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6211 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6211_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6217 : List (ℕ × ℕ) := [(6221, 6529), (6229, 6520), (6247, 6501), (6257, 6490), (6263, 6483), (6269, 6477), (6271, 6475), (6277, 6468), (6287, 6458), (6299, 6445), (6301, 6443), (6311, 6433), (6317, 6426), (6323, 6420), (6329, 6414), (6337, 6406), (6343, 6400), (6353, 6390), (6359, 6384), (6361, 6381), (6367, 6375), (6373, 6369), (6379, 6363)]
private lemma wQ_6217_ok : wQ_6217.all (fun p => witnessOk 6217 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6217 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6217 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6217 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6217 * q2 * q3) < 7879910584 * ((6217 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6217 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6217 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6217 + 2 ≤ q2 → 6217 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6217.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6217 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6217_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6221 : List (ℕ × ℕ) := [(6229, 6516), (6247, 6496), (6257, 6485), (6263, 6479), (6269, 6473), (6271, 6470), (6277, 6464), (6287, 6453), (6299, 6441), (6301, 6439), (6311, 6428), (6317, 6422), (6323, 6416), (6329, 6410), (6337, 6402), (6343, 6395), (6353, 6385), (6359, 6379), (6361, 6377), (6367, 6371), (6373, 6365), (6379, 6359)]
private lemma wQ_6221_ok : wQ_6221.all (fun p => witnessOk 6221 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6221 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6221 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6221 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6221 * q2 * q3) < 7879910584 * ((6221 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6221 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6221 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6221 + 2 ≤ q2 → 6221 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6221.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6221 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6221_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6229 : List (ℕ × ℕ) := [(6247, 6487), (6257, 6477), (6263, 6470), (6269, 6464), (6271, 6462), (6277, 6455), (6287, 6445), (6299, 6432), (6301, 6430), (6311, 6420), (6317, 6414), (6323, 6407), (6329, 6401), (6337, 6393), (6343, 6387), (6353, 6377), (6359, 6371), (6361, 6369), (6367, 6363), (6373, 6357), (6379, 6351)]
private lemma wQ_6229_ok : wQ_6229.all (fun p => witnessOk 6229 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6229 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6229 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6229 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6229 * q2 * q3) < 7879910584 * ((6229 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6229 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6229 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6229 + 2 ≤ q2 → 6229 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6229.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6229 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6229_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6247 : List (ℕ × ℕ) := [(6257, 6457), (6263, 6451), (6269, 6445), (6271, 6442), (6277, 6436), (6287, 6426), (6299, 6413), (6301, 6411), (6311, 6401), (6317, 6395), (6323, 6389), (6329, 6382), (6337, 6374), (6343, 6368), (6353, 6358), (6359, 6352), (6361, 6350), (6367, 6344)]
private lemma wQ_6247_ok : wQ_6247.all (fun p => witnessOk 6247 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6247 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6247 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6247 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6247 * q2 * q3) < 7879910584 * ((6247 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6247 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6247 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6247 + 2 ≤ q2 → 6247 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6247.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6247 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6247_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6257 : List (ℕ × ℕ) := [(6263, 6440), (6269, 6434), (6271, 6432), (6277, 6426), (6287, 6415), (6299, 6403), (6301, 6401), (6311, 6390), (6317, 6384), (6323, 6378), (6329, 6372), (6337, 6364), (6343, 6358), (6353, 6348), (6359, 6342), (6361, 6340)]
private lemma wQ_6257_ok : wQ_6257.all (fun p => witnessOk 6257 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6257 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6257 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6257 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6257 * q2 * q3) < 7879910584 * ((6257 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6257 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6257 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6257 + 2 ≤ q2 → 6257 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6257.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6257 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6257_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6263 : List (ℕ × ℕ) := [(6269, 6428), (6271, 6426), (6277, 6419), (6287, 6409), (6299, 6396), (6301, 6394), (6311, 6384), (6317, 6378), (6323, 6372), (6329, 6366), (6337, 6358), (6343, 6352), (6353, 6342), (6359, 6336), (6361, 6334)]
private lemma wQ_6263_ok : wQ_6263.all (fun p => witnessOk 6263 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6263 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6263 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6263 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6263 * q2 * q3) < 7879910584 * ((6263 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6263 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6263 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6263 + 2 ≤ q2 → 6263 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6263.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6263 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6263_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6269 : List (ℕ × ℕ) := [(6271, 6419), (6277, 6413), (6287, 6403), (6299, 6390), (6301, 6388), (6311, 6378), (6317, 6372), (6323, 6366), (6329, 6360), (6337, 6352), (6343, 6346), (6353, 6336), (6359, 6330)]
private lemma wQ_6269_ok : wQ_6269.all (fun p => witnessOk 6269 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6269 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6269 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6269 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6269 * q2 * q3) < 7879910584 * ((6269 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6269 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6269 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6269 + 2 ≤ q2 → 6269 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6269.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6269 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6269_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6271 : List (ℕ × ℕ) := [(6277, 6411), (6287, 6400), (6299, 6388), (6301, 6386), (6311, 6376), (6317, 6370), (6323, 6364), (6329, 6358), (6337, 6349), (6343, 6343), (6353, 6333), (6359, 6328)]
private lemma wQ_6271_ok : wQ_6271.all (fun p => witnessOk 6271 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6271 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6271 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6271 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6271 * q2 * q3) < 7879910584 * ((6271 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6271 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6271 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6271 + 2 ≤ q2 → 6271 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6271.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6271 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6271_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6277 : List (ℕ × ℕ) := [(6287, 6394), (6299, 6382), (6301, 6380), (6311, 6370), (6317, 6364), (6323, 6357), (6329, 6351), (6337, 6343), (6343, 6337), (6353, 6327)]
private lemma wQ_6277_ok : wQ_6277.all (fun p => witnessOk 6277 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6277 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6277 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6277 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6277 * q2 * q3) < 7879910584 * ((6277 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6277 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6277 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6277 + 2 ≤ q2 → 6277 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6277.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6277 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6277_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6287 : List (ℕ × ℕ) := [(6299, 6372), (6301, 6370), (6311, 6359), (6317, 6353), (6323, 6347), (6329, 6341), (6337, 6333), (6343, 6327)]
private lemma wQ_6287_ok : wQ_6287.all (fun p => witnessOk 6287 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6287 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6287 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6287 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6287 * q2 * q3) < 7879910584 * ((6287 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6287 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6287 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6287 + 2 ≤ q2 → 6287 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6287.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6287 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6287_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6299 : List (ℕ × ℕ) := [(6301, 6357), (6311, 6347), (6317, 6341), (6323, 6335), (6329, 6329), (6337, 6321), (6343, 6315)]
private lemma wQ_6299_ok : wQ_6299.all (fun p => witnessOk 6299 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6299 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6299 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6299 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6299 * q2 * q3) < 7879910584 * ((6299 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6299 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6299 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6299 + 2 ≤ q2 → 6299 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6299.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6299 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6299_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6301 : List (ℕ × ℕ) := [(6311, 6345), (6317, 6339), (6323, 6333), (6329, 6327), (6337, 6319), (6343, 6313)]
private lemma wQ_6301_ok : wQ_6301.all (fun p => witnessOk 6301 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6301 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6301 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6301 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6301 * q2 * q3) < 7879910584 * ((6301 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6301 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6301 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6301 + 2 ≤ q2 → 6301 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6301.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6301 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6301_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6311 : List (ℕ × ℕ) := [(6317, 6329), (6323, 6323), (6329, 6317), (6337, 6309)]
private lemma wQ_6311_ok : wQ_6311.all (fun p => witnessOk 6311 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6311 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6311 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6311 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6311 * q2 * q3) < 7879910584 * ((6311 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6311 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6311 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6311 + 2 ≤ q2 → 6311 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6311.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6311 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6311_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def wQ_6317 : List (ℕ × ℕ) := [(6323, 6317), (6329, 6311)]
private lemma wQ_6317_ok : wQ_6317.all (fun p => witnessOk 6317 p.1 p.2) = true := by decide
private lemma e_ge24_q1_6317 {q2 q3 e : ℕ} (hq2p : q2.Prime) (hq2_lo : 6317 + 2 ≤ q2) (hq2_hi : q2 ≤ 6599)
    (hP : 6317 * q2 * (q2 + 2) ≤ 253689528906)
    (hab : 2 * 3941826075 * (6317 * q2 * q3) < 7879910584 * ((6317 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((6317 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (6317 * q2 * q3) + e) :
    24 ≤ e := by
  have hm := odd_prime_mem_list hq2p (by omega) hq2_hi
  have hcov : primes5821_6599.all (fun q2 =>
      decide (6317 + 2 ≤ q2 → 6317 * q2 * (q2 + 2) ≤ 253689528906 → wQ_6317.any (fun p => p.1 == q2))) = true := by decide
  have hmemw : ∃ t, (q2, t) ∈ wQ_6317 := by
    have h := (decide_eq_true_eq.mp (List.all_eq_true.mp hcov q2 hm)) hq2_lo hP
    rw [List.any_eq_true] at h
    obtain ⟨⟨a, t⟩, hmem, ha⟩ := h
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨t, hmem⟩
  obtain ⟨t, ht⟩ := hmemw
  have hw := decide_eq_true_eq.mp (List.all_eq_true.mp wQ_6317_ok (q2, t) ht)
  exact e_ge24_of_witness hw.1 hw.2.1 hw.2.2 hab hineq


private def amgmInts : List (ℕ × ℕ × ℕ) := [(2163, 3447, 23424996), (3448, 4139, 29575690), (4140, 4560, 32407941), (4561, 4840, 34015848), (4841, 5038, 35044414), (5039, 5184, 35753902), (5185, 5295, 36268170), (5296, 5382, 36654327), (5383, 5452, 36954170), (5453, 5508, 37193668), (5509, 5554, 37384162), (5555, 5592, 37539916), (5593, 5624, 37668097), (5625, 5651, 37775701), (5652, 5674, 37866254), (5675, 5694, 37943221), (5695, 5711, 38010023), (5712, 5725, 38066712), (5726, 5738, 38113334), (5739, 5749, 38156574), (5750, 5758, 38193124), (5759, 5766, 38223003), (5767, 5773, 38249542), (5774, 5779, 38272749), (5780, 5784, 38292629), (5785, 5789, 38309188), (5790, 5793, 38325740), (5794, 5797, 38338976), (5798, 5800, 38352208), (5801, 5803, 38362129), (5804, 5805, 38372047), (5806, 5807, 38378658), (5808, 5809, 38385267), (5810, 5811, 38391876), (5812, 5813, 38398483), (5814, 5814, 38405089), (5815, 5815, 38408392), (5816, 5816, 38411694), (5817, 5817, 38414996), (5818, 5818, 38418298), (5819, 5819, 38421600), (5820, 5820, 38424901)]
private lemma amgmInts_ok : amgmInts.all (fun x =>
    decide (x.2.2 * x.2.2 ≤ x.1 * 253689528906 ∧
      x.2.1 * (2 * 3941826075 * 253689528906 + 48) < 7879910584 * (x.2.1 + 1) * (253689528906 + x.1 + 2 * x.2.2))) = true := by decide
private lemma amgmInts_cover {q : ℕ} (h1 : 2163 ≤ q) (h2 : q ≤ 5820) :
    ∃ x ∈ amgmInts, x.1 ≤ q ∧ q ≤ x.2.1 := by
  have hm : ∀ (lo hi u : ℕ), (lo, hi, u) ∈ amgmInts → lo ≤ q → q ≤ hi →
      ∃ x ∈ amgmInts, x.1 ≤ q ∧ q ≤ x.2.1 := fun lo hi u h hl hh => ⟨(lo, hi, u), h, hl, hh⟩
  by_cases hc0 : q ≤ 3447
  · exact hm 2163 3447 23424996 (by simp [amgmInts]) (by omega) hc0
  by_cases hc1 : q ≤ 4139
  · exact hm 3448 4139 29575690 (by simp [amgmInts]) (by omega) hc1
  by_cases hc2 : q ≤ 4560
  · exact hm 4140 4560 32407941 (by simp [amgmInts]) (by omega) hc2
  by_cases hc3 : q ≤ 4840
  · exact hm 4561 4840 34015848 (by simp [amgmInts]) (by omega) hc3
  by_cases hc4 : q ≤ 5038
  · exact hm 4841 5038 35044414 (by simp [amgmInts]) (by omega) hc4
  by_cases hc5 : q ≤ 5184
  · exact hm 5039 5184 35753902 (by simp [amgmInts]) (by omega) hc5
  by_cases hc6 : q ≤ 5295
  · exact hm 5185 5295 36268170 (by simp [amgmInts]) (by omega) hc6
  by_cases hc7 : q ≤ 5382
  · exact hm 5296 5382 36654327 (by simp [amgmInts]) (by omega) hc7
  by_cases hc8 : q ≤ 5452
  · exact hm 5383 5452 36954170 (by simp [amgmInts]) (by omega) hc8
  by_cases hc9 : q ≤ 5508
  · exact hm 5453 5508 37193668 (by simp [amgmInts]) (by omega) hc9
  by_cases hc10 : q ≤ 5554
  · exact hm 5509 5554 37384162 (by simp [amgmInts]) (by omega) hc10
  by_cases hc11 : q ≤ 5592
  · exact hm 5555 5592 37539916 (by simp [amgmInts]) (by omega) hc11
  by_cases hc12 : q ≤ 5624
  · exact hm 5593 5624 37668097 (by simp [amgmInts]) (by omega) hc12
  by_cases hc13 : q ≤ 5651
  · exact hm 5625 5651 37775701 (by simp [amgmInts]) (by omega) hc13
  by_cases hc14 : q ≤ 5674
  · exact hm 5652 5674 37866254 (by simp [amgmInts]) (by omega) hc14
  by_cases hc15 : q ≤ 5694
  · exact hm 5675 5694 37943221 (by simp [amgmInts]) (by omega) hc15
  by_cases hc16 : q ≤ 5711
  · exact hm 5695 5711 38010023 (by simp [amgmInts]) (by omega) hc16
  by_cases hc17 : q ≤ 5725
  · exact hm 5712 5725 38066712 (by simp [amgmInts]) (by omega) hc17
  by_cases hc18 : q ≤ 5738
  · exact hm 5726 5738 38113334 (by simp [amgmInts]) (by omega) hc18
  by_cases hc19 : q ≤ 5749
  · exact hm 5739 5749 38156574 (by simp [amgmInts]) (by omega) hc19
  by_cases hc20 : q ≤ 5758
  · exact hm 5750 5758 38193124 (by simp [amgmInts]) (by omega) hc20
  by_cases hc21 : q ≤ 5766
  · exact hm 5759 5766 38223003 (by simp [amgmInts]) (by omega) hc21
  by_cases hc22 : q ≤ 5773
  · exact hm 5767 5773 38249542 (by simp [amgmInts]) (by omega) hc22
  by_cases hc23 : q ≤ 5779
  · exact hm 5774 5779 38272749 (by simp [amgmInts]) (by omega) hc23
  by_cases hc24 : q ≤ 5784
  · exact hm 5780 5784 38292629 (by simp [amgmInts]) (by omega) hc24
  by_cases hc25 : q ≤ 5789
  · exact hm 5785 5789 38309188 (by simp [amgmInts]) (by omega) hc25
  by_cases hc26 : q ≤ 5793
  · exact hm 5790 5793 38325740 (by simp [amgmInts]) (by omega) hc26
  by_cases hc27 : q ≤ 5797
  · exact hm 5794 5797 38338976 (by simp [amgmInts]) (by omega) hc27
  by_cases hc28 : q ≤ 5800
  · exact hm 5798 5800 38352208 (by simp [amgmInts]) (by omega) hc28
  by_cases hc29 : q ≤ 5803
  · exact hm 5801 5803 38362129 (by simp [amgmInts]) (by omega) hc29
  by_cases hc30 : q ≤ 5805
  · exact hm 5804 5805 38372047 (by simp [amgmInts]) (by omega) hc30
  by_cases hc31 : q ≤ 5807
  · exact hm 5806 5807 38378658 (by simp [amgmInts]) (by omega) hc31
  by_cases hc32 : q ≤ 5809
  · exact hm 5808 5809 38385267 (by simp [amgmInts]) (by omega) hc32
  by_cases hc33 : q ≤ 5811
  · exact hm 5810 5811 38391876 (by simp [amgmInts]) (by omega) hc33
  by_cases hc34 : q ≤ 5813
  · exact hm 5812 5813 38398483 (by simp [amgmInts]) (by omega) hc34
  by_cases hc35 : q ≤ 5814
  · exact hm 5814 5814 38405089 (by simp [amgmInts]) (by omega) hc35
  by_cases hc36 : q ≤ 5815
  · exact hm 5815 5815 38408392 (by simp [amgmInts]) (by omega) hc36
  by_cases hc37 : q ≤ 5816
  · exact hm 5816 5816 38411694 (by simp [amgmInts]) (by omega) hc37
  by_cases hc38 : q ≤ 5817
  · exact hm 5817 5817 38414996 (by simp [amgmInts]) (by omega) hc38
  by_cases hc39 : q ≤ 5818
  · exact hm 5818 5818 38418298 (by simp [amgmInts]) (by omega) hc39
  by_cases hc40 : q ≤ 5819
  · exact hm 5819 5819 38421600 (by simp [amgmInts]) (by omega) hc40
  exact hm 5820 5820 38424901 (by simp [amgmInts]) (by omega) h2

private lemma e_ge24_2161 {q1 q2 q3 e : ℕ}
    (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq1_lo : 2163 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hP : q1 * q2 * q3 ≤ 253689528906)
    (hab : 2 * 3941826075 * (q1 * q2 * q3) < 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)))
    (hineq : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (q1 * q2 * q3) + e) :
    24 ≤ e := by
  by_cases hsafe : q1 * q2 * q3 ≤ 252208107842
  · exact e_ge24_amgm3_safe (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) hsafe hineq
  have hP_lo : 252208107842 < q1 * q2 * q3 := by omega
  by_cases h5820 : q1 ≤ 5820
  · obtain ⟨⟨lo, hi, u⟩, hmem, hlo, hhi⟩ := amgmInts_cover hq1_lo h5820
    have hok := decide_eq_true_eq.mp (List.all_eq_true.mp amgmInts_ok (lo, hi, u) hmem)
    exact e_ge24_amgm2_interval (by omega) hlo hhi hok.1 hok.2 hP_lo hP (by omega) (by omega) hineq
  have hq1_hi : q1 ≤ 6317 := by
    by_contra hgt
    have hq1_ge : 6319 ≤ q1 := by rcases hq1p.eq_two_or_odd with rfl | _ <;> omega
    have h1 : (q1 + 1) * (q2 + 1) * (q3 + 1) * (6319 * 6321 * 6323) ≤
        q1 * q2 * q3 * (6320 * 6322 * 6324) := by
      have f1 : (q1 + 1) * 6319 ≤ q1 * 6320 := by nlinarith
      have f2 : (q2 + 1) * 6321 ≤ q2 * 6322 := by nlinarith
      have f3 : (q3 + 1) * 6323 ≤ q3 * 6324 := by nlinarith
      calc (q1 + 1) * (q2 + 1) * (q3 + 1) * (6319 * 6321 * 6323)
          = ((q1 + 1) * 6319) * ((q2 + 1) * 6321) * ((q3 + 1) * 6323) := by ring
        _ ≤ (q1 * 6320) * (q2 * 6322) * (q3 * 6324) :=
            Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3
        _ = q1 * q2 * q3 * (6320 * 6322 * 6324) := by ring
    have h2 : 7879910584 * (6320 * 6322 * 6324) ≤ 2 * 3941826075 * (6319 * 6321 * 6323) := by norm_num
    have h3 : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) * (6319 * 6321 * 6323) ≤
        2 * 3941826075 * (q1 * q2 * q3) * (6319 * 6321 * 6323) := by
      calc 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) * (6319 * 6321 * 6323)
          = 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (6319 * 6321 * 6323)) := by ring
        _ ≤ 7879910584 * (q1 * q2 * q3 * (6320 * 6322 * 6324)) := Nat.mul_le_mul_left _ h1
        _ = (q1 * q2 * q3) * (7879910584 * (6320 * 6322 * 6324)) := by ring
        _ ≤ (q1 * q2 * q3) * (2 * 3941826075 * (6319 * 6321 * 6323)) := Nat.mul_le_mul_left _ h2
        _ = 2 * 3941826075 * (q1 * q2 * q3) * (6319 * 6321 * 6323) := by ring
    have h4 : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (q1 * q2 * q3) :=
      Nat.le_of_mul_le_mul_right h3 (by norm_num)
    omega
  have hP2 : q1 * q2 * (q2 + 2) ≤ 253689528906 := by
    calc q1 * q2 * (q2 + 2) ≤ q1 * q2 * q3 := Nat.mul_le_mul_left _ hq3_lo
      _ ≤ 253689528906 := hP
  have hq2_hi : q2 ≤ 6599 := by
    by_contra hgt
    have : 6601 ≤ q2 := by rcases hq2p.eq_two_or_odd with rfl | _ <;> omega
    have : 5821 * 6601 * 6603 ≤ q1 * q2 * (q2 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) this) (by omega)
    omega
  have hmem1 := odd_prime_mem_q1 hq1p (by omega) hq1_hi
  simp only [primes5821_6317, List.mem_cons, List.not_mem_nil, or_false] at hmem1
  rcases hmem1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e_ge24_q1_5821 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5827 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5839 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5843 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5849 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5851 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5857 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5861 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5867 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5869 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5879 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5881 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5897 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5903 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5923 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5927 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5939 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5953 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5981 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_5987 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6007 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6011 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6029 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6037 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6043 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6047 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6053 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6067 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6073 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6079 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6089 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6091 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6101 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6113 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6121 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6131 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6133 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6143 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6151 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6163 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6173 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6197 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6199 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6203 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6211 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6217 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6221 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6229 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6247 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6257 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6263 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6269 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6271 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6277 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6287 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6299 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6301 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6311 hq2p hq2_lo hq2_hi hP2 hab hineq
  · exact e_ge24_q1_6317 hq2p hq2_lo hq2_hi hP2 hab hineq


private lemma close_case {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1m : 2163 ≤ q1) (hq2m : q1 + 2 ≤ q2) (hq3m : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1)))))) < 10 ^ 21)
    (hweird : (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))).properDivisors, d.Deficient) :
    False := by
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 1 * (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1))))))
  have hq1_lo : 2163 ≤ q1 := hq1m
  have hq2_lo : 2165 ≤ q2 := by omega
  have hq3_lo : 2167 ≤ q3 := by omega
  have hM0_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 2161 ^ 1 = 3941826075 := by norm_num
  have hB_eq : (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 = 1824075 := by norm_num
  have hn_eq : n = 3941826075 * (q1 * q2 * q3) := by dsimp [n]; ring
  have hP_lt : 3941826075 * (q1 * q2 * q3) < 10 ^ 21 := hn_eq ▸ hn
  have hP_hi : q1 * q2 * q3 ≤ 253689528906 := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by norm_num : 0 < 3941826075)).mp (lt_of_lt_of_le hP_lt (by norm_num : 10 ^ 21 ≤ 3941826075 * (253689528906 + 1))))
  have hsig_eq : ∑ d ∈ n.divisors, d = 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have heq := sum_divisors_eq_prod_sigmaPE [(3, 2), (5, 2), (11, 2), (67, 1), (2161, 1), (q1, 1), (q2, 1), (q3, 1)]
      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hq1 | exact hq2 | exact hq3 | norm_num)
      (by simp [List.pairwise_cons]; refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega)
    have hprod_eq : (List.map (fun ((p, e) : ℕ × ℕ) => p ^ e) [(3, 2), (5, 2), (11, 2), (67, 1), (2161, 1), (q1, 1), (q2, 1), (q3, 1)]).prod = n := by
      rw [hn_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      have hcM : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 2161 = 3941826075 := by norm_num
      linarith [congrArg (· * (q1 * q2 * q3)) hcM]
    rw [hprod_eq] at heq; rw [heq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    have hc : sigmaPE 3 2 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 67 1 * sigmaPE 2161 1 = 7879910584 := by norm_num [sigmaPE]
    rw [hs1 q1, hs1 q2, hs1 q3]; linarith [congrArg (· * ((q1 + 1) * (q2 + 1) * (q3 + 1))) hc]
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have hse : ∑ d ∈ n.divisors, d = 2 * n + e := (Nat.add_sub_of_le (le_of_lt habund)).symm
  have hab : 2 * 3941826075 * (q1 * q2 * q3) < 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    rw [hsig_eq, hn_eq] at habund; linarith
  have hineq : 7879910584 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 2 * 3941826075 * (q1 * q2 * q3) + e := by
    rw [← hsig_eq, hse, hn_eq]; ring_nf; omega
  have he24 : 24 ≤ e := e_ge24_2161 hq1 hq2 hq1_lo hq2m hq3m hP_hi hab hineq
  have hq1_ub : q1 ≤ 6328 := by
    by_contra hnot
    have h1 : 6329 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h2 : 6331 ≤ q2 := le_trans (Nat.add_le_add_right h1 2) hq2m
    have h3 : 6333 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 3941826075 * (6329 * 6331 * 6333) ≤ 3941826075 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 3941826075 * (6329 * 6331 * 6333)) hm) hP_lt
  have hq2_ub : q2 ≤ 10828 := by
    by_contra hnot
    have h2 : 10829 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have h3 : 10831 ≤ q3 := le_trans (Nat.add_le_add_right h2 2) hq3m
    have hm : 3941826075 * (2163 * 10829 * 10831) ≤ 3941826075 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo h2) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 3941826075 * (2163 * 10829 * 10831)) hm) hP_lt
  have hq3_ub : q3 ≤ 54173 := by
    by_contra hnot
    have h3 : 54174 ≤ q3 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hm : 3941826075 * (2163 * 2165 * 54174) ≤ 3941826075 * (q1 * q2 * q3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hq1_lo hq2_lo) h3)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 3941826075 * (2163 * 2165 * 54174)) hm) hP_lt
  obtain ⟨PB, hPB, hcovB⟩ := covered_B0_67
  have hc_p5 : Nat.Coprime 2161 1824075 := by
    have hp1 : Nat.Coprime 2161 3 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp2 : Nat.Coprime 2161 5 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp3 : Nat.Coprime 2161 11 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hp4 : Nat.Coprime 2161 67 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    rw [← hB_eq]
    exact (((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)
  obtain ⟨PM, hPM, hcovM⟩ := covered_scale_q hPB (by norm_num) hc_p5 hcovB (by norm_num)
  have hM_mul : 1824075 * 2161 = 3941826075 := by norm_num
  rw [hM_mul] at hPM
  have hc_q1 : q1.Coprime 3941826075 := by
    have hp1 : q1.Coprime 3 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp2 : q1.Coprime 5 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp3 : q1.Coprime 11 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp4 : q1.Coprime 67 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    have hp5 : q1.Coprime 2161 := (Nat.coprime_primes hq1 (by norm_num)).mpr (by omega)
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_q hPM (by omega) hc_q1 hcovM (by omega)
  have hc_q2 : q2.Coprime (3941826075 * q1) := by
    have hp1 : q2.Coprime 3 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp2 : q2.Coprime 5 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp3 : q2.Coprime 11 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp4 : q2.Coprime 67 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hp5 : q2.Coprime 2161 := (Nat.coprime_primes hq2 (by norm_num)).mpr (by omega)
    have hqq : q2.Coprime q1 := (Nat.coprime_primes hq2 hq1).mpr (by omega)
    refine Nat.Coprime.mul_right ?_ hqq
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_q hP1 (by omega) hc_q2 hcov1 (by
    calc 24 * q2 + 24 ≤ 24 * 10828 + 24 := by omega
      _ ≤ 3874018616 * (2163 + 1) + 1 := by norm_num
      _ ≤ 3874018616 * (q1 + 1) + 1 := by gcongr)
  have hc_q3 : q3.Coprime (3941826075 * q1 * q2) := by
    have hp1 : q3.Coprime 3 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp2 : q3.Coprime 5 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp3 : q3.Coprime 11 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp4 : q3.Coprime 67 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hp5 : q3.Coprime 2161 := (Nat.coprime_primes hq3 (by norm_num)).mpr (by omega)
    have hqq1 : q3.Coprime q1 := (Nat.coprime_primes hq3 hq1).mpr (by omega)
    have hqq2 : q3.Coprime q2 := (Nat.coprime_primes hq3 hq2).mpr (by omega)
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ hqq1) hqq2
    rw [← hM0_eq]; simp only [pow_one]
    exact ((((hp1.pow_right 2).mul_right (hp2.pow_right 2)).mul_right (hp3.pow_right 2)).mul_right (hp4.pow_right 1)).mul_right hp5
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_q hP2 (by omega) hc_q3 hcov2 (by
    calc 24 * q3 + 24 ≤ 24 * 54173 + 24 := by omega
      _ ≤ 3874018616 * (2163 + 1) * (2165 + 1) + 1 := by norm_num
      _ ≤ 3874018616 * (q1 + 1) * (q2 + 1) + 1 := by gcongr)
  set m := 3941826075 * q1 * q2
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
  have he_hi : e ≤ 3874018616 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have h2M : 2 * 3941826075 ≤ 3874018616 * (q3 + 1) := le_trans (by norm_num : 2 * 3941826075 ≤ 3874018616 * (2167 + 1)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq3_lo 1))
    have hm_bd : 2 * m ≤ 3874018616 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      dsimp [m]
      calc 2 * (3941826075 * q1 * q2) = (2 * 3941826075) * q1 * q2 := by ring
        _ ≤ (3874018616 * (q3 + 1)) * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.mul_le_mul_right q1 h2M)
        _ ≤ (3874018616 * (q3 + 1)) * (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ q1)) (Nat.le_succ q2)
        _ = 3874018616 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
    exact le_trans (le_of_lt he_ub) hm_bd
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov3 e he24 he_hi
  refine hweird.2 (pseudoperfect_of_excess_subset hweird.1 ?_ ht_sum)
  intro x hx
  have ⟨hx1, hx2⟩ := hP3 x (ht_sub hx)
  have hneq : 3941826075 * q1 * q2 * q3 = n := by rw [hn_eq]; ring
  exact Nat.mem_properDivisors.mpr ⟨hneq ▸ hx1, hneq ▸ hx2⟩

private lemma close_main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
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
  have he11e : e11 = 2 := (h11c rfl).symm
  have he67e : e67 = 1 := (h67c rfl).symm
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try (exfalso; simp at hlen)
  rcases hys with ⟨hq1m, _, hq1, _, hf1, hq2m, _, hq2, _, hf2, hq3m, _, hq3, _, hf3, _⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn hweird hdef
  have hq1_lo : 2163 ≤ q1 := hq1m
  have hq2_lo : 2165 ≤ q2 := by omega
  have hq3_lo : 2167 ≤ q3 := by omega
  have hlb_q1 : 2163 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
  have hlb_q2 : 2165 ≤ q2 ^ f2 := le_trans hq2_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
  have hlb_q3 : 2167 ≤ q3 ^ f3 := le_trans hq3_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q3) hf3)
  have hlb_p : 2161 ^ 1 ≤ 2161 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 2161) hpb
  subst he3e; subst he5e; subst he11e; subst he67e
  set n := 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))))
  have hf1e : f1 = 1 := by
    by_contra hne; have h2 : 2 ≤ f1 := by omega
    have hq12 : 2163 * 2163 ≤ q1 ^ f1 := by calc 2163 * 2163 ≤ q1 ^ 2 := by nlinarith
      _ ≤ q1 ^ f1 := Nat.pow_le_pow_right (by omega : 1 ≤ q1) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 1 * ((2163 * 2163) * (2165 * 2167)))))) ≤ n := by
      dsimp [n]; exact Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul_left (11 ^ 2) (Nat.mul_le_mul_left (67 ^ 1) (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hq12 (Nat.mul_le_mul hlb_q2 hlb_q3))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have hf2e : f2 = 1 := by
    by_contra hne; have h2 : 2 ≤ f2 := by omega
    have hq22 : 2165 * 2165 ≤ q2 ^ f2 := by calc 2165 * 2165 ≤ q2 ^ 2 := by nlinarith
      _ ≤ q2 ^ f2 := Nat.pow_le_pow_right (by omega : 1 ≤ q2) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 1 * (2163 * ((2165 * 2165) * 2167)))))) ≤ n := by
      dsimp [n]; exact Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul_left (11 ^ 2) (Nat.mul_le_mul_left (67 ^ 1) (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hq22 hlb_q3))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have hf3e : f3 = 1 := by
    by_contra hne; have h2 : 2 ≤ f3 := by omega
    have hq32 : 2167 * 2167 ≤ q3 ^ f3 := by calc 2167 * 2167 ≤ q3 ^ 2 := by nlinarith
      _ ≤ q3 ^ f3 := Nat.pow_le_pow_right (by omega : 1 ≤ q3) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 1 * (2163 * (2165 * (2167 * 2167))))))) ≤ n := by
      dsimp [n]; exact Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul_left (11 ^ 2) (Nat.mul_le_mul_left (67 ^ 1) (Nat.mul_le_mul hlb_p (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hlb_q2 hq32))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  have hepe : ep = 1 := by
    by_contra hne; have h2 : 2 ≤ ep := by omega
    have hp2 : 2161 ^ 2 ≤ 2161 ^ ep := Nat.pow_le_pow_right (by decide : 0 < 2161) h2
    have hbig : 3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (67 ^ 1 * (2161 ^ 2 * (2163 * (2165 * 2167)))))) ≤ n := by
      dsimp [n]; exact Nat.mul_le_mul_left (3 ^ 2) (Nat.mul_le_mul_left (5 ^ 2) (Nat.mul_le_mul_left (11 ^ 2) (Nat.mul_le_mul_left (67 ^ 1) (Nat.mul_le_mul hp2 (Nat.mul_le_mul hlb_q1 (Nat.mul_le_mul hlb_q2 hlb_q3))))))
    exact not_lt_of_ge (le_trans (by norm_num) hbig) hn
  subst hepe; subst hf1e; subst hf2e; subst hf3e
  exact close_case hq1 hq2 hq3 hq1m hq2m hq3m hn hweird hdef

end E470_L2_67_2161

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := E470_L2_67_2161.close_main


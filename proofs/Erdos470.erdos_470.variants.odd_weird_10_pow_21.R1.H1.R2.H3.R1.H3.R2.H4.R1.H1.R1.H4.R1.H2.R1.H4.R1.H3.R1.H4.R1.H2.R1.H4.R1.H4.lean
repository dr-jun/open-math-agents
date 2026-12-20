import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1

import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring



private def baseDivs : List ℕ :=
  [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675,
    975, 1053, 1755, 2025, 2925, 5265, 8775]

private def prefix7 : List ℕ := [1, 3, 5, 9, 13, 15, 25]

private def tail22 : List ℕ :=
  [27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1755, 2025,
    2925, 5265, 8775]

private def checkListSum : List ℕ → ℕ → Bool
  | [], s => s == 0
  | d :: ds, s => checkListSum ds s || (d ≤ s && checkListSum ds (s - d))

private def checkRange (L : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i => checkListSum L (lo + i)

private def tailHi (hi : ℕ) : List ℕ → ℕ
  | [] => hi
  | d :: ds => tailHi (hi + d) ds

private def checkTail (hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (12 + d ≤ hi + 1) && checkTail (hi + d) ds

private theorem ok_split : prefix7 ++ tail22 = baseDivs := by decide +kernel
private theorem ok_nodup : baseDivs.Nodup := by decide +kernel
private theorem ok_dvd : baseDivs.all (fun d => 26325 % d == 0 && decide (d < 26325)) = true := by
  decide +kernel
private theorem ok_p7 : checkRange prefix7 12 59 = true := by decide +kernel
private theorem ok_e6 : checkListSum prefix7 6 = true := by decide +kernel
private theorem ok_e10 : checkListSum prefix7 10 = true := by decide +kernel
private theorem ok_tail : checkTail 59 tail22 = true := by decide +kernel
private theorem ok_tailHi : tailHi 59 tail22 = 26177 := by decide +kernel

private def IntervalCovered (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ t ⊆ S, ∑ x ∈ t, x = s

private lemma subsetSum_of_checkListSum :
    ∀ (L : List ℕ) (_ : L.Nodup) (s : ℕ), checkListSum L s = true →
      ∃ t ⊆ L.toFinset, ∑ x ∈ t, x = s
  | [], _, s, h => by
    simp [checkListSum] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | d :: ds, hnd, s, h => by
    simp only [checkListSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hnd
    rcases h with h | ⟨hd_le, hs⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 s h
      exact ⟨t, ht.trans (fun x hx => by
        simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢
        exact Or.inr hx), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 (s - d) hs
      have hd_not : d ∉ t := fun hm => hnd.1 (by simpa using ht hm)
      refine ⟨insert d t, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.toFinset_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ht hx)
      · rw [Finset.sum_insert hd_not, hsum]
        omega

private lemma intervalCovered_of_checkRange (L : List ℕ) (hnd : L.Nodup) (lo hi : ℕ)
    (h : checkRange L lo hi = true) : IntervalCovered L.toFinset lo hi := by
  intro s hs1 hs2
  simp only [checkRange, List.all_eq_true, List.mem_range] at h
  have hmem := h (s - lo) (by omega)
  rw [show lo + (s - lo) = s by omega] at hmem
  exact subsetSum_of_checkListSum L hnd s hmem

private lemma intervalCovered_tail :
    ∀ (L2 L1 : List ℕ) (hi : ℕ), (L1 ++ L2).Nodup →
      IntervalCovered L1.toFinset 12 hi →
      checkTail hi L2 = true →
      IntervalCovered (L1 ++ L2).toFinset 12 (tailHi hi L2)
  | [], L1, hi, _, hcov, _ => by simpa [tailHi] using hcov
  | d :: ds, L1, hi, hnd, hcov, hchk => by
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ L1 := by
      have h1 := hnd
      rw [List.nodup_append] at h1
      exact fun hm => h1.2.2 d hm d (by simp) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 12 (hi + d) := by
      intro s hs12 hshi
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs12 hs
        exact ⟨t, ht.trans (fun x hx => by
          simp only [List.toFinset_append, Finset.mem_union]
          exact Or.inl hx), hsum⟩
      · have hlo : 12 ≤ s - d := by omega
        have hhi : s - d ≤ hi := by omega
        obtain ⟨t, ht, hsum⟩ := hcov (s - d) hlo hhi
        have hd_not_t : d ∉ t := fun hm => hd_not (by simpa using ht hm)
        refine ⟨insert d t, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (ht hx)
        · rw [Finset.sum_insert hd_not_t, hsum]
          omega
    have hfin := intervalCovered_tail ds (L1 ++ [d]) (hi + d) hnd' hcov' hchk.2
    simpa [List.append_assoc, tailHi] using hfin

private lemma prefix7_nodup : prefix7.Nodup := by
  have h := ok_nodup
  rw [← ok_split, List.nodup_append] at h
  exact h.1

private lemma prefix7_sub_baseDivs : prefix7.toFinset ⊆ baseDivs.toFinset := by
  intro x hx
  simp only [List.mem_toFinset] at hx ⊢
  rw [← ok_split]
  exact List.mem_append_left tail22 hx

private lemma baseDivs_covered :
    ∃ S0 : Finset ℕ, (∀ x ∈ S0, x ∣ 26325 ∧ x < 26325) ∧
      IntervalCovered S0 12 26177 := by
  refine ⟨baseDivs.toFinset, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hcov0 : IntervalCovered prefix7.toFinset 12 59 :=
      intervalCovered_of_checkRange prefix7 prefix7_nodup 12 59 ok_p7
    have hnd_sp : (prefix7 ++ tail22).Nodup := ok_split ▸ ok_nodup
    have hcov1 := intervalCovered_tail tail22 prefix7 59 hnd_sp hcov0 ok_tail
    rw [ok_split, ok_tailHi] at hcov1
    exact hcov1

private lemma small_e_6_or_10 {n e : ℕ} (hM_dvd : 26325 ∣ n) (hM_le : 26325 ≤ n)
    (he : e = 6 ∨ e = 10) : ∃ t ⊆ n.properDivisors, ∑ x ∈ t, x = e := by
  have hbase : ∀ x ∈ prefix7.toFinset, x ∣ 26325 ∧ x < 26325 := by
    intro x hx
    have hx' := prefix7_sub_baseDivs hx
    simp only [List.mem_toFinset] at hx'
    have h := ok_dvd
    rw [List.all_eq_true] at h
    have hok := h x hx'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    exact ⟨Nat.dvd_of_mod_eq_zero hok.1, hok.2⟩
  rcases he with rfl | rfl
  · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum prefix7 prefix7_nodup 6 ok_e6
    refine ⟨t, fun x hx => ?_, hsum⟩
    have hxd := hbase x (ht hx)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hxd.1 hM_dvd, lt_of_lt_of_le hxd.2 hM_le⟩
  · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum prefix7 prefix7_nodup 10 ok_e10
    refine ⟨t, fun x hx => ?_, hsum⟩
    have hxd := hbase x (ht hx)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hxd.1 hM_dvd, lt_of_lt_of_le hxd.2 hM_le⟩

private lemma covered_scale_step {S : Finset ℕ} {M q hi : ℕ}
    (hS : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hcov : IntervalCovered S 12 hi)
    (hq1 : 1 < q)
    (hcop : q.Coprime M)
    (hstep : 12 * q + 12 ≤ hi + 1) :
    ∃ S' : Finset ℕ, (∀ x ∈ S', x ∣ M * q ∧ x < M * q) ∧
      IntervalCovered S' 12 (hi * (q + 1)) := by
  have hdisj : Disjoint S (S.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxIm
    rw [Finset.mem_image] at hxIm
    rcases hxIm with ⟨y, _, rfl⟩
    have hdvdM : q ∣ M := dvd_trans (dvd_mul_right q y) (hS (q * y) hxS).1
    have hq_dvd_one : q ∣ 1 :=
      (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdvdM
    have hq_eq_one := Nat.dvd_one.mp hq_dvd_one
    omega
  refine ⟨S ∪ S.image (q * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxS | ⟨y, hyS, rfl⟩
    · refine ⟨dvd_mul_of_dvd_left (hS x hxS).1 q, ?_⟩
      exact lt_of_lt_of_le (hS x hxS).2 (Nat.le_mul_of_pos_right M (by omega))
    · refine ⟨mul_dvd_mul_left q (hS y hyS).1 |>.trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * M := Nat.mul_lt_mul_of_pos_left (hS y hyS).2 (by omega)
        _ = M * q := mul_comm q M
  · intro s hs12 hshi
    by_cases hs : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs12 hs
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · have hq0 : 0 < q := by omega
      let k := min hi ((s - 12) / q)
      let r := s - q * k
      have hk_lo : 12 ≤ k := by
        dsimp [k]
        apply le_min
        · omega
        · rw [Nat.le_div_iff_mul_le hq0]
          omega
      have hk_hi : k ≤ hi := min_le_left _ _
      have hdiv_mod := Nat.div_add_mod (s - 12) q
      have hmod_lt := Nat.mod_lt (s - 12) hq0
      have hqr_eq : q * k + r = s := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 12) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 12 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_lo : 12 ≤ r := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 12) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 12 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 12) / q
        · rw [min_eq_left hcmp]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          have hq_hi : q + 11 ≤ hi := by nlinarith
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) :=
        hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]
        omega
      · intro a _ b _ hab
        exact mul_left_cancel₀ (by omega) hab

private lemma sum_divisors_baseM : ∑ d ∈ (26325 : ℕ).divisors, d = 52514 := by
  have h1 : (26325 : ℕ) = 81 * (25 * 13) := by norm_num
  have c81 : Nat.Coprime 81 (25 * 13) := by decide
  have c25 : Nat.Coprime 25 13 := by decide
  have s81 : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by decide +kernel
  have s25 : ∑ d ∈ (25 : ℕ).divisors, d = 31 := by decide +kernel
  have s13 : ∑ d ∈ (13 : ℕ).divisors, d = 14 := by decide +kernel
  rw [h1, c81.sum_divisors_mul, c25.sum_divisors_mul, s81, s25, s13]

private lemma sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private lemma coprime_prime_of_lt {p q : ℕ} (hq : q.Prime) (hp : 0 < p) (hlt : p < q) :
    q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hp hd) (not_le_of_gt hlt)

private lemma coprime_baseM {q : ℕ} (hq : q.Prime) (hgt : 13 < q) : q.Coprime 26325 := by
  have h1 : (26325 : ℕ) = 3 ^ 4 * (5 ^ 2 * 13) := by norm_num
  rw [h1]
  refine Nat.Coprime.mul_right ?_ (Nat.Coprime.mul_right ?_ ?_)
  · exact (coprime_prime_of_lt hq (by decide) (by omega)).pow_right 4
  · exact (coprime_prime_of_lt hq (by decide) (by omega)).pow_right 2
  · exact coprime_prime_of_lt hq (by decide) hgt

private lemma mul_five_ge_left {a b c d e : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) : a ≤ a * b * c * d * e := by
  calc a ≤ a * b := Nat.le_mul_of_pos_right _ hb
    _ ≤ a * b * c := Nat.le_mul_of_pos_right _ hc
    _ ≤ a * b * c * d := Nat.le_mul_of_pos_right _ hd
    _ ≤ a * b * c * d * e := Nat.le_mul_of_pos_right _ he

private lemma exp_eq_one_of_bound {p0 q1 q2 q3 q4 e0 e1 e2 e3 e4 : ℕ}
    (hp0 : 603 ≤ p0) (hq1 : p0 + 2 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3)
    (hq4 : q3 + 2 ≤ q4)
    (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hlt : 26325 * p0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < 10 ^ 21) :
    e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
  have h1089 : ∀ x, 603 ≤ x → ∀ e, 1 ≤ e → 603 ^ e ≤ x ^ e := fun x hx e _ =>
    Nat.pow_le_pow_left hx e
  have hprod : 26325 * 603 ^ (e0 + e1 + e2 + e3 + e4) ≤
      26325 * p0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    have h0 := h1089 p0 hp0 e0 he0
    have h1 := h1089 q1 (by omega) e1 he1
    have h2 := h1089 q2 (by omega) e2 he2
    have h3 := h1089 q3 (by omega) e3 he3
    have h4 := h1089 q4 (by omega) e4 he4
    have hpow : 603 ^ (e0 + e1 + e2 + e3 + e4) =
        603 ^ e0 * 603 ^ e1 * 603 ^ e2 * 603 ^ e3 * 603 ^ e4 := by
      simp only [pow_add]
    rw [hpow]
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26325 h0) h1) h2) h3) h4]
  have hsum_lt : e0 + e1 + e2 + e3 + e4 < 6 := by
    by_contra hge
    have h6 : 6 ≤ e0 + e1 + e2 + e3 + e4 := by omega
    have hb : (10 ^ 21 : ℕ) ≤ 26325 * 603 ^ 6 := by norm_num
    have hle : 26325 * 603 ^ 6 ≤ 26325 * 603 ^ (e0 + e1 + e2 + e3 + e4) :=
      Nat.mul_le_mul_left 26325 (Nat.pow_le_pow_right (by decide) h6)
    omega
  omega

private lemma q4_upper_bound {p0 q1 q2 q3 q4 : ℕ}
    (hp0 : 603 ≤ p0) (hq1 : p0 + 2 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3)
    (hlt : 26325 * p0 * q1 * q2 * q3 * q4 < 10 ^ 21) : q4 ≤ 281678 := by
  have hm : 26325 * 603 * 605 * 607 * 609 ≤ 26325 * p0 * q1 * q2 * q3 := by
    have h1 := Nat.mul_le_mul_left 26325 hp0
    have h2 := Nat.mul_le_mul h1 (show 605 ≤ q1 by omega)
    have h3 := Nat.mul_le_mul h2 (show 607 ≤ q2 by omega)
    exact Nat.mul_le_mul h3 (show 609 ≤ q3 by omega)
  have hle : (26325 * 603 * 605 * 607 * 609) * q4 < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right q4 hm) hlt
  have hbig : (10 ^ 21 : ℕ) ≤ (26325 * 603 * 605 * 607 * 609) * 281679 := by norm_num
  by_contra hgt
  have hge : 281679 ≤ q4 := by omega
  have := Nat.mul_le_mul_left (26325 * 603 * 605 * 607 * 609) hge
  omega

private lemma e_mod4_eq_two_gen {a b p0 q1 q2 q3 q4 e : ℕ}
    (hb : b % 2 = 1)
    (ho0 : Odd p0) (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3) (ho4 : Odd q4)
    (heq : a * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * b * (p0 * q1 * q2 * q3 * q4) + e) : e % 4 = 2 := by
  have h4 : 4 ∣ (p0 + 1) * (q1 + 1) := by
    rcases ho0 with ⟨k0, hk0⟩
    rcases ho1 with ⟨k1, hk1⟩
    exact ⟨(k0 + 1) * (k1 + 1), by rw [hk0, hk1]; ring⟩
  rcases h4 with ⟨t, ht⟩
  have h4' : 4 ∣ 2 * b * (p0 * q1 * q2 * q3 * q4) + e := by
    rw [← heq]
    refine ⟨a * (t * (q2 + 1) * (q3 + 1) * (q4 + 1)), ?_⟩
    rw [ht]; ring
  have hodd : Odd (b * (p0 * q1 * q2 * q3 * q4)) :=
    (Nat.odd_iff.mpr hb).mul ((((ho0.mul ho1).mul ho2).mul ho3).mul ho4)
  rcases hodd with ⟨v, hv⟩
  rcases h4' with ⟨u, hu⟩
  have h2 : 2 * b * (p0 * q1 * q2 * q3 * q4) = 4 * v + 2 := by
    rw [mul_assoc, hv]; ring
  rw [h2] at hu
  omega

private lemma e_mod4_eq_two {p0 q1 q2 q3 q4 e : ℕ}
    (ho0 : Odd p0) (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3) (ho4 : Odd q4)
    (heq : 52514 * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * 26325 * (p0 * q1 * q2 * q3 * q4) + e) : e % 4 = 2 :=
  e_mod4_eq_two_gen (by decide) ho0 ho1 ho2 ho3 ho4 heq

private lemma mul_mod3_2_2 {x y : ℕ} (hx : x % 3 = 2) (hy : y % 3 = 2) : (x * y) % 3 = 1 := by
  have : x = 3 * (x / 3) + 2 := by omega
  have : y = 3 * (y / 3) + 2 := by omega
  rw [‹x = _›, ‹y = _›]; ring_nf; omega

private lemma mul_mod3_1_1 {x y : ℕ} (hx : x % 3 = 1) (hy : y % 3 = 1) : (x * y) % 3 = 1 := by
  have : x = 3 * (x / 3) + 1 := by omega
  have : y = 3 * (y / 3) + 1 := by omega
  rw [‹x = _›, ‹y = _›]; ring_nf; omega

private lemma mul_mod3_2_1 {x y : ℕ} (hx : x % 3 = 2) (hy : y % 3 = 1) : (x * y) % 3 = 2 := by
  have : x = 3 * (x / 3) + 2 := by omega
  have : y = 3 * (y / 3) + 1 := by omega
  rw [‹x = _›, ‹y = _›]; ring_nf; omega

private lemma mod3_ne_zero_of_prime_gt {q : ℕ} (hq : q.Prime) (h3 : 3 < q) : q % 3 ≠ 0 := by
  intro hm
  have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

private lemma dvd3_contra {a b : ℕ} (h : 3 ∣ a) (heq : a = 3 * b + 2) : False := by
  rcases h with ⟨k, hk⟩; omega

private lemma no_e2_mod3 {p0 q1 q2 q3 q4 : ℕ}
    (hp0 : p0.Prime) (hg0 : 603 ≤ p0)
    (hq1 : q1.Prime) (hg1 : p0 + 2 ≤ q1)
    (hq2 : q2.Prime) (hg2 : q1 + 2 ≤ q2)
    (hq3 : q3.Prime) (hg3 : q2 + 2 ≤ q3)
    (hq4 : q4.Prime) (hg4 : q3 + 2 ≤ q4)
    (heq : 52514 * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * 26325 * (p0 * q1 * q2 * q3 * q4) + 2) : False := by
  have m0 := mod3_ne_zero_of_prime_gt hp0 (by omega)
  have m1 := mod3_ne_zero_of_prime_gt hq1 (by omega)
  have m2 := mod3_ne_zero_of_prime_gt hq2 (by omega)
  have m3 := mod3_ne_zero_of_prime_gt hq3 (by omega)
  have m4 := mod3_ne_zero_of_prime_gt hq4 (by omega)
  have heq3 : 52514 * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      3 * (17550 * (p0 * q1 * q2 * q3 * q4)) + 2 := by
    rw [heq, show (2 * 26325 : ℕ) = 3 * 17550 by norm_num, mul_assoc]
  by_cases h0 : p0 % 3 = 2
  · have hd : 3 ∣ p0 + 1 := ⟨p0 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _) heq3
  by_cases h1 : q1 % 3 = 2
  · have hd : 3 ∣ q1 + 1 := ⟨q1 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) heq3
  by_cases h2 : q2 % 3 = 2
  · have hd : 3 ∣ q2 + 1 := ⟨q2 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) heq3
  by_cases h3 : q3 % 3 = 2
  · have hd : 3 ∣ q3 + 1 := ⟨q3 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) heq3
  by_cases h4 : q4 % 3 = 2
  · have hd : 3 ∣ q4 + 1 := ⟨q4 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _) heq3
  have hp0' : (p0 + 1) % 3 = 2 := by omega
  have hp1' : (q1 + 1) % 3 = 2 := by omega
  have hp2' : (q2 + 1) % 3 = 2 := by omega
  have hp3' : (q3 + 1) % 3 = 2 := by omega
  have hp4' : (q4 + 1) % 3 = 2 := by omega
  have h12 : ((q1 + 1) * (q2 + 1)) % 3 = 1 := mul_mod3_2_2 hp1' hp2'
  have h34 : ((q3 + 1) * (q4 + 1)) % 3 = 1 := mul_mod3_2_2 hp3' hp4'
  have h1234 : ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 = 1 := by
    rw [show (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        ((q1 + 1) * (q2 + 1)) * ((q3 + 1) * (q4 + 1)) by ring]
    exact mul_mod3_1_1 h12 h34
  have h01234 : ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 = 2 := by
    rw [show (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        (p0 + 1) * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) by ring]
    exact mul_mod3_2_1 hp0' h1234
  have h52 : (52514 : ℕ) % 3 = 2 := by norm_num
  have hlhs : (52514 * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) % 3 = 1 :=
    mul_mod3_2_2 h52 h01234
  rw [heq3] at hlhs
  omega

private lemma e_upper_bound {q4 m sdiv n e : ℕ}
    (hq4 : 603 ≤ q4) (hn_mq4 : n = m * q4)
    (hs_eq : sdiv = 2 * n + e)
    (hs_le : sdiv ≤ (2 * m - 1) * (q4 + 1)) (hm1 : 1 ≤ m) :
    e < 2 * m := by
  have hm_mul : (2 * m - 1) * (q4 + 1) + q4 + 1 = 2 * m * q4 + 2 * m := by
    have : (2 * m - 1) + 1 = 2 * m := by omega
    nlinarith
  nlinarith

private lemma ge_12_of_mod4 {e : ℕ} (hpos : 0 < e) (hm4 : e % 4 = 2) (hne2 : e ≠ 2)
    (hne610 : ¬(e = 6 ∨ e = 10)) : 12 ≤ e := by omega

private lemma contradict_of_subsetSum {n e : ℕ}
    (hn_weird : n.Weird) (hprop_eq : ∑ d ∈ n.properDivisors, d = n + e)
    {t : Finset ℕ} (ht_prop : t ⊆ n.properDivisors) (hsum_t : ∑ x ∈ t, x = e) : False := by
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    omega
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

private lemma contradict_weird_core (p0 q1 q2 q3 q4 : ℕ)
    (hp0_lo : 603 ≤ p0) (hp0_hi : p0 < 2181)
    (hq1_lo : p0 + 2 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hp0_p : p0.Prime) (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (ho0 : Odd p0) (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3) (ho4 : Odd q4)
    (hq4_bd : q4 ≤ 281678)
    (hn_weird : (26325 * p0 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (26325 * p0 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  set n := 26325 * p0 * q1 * q2 * q3 * q4 with hn_def
  set m := 26325 * p0 * q1 * q2 * q3 with hm_def
  have c0 : p0.Coprime 26325 := coprime_baseM hp0_p (by omega)
  have c1 : q1.Coprime (26325 * p0) :=
    Nat.Coprime.mul_right (coprime_baseM hq1_p (by omega))
      (coprime_prime_of_lt hq1_p hp0_p.pos (by omega))
  have c2 : q2.Coprime (26325 * p0 * q1) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (coprime_baseM hq2_p (by omega))
        (coprime_prime_of_lt hq2_p hp0_p.pos (by omega)))
      (coprime_prime_of_lt hq2_p hq1_p.pos (by omega))
  have c3 : q3.Coprime (26325 * p0 * q1 * q2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (coprime_baseM hq3_p (by omega))
          (coprime_prime_of_lt hq3_p hp0_p.pos (by omega)))
        (coprime_prime_of_lt hq3_p hq1_p.pos (by omega)))
      (coprime_prime_of_lt hq3_p hq2_p.pos (by omega))
  have c4 : q4.Coprime m :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (coprime_baseM hq4_p (by omega))
            (coprime_prime_of_lt hq4_p hp0_p.pos (by omega)))
          (coprime_prime_of_lt hq4_p hq1_p.pos (by omega)))
        (coprime_prime_of_lt hq4_p hq2_p.pos (by omega)))
      (coprime_prime_of_lt hq4_p hq3_p.pos (by omega))
  have hsum_m : ∑ d ∈ m.divisors, d = 52514 * (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    rw [hm_def, c3.symm.sum_divisors_mul, c2.symm.sum_divisors_mul, c1.symm.sum_divisors_mul,
      c0.symm.sum_divisors_mul, sum_divisors_baseM, sum_divisors_prime_eq hp0_p,
      sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p, sum_divisors_prime_eq hq3_p]
  have hn_mq4 : n = m * q4 := by rw [hn_def, hm_def]
  have hsum_n : ∑ d ∈ n.divisors, d =
      52514 * (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hn_mq4, c4.symm.sum_divisors_mul, hsum_m, sum_divisors_prime_eq hq4_p]
  have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
  obtain ⟨e, he_def⟩ : ∃ e, e = (∑ d ∈ n.properDivisors, d) - n := ⟨_, rfl⟩
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + e := by omega
  have he_pos : 0 < e := by omega
  have hdiv_sum : ∑ d ∈ n.divisors, d = 2 * n + e := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hprop_eq]
    omega
  have he_eq : 52514 * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * 26325 * (p0 * q1 * q2 * q3 * q4) + e := by
    rw [show 52514 * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
        52514 * (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) by ring]
    rw [show 2 * 26325 * (p0 * q1 * q2 * q3 * q4) = 2 * (26325 * p0 * q1 * q2 * q3 * q4) by ring]
    rw [← hsum_n, hdiv_sum, hn_def]
  have he_mod4 : e % 4 = 2 := e_mod4_eq_two ho0 ho1 ho2 ho3 ho4 he_eq
  have he_ne2 : e ≠ 2 := by
    intro he2
    subst he2
    exact no_e2_mod3 hp0_p hp0_lo hq1_p hq1_lo hq2_p hq2_lo hq3_p hq3_lo hq4_p hq4_lo he_eq
  have hm_pos : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hp0_p.pos)
      hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨q4, by rw [hn_mq4]⟩, ?_⟩
    rw [hn_mq4]
    calc m = m * 1 := (mul_one m).symm
      _ < m * q4 := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
  have hm_defic : ∑ d ∈ m.properDivisors, d < m := hdef m hm_mem
  have hm_div_lt : ∑ d ∈ m.divisors, d < 2 * m := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hn_div_le : ∑ d ∈ n.divisors, d ≤ (2 * m - 1) * (q4 + 1) := by
    rw [hn_mq4, c4.symm.sum_divisors_mul, sum_divisors_prime_eq hq4_p]
    exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hm_div_lt)
  have he_lt : e < 2 * m := e_upper_bound (by linarith) hn_mq4 hdiv_sum hn_div_le hm_pos
  obtain ⟨S0, hD_dvd, hcov0⟩ := baseDivs_covered
  have hstep0 : 12 * p0 + 12 ≤ 26177 + 1 := by linarith
  obtain ⟨S1, hS1, hcov1⟩ := covered_scale_step hD_dvd hcov0 (by linarith) c0 hstep0
  have hstep1 : 12 * q1 + 12 ≤ 26177 * (p0 + 1) + 1 := by
    have : 26177 * 604 ≤ 26177 * (p0 + 1) := Nat.mul_le_mul_left 26177 (by linarith)
    linarith
  obtain ⟨S2, hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by linarith) c1 hstep1
  have hstep2 : 12 * q2 + 12 ≤ 26177 * (p0 + 1) * (q1 + 1) + 1 := by
    have h1 : 26177 * 604 ≤ 26177 * (p0 + 1) := Nat.mul_le_mul_left 26177 (by linarith)
    have h2 : 26177 * (p0 + 1) ≤ 26177 * (p0 + 1) * (q1 + 1) :=
      Nat.le_mul_of_pos_right _ (by linarith)
    linarith
  obtain ⟨S3, hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by linarith) c2 hstep2
  have hstep3 : 12 * q3 + 12 ≤ 26177 * (p0 + 1) * (q1 + 1) * (q2 + 1) + 1 := by
    have h1 : 26177 * 604 ≤ 26177 * (p0 + 1) := Nat.mul_le_mul_left 26177 (by linarith)
    have h2 : 26177 * (p0 + 1) ≤ 26177 * (p0 + 1) * (q1 + 1) * (q2 + 1) :=
      le_trans (Nat.le_mul_of_pos_right _ (by linarith)) (Nat.le_mul_of_pos_right _ (by linarith))
    linarith
  obtain ⟨S4, hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by linarith) c3 hstep3
  have hstep4 : 12 * q4 + 12 ≤ 26177 * (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have h1 : 26177 * 604 ≤ 26177 * (p0 + 1) := Nat.mul_le_mul_left 26177 (by linarith)
    have h2 : 26177 * (p0 + 1) ≤ 26177 * (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
      le_trans (Nat.le_mul_of_pos_right _ (by linarith))
        (le_trans (Nat.le_mul_of_pos_right _ (by linarith))
          (Nat.le_mul_of_pos_right _ (by linarith)))
    linarith
  obtain ⟨S5, hS5, hcov5⟩ := covered_scale_step hS4 hcov4 (by linarith) (hm_def ▸ c4) hstep4
  have he_le : e ≤ 26177 * (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have hp : p0 * q1 * q2 * q3 ≤ (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    have h2m : 2 * m = 52650 * (p0 * q1 * q2 * q3) := by rw [hm_def]; ring
    have hc : 52650 ≤ 26177 * (q4 + 1) := by omega
    have hfin : 52650 * (p0 * q1 * q2 * q3) ≤
        26177 * (q4 + 1) * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1)) :=
      Nat.mul_le_mul hc hp
    have heq_rhs : 26177 * (q4 + 1) * ((p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1)) =
        26177 * (p0 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
    exact le_trans (le_of_lt he_lt) (by rw [h2m, ← heq_rhs]; exact hfin)
  have hM_le_n : 26325 ≤ n := by
    rw [hn_def, hm_def]
    exact le_trans (mul_five_ge_left hp0_p.pos hq1_p.pos hq2_p.pos hq3_p.pos)
      (Nat.le_mul_of_pos_right _ hq4_p.pos)
  have hM_dvd_n : 26325 ∣ n := by
    rw [hn_def, hm_def]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  by_cases he610 : e = 6 ∨ e = 10
  · obtain ⟨t, ht_prop, hsum_t⟩ := small_e_6_or_10 hM_dvd_n hM_le_n he610
    exact contradict_of_subsetSum hn_weird hprop_eq ht_prop hsum_t
  · obtain ⟨t, ht_S5, hsum_t⟩ := hcov5 e (ge_12_of_mod4 he_pos he_mod4 he_ne2 he610) he_le
    have ht_prop : t ⊆ n.properDivisors := by
      intro x hx
      have hxn := hS5 x (ht_S5 hx)
      rw [Nat.mem_properDivisors, hn_def, hm_def]
      exact ⟨by simpa [mul_assoc] using hxn.1, by simpa [mul_assoc] using hxn.2⟩
    exact contradict_of_subsetSum hn_weird hprop_eq ht_prop hsum_t

private lemma close_one_p0 (p0 : ℕ) (hp0_lo : 603 ≤ p0) (hp0_hi : p0 < 2181) (hp0_p : p0.Prime) (ho0 : Odd p0) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true), (p0, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) (p0 + 2)) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
      ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.Weird →
      (∀ d ∈ ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hn_pw hn_lt hn_weird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨a0, b0⟩, xs1, h0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨a1, b1⟩, xs2, h1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨a2, b2⟩, xs3, h2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨a3, e0⟩, xs4, h3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h0 with ⟨_, rfl, _, heq0⟩
  rcases h1 with ⟨_, rfl, _, heq1⟩
  rcases h2 with ⟨_, rfl, _, heq2⟩
  rcases h3 with ⟨_, rfl, he0, _⟩
  have hb0 : b0 = 4 := (heq0 rfl).symm
  have hb1 : b1 = 2 := (heq1 rfl).symm
  have hb2 : b2 = 1 := (heq2 rfl).symm
  subst hb0 hb1 hb2
  match ys with
  | [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] =>
    dsimp [List.foldr] at hys_fold
    rcases hys_fold with ⟨hq1_lo, _, hq1_p, ho1, he1,
      hq2_lo, _, hq2_p, ho2, he2,
      hq3_lo, _, hq3_p, ho3, he3,
      hq4_lo, _, hq4_p, ho4, he4, _⟩
    change 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1))))))) < 10 ^ 21 at hn_lt
    change (3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1)))))))).Weird at hn_weird
    change ∀ d ∈ (3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1)))))))).properDivisors, d.Deficient at hdef
    have hnorm_e : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1))))))) =
        26325 * p0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    rw [hnorm_e] at hn_lt hn_weird hdef
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      exp_eq_one_of_bound hp0_lo hq1_lo hq2_lo hq3_lo hq4_lo he0 he1 he2 he3 he4 hn_lt
    simp only [pow_one] at hn_lt hn_weird hdef
    have hq4_bd : q4 ≤ 281678 := q4_upper_bound hp0_lo hq1_lo hq2_lo hq3_lo hn_lt
    exact contradict_weird_core p0 q1 q2 q3 q4 hp0_lo hp0_hi hq1_lo hq2_lo hq3_lo hq4_lo
      hp0_p hq1_p hq2_p hq3_p hq4_p ho0 ho1 ho2 ho3 ho4 hq4_bd hn_weird hdef
  | [] => simp at hys_len
  | [_] => simp at hys_len
  | [_, _] => simp at hys_len
  | [_, _, _] => simp at hys_len
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hys_len

private lemma close_753 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 2, true), (13, 1, true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 753) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
      ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.Weird →
      (∀ d ∈ ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpw hn_lt hn_weird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨a0, b0⟩, xs1, h0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨a1, b1⟩, xs2, h1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨a2, b2⟩, xs3, h2, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h0 with ⟨_, rfl, _, heq0⟩
  rcases h1 with ⟨_, rfl, _, heq1⟩
  rcases h2 with ⟨_, rfl, _, heq2⟩
  have hb0 : b0 = 4 := (heq0 rfl).symm
  have hb1 : b1 = 2 := (heq1 rfl).symm
  have hb2 : b2 = 1 := (heq2 rfl).symm
  subst hb0 hb1 hb2
  match ys with
  | [(p0, e0), (q1, e1), (q2, e2), (q3, e3), (q4, e4)] =>
    dsimp [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp0_lo, _, hp0_p, ho0, he0,
      hq1_lo, _, hq1_p, ho1, he1,
      hq2_lo, _, hq2_p, ho2, he2,
      hq3_lo, _, hq3_p, ho3, he3,
      hq4_lo, _, hq4_p, ho4, he4, _⟩
    change 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1))))))) < 10 ^ 21 at hn_lt
    change (3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1)))))))).Weird at hn_weird
    change ∀ d ∈ (3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1)))))))).properDivisors, d.Deficient at hdef
    have hnorm_e : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (p0 ^ e0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1))))))) =
        26325 * p0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    rw [hnorm_e] at hn_lt hn_weird hdef
    have hp0_lo' : 603 ≤ p0 := by omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      exp_eq_one_of_bound hp0_lo' hq1_lo hq2_lo hq3_lo hq4_lo he0 he1 he2 he3 he4 hn_lt
    simp only [pow_one] at hn_lt hn_weird hdef
    have hp0_hi : p0 < 2181 := by
      by_contra hge
      have h0' : 2181 ≤ p0 := by omega
      have h1' : 2183 ≤ q1 := by omega
      have h2' : 2185 ≤ q2 := by omega
      have h3' : 2187 ≤ q3 := by omega
      have h4' : 2189 ≤ q4 := by omega
      have hm1 := Nat.mul_le_mul_left 26325 h0'
      have hm2 := Nat.mul_le_mul hm1 h1'
      have hm3 := Nat.mul_le_mul hm2 h2'
      have hm4 := Nat.mul_le_mul hm3 h3'
      have hm5 := Nat.mul_le_mul hm4 h4'
      have hbig : (10 ^ 21 : ℕ) ≤ 26325 * 2181 * 2183 * 2185 * 2187 * 2189 := by norm_num
      omega
    have hq4_bd : q4 ≤ 281678 := q4_upper_bound hp0_lo' hq1_lo hq2_lo hq3_lo hn_lt
    exact contradict_weird_core p0 q1 q2 q3 q4 hp0_lo' hp0_hi hq1_lo hq2_lo hq3_lo hq4_lo
      hp0_p hq1_p hq2_p hq3_p hq4_p ho0 ho1 ho2 ho3 ho4 hq4_bd hn_weird hdef
  | [] => simp at hys_len
  | [_] => simp at hys_len
  | [_, _] => simp at hys_len
  | [_, _, _] => simp at hys_len
  | [_, _, _, _] => simp at hys_len
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hys_len

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4]
  exact ⟨close_one_p0 751 (by decide) (by decide) (by norm_num) (by decide), close_753⟩

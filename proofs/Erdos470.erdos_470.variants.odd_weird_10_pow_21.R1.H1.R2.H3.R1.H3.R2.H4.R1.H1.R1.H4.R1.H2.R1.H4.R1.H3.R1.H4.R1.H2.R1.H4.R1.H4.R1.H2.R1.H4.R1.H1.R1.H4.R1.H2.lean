import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def prefix7 : List ℕ := [1, 3, 5, 9, 13, 15, 25]
private def tail22 : List ℕ := [27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1755, 2025, 2925, 5265, 8775]
private def baseDivs : List ℕ := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1755, 2025, 2925, 5265, 8775]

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
      exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢; exact Or.inr hx), hsum⟩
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
      rw [List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 d hm d (List.mem_cons_self ..) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 12 (hi + d) := by
      intro s hs1 hs2
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs1 hs
        exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx), hsum⟩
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

private lemma baseDivs_covered :
    (∀ x ∈ baseDivs.toFinset, x ∣ 26325 ∧ x < 26325) ∧
    IntervalCovered baseDivs.toFinset 12 26177 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hnd_p7 : prefix7.Nodup := by
      have h := ok_nodup
      rw [← ok_split, List.nodup_append] at h
      exact h.1
    have hcov0 : IntervalCovered prefix7.toFinset 12 59 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 12 59 ok_p7
    have hnd_sp : (prefix7 ++ tail22).Nodup := ok_split ▸ ok_nodup
    have hcov1 := intervalCovered_tail tail22 prefix7 59 hnd_sp hcov0 ok_tail
    rw [ok_split, ok_tailHi] at hcov1
    exact hcov1

private lemma covered_scale_step {S : Finset ℕ} {M q hi : ℕ}
    (hS : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hcov : IntervalCovered S 12 hi)
    (hq1 : 1 < q)
    (hcop : q.Coprime M)
    (hstep : 12 * q + 12 ≤ hi + 1) :
    (∀ x ∈ S ∪ S.image (q * ·), x ∣ M * q ∧ x < M * q) ∧
    IntervalCovered (S ∪ S.image (q * ·)) 12 (hi * (q + 1)) := by
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    simp at hcop
    omega
  have hdisj : Disjoint S (S.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxIm
    rw [Finset.mem_image] at hxIm
    rcases hxIm with ⟨y, _, rfl⟩
    have hdvdM : q ∣ M := dvd_trans (dvd_mul_right q y) (hS (q * y) hxS).1
    have hq_dvd_one : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdvdM
    have hq_eq_one := Nat.dvd_one.mp hq_dvd_one
    omega
  refine ⟨?_, ?_⟩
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
  rw [h1]
  have c1 : Nat.Coprime 81 (25 * 13) := by decide +kernel
  have c2 : Nat.Coprime 25 13 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul]
  have s81 : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by decide +kernel
  have s25 : ∑ d ∈ (25 : ℕ).divisors, d = 31 := by decide +kernel
  have s13 : ∑ d ∈ (13 : ℕ).divisors, d = 14 := by decide +kernel
  rw [s81, s25, s13]

private lemma sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private lemma coprime_prime_of_lt {p q : ℕ} (hq : q.Prime) (hp : 0 < p) (hlt : p < q) :
    q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hlt)

private lemma coprime_baseM {q : ℕ} (hq : q.Prime) (hgt : 13 < q) : q.Coprime 26325 := by
  rw [show (26325 : ℕ) = 3 * 3 * 3 * 3 * 5 * 5 * 13 by norm_num]
  have c3 : q.Coprime 3 := coprime_prime_of_lt hq (by omega) (by omega)
  have c5 : q.Coprime 5 := coprime_prime_of_lt hq (by omega) (by omega)
  have c13 : q.Coprime 13 := coprime_prime_of_lt hq (by omega) (by omega)
  exact ((((((c3.mul_right c3).mul_right c3).mul_right c3).mul_right c5).mul_right c5).mul_right c13)

private lemma mul_five_le_mul_five {a b c d e a' b' c' d' e' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') :
    a * b * c * d * e ≤ a' * b' * c' * d' * e' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd) he

private lemma mul_five_ge_left {a b c d e : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    a ≤ a * b * c * d * e :=
  le_trans
    (le_trans
      (le_trans (Nat.le_mul_of_pos_right a hb) (Nat.le_mul_of_pos_right (a * b) hc))
      (Nat.le_mul_of_pos_right (a * b * c) hd))
    (Nat.le_mul_of_pos_right (a * b * c * d) he)

private lemma exp_eq_one_of_bound {q1 q2 q3 q4 q5 e1 e2 e3 e4 e5 : ℕ}
    (hq1 : 1089 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3) (hq4 : q3 + 2 ≤ q4) (hq5 : q4 + 2 ≤ q5)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5)
    (hbd : 26325 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 < 10 ^ 21) :
    e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 ∧ e5 = 1 := by
  have h6 : 10 ^ 21 < 26325 * 1089 ^ 6 := by decide +kernel
  have h1 : 1089 ^ e1 ≤ q1 ^ e1 := Nat.pow_le_pow_left hq1 e1
  have h2 : 1089 ^ e2 ≤ q2 ^ e2 := Nat.pow_le_pow_left (by omega) e2
  have h3 : 1089 ^ e3 ≤ q3 ^ e3 := Nat.pow_le_pow_left (by omega) e3
  have h4 : 1089 ^ e4 ≤ q4 ^ e4 := Nat.pow_le_pow_left (by omega) e4
  have h5 : 1089 ^ e5 ≤ q5 ^ e5 := Nat.pow_le_pow_left (by omega) e5
  have hmul : 26325 * 1089 ^ (e1 + e2 + e3 + e4 + e5) ≤
      26325 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by
    calc 26325 * 1089 ^ (e1 + e2 + e3 + e4 + e5)
        = 26325 * (1089 ^ e1 * 1089 ^ e2 * 1089 ^ e3 * 1089 ^ e4 * 1089 ^ e5) := by
          simp only [pow_add, mul_assoc]
      _ = 26325 * 1089 ^ e1 * 1089 ^ e2 * 1089 ^ e3 * 1089 ^ e4 * 1089 ^ e5 := by ring
      _ ≤ 26325 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 :=
          Nat.mul_le_mul (mul_five_le_mul_five (le_refl _) h1 h2 h3 h4) h5
  by_contra hne
  have hsum6 : 6 ≤ e1 + e2 + e3 + e4 + e5 := by omega
  have hpow6 : 1089 ^ 6 ≤ 1089 ^ (e1 + e2 + e3 + e4 + e5) := Nat.pow_le_pow_right (by omega) hsum6
  have hpow6' : 26325 * 1089 ^ 6 ≤ 26325 * 1089 ^ (e1 + e2 + e3 + e4 + e5) :=
    Nat.mul_le_mul_left _ hpow6
  omega

private lemma mod3_ne_zero_of_prime_gt {q : ℕ} (hq : q.Prime) (h3 : 3 < q) : q % 3 ≠ 0 := by
  intro hmod
  have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

private lemma mul_mod3_2_2 {x y : ℕ} (hx : x % 3 = 2) (hy : y % 3 = 2) : (x * y) % 3 = 1 := by
  rw [show x = 3 * (x / 3) + 2 by omega, show y = 3 * (y / 3) + 2 by omega]
  rw [show (3 * (x / 3) + 2) * (3 * (y / 3) + 2) =
      3 * (3 * (x / 3) * (y / 3) + 2 * (x / 3) + 2 * (y / 3) + 1) + 1 by ring]
  omega

private lemma mul_mod3_1_2 {x y : ℕ} (hx : x % 3 = 1) (hy : y % 3 = 2) : (x * y) % 3 = 2 := by
  rw [show x = 3 * (x / 3) + 1 by omega, show y = 3 * (y / 3) + 2 by omega]
  rw [show (3 * (x / 3) + 1) * (3 * (y / 3) + 2) =
      3 * (3 * (x / 3) * (y / 3) + 2 * (x / 3) + (y / 3)) + 2 by ring]
  omega

private lemma contradict_mod3_factor_two {q k r : ℕ} (hq : q % 3 = 2)
    (heq : (q + 1) * k = 26325 * r + 1) : False := by
  rw [show q + 1 = 3 * (q / 3 + 1) by omega] at heq
  have hk : 3 * ((q / 3 + 1) * k) = 3 * (8775 * r) + 1 := by linarith
  omega

private lemma no_e2 {q1 q2 q3 q4 q5 : ℕ}
    (hq1 : q1.Prime) (hg1 : 3 < q1)
    (hq2 : q2.Prime) (hg2 : 3 < q2)
    (hq3 : q3.Prime) (hg3 : 3 < q3)
    (hq4 : q4.Prime) (hg4 : 3 < q4)
    (hq5 : q5.Prime) (hg5 : 3 < q5)
    (heq : 26257 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) =
      26325 * q1 * q2 * q3 * q4 * q5 + 1) : False := by
  have m1 := mod3_ne_zero_of_prime_gt hq1 hg1
  have m2 := mod3_ne_zero_of_prime_gt hq2 hg2
  have m3 := mod3_ne_zero_of_prime_gt hq3 hg3
  have m4 := mod3_ne_zero_of_prime_gt hq4 hg4
  have m5 := mod3_ne_zero_of_prime_gt hq5 hg5
  by_cases h1 : q1 % 3 = 2
  · exact contradict_mod3_factor_two h1
      (show (q1 + 1) * (26257 * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
        26325 * (q1 * q2 * q3 * q4 * q5) + 1 by
        rw [show 26325 * (q1 * q2 * q3 * q4 * q5) + 1 = 26325 * q1 * q2 * q3 * q4 * q5 + 1 by ring, ← heq]; ring)
  by_cases h2 : q2 % 3 = 2
  · exact contradict_mod3_factor_two h2
      (show (q2 + 1) * (26257 * (q1 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
        26325 * (q1 * q2 * q3 * q4 * q5) + 1 by
        rw [show 26325 * (q1 * q2 * q3 * q4 * q5) + 1 = 26325 * q1 * q2 * q3 * q4 * q5 + 1 by ring, ← heq]; ring)
  by_cases h3 : q3 % 3 = 2
  · exact contradict_mod3_factor_two h3
      (show (q3 + 1) * (26257 * (q1 + 1) * (q2 + 1) * (q4 + 1) * (q5 + 1)) =
        26325 * (q1 * q2 * q3 * q4 * q5) + 1 by
        rw [show 26325 * (q1 * q2 * q3 * q4 * q5) + 1 = 26325 * q1 * q2 * q3 * q4 * q5 + 1 by ring, ← heq]; ring)
  by_cases h4 : q4 % 3 = 2
  · exact contradict_mod3_factor_two h4
      (show (q4 + 1) * (26257 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q5 + 1)) =
        26325 * (q1 * q2 * q3 * q4 * q5) + 1 by
        rw [show 26325 * (q1 * q2 * q3 * q4 * q5) + 1 = 26325 * q1 * q2 * q3 * q4 * q5 + 1 by ring, ← heq]; ring)
  by_cases h5 : q5 % 3 = 2
  · exact contradict_mod3_factor_two h5
      (show (q5 + 1) * (26257 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
        26325 * (q1 * q2 * q3 * q4 * q5) + 1 by
        rw [show 26325 * (q1 * q2 * q3 * q4 * q5) + 1 = 26325 * q1 * q2 * q3 * q4 * q5 + 1 by ring, ← heq]; ring)
  have p0 : 26257 % 3 = 1 := by decide
  have p1 : (q1 + 1) % 3 = 2 := by omega
  have p2 : (q2 + 1) % 3 = 2 := by omega
  have p3 : (q3 + 1) % 3 = 2 := by omega
  have p4 : (q4 + 1) % 3 = 2 := by omega
  have p5 : (q5 + 1) % 3 = 2 := by omega
  have a1 : (26257 * (q1 + 1)) % 3 = 2 := mul_mod3_1_2 p0 p1
  have a2 : (26257 * (q1 + 1) * (q2 + 1)) % 3 = 1 := mul_mod3_2_2 a1 p2
  have a3 : (26257 * (q1 + 1) * (q2 + 1) * (q3 + 1)) % 3 = 2 := mul_mod3_1_2 a2 p3
  have a4 : (26257 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 = 1 := mul_mod3_2_2 a3 p4
  have a5 : (26257 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) % 3 = 2 :=
    mul_mod3_1_2 a4 p5
  have hrhs : (26325 * q1 * q2 * q3 * q4 * q5 + 1) % 3 = 1 := by
    rw [show 26325 * q1 * q2 * q3 * q4 * q5 + 1 = 3 * (8775 * q1 * q2 * q3 * q4 * q5) + 1 by ring]
    omega
  rw [heq] at a5
  exact absurd (a5.symm.trans hrhs) (by decide)

private lemma mod4_of_eq (u k e : ℕ) (h : 4 * u = 4 * k + 2 + e) : e % 4 = 2 := by omega

private lemma e_mod4_eq_two {q1 q2 q3 q4 q5 e : ℕ}
    (hq1 : q1 % 2 = 1) (hq2 : q2 % 2 = 1) (hq3 : q3 % 2 = 1) (hq4 : q4 % 2 = 1) (hq5 : q5 % 2 = 1)
    (he_eq : 52514 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
      52650 * (q1 * q2 * q3 * q4 * q5) + e) : e % 4 = 2 := by
  have hp_odd : (q1 * q2 * q3 * q4 * q5) % 2 = 1 := by
    simp [Nat.mul_mod, hq1, hq2, hq3, hq4, hq5]
  have h1_even : 2 ∣ q1 + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h4_lhs : 4 ∣ 52514 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) := by
    have h2a : 2 ∣ 52514 := ⟨26257, rfl⟩
    have h2b : 2 ∣ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h1_even _) _) _) _
    exact mul_dvd_mul h2a h2b
  obtain ⟨u, hu⟩ := h4_lhs
  have hv : q1 * q2 * q3 * q4 * q5 = 2 * ((q1 * q2 * q3 * q4 * q5) / 2) + 1 := by
    have := Nat.div_add_mod (q1 * q2 * q3 * q4 * q5) 2
    rw [hp_odd] at this
    exact this.symm
  rw [hu, hv, show 52650 * (2 * ((q1 * q2 * q3 * q4 * q5) / 2) + 1) =
      4 * (26325 * ((q1 * q2 * q3 * q4 * q5) / 2) + 13162) + 2 by ring] at he_eq
  exact mod4_of_eq u _ e he_eq

private lemma e_cases_of_mod4 {e : ℕ} (hp : 0 < e) (hm : e % 4 = 2) (hne2 : e ≠ 2) :
    e = 6 ∨ e = 10 ∨ 12 ≤ e := by omega

private lemma sub_eq_add_of_lt {a b e : ℕ} (hlt : b < a) (he : e = a - b) : a = b + e := by omega

private lemma e_upper_bound {q5 m sdiv n e : ℕ}
    (hq5 : 1089 ≤ q5) (hn_mq5 : n = m * q5)
    (hs_eq : sdiv = 2 * n + e)
    (hs_le : sdiv ≤ (2 * m - 1) * (q5 + 1)) (hm1 : 1 ≤ m) :
    e < 2 * m := by
  have hadd : (2 * m - 1) * (q5 + 1) + (q5 + 1) = 2 * m * (q5 + 1) := by
    rw [← add_one_mul]
    congr 1
    omega
  have hle2 : 2 * m * q5 + e + (q5 + 1) ≤ 2 * m * q5 + 2 * m := by
    calc 2 * m * q5 + e + (q5 + 1)
        = sdiv + (q5 + 1) := by rw [hs_eq, hn_mq5]; ring
      _ ≤ (2 * m - 1) * (q5 + 1) + (q5 + 1) := Nat.add_le_add_right hs_le _
      _ = 2 * m * (q5 + 1) := hadd
      _ = 2 * m * q5 + 2 * m := by ring
  omega

private lemma pair_not_weird {n a b e : ℕ}
    (hn_weird : n.Weird) (hprop_eq : ∑ d ∈ n.properDivisors, d = n + e)
    (he_eq : e = a + b) (hab : a ≠ b)
    (ha_dvd : a ∣ n) (ha_lt : a < n) (hb_dvd : b ∣ n) (hb_lt : b < n) : False := by
  have ht_prop : ({a, b} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨ha_dvd, ha_lt⟩
    · exact ⟨hb_dvd, hb_lt⟩
  have hsum_t : ∑ x ∈ ({a, b} : Finset ℕ), x = e := by
    rw [Finset.sum_pair hab, ← he_eq]
  have hcomp : ∑ x ∈ n.properDivisors \ ({a, b} : Finset ℕ), x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    omega
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ {a, b}, Finset.sdiff_subset, hcomp⟩

private lemma contradict_weird (q1 q2 q3 q4 q5 : ℕ)
    (hq1_lo : 1089 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hq4_lo : q3 + 2 ≤ q4) (hq5_lo : q4 + 2 ≤ q5)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime) (hq5_p : q5.Prime)
    (hq1_o : Odd q1) (hq2_o : Odd q2) (hq3_o : Odd q3) (hq4_o : Odd q4) (hq5_o : Odd q5)
    (hn_lt : 26325 * q1 * q2 * q3 * q4 * q5 < 10 ^ 21)
    (hn_weird : (26325 * q1 * q2 * q3 * q4 * q5).Weird)
    (hdef : ∀ d ∈ (26325 * q1 * q2 * q3 * q4 * q5).properDivisors, d.Deficient) : False := by
  have hq1_bd : q1 ≤ 2069 := by
    by_contra hgt
    have hlo : 2070 ≤ q1 := by omega
    have hpow : 26325 * 2070 ^ 5 ≤ 26325 * q1 * q2 * q3 * q4 * q5 := by
      calc 26325 * 2070 ^ 5
          = 26325 * 2070 * 2070 * 2070 * 2070 * 2070 := by ring
        _ ≤ 26325 * q1 * q2 * q3 * q4 * q5 :=
            Nat.mul_le_mul (mul_five_le_mul_five (le_refl _) hlo (by omega) (by omega) (by omega)) (by omega)
    have hbig : 10 ^ 21 < 26325 * 2070 ^ 5 := by decide +kernel
    omega
  have hq5_bd : q5 ≤ 27009 := by
    have hlb : 26325 * 1089 * 1089 * 1089 * 1089 * q5 ≤ 26325 * q1 * q2 * q3 * q4 * q5 :=
      Nat.mul_le_mul (mul_five_le_mul_five (le_refl _) hq1_lo (by omega) (by omega) (by omega)) (le_refl _)
    omega
  obtain ⟨m, hm_def⟩ : ∃ m, m = 26325 * q1 * q2 * q3 * q4 := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = 26325 * q1 * q2 * q3 * q4 * q5 := ⟨_, rfl⟩
  rw [← hn_def] at hn_lt hn_weird hdef
  have c1 : q1.Coprime 26325 := coprime_baseM hq1_p (by omega)
  have c2 : q2.Coprime (26325 * q1) :=
    (coprime_baseM hq2_p (by omega)).mul_right (coprime_prime_of_lt hq2_p hq1_p.pos (by omega))
  have c3 : q3.Coprime (26325 * q1 * q2) :=
    ((coprime_baseM hq3_p (by omega)).mul_right (coprime_prime_of_lt hq3_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq3_p hq2_p.pos (by omega))
  have c4 : q4.Coprime (26325 * q1 * q2 * q3) :=
    (((coprime_baseM hq4_p (by omega)).mul_right (coprime_prime_of_lt hq4_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq2_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq3_p.pos (by omega))
  have c5 : q5.Coprime m := by
    rw [hm_def]
    exact ((((coprime_baseM hq5_p (by omega)).mul_right (coprime_prime_of_lt hq5_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq5_p hq2_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq5_p hq3_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq5_p hq4_p.pos (by omega))
  have hsum_m : ∑ d ∈ m.divisors, d = 52514 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hm_def, c4.symm.sum_divisors_mul, c3.symm.sum_divisors_mul, c2.symm.sum_divisors_mul,
      c1.symm.sum_divisors_mul, sum_divisors_baseM, sum_divisors_prime_eq hq1_p,
      sum_divisors_prime_eq hq2_p, sum_divisors_prime_eq hq3_p, sum_divisors_prime_eq hq4_p]
  have hn_mq5 : n = m * q5 := by rw [hn_def, hm_def]
  have hsum_n : ∑ d ∈ n.divisors, d = 52514 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by
    rw [hn_mq5, c5.symm.sum_divisors_mul, hsum_m, sum_divisors_prime_eq hq5_p]
  have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
  obtain ⟨e, he_def⟩ : ∃ e, e = (∑ d ∈ n.properDivisors, d) - n := ⟨_, rfl⟩
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + e := sub_eq_add_of_lt hab he_def
  have he_pos : 0 < e := by omega
  have hdiv_sum : ∑ d ∈ n.divisors, d = 2 * n + e := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hprop_eq]
    omega
  have he_eq : 52514 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
      52650 * (q1 * q2 * q3 * q4 * q5) + e := by
    rw [show 52514 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
        52514 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) by ring]
    rw [show 52650 * (q1 * q2 * q3 * q4 * q5) = 2 * (26325 * q1 * q2 * q3 * q4 * q5) by ring]
    rw [← hsum_n, hdiv_sum, hn_def]
  have he_mod4 : e % 4 = 2 :=
    e_mod4_eq_two (Nat.odd_iff.mp hq1_o) (Nat.odd_iff.mp hq2_o) (Nat.odd_iff.mp hq3_o)
      (Nat.odd_iff.mp hq4_o) (Nat.odd_iff.mp hq5_o) he_eq
  have he_ne2 : e ≠ 2 := by
    intro he2
    rw [he2] at he_eq
    have heq2 : 26257 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) =
        26325 * q1 * q2 * q3 * q4 * q5 + 1 := by
      have h2 : 2 * (26257 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1))) =
          2 * (26325 * (q1 * q2 * q3 * q4 * q5) + 1) := by
        calc 2 * (26257 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)))
            = 52514 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) := by ring
          _ = 52650 * (q1 * q2 * q3 * q4 * q5) + 2 := he_eq
          _ = 2 * (26325 * (q1 * q2 * q3 * q4 * q5) + 1) := by ring
      have htmp : 26257 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
          26325 * (q1 * q2 * q3 * q4 * q5) + 1 := Nat.eq_of_mul_eq_mul_left (by decide) h2
      calc 26257 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)
          = 26257 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) := by ring
        _ = 26325 * (q1 * q2 * q3 * q4 * q5) + 1 := htmp
        _ = 26325 * q1 * q2 * q3 * q4 * q5 + 1 := by ring
    exact no_e2 hq1_p (by omega) hq2_p (by omega) hq3_p (by omega) hq4_p (by omega) hq5_p (by omega) heq2
  have h26325_dvd : 26325 ∣ n := by rw [hn_def]; exact ⟨q1 * q2 * q3 * q4 * q5, by ring⟩
  have h26325_le : 26325 ≤ n := Nat.le_of_dvd hn_weird.pos h26325_dvd
  have hn_gt1 : 1 < n := lt_of_lt_of_le (by decide) h26325_le
  have hn_gt5 : 5 < n := lt_of_lt_of_le (by decide) h26325_le
  have hn_gt9 : 9 < n := lt_of_lt_of_le (by decide) h26325_le
  rcases e_cases_of_mod4 he_pos he_mod4 he_ne2 with rfl | rfl | he12
  · exact pair_not_weird hn_weird hprop_eq (by decide : 6 = 1 + 5) (by decide)
      (one_dvd n) hn_gt1 (dvd_trans (by decide : 5 ∣ 26325) h26325_dvd) hn_gt5
  · exact pair_not_weird hn_weird hprop_eq (by decide : 10 = 1 + 9) (by decide)
      (one_dvd n) hn_gt1 (dvd_trans (by decide : 9 ∣ 26325) h26325_dvd) hn_gt9
  have hm_pos : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq1_p.pos) hq2_p.pos) hq3_p.pos) hq4_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨q5, by rw [hn_mq5]⟩, ?_⟩
    rw [hn_mq5]
    calc m = m * 1 := (mul_one m).symm
      _ < m * q5 := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
  have hm_defic : ∑ d ∈ m.properDivisors, d < m := hdef m hm_mem
  have hm_div_lt : ∑ d ∈ m.divisors, d < 2 * m := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hn_div_le : ∑ d ∈ n.divisors, d ≤ (2 * m - 1) * (q5 + 1) := by
    rw [hn_mq5, c5.symm.sum_divisors_mul, sum_divisors_prime_eq hq5_p]
    exact Nat.mul_le_mul_right _ (by omega)
  have he_lt : e < 2 * m := e_upper_bound (by omega) hn_mq5 hdiv_sum hn_div_le hm_pos
  have ⟨hS0, hcov0⟩ := baseDivs_covered
  have ⟨hS1, hcov1⟩ := covered_scale_step hS0 hcov0 (by omega) c1 (by omega)
  have hq1s : 1090 ≤ q1 + 1 := Nat.succ_le_succ hq1_lo
  have hstep2 : 12 * q2 + 12 ≤ 26177 * (q1 + 1) + 1 := by
    have h1 : 26177 * 1090 ≤ 26177 * (q1 + 1) := Nat.mul_le_mul_left 26177 hq1s
    have h2 : 12 * q2 + 12 ≤ 26177 * 1090 + 1 := by linarith [hq5_bd, hq3_lo, hq4_lo, hq5_lo]
    exact le_trans h2 (Nat.add_le_add_right h1 1)
  have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by linarith) c2 hstep2
  have hstep3 : 12 * q3 + 12 ≤ 26177 * (q1 + 1) * (q2 + 1) + 1 := by
    have h1 : 26177 * 1090 ≤ 26177 * (q1 + 1) * (q2 + 1) :=
      le_trans (Nat.mul_le_mul_left 26177 hq1s)
        (Nat.le_mul_of_pos_right (26177 * (q1 + 1)) (Nat.succ_pos q2))
    have h2 : 12 * q3 + 12 ≤ 26177 * 1090 + 1 := by linarith [hq5_bd, hq4_lo, hq5_lo]
    exact le_trans h2 (Nat.add_le_add_right h1 1)
  have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by linarith) c3 hstep3
  have hstep4 : 12 * q4 + 12 ≤ 26177 * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have h1 : 26177 * 1090 ≤ 26177 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
      le_trans (Nat.mul_le_mul_left 26177 hq1s)
        (le_trans (Nat.le_mul_of_pos_right (26177 * (q1 + 1)) (Nat.succ_pos q2))
          (Nat.le_mul_of_pos_right (26177 * (q1 + 1) * (q2 + 1)) (Nat.succ_pos q3)))
    have h2 : 12 * q4 + 12 ≤ 26177 * 1090 + 1 := by linarith [hq5_bd, hq5_lo]
    exact le_trans h2 (Nat.add_le_add_right h1 1)
  have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by omega) c4 hstep4
  have hstep5 : 12 * q5 + 12 ≤ 26177 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) + 1 := by
    have hprod_ge : 26177 * 1090 ≤ 26177 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
      le_trans (Nat.mul_le_mul_left 26177 (by omega : 1090 ≤ q1 + 1))
        (le_trans (Nat.le_mul_of_pos_right (26177 * (q1 + 1)) (by omega))
          (le_trans (Nat.le_mul_of_pos_right (26177 * (q1 + 1) * (q2 + 1)) (by omega))
            (Nat.le_mul_of_pos_right (26177 * (q1 + 1) * (q2 + 1) * (q3 + 1)) (by omega))))
    have hq5_lin : 12 * q5 + 12 ≤ 26177 * 1090 + 1 := by
      have := Nat.mul_le_mul_left 12 hq5_bd
      linarith
    exact le_trans hq5_lin (Nat.add_le_add_right hprod_ge 1)
  have ⟨hS5, hcov5⟩ := covered_scale_step hS4 hcov4 (by omega) (hm_def ▸ c5) hstep5
  have he_le : e ≤ 26177 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by
    have h1 : 26177 * q1 * q2 * q3 * q4 * 1089 ≤
        26177 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) :=
      Nat.mul_le_mul (mul_five_le_mul_five (le_refl _) (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _))
        (by omega)
    have h2 : 2 * m ≤ 26177 * q1 * q2 * q3 * q4 * 1089 := by
      rw [hm_def]
      calc 2 * (26325 * q1 * q2 * q3 * q4)
          = 52650 * (q1 * q2 * q3 * q4) := by ring
        _ ≤ 28506753 * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ (by decide)
        _ = 26177 * q1 * q2 * q3 * q4 * 1089 := by ring
    exact le_trans (Nat.le_of_lt he_lt) (le_trans h2 h1)
  obtain ⟨t, ht_sub, hsum_t⟩ := hcov5 e he12 he_le
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxn := hS5 x (ht_sub hx)
    rw [Nat.mem_properDivisors, hn_def]
    exact ⟨by simpa [mul_assoc] using hxn.1, by simpa [mul_assoc] using hxn.2⟩
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    exact Nat.add_right_cancel hs
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2]
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ hn_lt hn_weird hdef
  cases hxs with | cons h0 hxs1 =>
  cases hxs1 with | cons h1 hxs2 =>
  cases hxs2 with | cons h2 hxs3 =>
  cases hxs3 with | nil =>
  obtain ⟨_, hp0, _, ha0b⟩ := h0
  obtain ⟨_, hp1, _, ha1b⟩ := h1
  obtain ⟨_, hp2, _, ha2b⟩ := h2
  have ha0 : _ = 4 := (ha0b rfl).symm
  have ha1 : _ = 2 := (ha1b rfl).symm
  have ha2 : _ = 1 := (ha2b rfl).symm
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | ⟨⟨q5, e5⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hys_len; done)
  dsimp [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_lo, _, hq1_p, hq1_o, he1, hq2_lo, _, hq2_p, hq2_o, he2,
    hq3_lo, _, hq3_p, hq3_o, he3, hq4_lo, _, hq4_p, hq4_o, he4,
    hq5_lo, _, hq5_p, hq5_o, he5, _⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ← hp0, ← hp1, ← hp2,
    ha0, ha1, ha2] at hn_lt hn_weird hdef
  have hn_norm : (3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * q5 ^ e5))))))) =
      26325 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by ring
  rw [hn_norm] at hn_lt hn_weird hdef
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    exp_eq_one_of_bound hq1_lo hq2_lo hq3_lo hq4_lo hq5_lo he1 he2 he3 he4 he5 hn_lt
  simp only [pow_one] at hn_lt hn_weird hdef
  exact contradict_weird q1 q2 q3 q4 q5 hq1_lo hq2_lo hq3_lo hq4_lo hq5_lo
    hq1_p hq2_p hq3_p hq4_p hq5_p hq1_o hq2_o hq3_o hq4_o hq5_o
    hn_lt hn_weird hdef

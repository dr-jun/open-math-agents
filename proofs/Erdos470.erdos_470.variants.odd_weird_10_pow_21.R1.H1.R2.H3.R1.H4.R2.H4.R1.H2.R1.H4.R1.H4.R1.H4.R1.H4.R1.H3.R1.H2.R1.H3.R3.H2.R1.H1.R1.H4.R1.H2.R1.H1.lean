import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def baseDivs : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]
private def prefix7 : List ℕ := [1, 3, 7, 9, 11, 19, 21]
private def tail88 : List ℕ := [31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]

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
  | d :: ds => decide (7 + d ≤ hi + 1) && checkTail (hi + d) ds

private theorem ok_split : prefix7 ++ tail88 = baseDivs := by decide +kernel
private theorem ok_nodup : baseDivs.Nodup := by decide +kernel
private theorem ok_dvd : baseDivs.all (fun d => 20000673 % d == 0 && decide (d < 20000673)) = true := by
  decide +kernel
private theorem ok_p7 : checkRange prefix7 7 64 = true := by decide +kernel
private theorem ok_tail : checkTail 64 tail88 = true := by decide +kernel
private theorem ok_tailHi : tailHi 64 tail88 = 19935320 := by decide +kernel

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
      IntervalCovered L1.toFinset 7 hi →
      checkTail hi L2 = true →
      IntervalCovered (L1 ++ L2).toFinset 7 (tailHi hi L2)
  | [], L1, hi, _, hcov, _ => by simpa [tailHi] using hcov
  | d :: ds, L1, hi, hnd, hcov, hchk => by
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ L1 := by
      have h1 := hnd
      rw [List.nodup_append] at h1
      exact fun hm => h1.2.2 d hm d (by simp) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 7 (hi + d) := by
      intro s hs7 hshi
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs7 hs
        exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx), hsum⟩
      · have hlo : 7 ≤ s - d := by omega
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
    (∀ x ∈ baseDivs.toFinset, x ∣ 20000673 ∧ x < 20000673) ∧
    IntervalCovered baseDivs.toFinset 7 19935320 := by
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
    have hcov0 : IntervalCovered prefix7.toFinset 7 64 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 7 64 ok_p7
    have hnd_sp : (prefix7 ++ tail88).Nodup := ok_split ▸ ok_nodup
    have hcov1 := intervalCovered_tail tail88 prefix7 64 hnd_sp hcov0 ok_tail
    rw [ok_split, ok_tailHi] at hcov1
    exact hcov1

private lemma covered_scale_step {S : Finset ℕ} {M q hi : ℕ}
    (hS : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hcov : IntervalCovered S 7 hi)
    (hq1 : 1 < q)
    (hcop : q.Coprime M)
    (hstep : 7 * q + 7 ≤ hi + 1) :
    (∀ x ∈ S ∪ S.image (q * ·), x ∣ M * q ∧ x < M * q) ∧
    IntervalCovered (S ∪ S.image (q * ·)) 7 (hi * (q + 1)) := by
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
  · intro s hs7 hshi
    by_cases hs : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs7 hs
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · have hq0 : 0 < q := by omega
      let k := min hi ((s - 7) / q)
      let r := s - q * k
      have hk_lo : 7 ≤ k := by
        dsimp [k]
        apply le_min
        · omega
        · rw [Nat.le_div_iff_mul_le hq0]
          omega
      have hk_hi : k ≤ hi := min_le_left _ _
      have hdiv_mod := Nat.div_add_mod (s - 7) q
      have hmod_lt := Nat.mod_lt (s - 7) hq0
      have hqr_eq : q * k + r = s := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_lo : 7 ≤ r := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          have hq_hi : q + 6 ≤ hi := by nlinarith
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

private lemma sum_divisors_baseM : ∑ d ∈ (20000673 : ℕ).divisors, d = 39936000 := by
  have h1 : (20000673 : ℕ) = 9 * (343 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 9 (343 * (11 * (19 * 31))) := by decide +kernel
  have c2 : Nat.Coprime 343 (11 * (19 * 31)) := by decide +kernel
  have c3 : Nat.Coprime 11 (19 * 31) := by decide +kernel
  have c4 : Nat.Coprime 19 31 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul, c4.sum_divisors_mul]
  have s9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide +kernel
  have s343 : ∑ d ∈ (343 : ℕ).divisors, d = 400 := by decide +kernel
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide +kernel
  have s19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide +kernel
  have s31 : ∑ d ∈ (31 : ℕ).divisors, d = 32 := by decide +kernel
  rw [s9, s343, s11, s19, s31]

private lemma sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private lemma coprime_prime_of_lt {p q : ℕ} (hq : q.Prime) (hp : 0 < p) (hlt : p < q) :
    q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hlt)

private lemma coprime_baseM {q : ℕ} (hq : q.Prime) (hgt : 31 < q) : q.Coprime 20000673 := by
  rw [show (20000673 : ℕ) = 3 * 3 * 7 * 7 * 7 * 11 * 19 * 31 by norm_num]
  have c3 : q.Coprime 3 := coprime_prime_of_lt hq (by omega) (by omega)
  have c7 : q.Coprime 7 := coprime_prime_of_lt hq (by omega) (by omega)
  have c11 : q.Coprime 11 := coprime_prime_of_lt hq (by omega) (by omega)
  have c19 : q.Coprime 19 := coprime_prime_of_lt hq (by omega) (by omega)
  have c31 : q.Coprime 31 := coprime_prime_of_lt hq (by omega) (by omega)
  exact (((((((c3.mul_right c3).mul_right c7).mul_right c7).mul_right c7).mul_right c11).mul_right c19).mul_right c31)

private lemma mul_four_le_mul_four {a b c d a' b' c' d' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd

private lemma exp_eq_one_of_bound {q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (hq1 : 789 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3) (hq4 : q3 + 2 ≤ q4)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hbd : 20000673 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < 10 ^ 21) :
    e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
  have h5 : 10 ^ 21 < 20000673 * 789 ^ 5 := by decide +kernel
  have h1 : 789 ^ e1 ≤ q1 ^ e1 := Nat.pow_le_pow_left hq1 e1
  have h2 : 789 ^ e2 ≤ q2 ^ e2 := Nat.pow_le_pow_left (by omega) e2
  have h3 : 789 ^ e3 ≤ q3 ^ e3 := Nat.pow_le_pow_left (by omega) e3
  have h4 : 789 ^ e4 ≤ q4 ^ e4 := Nat.pow_le_pow_left (by omega) e4
  have hmul : 20000673 * 789 ^ (e1 + e2 + e3 + e4) ≤
      20000673 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    calc 20000673 * 789 ^ (e1 + e2 + e3 + e4)
        = 20000673 * (789 ^ e1 * 789 ^ e2 * 789 ^ e3 * 789 ^ e4) := by
          simp only [pow_add, mul_assoc]
      _ = 20000673 * 789 ^ e1 * 789 ^ e2 * 789 ^ e3 * 789 ^ e4 := by ring
      _ ≤ 20000673 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3) h4
  by_contra hne
  have hsum5 : 5 ≤ e1 + e2 + e3 + e4 := by omega
  have hpow5 : 789 ^ 5 ≤ 789 ^ (e1 + e2 + e3 + e4) := Nat.pow_le_pow_right (by omega) hsum5
  have hpow5' : 20000673 * 789 ^ 5 ≤ 20000673 * 789 ^ (e1 + e2 + e3 + e4) :=
    Nat.mul_le_mul_left _ hpow5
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

private lemma contradict_mod3_factor {q k r : ℕ} (hq : q % 3 = 2)
    (heq : (q + 1) * k = 6666891 * r + 1) : False := by
  rw [show q + 1 = 3 * (q / 3 + 1) by omega] at heq
  have hk : 3 * ((q / 3 + 1) * k) = 3 * (2222297 * r) + 1 := by linarith
  omega

private lemma no_e6 {q1 q2 q3 q4 : ℕ}
    (hq1 : q1.Prime) (hg1 : 3 < q1)
    (hq2 : q2.Prime) (hg2 : 3 < q2)
    (hq3 : q3.Prime) (hg3 : 3 < q3)
    (hq4 : q4.Prime) (hg4 : 3 < q4)
    (heq : 6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
      6666891 * q1 * q2 * q3 * q4 + 1) : False := by
  have m1 := mod3_ne_zero_of_prime_gt hq1 hg1
  have m2 := mod3_ne_zero_of_prime_gt hq2 hg2
  have m3 := mod3_ne_zero_of_prime_gt hq3 hg3
  have m4 := mod3_ne_zero_of_prime_gt hq4 hg4
  by_cases h1 : q1 % 3 = 2
  · exact contradict_mod3_factor h1
      (show (q1 + 1) * (6656000 * (q2 + 1) * (q3 + 1) * (q4 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  by_cases h2 : q2 % 3 = 2
  · exact contradict_mod3_factor h2
      (show (q2 + 1) * (6656000 * (q1 + 1) * (q3 + 1) * (q4 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  by_cases h3 : q3 % 3 = 2
  · exact contradict_mod3_factor h3
      (show (q3 + 1) * (6656000 * (q1 + 1) * (q2 + 1) * (q4 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  by_cases h4 : q4 % 3 = 2
  · exact contradict_mod3_factor h4
      (show (q4 + 1) * (6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  have p0 : 6656000 % 3 = 2 := by decide
  have p1 : (q1 + 1) % 3 = 2 := by omega
  have p2 : (q2 + 1) % 3 = 2 := by omega
  have p3 : (q3 + 1) % 3 = 2 := by omega
  have p4 : (q4 + 1) % 3 = 2 := by omega
  have a1 : (6656000 * (q1 + 1)) % 3 = 1 := mul_mod3_2_2 p0 p1
  have a2 : (6656000 * (q1 + 1) * (q2 + 1)) % 3 = 2 := mul_mod3_1_2 a1 p2
  have a3 : (6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1)) % 3 = 1 := mul_mod3_2_2 a2 p3
  have a4 : (6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 = 2 := mul_mod3_1_2 a3 p4
  have hrhs : (6666891 * q1 * q2 * q3 * q4 + 1) % 3 = 1 := by
    rw [show 6666891 * q1 * q2 * q3 * q4 + 1 = 3 * (2222297 * q1 * q2 * q3 * q4) + 1 by ring]
    omega
  omega

private lemma bound_q4_helper {q1 q2 q3 q4 : ℕ}
    (hq1 : 789 ≤ q1) (hq2 : 791 ≤ q2) (hq3 : 793 ≤ q3)
    (hn : 20000673 * q1 * q2 * q3 * q4 < 10 ^ 21) : q4 ≤ 101024 := by
  by_contra hgt
  have h4 : 101025 ≤ q4 := by omega
  have hlb : 20000673 * 789 * 791 * 793 * 101025 ≤ 20000673 * q1 * q2 * q3 * q4 := by
    gcongr
  have hbig : 10 ^ 21 ≤ 20000673 * 789 * 791 * 793 * 101025 := by decide
  exact not_lt_of_ge (le_trans hbig hlb) hn

private lemma dvd6_sub {a b e : ℕ} (h : 39936000 * a = 40001346 * b + e) : e % 6 = 0 := by
  have h6 : 6 * (6656000 * a) = 6 * (6666891 * b) + e := by linarith
  omega

private lemma div6_of_e6 {a b : ℕ} (h : 39936000 * a = 40001346 * b + 6) :
    6656000 * a = 6666891 * b + 1 := by linarith

private lemma e_upper_bound {q4 m sdiv n e : ℕ}
    (hq4 : 789 ≤ q4) (hn_mq4 : n = m * q4)
    (hs_eq : sdiv = 2 * n + e)
    (hs_le : sdiv ≤ (2 * m - 1) * (q4 + 1)) (hm1 : 1 ≤ m) :
    e < 2 * m := by
  have hadd : (2 * m - 1) * (q4 + 1) + (q4 + 1) = 2 * m * (q4 + 1) := by
    rw [← add_one_mul]
    congr 1
    omega
  have hle2 : 2 * m * q4 + e + (q4 + 1) ≤ 2 * m * q4 + 2 * m := by
    calc 2 * m * q4 + e + (q4 + 1)
        = sdiv + (q4 + 1) := by rw [hs_eq, hn_mq4]; ring
      _ ≤ (2 * m - 1) * (q4 + 1) + (q4 + 1) := Nat.add_le_add_right hs_le _
      _ = 2 * m * (q4 + 1) := hadd
      _ = 2 * m * q4 + 2 * m := by ring
  omega

private lemma cover_upper_bound {q1 q2 q3 q4 m e : ℕ}
    (hm_def : m = 20000673 * q1 * q2 * q3) (hq4 : 789 ≤ q4) (he_lt : e < 2 * m) :
    e ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
  have h1 : 19935320 * q1 * q2 * q3 * 789 ≤
      19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
    Nat.mul_le_mul (mul_four_le_mul_four (le_refl _) (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _))
      (by omega)
  have h2 : 2 * m ≤ 19935320 * q1 * q2 * q3 * 789 := by
    rw [hm_def]
    calc 2 * (20000673 * q1 * q2 * q3)
        = 40001346 * (q1 * q2 * q3) := by ring
      _ ≤ 15728967480 * (q1 * q2 * q3) := Nat.mul_le_mul_right _ (by omega)
      _ = 19935320 * q1 * q2 * q3 * 789 := by ring
  omega

private lemma mul_four_ge_left {a b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    a ≤ a * b * c * d :=
  le_trans (le_trans (Nat.le_mul_of_pos_right a hb) (Nat.le_mul_of_pos_right (a * b) hc))
    (Nat.le_mul_of_pos_right (a * b * c) hd)

private lemma ge_seven_of_pos_mod6_ne6 {e : ℕ} (hp : 0 < e) (hm : e % 6 = 0) (hne : e ≠ 6) :
    7 ≤ e := by omega

private lemma sub_eq_add_of_lt {a b e : ℕ} (hlt : b < a) (he : e = a - b) : a = b + e := by omega

private lemma contradict_weird (q1 q2 q3 q4 : ℕ)
    (hq1_lo : 789 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hn_lt : 20000673 * q1 * q2 * q3 * q4 < 10 ^ 21)
    (hn_weird : (20000673 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (20000673 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  have hq4_bd : q4 ≤ 101024 := bound_q4_helper hq1_lo (by omega) (by omega) hn_lt
  obtain ⟨m, hm_def⟩ : ∃ m, m = 20000673 * q1 * q2 * q3 := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = 20000673 * q1 * q2 * q3 * q4 := ⟨_, rfl⟩
  rw [← hn_def] at hn_lt hn_weird hdef
  have c1 : q1.Coprime 20000673 := coprime_baseM hq1_p (by omega)
  have c2 : q2.Coprime (20000673 * q1) :=
    (coprime_baseM hq2_p (by omega)).mul_right (coprime_prime_of_lt hq2_p hq1_p.pos (by omega))
  have c3 : q3.Coprime (20000673 * q1 * q2) :=
    ((coprime_baseM hq3_p (by omega)).mul_right (coprime_prime_of_lt hq3_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq3_p hq2_p.pos (by omega))
  have c4 : q4.Coprime m := by
    rw [hm_def]
    exact (((coprime_baseM hq4_p (by omega)).mul_right (coprime_prime_of_lt hq4_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq2_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq3_p.pos (by omega))
  have hsum_m : ∑ d ∈ m.divisors, d = 39936000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    rw [hm_def, c3.symm.sum_divisors_mul, c2.symm.sum_divisors_mul, c1.symm.sum_divisors_mul,
      sum_divisors_baseM, sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p, sum_divisors_prime_eq hq3_p]
  have hn_mq4 : n = m * q4 := by rw [hn_def, hm_def]
  have hsum_n : ∑ d ∈ n.divisors, d = 39936000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hn_mq4, c4.symm.sum_divisors_mul, hsum_m, sum_divisors_prime_eq hq4_p]
  have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
  obtain ⟨e, he_def⟩ : ∃ e, e = (∑ d ∈ n.properDivisors, d) - n := ⟨_, rfl⟩
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + e := sub_eq_add_of_lt hab he_def
  have he_pos : 0 < e := by omega
  have hdiv_sum : ∑ d ∈ n.divisors, d = 2 * n + e := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hprop_eq]
    omega
  have he_eq : 39936000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      40001346 * (q1 * q2 * q3 * q4) + e := by
    rw [show 39936000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
        39936000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) by ring]
    rw [show 40001346 * (q1 * q2 * q3 * q4) = 2 * (20000673 * q1 * q2 * q3 * q4) by ring]
    rw [← hsum_n, hdiv_sum, hn_def]
  have he_mod6 : e % 6 = 0 := dvd6_sub he_eq
  have he_ne6 : e ≠ 6 := by
    intro he6
    rw [he6] at he_eq
    have heq6 : 6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        6666891 * q1 * q2 * q3 * q4 + 1 := by
      have htmp := div6_of_e6 he_eq
      calc 6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)
          = 6656000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
        _ = 6666891 * (q1 * q2 * q3 * q4) + 1 := htmp
        _ = 6666891 * q1 * q2 * q3 * q4 + 1 := by ring
    exact no_e6 hq1_p (by omega) hq2_p (by omega) hq3_p (by omega) hq4_p (by omega) heq6
  have he7 : 7 ≤ e := ge_seven_of_pos_mod6_ne6 he_pos he_mod6 he_ne6
  have hm_pos : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq1_p.pos) hq2_p.pos) hq3_p.pos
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
    exact Nat.mul_le_mul_right _ (by omega)
  have he_lt : e < 2 * m := e_upper_bound (by omega) hn_mq4 hdiv_sum hn_div_le hm_pos
  have ⟨hS0, hcov0⟩ := baseDivs_covered
  have ⟨hS1, hcov1⟩ := covered_scale_step hS0 hcov0 (by omega) c1 (by omega)
  have hstep2 : 7 * q2 + 7 ≤ 19935320 * (q1 + 1) + 1 := by
    have : 19935320 ≤ 19935320 * (q1 + 1) := Nat.le_mul_of_pos_right 19935320 (by omega)
    omega
  have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by omega) c2 hstep2
  have hstep3 : 7 * q3 + 7 ≤ 19935320 * (q1 + 1) * (q2 + 1) + 1 := by
    have : 19935320 ≤ 19935320 * (q1 + 1) * (q2 + 1) :=
      le_trans (Nat.le_mul_of_pos_right 19935320 (by omega))
        (Nat.le_mul_of_pos_right (19935320 * (q1 + 1)) (by omega))
    omega
  have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by omega) c3 hstep3
  have hstep4 : 7 * q4 + 7 ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have : 19935320 ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
      mul_four_ge_left (by omega) (by omega) (by omega)
    omega
  have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by omega) (hm_def ▸ c4) hstep4
  have he_le : e ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
    cover_upper_bound hm_def (by omega) he_lt
  obtain ⟨t, ht_sub, hsum_t⟩ := hcov4 e he7 he_le
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxn := hS4 x (ht_sub hx)
    rw [Nat.mem_properDivisors, hn_def]
    exact ⟨by simpa [mul_assoc] using hxn.1, by simpa [mul_assoc] using hxn.2⟩
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    omega
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩



namespace E7_4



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


private def divs4 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 7203, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 21609, 26411, 28861, 30723, 31899, 33957, 37107, 45353, 45619, 50127, 58311, 58653, 71687, 74431, 79233, 86583, 92169, 95697, 116963, 136059, 136857, 150381, 202027, 215061, 223293, 237699, 259749, 317471, 350889, 408177, 410571, 501809, 606081, 645183, 669879, 818741, 952413, 1052667, 1414189, 1505427, 1818243, 2222297, 2456223, 2857239, 4242567, 4516281, 6666891, 7368669, 12727701, 15556079, 20000673, 46668237]

private def chk4 : Bool :=
  let pref := divs4.take 7
  let rest := divs4.drop 7
  strictlyInc divs4 &&
  divs4.all (fun d => 140004711 % d == 0 && decide (d < 140004711)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs4.sum = 139647129)

private lemma cov4 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 140004711 ∧ d < 140004711) ∧ Covered D 7 139647122 := by
  have hchk : chk4 = true := by decide +kernel
  unfold chk4 at hchk
  set pref := divs4.take 7 with hpref
  set rest := divs4.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs4.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs4 := List.take_append_drop 7 divs4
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs4.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs4.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs4.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma amgm4_sq (a b c d : ℕ) : 256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * (a + b) * (c + d) ≤ ((a + b) + (c + d)) ^ 2 := by
    nlinarith [sq_nonneg (((a : ℤ) + b) - (c + d))]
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

private lemma e_ge7_amgm4 {q1 q2 q3 q4 e : ℕ}
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3) (hq4 : 1 ≤ q4)
    (hP_lo : 7 ≤ q1 * q2 * q3 * q4)
    (hP_hi : q1 * q2 * q3 * q4 ≤ 7142616793802)
    (heq : 279651840 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = 2 * 140004711 * (q1 * q2 * q3 * q4) + e) :
    7 ≤ e := by
  by_contra hlt
  set P := q1 * q2 * q3 * q4
  set S := q1 * q2 * q3 + q1 * q2 * q4 + q1 * q3 * q4 + q2 * q3 * q4
  have hP_pos : 0 < P := by positivity
  have hprod_lb : P + S ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have : (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        P + S + q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4 + q1 + q2 + q3 + q4 + 1 := by
      dsimp [P, S]; ring
    omega
  have hCS : 279651840 * S ≤ 357583 * P := by
    have h1 : 279651840 * (P + S) ≤ 2 * 140004711 * P + e := by
      calc 279651840 * (P + S) ≤ 279651840 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := Nat.mul_le_mul_left _ hprod_lb
        _ = 279651840 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
        _ = 2 * 140004711 * P + e := heq
    have h2 : 2 * 140004711 = 279651840 + 357582 := by decide
    nlinarith
  have ham : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_sq (q1 * q2 * q3) (q1 * q2 * q4) (q1 * q3 * q4) (q2 * q3 * q4)
    have hp3 : (q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4) = P ^ 3 := by
      dsimp [P]; ring
    calc 256 * P ^ 3 = 256 * ((q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4)) := by rw [hp3]
      _ = 256 * (q1 * q2 * q3) * (q1 * q2 * q4) * (q1 * q3 * q4) * (q2 * q3 * q4) := by ring
      _ ≤ S ^ 4 := h
  have hpow4 : 279651840 ^ 4 * S ^ 4 ≤ 357583 ^ 4 * P ^ 4 := by
    have h := Nat.pow_le_pow_left hCS 4
    calc 279651840 ^ 4 * S ^ 4 = (279651840 * S) ^ 4 := by ring
      _ ≤ (357583 * P) ^ 4 := h
      _ = 357583 ^ 4 * P ^ 4 := by ring
  have hmul : (256 * 279651840 ^ 4) * P ^ 3 ≤ (357583 ^ 4 * 7142616793802) * P ^ 3 := by
    calc (256 * 279651840 ^ 4) * P ^ 3 = 279651840 ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ 279651840 ^ 4 * S ^ 4 := Nat.mul_le_mul_left _ ham
      _ ≤ 357583 ^ 4 * P ^ 4 := hpow4
      _ = 357583 ^ 4 * P * P ^ 3 := by ring
      _ ≤ 357583 ^ 4 * 7142616793802 * P ^ 3 := by gcongr
  have hfin : 256 * 279651840 ^ 4 ≤ 357583 ^ 4 * 7142616793802 :=
    Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hcontra : 357583 ^ 4 * 7142616793802 < 256 * 279651840 ^ 4 := by decide
  omega

private lemma cop4 {q : ℕ} (hq : q.Prime) (hmin : 789 ≤ q) : Nat.Coprime 140004711 q := by
  have heq : 140004711 = 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc7 : Nat.Coprime (7 ^ 4) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 4
  have hc11 : Nat.Coprime 11 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hc19 : Nat.Coprime 19 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hc31 : Nat.Coprime 31 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  simpa [mul_assoc] using hc3.mul_left (hc7.mul_left (hc11.mul_left (hc19.mul_left hc31)))

private lemma covered_scale_step4 {D P : Finset ℕ} {S : ℕ} {q : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hD : ∀ x ∈ D, x ∣ 140004711 ∧ x < 140004711)
    (hM_dvd : 140004711 ∣ S) (hM_le : 140004711 ≤ S)
    (hq1 : 1 < q) (hcop : q.Coprime S)
    (hi : ℕ) (hcov : Covered P 7 hi) (hstep : 7 * q + 7 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ∧ x < S * q) ∧ Covered P' 7 (hi * (q + 1)) := by
  have hdisj : Disjoint P (P.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
    have hd : q ∣ S := dvd_trans (dvd_mul_right q y) (hS (q * y) hxP).1
    have hq1' : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hd
    have := Nat.dvd_one.mp hq1'; omega
  refine ⟨P ∪ P.image (q * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hyP, rfl⟩
    · exact ⟨dvd_mul_of_dvd_left (hS x hxP).1 q, lt_of_lt_of_le (hS x hxP).2 (Nat.le_mul_of_pos_right S (by omega))⟩
    · refine ⟨(mul_dvd_mul_left q (hS y hyP).1).trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * S := Nat.mul_lt_mul_of_pos_left (hS y hyP).2 (by omega)
        _ = S * q := mul_comm q S
  · have hcov_eq : Covered P 7 hi := hcov
    intro s hs7 hshi
    by_cases hle : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov_eq s hs7 hle
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi ((s - 7) / q)
      let r := s - q * k
      have hq0 : 0 < q := by omega
      have hdiv_mod := Nat.div_add_mod (s - 7) q
      have hmod_lt := Nat.mod_lt (s - 7) hq0
      have hstep_q : q * 7 + 7 ≤ hi + 1 := by linarith
      have hk_lo : 7 ≤ k := by dsimp [k]; apply le_min (by omega); exact (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      have hk_hi : k ≤ hi := min_le_left _ _
      have hqk_le : q * k ≤ s - 7 := (Nat.mul_le_mul_left q (min_le_right _ _)).trans (Nat.mul_div_le (s - 7) q)
      have hqr_eq : q * k + r = s := by dsimp [r]; omega
      have hr_lo : 7 ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : (s - 7) / q ≤ hi
        · rw [min_eq_right hcmp]
          have hmod : (s - 7) - q * ((s - 7) / q) < q := by omega
          have hq_le : q ≤ 7 * q := Nat.le_mul_of_pos_left q (by decide)
          omega
        · rw [min_eq_left (by omega)]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov_eq r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov_eq k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]; omega
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hq0 hab

private lemma contradict_weird4 (q1 q2 q3 q4 : ℕ)
    (hq1_lo : 789 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hn_lt : 140004711 * q1 * q2 * q3 * q4 < 10 ^ 21)
    (hn_weird : (140004711 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (140004711 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  set m := 140004711 * q1 * q2 * q3
  set n := 140004711 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 14432 := by
    by_contra hnot
    have h14433 : 14433 ≤ q4 := by omega
    have hmul : 140004711 * 789 * 791 * 793 * 14433 ≤ 140004711 * q1 * q2 * q3 * q4 := by
      gcongr <;> omega
    have hbig : 10 ^ 21 ≤ 140004711 * 789 * 791 * 793 * 14433 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn_lt
  have hP_hi : q1 * q2 * q3 * q4 ≤ 7142616793802 := by
    by_contra hnot
    have hp : 7142616793803 ≤ q1 * q2 * q3 * q4 := by omega
    have hmul : 140004711 * 7142616793803 ≤ 140004711 * q1 * q2 * q3 * q4 := by
      calc 140004711 * 7142616793803 ≤ 140004711 * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_left _ hp
        _ = 140004711 * q1 * q2 * q3 * q4 := by ring
    have hbig : 10 ^ 21 ≤ 140004711 * 7142616793803 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn_lt
  have hsn : ∑ d ∈ n.divisors, d = 279651840 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | exact hq4_p | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 = 279651840 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 279651840 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 2), (7, 4), (11, 1), (19, 1), (31, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (p, e) => p ^ e).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 2 * sigmaPE 7 4 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 = 279651840 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hm_pos : 0 < m := by
    dsimp [m]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [show n = m * q4 by dsimp [n, m]]
    exact mem_prop_mul hm_pos (by omega)
  have hsig_m := def_sig hm_pos (hdef _ hm_mem)
  rw [hsdm] at hsig_m
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hn_weird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_lt : e < 2 * m := by
    have h1 : 279651840 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have heq_e : 279651840 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = 2 * 140004711 * (q1 * q2 * q3 * q4) + e := by
    rw [← hsn]; have : 2 * 140004711 * (q1 * q2 * q3 * q4) = 2 * n := by dsimp [n]; ring
    rw [this]; omega
  have hP_lo : 7 ≤ q1 * q2 * q3 * q4 := by
    have : 789 * 791 * 793 * 795 ≤ q1 * q2 * q3 * q4 := by gcongr <;> omega
    omega
  have he7 : 7 ≤ e := e_ge7_amgm4 hq1_p.pos hq2_p.pos hq3_p.pos hq4_p.pos hP_lo hP_hi heq_e
  obtain ⟨D, hD, hcov0⟩ := cov4
  have c1 : q1.Coprime 140004711 := (cop4 hq1_p hq1_lo).symm
  have c2 : q2.Coprime (140004711 * q1) := (cop4 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
  have c3 : q3.Coprime (140004711 * q1 * q2) := ((cop4 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
  have c4 : q4.Coprime m := by
    dsimp [m]
    exact (((cop4 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step4 hD hD (dvd_refl _) (le_refl _) (by omega) c1 139647122 hcov0 (by omega)
  have hstep2 : 7 * q2 + 7 ≤ 139647122 * (q1 + 1) + 1 := by
    have : 139647122 ≤ 139647122 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step4 hP1 hD (dvd_mul_right _ _) (Nat.le_mul_of_pos_right _ hq1_p.pos) (by omega) c2 (139647122 * (q1 + 1)) hcov1 hstep2
  have hstep3 : 7 * q3 + 7 ≤ 139647122 * (q1 + 1) * (q2 + 1) + 1 := by
    have : 139647122 ≤ 139647122 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step4 hP2 hD (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (le_trans (Nat.le_mul_of_pos_right _ hq1_p.pos) (Nat.le_mul_of_pos_right _ hq2_p.pos)) (by omega) c3 (139647122 * (q1 + 1) * (q2 + 1)) hcov2 hstep3
  have hstep4 : 7 * q4 + 7 ≤ 139647122 * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have : 139647122 ≤ 139647122 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step4 hP3 hD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) (le_trans (le_trans (Nat.le_mul_of_pos_right _ hq1_p.pos) (Nat.le_mul_of_pos_right _ hq2_p.pos)) (Nat.le_mul_of_pos_right _ hq3_p.pos)) (by omega) c4 (139647122 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 hstep4
  have he_le : e ≤ 139647122 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by gcongr <;> omega
    have hc : 2 * 140004711 ≤ 139647122 * (q4 + 1) := by
      have : 2 * 140004711 ≤ 139647122 * 789 := by decide
      exact le_trans this (Nat.mul_le_mul_left _ (by omega))
    calc e ≤ 2 * m := le_of_lt he_lt
      _ = (2 * 140004711) * (q1 * q2 * q3) := by dsimp [m]; ring
      _ ≤ (139647122 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
      _ = 139647122 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he7 he_le
  refine hn_weird.2 (pseudoperfect_of_excess_subset hn_weird.1 ?_ ht_sum)
  intro x hx
  have hxn := hP4 x (ht_sub hx)
  rw [Nat.mem_properDivisors]
  exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩



end E7_4
namespace M32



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


private def divs4 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 961, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 2883, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 6727, 7161, 8379, 8649, 10241, 10571, 10633, 11319, 12369, 13167, 13671, 16709, 18259, 19437, 19551, 20181, 21483, 28861, 30723, 31713, 31899, 33957, 37107, 45353, 47089, 50127, 54777, 58311, 58653, 60543, 71687, 73997, 86583, 92169, 95139, 95697, 116963, 127813, 136059, 141267, 150381, 164331, 200849, 202027, 215061, 221991, 259749, 317471, 329623, 350889, 383439, 408177, 423801, 517979, 602547, 606081, 645183, 665973, 894691, 952413, 988869, 1052667, 1150317, 1405943, 1553937, 1807641, 1818243, 2222297, 2684073, 2857239, 2966607, 3625853, 4217829, 4661811, 6262837, 6666891, 8052219, 9841601, 10877559, 12653487, 18788511, 20000673, 29524803, 32632677, 56365533, 68891207, 88574409, 206673621]

private def chk4 : Bool :=
  let pref := divs4.take 7
  let rest := divs4.drop 7
  strictlyInc divs4 &&
  divs4.all (fun d => 620020863 % d == 0 && decide (d < 620020863)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs4.sum = 619243137)

private lemma cov4 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 620020863 ∧ d < 620020863) ∧ Covered D 7 619243130 := by
  have hchk : chk4 = true := by decide +kernel
  unfold chk4 at hchk
  set pref := divs4.take 7 with hpref
  set rest := divs4.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs4.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs4 := List.take_append_drop 7 divs4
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs4.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs4.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs4.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma amgm4_sq (a b c d : ℕ) : 256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * (a + b) * (c + d) ≤ ((a + b) + (c + d)) ^ 2 := by
    nlinarith [sq_nonneg (((a : ℤ) + b) - (c + d))]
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

private lemma cop4 {q : ℕ} (hq : q.Prime) (hmin : 789 ≤ q) : Nat.Coprime 620020863 q := by
  have heq : 620020863 = 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc7 : Nat.Coprime (7 ^ 3) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 3
  have hc11 : Nat.Coprime 11 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hc19 : Nat.Coprime 19 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hc31 : Nat.Coprime (31 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  simpa [mul_assoc] using hc3.mul_left (hc7.mul_left (hc11.mul_left (hc19.mul_left hc31)))

private lemma covered_scale_step4 {D P : Finset ℕ} {S : ℕ} {q : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hD : ∀ x ∈ D, x ∣ 620020863 ∧ x < 620020863)
    (hM_dvd : 620020863 ∣ S) (hM_le : 620020863 ≤ S)
    (hq1 : 1 < q) (hcop : q.Coprime S)
    (hi : ℕ) (hcov : Covered P 7 hi) (hstep : 7 * q + 7 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ∧ x < S * q) ∧ Covered P' 7 (hi * (q + 1)) := by
  have hdisj : Disjoint P (P.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
    have hd : q ∣ S := dvd_trans (dvd_mul_right q y) (hS (q * y) hxP).1
    have hq1' : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hd
    have := Nat.dvd_one.mp hq1'; omega
  refine ⟨P ∪ P.image (q * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hyP, rfl⟩
    · exact ⟨dvd_mul_of_dvd_left (hS x hxP).1 q, lt_of_lt_of_le (hS x hxP).2 (Nat.le_mul_of_pos_right S (by omega))⟩
    · refine ⟨(mul_dvd_mul_left q (hS y hyP).1).trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * S := Nat.mul_lt_mul_of_pos_left (hS y hyP).2 (by omega)
        _ = S * q := mul_comm q S
  · have hcov_eq : Covered P 7 hi := hcov
    intro s hs7 hshi
    by_cases hle : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov_eq s hs7 hle
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi ((s - 7) / q)
      let r := s - q * k
      have hq0 : 0 < q := by omega
      have hdiv_mod := Nat.div_add_mod (s - 7) q
      have hmod_lt := Nat.mod_lt (s - 7) hq0
      have hstep_q : q * 7 + 7 ≤ hi + 1 := by linarith
      have hk_lo : 7 ≤ k := by dsimp [k]; apply le_min (by omega); exact (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      have hk_hi : k ≤ hi := min_le_left _ _
      have hqk_le : q * k ≤ s - 7 := (Nat.mul_le_mul_left q (min_le_right _ _)).trans (Nat.mul_div_le (s - 7) q)
      have hqr_eq : q * k + r = s := by dsimp [r]; omega
      have hr_lo : 7 ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : (s - 7) / q ≤ hi
        · rw [min_eq_right hcmp]
          have hmod : (s - 7) - q * ((s - 7) / q) < q := by omega
          have hq_le : q ≤ 7 * q := Nat.le_mul_of_pos_left q (by decide)
          omega
        · rw [min_eq_left (by omega)]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov_eq r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov_eq k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]; omega
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hq0 hab

private lemma contradict_weird4 (q1 q2 q3 q4 : ℕ)
    (hq1_lo : 789 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hn_lt : 620020863 * q1 * q2 * q3 * q4 < 10 ^ 21)
    (hn_weird : (620020863 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (620020863 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  set m := 620020863 * q1 * q2 * q3
  set n := 620020863 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 3258 := by
    by_contra hnot
    have h4911 : 3259 ≤ q4 := by omega
    have hmul : 620020863 * 789 * 791 * 793 * 3259 ≤ 620020863 * q1 * q2 * q3 * q4 := by
      gcongr <;> omega
    have hbig : 10 ^ 21 ≤ 620020863 * 789 * 791 * 793 * 3259 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn_lt
  have hsn : ∑ d ∈ n.divisors, d = 1239264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | exact hq4_p | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 = 1239264000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 1239264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 2), (7, 3), (11, 1), (19, 1), (31, 2), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (p, e) => p ^ e).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 2 * sigmaPE 7 3 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 2 = 1239264000 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hm_pos : 0 < m := by
    dsimp [m]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [show n = m * q4 by dsimp [n, m]]
    exact mem_prop_mul hm_pos (by omega)
  have hsig_m := def_sig hm_pos (hdef _ hm_mem)
  rw [hsdm] at hsig_m
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hn_weird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_lt : e < 2 * m := by
    have h1 : 1239264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have heq_e : 1239264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = 2 * 620020863 * (q1 * q2 * q3 * q4) + e := by
    rw [← hsn]; have : 2 * 620020863 * (q1 * q2 * q3 * q4) = 2 * n := by dsimp [n]; ring
    rw [this]; omega
  have he7 : 7 ≤ e := by
    have h18_sig : 18 ∣ 1239264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
    have h18_2M : 18 ∣ 2 * 620020863 * (q1 * q2 * q3 * q4) :=
      dvd_mul_of_dvd_left (by decide) _
    have he_pos : 0 < e := by omega
    obtain ⟨a, ha⟩ := h18_sig
    obtain ⟨b, hb⟩ := h18_2M
    have hmul_eq : 1239264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = 2 * 620020863 * (q1 * q2 * q3 * q4) + e := by
      have : 1239264000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = ∑ d ∈ n.divisors, d := hsn.symm
      rw [this]; have : 2 * 620020863 * (q1 * q2 * q3 * q4) = 2 * n := by dsimp [n]; ring
      rw [this]; omega
    omega
  obtain ⟨D, hD, hcov0⟩ := cov4
  have c1 : q1.Coprime 620020863 := (cop4 hq1_p hq1_lo).symm
  have c2 : q2.Coprime (620020863 * q1) := (cop4 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
  have c3 : q3.Coprime (620020863 * q1 * q2) := ((cop4 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
  have c4 : q4.Coprime m := by
    dsimp [m]
    exact (((cop4 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step4 hD hD (dvd_refl _) (le_refl _) (by omega) c1 619243130 hcov0 (by omega)
  have hstep2 : 7 * q2 + 7 ≤ 619243130 * (q1 + 1) + 1 := by
    have : 619243130 ≤ 619243130 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step4 hP1 hD (dvd_mul_right _ _) (Nat.le_mul_of_pos_right _ hq1_p.pos) (by omega) c2 (619243130 * (q1 + 1)) hcov1 hstep2
  have hstep3 : 7 * q3 + 7 ≤ 619243130 * (q1 + 1) * (q2 + 1) + 1 := by
    have : 619243130 ≤ 619243130 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step4 hP2 hD (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (le_trans (Nat.le_mul_of_pos_right _ hq1_p.pos) (Nat.le_mul_of_pos_right _ hq2_p.pos)) (by omega) c3 (619243130 * (q1 + 1) * (q2 + 1)) hcov2 hstep3
  have hstep4 : 7 * q4 + 7 ≤ 619243130 * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have : 619243130 ≤ 619243130 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step4 hP3 hD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) (le_trans (le_trans (Nat.le_mul_of_pos_right _ hq1_p.pos) (Nat.le_mul_of_pos_right _ hq2_p.pos)) (Nat.le_mul_of_pos_right _ hq3_p.pos)) (by omega) c4 (619243130 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 hstep4
  have he_le : e ≤ 619243130 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by gcongr <;> omega
    have hc : 2 * 620020863 ≤ 619243130 * (q4 + 1) := by
      have : 2 * 620020863 ≤ 619243130 * 789 := by decide
      exact le_trans this (Nat.mul_le_mul_left _ (by omega))
    calc e ≤ 2 * m := le_of_lt he_lt
      _ = (2 * 620020863) * (q1 * q2 * q3) := by dsimp [m]; ring
      _ ≤ (619243130 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
      _ = 619243130 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he7 he_le
  refine hn_weird.2 (pseudoperfect_of_excess_subset hn_weird.1 ?_ ht_sum)
  intro x hx
  have hxn := hP4 x (ht_sub hx)
  rw [Nat.mem_properDivisors]
  exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩

end M32



namespace M51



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


private def divs4 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 7203, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 16807, 19437, 19551, 21483, 21609, 26411, 28861, 30723, 31899, 33957, 37107, 45353, 45619, 50127, 50421, 58311, 58653, 71687, 74431, 79233, 86583, 92169, 95697, 116963, 136059, 136857, 150381, 151263, 184877, 202027, 215061, 223293, 237699, 259749, 317471, 319333, 350889, 408177, 410571, 501809, 521017, 554631, 606081, 645183, 669879, 818741, 952413, 957999, 1052667, 1414189, 1505427, 1563051, 1663893, 1818243, 2222297, 2456223, 2857239, 2873997, 3512663, 4242567, 4516281, 4689153, 5731187, 6666891, 7368669, 9899323, 10537989, 12727701, 15556079, 17193561, 20000673, 29697969, 31613967, 46668237, 51580683, 89093907, 108892553, 140004711, 326677659]

private def chk4 : Bool :=
  let pref := divs4.take 7
  let rest := divs4.drop 7
  strictlyInc divs4 &&
  divs4.all (fun d => 980032977 % d == 0 && decide (d < 980032977)) &&
  decide (7 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 7 (pref.sum - 7) &&
  checkGreedy 7 pref.sum rest &&
  decide (divs4.sum = 977629743)

private lemma cov4 :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 980032977 ∧ d < 980032977) ∧ Covered D 7 977629736 := by
  have hchk : chk4 = true := by decide +kernel
  unfold chk4 at hchk
  set pref := divs4.take 7 with hpref
  set rest := divs4.drop 7 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : divs4.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = divs4 := List.take_append_drop 7 divs4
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
  have hunion : pref.toFinset ∪ rest.toFinset = divs4.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = divs4.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨divs4.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma amgm4_sq (a b c d : ℕ) : 256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * (a + b) * (c + d) ≤ ((a + b) + (c + d)) ^ 2 := by
    nlinarith [sq_nonneg (((a : ℤ) + b) - (c + d))]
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

private lemma cop4 {q : ℕ} (hq : q.Prime) (hmin : 789 ≤ q) : Nat.Coprime 980032977 q := by
  have heq : 980032977 = 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 1 := by decide
  rw [heq]
  have hc3 : Nat.Coprime (3 ^ 2) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 2
  have hc7 : Nat.Coprime (7 ^ 5) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 5
  have hc11 : Nat.Coprime 11 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hc19 : Nat.Coprime 19 q := (hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
  have hc31 : Nat.Coprime (31 ^ 1) q := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm).pow_left 1
  simpa [mul_assoc] using hc3.mul_left (hc7.mul_left (hc11.mul_left (hc19.mul_left hc31)))

private lemma covered_scale_step4 {D P : Finset ℕ} {S : ℕ} {q : ℕ}
    (hS : ∀ x ∈ P, x ∣ S ∧ x < S)
    (hD : ∀ x ∈ D, x ∣ 980032977 ∧ x < 980032977)
    (hM_dvd : 980032977 ∣ S) (hM_le : 980032977 ≤ S)
    (hq1 : 1 < q) (hcop : q.Coprime S)
    (hi : ℕ) (hcov : Covered P 7 hi) (hstep : 7 * q + 7 ≤ hi + 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ S * q ∧ x < S * q) ∧ Covered P' 7 (hi * (q + 1)) := by
  have hdisj : Disjoint P (P.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
    have hd : q ∣ S := dvd_trans (dvd_mul_right q y) (hS (q * y) hxP).1
    have hq1' : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hd
    have := Nat.dvd_one.mp hq1'; omega
  refine ⟨P ∪ P.image (q * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hyP, rfl⟩
    · exact ⟨dvd_mul_of_dvd_left (hS x hxP).1 q, lt_of_lt_of_le (hS x hxP).2 (Nat.le_mul_of_pos_right S (by omega))⟩
    · refine ⟨(mul_dvd_mul_left q (hS y hyP).1).trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * S := Nat.mul_lt_mul_of_pos_left (hS y hyP).2 (by omega)
        _ = S * q := mul_comm q S
  · have hcov_eq : Covered P 7 hi := hcov
    intro s hs7 hshi
    by_cases hle : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov_eq s hs7 hle
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi ((s - 7) / q)
      let r := s - q * k
      have hq0 : 0 < q := by omega
      have hdiv_mod := Nat.div_add_mod (s - 7) q
      have hmod_lt := Nat.mod_lt (s - 7) hq0
      have hstep_q : q * 7 + 7 ≤ hi + 1 := by linarith
      have hk_lo : 7 ≤ k := by dsimp [k]; apply le_min (by omega); exact (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      have hk_hi : k ≤ hi := min_le_left _ _
      have hqk_le : q * k ≤ s - 7 := (Nat.mul_le_mul_left q (min_le_right _ _)).trans (Nat.mul_div_le (s - 7) q)
      have hqr_eq : q * k + r = s := by dsimp [r]; omega
      have hr_lo : 7 ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : (s - 7) / q ≤ hi
        · rw [min_eq_right hcmp]
          have hmod : (s - 7) - q * ((s - 7) / q) < q := by omega
          have hq_le : q ≤ 7 * q := Nat.le_mul_of_pos_left q (by decide)
          omega
        · rw [min_eq_left (by omega)]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov_eq r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov_eq k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]; omega
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hq0 hab

private lemma contradict_weird4 (q1 q2 q3 q4 : ℕ)
    (hq1_lo : 789 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hn_lt : 980032977 * q1 * q2 * q3 * q4 < 10 ^ 21)
    (hn_weird : (980032977 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (980032977 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  set m := 980032977 * q1 * q2 * q3
  set n := 980032977 * q1 * q2 * q3 * q4
  have hq4_le : q4 ≤ 2061 := by
    by_contra hnot
    have h4911 : 2062 ≤ q4 := by omega
    have hmul : 980032977 * 789 * 791 * 793 * 2062 ≤ 980032977 * q1 * q2 * q3 * q4 := by
      gcongr <;> omega
    have hbig : 10 ^ 21 ≤ 980032977 * 789 * 791 * 793 * 2062 := by decide
    exact not_lt_of_ge (le_trans hbig hmul) hn_lt
  have hsn : ∑ d ∈ n.divisors, d = 1957662720 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    let ln : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (q1, 1), (q2, 1), (q3, 1), (q4, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n]; ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | exact hq4_p | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 = 1957662720 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3, hs1 q4]; ring
  have hsdm : ∑ d ∈ m.divisors, d = 1957662720 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let lm : List (ℕ × ℕ) := [(3, 2), (7, 5), (11, 1), (19, 1), (31, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (lm.map fun (p, e) => p ^ e).prod = m := by
      simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]; ring
    have hpr : ∀ x ∈ lm, x.1.Prime := by
      simp only [lm, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1_p | exact hq2_p | exact hq3_p | norm_num
    have hpw : lm.Pairwise (fun x y => x.1 < y.1) := by simp [lm]; omega
    have heq := sum_divisors_eq_prod_sigmaPE lm hpr hpw
    rw [hprod] at heq; rw [heq]
    simp only [lm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hbase : sigmaPE 3 2 * sigmaPE 7 5 * sigmaPE 11 1 * sigmaPE 19 1 * sigmaPE 31 1 = 1957662720 := by decide
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    rw [← hbase, hs1 q1, hs1 q2, hs1 q3]; ring
  have hm_pos : 0 < m := by
    dsimp [m]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [show n = m * q4 by dsimp [n, m]]
    exact mem_prop_mul hm_pos (by omega)
  have hsig_m := def_sig hm_pos (hdef _ hm_mem)
  rw [hsdm] at hsig_m
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hn_weird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_lt : e < 2 * m := by
    have h1 : 1957662720 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) < (2 * m) * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_m (by omega)
    have h2 : (2 * m) * (q4 + 1) = 2 * n + 2 * m := by dsimp [n, m]; ring
    omega
  have heq_e : 1957662720 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = 2 * 980032977 * (q1 * q2 * q3 * q4) + e := by
    rw [← hsn]; have : 2 * 980032977 * (q1 * q2 * q3 * q4) = 2 * n := by dsimp [n]; ring
    rw [this]; omega
  have he7 : 7 ≤ e := by
    have h18_sig : 18 ∣ 1957662720 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
    have h18_2M : 18 ∣ 2 * 980032977 * (q1 * q2 * q3 * q4) :=
      dvd_mul_of_dvd_left (by decide) _
    have he_pos : 0 < e := by omega
    obtain ⟨a, ha⟩ := h18_sig
    obtain ⟨b, hb⟩ := h18_2M
    have hmul_eq : 1957662720 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = 2 * 980032977 * (q1 * q2 * q3 * q4) + e := by
      have : 1957662720 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) = ∑ d ∈ n.divisors, d := hsn.symm
      rw [this]; have : 2 * 980032977 * (q1 * q2 * q3 * q4) = 2 * n := by dsimp [n]; ring
      rw [this]; omega
    omega
  obtain ⟨D, hD, hcov0⟩ := cov4
  have c1 : q1.Coprime 980032977 := (cop4 hq1_p hq1_lo).symm
  have c2 : q2.Coprime (980032977 * q1) := (cop4 hq2_p (by omega)).symm.mul_right (hq2_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))
  have c3 : q3.Coprime (980032977 * q1 * q2) := ((cop4 hq3_p (by omega)).symm.mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq3_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))
  have c4 : q4.Coprime m := by
    dsimp [m]
    exact (((cop4 hq4_p (by omega)).symm.mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq1_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq2_p.pos hd) (by omega))).mul_right (hq4_p.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hq3_p.pos hd) (by omega))
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step4 hD hD (dvd_refl _) (le_refl _) (by omega) c1 977629736 hcov0 (by omega)
  have hstep2 : 7 * q2 + 7 ≤ 977629736 * (q1 + 1) + 1 := by
    have : 977629736 ≤ 977629736 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step4 hP1 hD (dvd_mul_right _ _) (Nat.le_mul_of_pos_right _ hq1_p.pos) (by omega) c2 (977629736 * (q1 + 1)) hcov1 hstep2
  have hstep3 : 7 * q3 + 7 ≤ 977629736 * (q1 + 1) * (q2 + 1) + 1 := by
    have : 977629736 ≤ 977629736 * (q1 + 1) * (q2 + 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step4 hP2 hD (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (le_trans (Nat.le_mul_of_pos_right _ hq1_p.pos) (Nat.le_mul_of_pos_right _ hq2_p.pos)) (by omega) c3 (977629736 * (q1 + 1) * (q2 + 1)) hcov2 hstep3
  have hstep4 : 7 * q4 + 7 ≤ 977629736 * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have : 977629736 ≤ 977629736 * (q1 + 1) * (q2 + 1) * (q3 + 1) := le_trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step4 hP3 hD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) (le_trans (le_trans (Nat.le_mul_of_pos_right _ hq1_p.pos) (Nat.le_mul_of_pos_right _ hq2_p.pos)) (Nat.le_mul_of_pos_right _ hq3_p.pos)) (by omega) c4 (977629736 * (q1 + 1) * (q2 + 1) * (q3 + 1)) hcov3 hstep4
  have he_le : e ≤ 977629736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have hq : q1 * q2 * q3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by gcongr <;> omega
    have hc : 2 * 980032977 ≤ 977629736 * (q4 + 1) := by
      have : 2 * 980032977 ≤ 977629736 * 789 := by decide
      exact le_trans this (Nat.mul_le_mul_left _ (by omega))
    calc e ≤ 2 * m := le_of_lt he_lt
      _ = (2 * 980032977) * (q1 * q2 * q3) := by dsimp [m]; ring
      _ ≤ (977629736 * (q4 + 1)) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul hc hq
      _ = 977629736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov4 e he7 he_le
  refine hn_weird.2 (pseudoperfect_of_excess_subset hn_weird.1 ?_ ht_sum)
  intro x hx
  have hxn := hP4 x (ht_sub hx)
  rw [Nat.mem_properDivisors]
  exact ⟨by simpa [n, m, mul_assoc] using hxn.1, by simpa [n, m, mul_assoc] using hxn.2⟩

end M51

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1.H1]
  intro ⟨_, _, _, _, _, _, _, h1131⟩ xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hpw1, hpw2⟩ hn_lt hn_weird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3s⟩, _, h0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e7⟩, _, h1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e11⟩, _, h2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e19⟩, _, h3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, e31⟩, _, h4, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  obtain ⟨hp0_p, hp0, _, ha0b⟩ := h0
  obtain ⟨hp1_p, hp1, ha1_ge, _⟩ := h1
  obtain ⟨hp2_p, hp2, _, ha2b⟩ := h2
  obtain ⟨hp3_p, hp3, _, ha3b⟩ := h3
  obtain ⟨hp4_p, hp4, ha4_ge, _⟩ := h4
  have ha0 : e3s = 2 := (ha0b rfl).symm
  have ha2 : e11 = 1 := (ha2b rfl).symm
  have ha3 : e19 = 1 := (ha3b rfl).symm
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp at hys_len; done)
  dsimp [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_lo, hq1_2, hq1_p, ho1, he1, hq2_lo, hq2_2, hq2_p, ho2, he2,
    hq3_lo, hq3_2, hq3_p, ho3, he3, hq4_lo, hq4_2, hq4_p, ho4, he4, _⟩
  by_cases huse : e31 = 1 ∧ 1131 ≤ q1
  · exact h1131 _ _ ⟨List.Forall₂.cons ⟨hp0_p, hp0, by omega, ha0b⟩
      (List.Forall₂.cons ⟨hp1_p, hp1, ha1_ge, by simp⟩
        (List.Forall₂.cons ⟨hp2_p, hp2, by omega, ha2b⟩
          (List.Forall₂.cons ⟨hp3_p, hp3, by omega, ha3b⟩
            (List.Forall₂.cons ⟨hp4_p, hp4, by omega, fun _ => huse.1.symm⟩ List.Forall₂.nil)))),
      by
        dsimp [List.foldr]
        exact ⟨huse.2, hq1_2, hq1_p, ho1, he1, hq2_lo, hq2_2, hq2_p, ho2, he2,
          hq3_lo, hq3_2, hq3_p, ho3, he3, hq4_lo, hq4_2, hq4_p, ho4, he4, trivial⟩,
      by simp⟩ ⟨hpw1, hpw2⟩ hn_lt hn_weird hdef
  · dsimp only at hp0 hp1 hp2 hp3 hp4
    subst ha0 ha2 ha3
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at hn_lt hn_weird hdef
    rw [← hp0, ← hp1, ← hp2, ← hp3, ← hp4] at hn_lt hn_weird hdef
    have hnorm : ∀ e7 e31, (3 ^ 2 * (7 ^ e7 * (11 ^ 1 * (19 ^ 1 * (31 ^ e31 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)))))))) =
        3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := fun _ _ => by ring
    rw [hnorm] at hn_lt hn_weird hdef
    have h7_ge : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) ha1_ge
    have h31_ge : 31 ^ 1 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) ha4_ge
    have hq2m : 791 ≤ q2 := by omega
    have hq3m : 793 ≤ q3 := by omega
    have hq4m : 795 ≤ q4 := by omega
    have g1 : 789 ≤ q1 ^ e1 := le_trans hq1_lo (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he1))
    have g2 : 791 ≤ q2 ^ e2 := le_trans hq2m (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he2))
    have g3 : 793 ≤ q3 ^ e3 := le_trans hq3m (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he3))
    have g4 : 795 ≤ q4 ^ e4 := le_trans hq4m (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he4))
    have he1_eq : e1 = 1 := by
      by_contra hnot
      have hsq : 789 ^ 2 ≤ q1 ^ e1 := le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hm : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 ^ 2 * 791 * 793 * 795 ≤ 3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 ^ 2 * 791 * 793 * 795 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt
    have he2_eq : e2 = 1 := by
      by_contra hnot
      have hsq : 791 ^ 2 ≤ q2 ^ e2 := le_trans (Nat.pow_le_pow_left hq2m 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hm : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 * 791 ^ 2 * 793 * 795 ≤ 3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 * 791 ^ 2 * 793 * 795 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt
    have he3_eq : e3 = 1 := by
      by_contra hnot
      have hsq : 793 ^ 2 ≤ q3 ^ e3 := le_trans (Nat.pow_le_pow_left hq3m 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hm : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 * 791 * 793 ^ 2 * 795 ≤ 3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 * 791 * 793 ^ 2 * 795 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt
    have he4_eq : e4 = 1 := by
      by_contra hnot
      have hsq : 795 ^ 2 ≤ q4 ^ e4 := le_trans (Nat.pow_le_pow_left hq4m 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hm : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 * 791 * 793 * 795 ^ 2 ≤ 3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 789 * 791 * 793 * 795 ^ 2 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt
    subst he1_eq he2_eq he3_eq he4_eq
    simp only [pow_one] at hn_lt hn_weird hdef
    have he7_le : e7 ≤ 5 := by
      by_contra hnot
      have h6 : 7 ^ 6 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 789 * 791 * 793 * 795 ≤ 3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * q1 * q2 * q3 * q4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 789 * 791 * 793 * 795 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt
    have he31_le : e31 ≤ 2 := by
      by_contra hnot
      have h3 : 31 ^ 3 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 789 * 791 * 793 * 795 ≤ 3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * q1 * q2 * q3 * q4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 789 * 791 * 793 * 795 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt
    interval_cases e7 <;> interval_cases e31
    · rw [show 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 = 20000673 by decide] at hn_lt hn_weird hdef
      exact contradict_weird q1 q2 q3 q4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p hn_lt hn_weird hdef
    · rw [show 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 = 620020863 by decide] at hn_lt hn_weird hdef
      exact M32.contradict_weird4 q1 q2 q3 q4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p hn_lt hn_weird hdef
    · rw [show 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 1 = 140004711 by decide] at hn_lt hn_weird hdef
      exact E7_4.contradict_weird4 q1 q2 q3 q4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p hn_lt hn_weird hdef
    · have hm : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 789 * 791 * 793 * 795 ≤ 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * q1 * q2 * q3 * q4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 789 * 791 * 793 * 795 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt
    · rw [show 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 1 = 980032977 by decide] at hn_lt hn_weird hdef
      exact M51.contradict_weird4 q1 q2 q3 q4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p hn_lt hn_weird hdef
    · have hm : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 789 * 791 * 793 * 795 ≤ 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * q1 * q2 * q3 * q4 := by gcongr
      have hb : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 789 * 791 * 793 * 795 := by decide
      exact not_lt_of_ge (le_trans hb hm) hn_lt

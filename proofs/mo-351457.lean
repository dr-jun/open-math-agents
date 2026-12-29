import OMAStatements.S_mo_351457

namespace OMA.P_mo_351457

open OMA.S_mo_351457

private def twoSumIcc (k r : ℕ) : ℕ := (r - k + 1) * (k + r)

private lemma two_mul_sum_Icc (k r : ℕ) (hkr : k ≤ r) :
    2 * ∑ j ∈ Finset.Icc k r, j = twoSumIcc k r := by
  induction r with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; simp [twoSumIcc]
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; simp [twoSumIcc]; ring
    · have hkm : k ≤ m := by omega
      have hs : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), mul_add, ih hkm]
      simp only [twoSumIcc]
      zify [hkm, show k ≤ m + 1 by omega]
      ring

private def sumQ2Aux (n k fuel acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if k = 0 ∨ n < k then acc
    else
      let q := n / k
      let r := n / q
      sumQ2Aux n (r + 1) fuel' (acc + q * twoSumIcc k r)

private lemma sumQ2Aux_spec (n : ℕ) : ∀ (fuel k acc : ℕ), 1 ≤ k → n + 1 - k ≤ fuel →
    sumQ2Aux n k fuel acc = acc + 2 * ∑ j ∈ Finset.Icc k n, j * (n / j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc _ hfuel
    have hem : Finset.Icc k n = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [sumQ2Aux, hem]
  | succ f ih =>
    intro k acc hk hfuel
    by_cases hgt : n < k
    · have hem : Finset.Icc k n = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [sumQ2Aux, hgt]
    · have hkn : k ≤ n := by omega
      have hqpos : 0 < n / k := Nat.div_pos hkn hk
      set q := n / k
      set r := n / q
      have hkr : k ≤ r := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm]; exact Nat.div_mul_le_self n k)
      have hrn : r ≤ n := Nat.div_le_self n q
      have hdiv_const : ∀ j ∈ Finset.Icc k r, n / j = q := by
        intro j hj
        obtain ⟨hjk, hjr⟩ := Finset.mem_Icc.mp hj
        have h1 : q ≤ n / j := by
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          have := (Nat.le_div_iff_mul_le hqpos).mp hjr
          linarith
        have h2 : n / j ≤ q := Nat.div_le_div_left hjk (by omega)
        exact le_antisymm h2 h1
      have hsplit : Finset.Icc k n = Finset.Icc k r ∪ Finset.Icc (r + 1) n := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc k r) (Finset.Icc (r + 1) n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      have hblk : 2 * ∑ j ∈ Finset.Icc k r, j * (n / j) = q * twoSumIcc k r := by
        rw [Finset.sum_congr rfl (fun j hj => by rw [hdiv_const j hj]),
            ← Finset.sum_mul, mul_comm _ q, mul_left_comm, two_mul_sum_Icc k r hkr]
      rw [show sumQ2Aux n k (f + 1) acc = sumQ2Aux n (r + 1) f (acc + q * twoSumIcc k r) by
            simp [sumQ2Aux, show k ≠ 0 by omega, hgt, q, r]]
      rw [ih (r + 1) _ (by omega) (by omega), hsplit, Finset.sum_union hdisj, mul_add, hblk]
      omega

private lemma two_mul_S_eq (n : ℕ) :
    2 * S n + sumQ2Aux n 1 n 0 = 2 * n * n := by
  have hspec := sumQ2Aux_spec n n 1 0 (by omega) (by omega)
  rw [zero_add] at hspec
  rw [hspec, S]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (n % k + k * (n / k)) = ∑ _k ∈ Finset.Icc 1 n, n := by
    apply Finset.sum_congr rfl
    intro k _
    have := Nat.div_add_mod' n k; linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc] at hsum
  simp only [Nat.add_sub_cancel, smul_eq_mul] at hsum
  rw [show 2 * n * n = 2 * (n * n) by ring]
  omega

private lemma dvd_S_iff_dvd_sumQ2 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    p ∣ S p ↔ sumQ2Aux p 1 p 0 % p = 0 := by
  have heq := two_mul_S_eq p
  have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd =>
    hodd ((Nat.prime_two.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  constructor
  · intro hd
    have h2S : p ∣ 2 * S p := dvd_mul_of_dvd_right hd 2
    have h2p : p ∣ 2 * p * p := ⟨2 * p, by ring⟩
    have hq : p ∣ sumQ2Aux p 1 p 0 := (Nat.dvd_add_right h2S).mp (by rwa [heq])
    exact Nat.mod_eq_zero_of_dvd hq
  · intro hm
    have hq : p ∣ sumQ2Aux p 1 p 0 := Nat.dvd_of_mod_eq_zero hm
    have h2p : p ∣ 2 * p * p := ⟨2 * p, by ring⟩
    have h2S : p ∣ 2 * S p := (Nat.dvd_add_left hq).mp (by rwa [heq])
    exact hcop.dvd_of_dvd_mul_left h2S

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def checkCand (p : ℕ) : Bool :=
  if p < 2 then true
  else if smallPrimes.any (fun d => p != d && p % d == 0) then true
  else if p == 2 || p == 11 || p == 17 || p == 2161 then true
  else sumQ2Aux p 1 p 0 % p != 0

set_option maxRecDepth 20000 in
private lemma chk0 : (List.range' 0 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk1 : (List.range' 200 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk2 : (List.range' 400 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk3 : (List.range' 600 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk4 : (List.range' 800 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk5 : (List.range' 1000 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk6 : (List.range' 1200 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk7 : (List.range' 1400 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk8 : (List.range' 1600 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk9 : (List.range' 1800 200).all checkCand = true := by decide
set_option maxRecDepth 20000 in
private lemma chk10 : (List.range' 2000 162).all checkCand = true := by decide

private lemma all_checkCand (p : ℕ) (hp : p ≤ 2161) : checkCand p = true := by
  by_cases h0 : p < 200
  · exact List.all_eq_true.mp chk0 p (List.mem_range'.mpr ⟨p, by omega, by omega⟩)
  by_cases h1 : p < 400
  · exact List.all_eq_true.mp chk1 p (List.mem_range'.mpr ⟨p - 200, by omega, by omega⟩)
  by_cases h2 : p < 600
  · exact List.all_eq_true.mp chk2 p (List.mem_range'.mpr ⟨p - 400, by omega, by omega⟩)
  by_cases h3 : p < 800
  · exact List.all_eq_true.mp chk3 p (List.mem_range'.mpr ⟨p - 600, by omega, by omega⟩)
  by_cases h4 : p < 1000
  · exact List.all_eq_true.mp chk4 p (List.mem_range'.mpr ⟨p - 800, by omega, by omega⟩)
  by_cases h5 : p < 1200
  · exact List.all_eq_true.mp chk5 p (List.mem_range'.mpr ⟨p - 1000, by omega, by omega⟩)
  by_cases h6 : p < 1400
  · exact List.all_eq_true.mp chk6 p (List.mem_range'.mpr ⟨p - 1200, by omega, by omega⟩)
  by_cases h7 : p < 1600
  · exact List.all_eq_true.mp chk7 p (List.mem_range'.mpr ⟨p - 1400, by omega, by omega⟩)
  by_cases h8 : p < 1800
  · exact List.all_eq_true.mp chk8 p (List.mem_range'.mpr ⟨p - 1600, by omega, by omega⟩)
  by_cases h9 : p < 2000
  · exact List.all_eq_true.mp chk9 p (List.mem_range'.mpr ⟨p - 1800, by omega, by omega⟩)
  · exact List.all_eq_true.mp chk10 p (List.mem_range'.mpr ⟨p - 2000, by omega, by omega⟩)

private lemma proof : ∀ p ≤ 2161,
    (p.Prime ∧ 1 < Nat.gcd p (S p)) ↔ p ∈ ({2, 11, 17, 2161} : Finset ℕ) := by
  intro p hp
  constructor
  · rintro ⟨hprime, hgcd⟩
    have hpdvd : p ∣ S p := by
      have hg1 : Nat.gcd p (S p) ∣ p := Nat.gcd_dvd_left _ _
      have hgp : Nat.gcd p (S p) = p :=
        (hprime.eq_one_or_self_of_dvd _ hg1).resolve_left (by omega)
      calc p = Nat.gcd p (S p) := hgp.symm
        _ ∣ S p := Nat.gcd_dvd_right _ _
    by_cases heq2 : p = 2
    · subst heq2; simp
    by_cases heq11 : p = 11
    · subst heq11; simp
    by_cases heq17 : p = 17
    · subst heq17; simp
    by_cases heq2161 : p = 2161
    · subst heq2161; simp
    exfalso
    have hcc := all_checkCand p hp
    have hnot_small : smallPrimes.any (fun d => p != d && p % d == 0) = false := by
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨d, hd, hcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      have hd2 : 2 ≤ d := by
        simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hcond.2
      rcases hprime.eq_one_or_self_of_dvd d hdvd with h1 | hs
      · omega
      · exact hcond.1 hs.symm
    have hmod0 : sumQ2Aux p 1 p 0 % p = 0 := (dvd_S_iff_dvd_sumQ2 p hprime heq2).mp hpdvd
    have hge2 : ¬ p < 2 := by have := hprime.two_le; omega
    simp [checkCand, hge2, hnot_small, heq2, heq11, heq17, heq2161, hmod0] at hcc
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have hm : sumQ2Aux 2 1 2 0 = 8 := by decide
      have he := two_mul_S_eq 2
      have hS0 : S 2 = 0 := by omega
      rw [hS0]; norm_num
    · refine ⟨by norm_num, ?_⟩
      have hp11 : Nat.Prime 11 := by norm_num
      have hq : sumQ2Aux 11 1 11 0 % 11 = 0 := by decide
      have hd : 11 ∣ S 11 := (dvd_S_iff_dvd_sumQ2 11 hp11 (by omega)).mpr hq
      rw [Nat.gcd_eq_left hd]; omega
    · refine ⟨by norm_num, ?_⟩
      have hp17 : Nat.Prime 17 := by norm_num
      have hq : sumQ2Aux 17 1 17 0 % 17 = 0 := by decide
      have hd : 17 ∣ S 17 := (dvd_S_iff_dvd_sumQ2 17 hp17 (by omega)).mpr hq
      rw [Nat.gcd_eq_left hd]; omega
    · refine ⟨by norm_num, ?_⟩
      have hp2161 : Nat.Prime 2161 := by norm_num
      have hq : sumQ2Aux 2161 1 2161 0 % 2161 = 0 := by decide
      have hd : 2161 ∣ S 2161 := (dvd_S_iff_dvd_sumQ2 2161 hp2161 (by omega)).mpr hq
      rw [Nat.gcd_eq_left hd]; omega

end OMA.P_mo_351457

theorem OMA.solution : type_of% @OMA.S_mo_351457.main :=
  OMA.P_mo_351457.proof

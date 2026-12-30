import OMAStatements.S_mo_210286_c2
import Mathlib

namespace OMA.Proof_mo_210286_c2

open OMA.S_mo_210286_c2

private lemma fib_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.fib n := by
  exact Nat.fib_pos.mpr hn

private lemma fib_dvd_iff {d m n : ℕ} (hm : 0 < m) (_hn : 0 < n)
    (hmin : ∀ k < m, 0 < k → ¬ d ∣ Nat.fib k) (hd : d ∣ Nat.fib m) :
    d ∣ Nat.fib n ↔ m ∣ n := by
  constructor
  · intro hdn
    have hgcd : d ∣ Nat.fib (Nat.gcd m n) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hd hdn
    have hle : Nat.gcd m n ≤ m := Nat.gcd_le_left n hm
    have hge : m ≤ Nat.gcd m n := by
      by_contra hlt
      exact hmin _ (lt_of_not_ge hlt) (Nat.gcd_pos_of_pos_left n hm) hgcd
    have heq : Nat.gcd m n = m := le_antisymm hle hge
    exact heq ▸ Nat.gcd_dvd_right m n
  · intro hmn
    exact dvd_trans hd (Nat.fib_dvd _ _ hmn)

private lemma exists_unique_rank {d n : ℕ} (hn : 0 < n) (hd : d ∣ Nat.fib n) :
    ∃! m : ℕ, m ∈ n.divisors ∧ HasRank d m := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ d ∣ Nat.fib m := ⟨n, hn, hd⟩
  let m0 := Nat.find hex
  have hm0 : 0 < m0 ∧ d ∣ Nat.fib m0 := Nat.find_spec hex
  have hmin : ∀ k < m0, 0 < k → ¬ d ∣ Nat.fib k := fun k hk hkpos hdk =>
    Nat.find_min hex hk ⟨hkpos, hdk⟩
  have hr0 : HasRank d m0 := ⟨hm0.1, hm0.2, hmin⟩
  have hdiv0 : m0 ∣ n := (fib_dvd_iff hm0.1 hn hmin hm0.2).mp hd
  refine ⟨m0, ⟨Nat.mem_divisors.mpr ⟨hdiv0, hn.ne'⟩, hr0⟩, ?_⟩
  rintro m ⟨_, hm_pos, hm_dvd, hm_min⟩
  have hle : m ≤ m0 := by
    by_contra hgt
    exact hm_min m0 (lt_of_not_ge hgt) hm0.1 hm0.2
  have hge : m0 ≤ m := by
    by_contra hlt
    exact hmin m (lt_of_not_ge hlt) hm_pos hm_dvd
  exact le_antisymm hle hge

private lemma sum_contract_divisors (g : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ n.divisors, contract g m = ∑ d ∈ (Nat.fib n).divisors, g d := by
  classical
  have hfn_pos : 0 < Nat.fib n := fib_pos_of_pos hn
  have hpart : ∀ m ∈ n.divisors,
      (Nat.fib m).divisors.filter (fun d => HasRank d m) =
        (Nat.fib n).divisors.filter (fun d => HasRank d m) := by
    intro m hm
    have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hn
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdfm, _⟩, hr⟩
      exact ⟨⟨dvd_trans hdfm (Nat.fib_dvd _ _ hm_dvd), hfn_pos.ne'⟩, hr⟩
    · rintro ⟨⟨_, _⟩, hr⟩
      exact ⟨⟨hr.2.1, (fib_pos_of_pos hm_pos).ne'⟩, hr⟩
  calc ∑ m ∈ n.divisors, contract g m
      = ∑ m ∈ n.divisors, ∑ d ∈ (Nat.fib n).divisors.filter (fun d => HasRank d m), g d := by
          refine Finset.sum_congr rfl fun m hm => ?_
          unfold contract
          rw [hpart m hm]
    _ = ∑ m ∈ n.divisors, ∑ d ∈ (Nat.fib n).divisors, if HasRank d m then g d else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ d ∈ (Nat.fib n).divisors, ∑ m ∈ n.divisors, if HasRank d m then g d else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ (Nat.fib n).divisors, g d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨m0, ⟨hm0_mem, hm0_rank⟩, hm0_uniq⟩ :=
            exists_unique_rank hn (Nat.mem_divisors.mp hd).1
          rw [Finset.sum_eq_single m0]
          · simp [hm0_rank]
          · intro m hm hne
            have hnr : ¬ HasRank d m := fun hr => hne (hm0_uniq m ⟨hm, hr⟩)
            simp [hnr]
          · intro h; exact (h hm0_mem).elim

private lemma eq_of_sum_divisors_eq {g h : ℕ → ℤ}
    (heq : ∀ n : ℕ, 0 < n → ∑ m ∈ n.divisors, g m = ∑ m ∈ n.divisors, h m) :
    ∀ n : ℕ, 0 < n → g n = h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hsum := heq n hn
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hsum
    have hrest : ∑ m ∈ n.divisors.erase n, g m = ∑ m ∈ n.divisors.erase n, h m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ n := (Finset.mem_erase.mp hm).1
      have hdvd : m ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hm).2).1
      have hlt : m < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne
      have hpos : 0 < m := Nat.pos_of_dvd_of_pos hdvd hn
      exact ih m hlt hpos
    linarith

private lemma sum_moebius_divisors (N : ℕ) (_hN : 0 < N) :
    ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) = if N = 1 then 1 else 0 := by
  have hm := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) N
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hm
  rw [hm, ArithmeticFunction.one_apply]

private lemma sum_moebius_div_divisors (k N : ℕ) (hk : 0 < k) (hN : 0 < N) :
    ∑ d ∈ N.divisors, (if k ∣ d then (ArithmeticFunction.moebius (d / k) : ℤ) else 0) =
      if N = k then 1 else 0 := by
  by_cases hkn : k ∣ N
  · obtain ⟨q, rfl⟩ := hkn
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      simp [this] at hN
    have hsum : ∑ d ∈ (k * q).divisors, (if k ∣ d then (ArithmeticFunction.moebius (d / k) : ℤ) else 0) =
        ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => d / k) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        obtain ⟨⟨hdvd, _⟩, hkd⟩ := hd
        refine ⟨?_, hq_pos.ne'⟩
        obtain ⟨t, ht⟩ := hdvd
        obtain ⟨s, hs⟩ := hkd
        rw [hs, Nat.mul_div_cancel_left _ hk]
        have : k * q = k * (s * t) := by rw [ht, hs]; ring
        exact ⟨t, Nat.eq_of_mul_eq_mul_left hk this⟩
      · intro a ha b hb hab
        simp only [Finset.mem_filter] at ha hb
        have h1 := Nat.mul_div_cancel' ha.2
        have h2 := Nat.mul_div_cancel' hb.2
        rw [← h1, hab, h2]
      · intro e he
        simp only [Nat.mem_divisors] at he
        refine ⟨k * e, ?_, Nat.mul_div_cancel_left e hk⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_dvd_mul_left k he.1, hN.ne'⟩, dvd_mul_right k e⟩
      · intro d _; rfl
    rw [hsum, sum_moebius_divisors q hq_pos]
    by_cases hq1 : q = 1
    · simp [hq1]
    · have hne : k * q ≠ k := by
        intro h
        exact hq1 (Nat.eq_of_mul_eq_mul_left hk (by simpa using h))
      simp [hq1, hne]
  · have hzero : ∑ d ∈ N.divisors, (if k ∣ d then (ArithmeticFunction.moebius (d / k) : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hnd : ¬ k ∣ d := fun hkd => hkn (dvd_trans hkd (Nat.mem_divisors.mp hd).1)
      simp [hnd]
    rw [hzero]
    have hne : N ≠ k := fun h => hkn (h ▸ dvd_rfl)
    simp [hne]

private def c1 (n : ℕ) : ℤ :=
  ArithmeticFunction.moebius n + if 2 ∣ n then ArithmeticFunction.moebius (n / 2) else 0

private def c2 (n : ℕ) : ℤ :=
  c1 n + if 3 ∣ n then ArithmeticFunction.moebius (n / 3) else 0

private def c3 (n : ℕ) : ℤ :=
  c2 n + if 4 ∣ n then ArithmeticFunction.moebius (n / 4) else 0

private lemma fib_eq_one_iff {n : ℕ} (hn : 0 < n) : Nat.fib n = 1 ↔ n = 1 ∨ n = 2 := by
  constructor
  · intro h
    match n with
    | 1 => left; rfl
    | 2 => right; rfl
    | 3 => simp [Nat.fib] at h
    | m + 4 =>
      have hge : Nat.fib 3 ≤ Nat.fib (m + 4) := Nat.fib_mono (by omega)
      have h3 : Nat.fib 3 = 2 := by decide
      omega
  · rintro (rfl | rfl) <;> decide

private lemma fib_eq_two_iff {n : ℕ} (hn : 0 < n) : Nat.fib n = 2 ↔ n = 3 := by
  constructor
  · intro h
    match n with
    | 1 => simp at h
    | 2 => simp at h
    | 3 => rfl
    | m + 4 =>
      have hge : Nat.fib 4 ≤ Nat.fib (m + 4) := Nat.fib_mono (by omega)
      have h4 : Nat.fib 4 = 3 := by decide
      omega
  · rintro rfl; decide

private lemma fib_eq_three_iff {n : ℕ} (hn : 0 < n) : Nat.fib n = 3 ↔ n = 4 := by
  constructor
  · intro h
    match n with
    | 1 => simp at h
    | 2 => simp at h
    | 3 => simp [show Nat.fib 3 = 2 by decide] at h
    | 4 => rfl
    | m + 5 =>
      have hge : Nat.fib 5 ≤ Nat.fib (m + 5) := Nat.fib_mono (by omega)
      have h5 : Nat.fib 5 = 5 := by decide
      omega
  · rintro rfl; decide

private lemma fib_ne_four {n : ℕ} : Nat.fib n ≠ 4 := by
  intro h
  match n with
  | 0 => simp at h
  | 1 => simp at h
  | 2 => simp at h
  | 3 => simp [show Nat.fib 3 = 2 by decide] at h
  | 4 => simp [show Nat.fib 4 = 3 by decide] at h
  | m + 5 =>
    have hge : Nat.fib 5 ≤ Nat.fib (m + 5) := Nat.fib_mono (by omega)
    have h5 : Nat.fib 5 = 5 := by decide
    omega

private lemma sum_c1_eq {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.divisors, c1 d = if N = 1 ∨ N = 2 then 1 else 0 := by
  simp only [c1, Finset.sum_add_distrib]
  rw [sum_moebius_divisors N hN, sum_moebius_div_divisors 2 N (by norm_num) hN]
  by_cases h1 : N = 1 <;> by_cases h2 : N = 2 <;> simp_all

private lemma sum_c2_eq {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.divisors, c2 d = if N = 1 ∨ N = 2 ∨ N = 3 then 1 else 0 := by
  simp only [c2, Finset.sum_add_distrib]
  rw [sum_c1_eq hN, sum_moebius_div_divisors 3 N (by norm_num) hN]
  by_cases h1 : N = 1 <;> by_cases h2 : N = 2 <;> by_cases h3 : N = 3 <;> simp_all

private lemma sum_c3_eq {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.divisors, c3 d = if N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 then 1 else 0 := by
  simp only [c3, Finset.sum_add_distrib]
  rw [sum_c2_eq hN, sum_moebius_div_divisors 4 N (by norm_num) hN]
  by_cases h1 : N = 1 <;> by_cases h2 : N = 2 <;> by_cases h3 : N = 3 <;> by_cases h4 : N = 4 <;> simp_all

private lemma contract_mu_eq_c1 {n : ℕ} (hn : 0 < n) :
    contract ArithmeticFunction.moebius n = c1 n := by
  refine eq_of_sum_divisors_eq (fun m hm => ?_) n hn
  rw [sum_contract_divisors _ hm, sum_moebius_divisors (Nat.fib m) (fib_pos_of_pos hm), sum_c1_eq hm]
  simp only [fib_eq_one_iff hm]

private lemma contract_c1_eq_c2 {n : ℕ} (hn : 0 < n) :
    contract c1 n = c2 n := by
  refine eq_of_sum_divisors_eq (fun m hm => ?_) n hn
  rw [sum_contract_divisors _ hm, sum_c1_eq (fib_pos_of_pos hm), sum_c2_eq hm]
  have hiff : (Nat.fib m = 1 ∨ Nat.fib m = 2) ↔ (m = 1 ∨ m = 2 ∨ m = 3) := by
    rw [fib_eq_one_iff hm, fib_eq_two_iff hm]
    tauto
  simp only [hiff]

private lemma contract_c2_eq_c3 {n : ℕ} (hn : 0 < n) :
    contract c2 n = c3 n := by
  refine eq_of_sum_divisors_eq (fun m hm => ?_) n hn
  rw [sum_contract_divisors _ hm, sum_c2_eq (fib_pos_of_pos hm), sum_c3_eq hm]
  have hiff : (Nat.fib m = 1 ∨ Nat.fib m = 2 ∨ Nat.fib m = 3) ↔ (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) := by
    rw [fib_eq_one_iff hm, fib_eq_two_iff hm, fib_eq_three_iff hm]
    tauto
  simp only [hiff]

private lemma contract_c3_eq_c3 {n : ℕ} (hn : 0 < n) :
    contract c3 n = c3 n := by
  refine eq_of_sum_divisors_eq (fun m hm => ?_) n hn
  rw [sum_contract_divisors _ hm, sum_c3_eq (fib_pos_of_pos hm), sum_c3_eq hm]
  have hiff : (Nat.fib m = 1 ∨ Nat.fib m = 2 ∨ Nat.fib m = 3 ∨ Nat.fib m = 4) ↔
      (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) := by
    rw [fib_eq_one_iff hm, fib_eq_two_iff hm, fib_eq_three_iff hm]
    simp only [fib_ne_four, or_false]
    tauto
  simp only [hiff]

private lemma contract_congr {g h : ℕ → ℤ} (heq : ∀ k : ℕ, 0 < k → g k = h k) (n : ℕ) :
    contract g n = contract h n := by
  unfold contract
  refine Finset.sum_congr rfl fun d hd => ?_
  have hr := (Finset.mem_filter.mp hd).2
  have hpos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hr
    exact (fib_pos_of_pos hr.1).ne' (zero_dvd_iff.mp hr.2.1)
  exact heq d hpos

private lemma moebius_mul_two_of_odd {k : ℕ} (hk : Odd k) :
    ArithmeticFunction.moebius (2 * k) = -ArithmeticFunction.moebius k := by
  have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨t, rfl⟩ := hk; omega)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  have h2 : ArithmeticFunction.moebius 2 = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  rw [h2]; ring

private lemma moebius_eq_zero_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) :
    ArithmeticFunction.moebius n = 0 := by
  refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree ?_
  intro hsq
  have := hsq 2 (by obtain ⟨t, rfl⟩ := h4; exact ⟨t, by ring⟩)
  exact absurd (Nat.isUnit_iff.mp this) (by norm_num)

private lemma f_eq_c3 (n : ℕ) : f n = c3 n := by
  unfold f c3 c2 c1
  by_cases h4 : n % 4 = 0
  · have hd4 : 4 ∣ n := Nat.dvd_of_mod_eq_zero h4
    have hd2 : 2 ∣ n := dvd_trans (by norm_num : 2 ∣ 4) hd4
    have hmu_n : ArithmeticFunction.moebius n = 0 := moebius_eq_zero_of_four_dvd hd4
    have hmu_3 : (if 3 ∣ n then ArithmeticFunction.moebius (n / 3) else 0) = 0 := by
      split_ifs with hd3
      · refine moebius_eq_zero_of_four_dvd ?_
        have hcop : Nat.Coprime 4 3 := by norm_num
        obtain ⟨t, ht⟩ := hd3
        have : 4 ∣ 3 * t := ht ▸ hd4
        have h4t : 4 ∣ t := hcop.dvd_of_dvd_mul_left this
        rwa [ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
      · rfl
    simp [h4, hd2, hd4, hmu_n, hmu_3]
  · have hnd4 : ¬ 4 ∣ n := fun h => h4 (Nat.mod_eq_zero_of_dvd h)
    by_cases h210 : n % 12 = 2 ∨ n % 12 = 10
    · have hd2 : 2 ∣ n := by omega
      have hnd3 : ¬ 3 ∣ n := by omega
      have hodd : Odd (n / 2) := ⟨n / 4, by omega⟩
      have hmul : ArithmeticFunction.moebius n = -ArithmeticFunction.moebius (n / 2) := by
        have := moebius_mul_two_of_odd hodd
        rwa [Nat.mul_div_cancel' hd2] at this
      simp [h4, h210, hd2, hnd3, hnd4, hmul]
    · by_cases h39 : n % 12 = 3 ∨ n % 12 = 9
      · have hnd2 : ¬ 2 ∣ n := by omega
        have hd3 : 3 ∣ n := by omega
        simp [h4, h210, h39, hnd2, hd3, hnd4]
      · by_cases h6 : n % 12 = 6
        · have hd2 : 2 ∣ n := by omega
          have hd3 : 3 ∣ n := by omega
          have hodd : Odd (n / 2) := ⟨n / 4, by omega⟩
          have hmul : ArithmeticFunction.moebius n = -ArithmeticFunction.moebius (n / 2) := by
            have := moebius_mul_two_of_odd hodd
            rwa [Nat.mul_div_cancel' hd2] at this
          simp [h4, h6, hd2, hd3, hnd4, hmul]
        · have hnd2 : ¬ 2 ∣ n := by omega
          have hnd3 : ¬ 3 ∣ n := by omega
          simp [h4, h210, h39, h6, hnd2, hnd3, hnd4]

private theorem solution_proof : type_of% @OMA.S_mo_210286_c2.main := by
  intro n hn
  have hc1 : ∀ k, 0 < k → contract ArithmeticFunction.moebius k = c1 k := fun _ hk => contract_mu_eq_c1 hk
  have hc2 : ∀ k, 0 < k → contract (contract ArithmeticFunction.moebius) k = c2 k := fun k hk => by
    rw [contract_congr hc1 k, contract_c1_eq_c2 hk]
  have hc3 : ∀ k, 0 < k → contract (contract (contract ArithmeticFunction.moebius)) k = c3 k := fun k hk => by
    rw [contract_congr hc2 k, contract_c2_eq_c3 hk]
  constructor
  · rw [hc3 n hn, f_eq_c3 n]
  · rw [contract_congr (fun k _ => f_eq_c3 k) n, contract_c3_eq_c3 hn, f_eq_c3 n]

end OMA.Proof_mo_210286_c2

theorem OMA.solution : type_of% @OMA.S_mo_210286_c2.main :=
  OMA.Proof_mo_210286_c2.solution_proof

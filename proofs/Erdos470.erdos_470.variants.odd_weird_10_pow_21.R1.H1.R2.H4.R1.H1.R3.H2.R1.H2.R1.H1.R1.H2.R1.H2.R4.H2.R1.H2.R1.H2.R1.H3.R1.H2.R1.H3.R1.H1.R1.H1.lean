import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace E470_C4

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

private lemma sigmaPE_mul_pred_lt {p e : ℕ} (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE]
    have hpow : p ^ (e + 1) = p * p ^ e := by ring
    calc (p - 1) * (sigmaPE p e + p ^ (e + 1))
        = (p - 1) * sigmaPE p e + (p - 1) * p ^ (e + 1) := by ring
      _ < p * p ^ e + (p - 1) * p ^ (e + 1) := Nat.add_lt_add_right ih _
      _ = p ^ (e + 1) + (p - 1) * p ^ (e + 1) := by rw [← hpow]
      _ = (1 + (p - 1)) * p ^ (e + 1) := by ring
      _ = p * p ^ (e + 1) := by rw [show 1 + (p - 1) = p by omega]

private lemma sigmaPE_lt_two_mul_pow {p e : ℕ} (hp : 2 ≤ p) :
    sigmaPE p e < 2 * p ^ e := by
  have h := sigmaPE_mul_pred_lt (e := e) hp
  have h1 : 1 * sigmaPE p e ≤ (p - 1) * sigmaPE p e := Nat.mul_le_mul_right _ (by omega)
  have h2 : p * p ^ e ≤ (p - 1) * (2 * p ^ e) := by
    calc p * p ^ e ≤ (2 * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ (by omega)
      _ = (p - 1) * (2 * p ^ e) := by ring
  have h3 : (p - 1) * sigmaPE p e < (p - 1) * (2 * p ^ e) := lt_of_lt_of_le h h2
  exact Nat.lt_of_mul_lt_mul_left h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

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

private lemma cov_insert {D : Finset ℕ} {lo hi v : ℕ}
    (hv : v ∉ D) (hcov : Covered D lo hi) (hstep : v ≤ hi - lo + 1) (hle : lo ≤ hi := by omega) :
    Covered (insert v D) lo (hi + v) := by
  intro s hlo hhi
  by_cases h1 : s ≤ hi
  · obtain ⟨t, ht, hsum⟩ := hcov s hlo h1
    exact ⟨t, ht.trans (Finset.subset_insert v D), hsum⟩
  · obtain ⟨t, ht, hsum⟩ := hcov (s - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hsum]; omega

private def chainEnd (lo : ℕ) : ℕ → List ℕ → Option ℕ
  | hi, [] => some hi
  | hi, v :: vs => if v ≤ hi - lo + 1 then chainEnd lo (hi + v) vs else none

private lemma cov_of_chain {B lo : ℕ} :
    ∀ (vs : List ℕ) (P : Finset ℕ) (hi hi_end : ℕ),
      (∀ x ∈ P, x ∣ B ∧ x < B) →
      Covered P lo hi → lo ≤ hi →
      vs.Pairwise (· < ·) →
      (∀ x ∈ P, ∀ v ∈ vs, x < v) →
      (∀ v ∈ vs, v ∣ B ∧ v < B) →
      chainEnd lo hi vs = some hi_end →
      ∃ P' : Finset ℕ, (∀ x ∈ P', x ∣ B ∧ x < B) ∧ Covered P' lo hi_end
  | [], P, hi, hi_end, hP, hcov, _, _, _, _, heq => by
    simp [chainEnd] at heq; subst heq; exact ⟨P, hP, hcov⟩
  | v :: vs, P, hi, hi_end, hP, hcov, hle, hpw, hlt, hdvd, heq => by
    unfold chainEnd at heq
    split_ifs at heq with hst
    · have hv_not : v ∉ P := fun hm => lt_irrefl v (hlt v hm v List.mem_cons_self)
      have hv_ok : v ∣ B ∧ v < B := hdvd v List.mem_cons_self
      have hP' : ∀ x ∈ insert v P, x ∣ B ∧ x < B := fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun h => h ▸ hv_ok) (hP x)
      have hcov' : Covered (insert v P) lo (hi + v) := cov_insert hv_not hcov hst hle
      have hpw' := List.pairwise_cons.mp hpw
      have hlt' : ∀ x ∈ insert v P, ∀ w ∈ vs, x < w := fun x hx w hw =>
        (Finset.mem_insert.mp hx).elim (fun h => h ▸ hpw'.1 w hw)
          (fun h => hlt x h w (List.mem_cons_of_mem _ hw))
      exact cov_of_chain vs (insert v P) (hi + v) hi_end hP' hcov' (by omega) hpw'.2 hlt'
        (fun w hw => hdvd w (List.mem_cons_of_mem _ hw)) heq

private lemma prop_subset_of_dvd {P : Finset ℕ} {S n : ℕ}
    (hP : ∀ x ∈ P, x ∣ S ∧ x < S) (hSn : S ∣ n) (hn_pos : 0 < n) :
    P ⊆ n.properDivisors := by
  intro x hx
  have ⟨hd, hlt⟩ := hP x hx
  exact Nat.mem_properDivisors.mpr ⟨hd.trans hSn, lt_of_lt_of_le hlt (Nat.le_of_dvd hn_pos hSn)⟩


private lemma cov_add_qmul_set {P_prev P0 : Finset ℕ} {S_prev S0 lo qm hi_prev hi0 S_new : ℕ}
    (hP_prev : ∀ x ∈ P_prev, x ∣ S_prev ∧ x < S_prev)
    (hP0 : ∀ x ∈ P0, x ∣ S0 ∧ x < S0)
    (hlo0 : 0 < lo) (hqm : 1 < qm) (hndvd : ¬ qm ∣ S_prev)
    (hcov_prev : Covered P_prev lo hi_prev)
    (hcov0 : Covered P0 lo hi0)
    (hhi0_lo : lo ≤ hi0)
    (hstep : lo * qm + lo ≤ hi_prev + 1)
    (hS_prev_dvd : S_prev ∣ S_new) (hS_prev_le : S_prev ≤ S_new)
    (hS0_mul : S0 * qm = S_new) :
    (∀ x ∈ P_prev ∪ P0.image (qm * ·), x ∣ S_new ∧ x < S_new) ∧
    Covered (P_prev ∪ P0.image (qm * ·)) lo (hi_prev + qm * hi0) := by
  have hqm0 : 0 < qm := by omega
  have hdisj : Disjoint P_prev (P0.image (qm * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
    exact hndvd (dvd_trans (dvd_mul_right qm y) (hP_prev (qm * y) hxP).1)
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hy0, rfl⟩
    · exact ⟨dvd_trans (hP_prev x hxP).1 hS_prev_dvd, lt_of_lt_of_le (hP_prev x hxP).2 hS_prev_le⟩
    · refine ⟨?_, ?_⟩
      · rw [← hS0_mul, mul_comm S0 qm]; exact mul_dvd_mul_left qm (hP0 y hy0).1
      · rw [← hS0_mul, mul_comm S0 qm]; exact Nat.mul_lt_mul_of_pos_left (hP0 y hy0).2 hqm0
  · intro s hslo hshi
    by_cases h1 : s ≤ hi_prev
    · obtain ⟨t, ht, hsum⟩ := hcov_prev s hslo h1
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · let k := min hi0 ((s - lo) / qm)
      let r := s - qm * k
      have hdiv_mod := Nat.div_add_mod (s - lo) qm
      have hk_lo : lo ≤ k := by
        dsimp [k]; apply le_min hhi0_lo
        exact (Nat.le_div_iff_mul_le hqm0).mpr (by omega)
      have hk_hi : k ≤ hi0 := min_le_left _ _
      have hqk_le : qm * k ≤ s - lo :=
        (Nat.mul_le_mul_left qm (min_le_right _ _)).trans (Nat.mul_div_le (s - lo) qm)
      have hr_lo : lo ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ hi_prev := by
        dsimp [k, r]
        by_cases hcmp : (s - lo) / qm ≤ hi0
        · rw [min_eq_right hcmp]
          have hmod_lt := Nat.mod_lt (s - lo) hqm0
          have hmod : (s - lo) - qm * ((s - lo) / qm) < qm := by omega
          have hq_le : qm ≤ lo * qm := Nat.le_mul_of_pos_left qm hlo0
          omega
        · rw [min_eq_left (by omega)]; omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov_prev r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov0 k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (qm * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (qm * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hqm0 hab)]
      have hqsum : ∑ x ∈ t2, qm * x = qm * ∑ x ∈ t2, x := (Finset.mul_sum t2 id qm).symm
      rw [hqsum, hsum2]; dsimp [r]; omega

private lemma cov_mul_qpow_full {B q lo hiB : ℕ}
    (hq : q.Prime) (hcop : q.Coprime B) (hB_pos : 0 < B)
    (hlo0 : 0 < lo) (hlo_hi : lo ≤ hiB) (hratio : 9 * B ≤ 10 * hiB)
    {P0 : Finset ℕ} (hP0 : ∀ x ∈ P0, x ∣ B ∧ x < B)
    (hcov0 : Covered P0 lo hiB)
    (hstep : lo * q + lo ≤ hiB + 1) :
    ∀ f : ℕ, 1 ≤ f →
      ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ B * q ^ f ∧ x < B * q ^ f) ∧
        Covered P lo (hiB * sigmaPE q f + B * sigmaPE q (f - 1)) := by
  intro f hf
  induction f with
  | zero => omega
  | succ f ih =>
    have hndvd : ∀ k : ℕ, ¬ q ^ (k + 1) ∣ B * q ^ k := by
      intro k hd
      have : q ^ k * q ∣ q ^ k * B := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hd
      have hqB : q ∣ B := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hq.pos)).mp this
      exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB))
    have hq_ge2 : 2 ≤ q := hq.two_le
    cases f with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.sub_self, sigmaPE, mul_one]
      have hnd1 : ¬ q ∣ B := by simpa using hndvd 0
      obtain ⟨hPm_ok, hPm_cov⟩ := cov_add_qmul_set hP0 hP0 hlo0 hq.one_lt hnd1 hcov0 hcov0 hlo_hi hstep
        (dvd_mul_right B q) (Nat.le_mul_of_pos_right B hq.pos) rfl
      have hB_not : B ∉ P0 ∪ P0.image (q * ·) := by
        simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨fun hm => lt_irrefl B (hP0 B hm).2, fun y _ hy => hnd1 ⟨y, hy.symm⟩⟩
      have hB_le_qhi : B ≤ q * hiB := by nlinarith
      have hB_step : B ≤ hiB + q * hiB - lo + 1 := by omega
      refine ⟨insert B (P0 ∪ P0.image (q * ·)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxm
        · exact ⟨dvd_mul_right x q, lt_mul_of_one_lt_right hB_pos hq.one_lt⟩
        · exact hPm_ok x hxm
      · have hc := cov_insert hB_not hPm_cov hB_step (by omega)
        convert hc using 1; ring
    | succ f' =>
      set f1 := f' + 1
      obtain ⟨Pp, hPp, hcovp⟩ := ih (by omega)
      set hi_p := hiB * sigmaPE q f1 + B * sigmaPE q (f1 - 1)
      have hsig_ge : q ^ f1 ≤ sigmaPE q f1 := by
        cases f1 with
        | zero => simp [sigmaPE]
        | succ k => simp [sigmaPE]
      have hhi_p_ge : hiB * q ^ f1 ≤ hi_p :=
        le_trans (Nat.mul_le_mul_left hiB hsig_ge) (Nat.le_add_right _ _)
      have hqf1_pos : 0 < q ^ f1 := Nat.pow_pos hq.pos
      have hqf1_ge1 : 1 ≤ q ^ f1 := hqf1_pos
      have hstep_f : lo * q ^ (f1 + 1) + lo ≤ hi_p + 1 := by
        have h1 : (lo * q + lo) * q ^ f1 ≤ (hiB + 1) * q ^ f1 := Nat.mul_le_mul_right _ hstep
        have : lo * q ^ (f1 + 1) = lo * q * q ^ f1 := by ring
        nlinarith
      obtain ⟨hPm_ok, hPm_cov⟩ := cov_add_qmul_set hPp hP0 hlo0 (Nat.one_lt_pow (by omega) hq.one_lt) (hndvd f1)
        hcovp hcov0 hlo_hi hstep_f
        (S_new := B * q ^ (f1 + 1)) (mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ f1)))
        (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos (Nat.le_succ f1)))
        (by ring)
      have hBq_not : B * q ^ f1 ∉ Pp ∪ P0.image (q ^ (f1 + 1) * ·) := by
        simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨fun hm => lt_irrefl _ (hPp _ hm).2, fun y _ hy => hndvd f1 ⟨y, hy.symm⟩⟩
      have hBq_step : B * q ^ f1 ≤ hi_p + q ^ (f1 + 1) * hiB - lo + 1 := by
        have hlo_hip : lo ≤ hi_p := by nlinarith
        have h2 : B * q ^ f1 ≤ q * hiB * q ^ f1 := by
          have : B ≤ q * hiB := by nlinarith
          exact Nat.mul_le_mul_right _ this
        have h3 : q * hiB * q ^ f1 = q ^ (f1 + 1) * hiB := by ring
        omega
      refine ⟨insert (B * q ^ f1) (Pp ∪ P0.image (q ^ (f1 + 1) * ·)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxm
        · exact ⟨mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ f1)),
                 Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self f1)) hB_pos⟩
        · exact hPm_ok x hxm
      · have hlo_hip : lo ≤ hi_p := by nlinarith
        have hc := cov_insert hBq_not hPm_cov hBq_step (by omega)
        have heq_hi : (hi_p + q ^ (f1 + 1) * hiB) + B * q ^ f1 =
            hiB * sigmaPE q (f1 + 1) + B * sigmaPE q f1 := by
          have hf1_eq : f1 = (f1 - 1) + 1 := by omega
          dsimp [hi_p]
          have hs1 : sigmaPE q (f1 + 1) = sigmaPE q f1 + q ^ (f1 + 1) := rfl
          have hs2 : sigmaPE q f1 = sigmaPE q (f1 - 1) + q ^ f1 := by
            conv_lhs => rw [hf1_eq]
            rfl
          rw [hs1, hs2]; ring
        rw [heq_hi] at hc
        simpa [Nat.add_sub_cancel] using hc

private lemma cov_mul_qpow {B q lo hiB : ℕ}
    (hq : q.Prime) (hcop : q.Coprime B)
    (hlo0 : 0 < lo) (hlo_hi : lo ≤ hiB)
    {P0 : Finset ℕ} (hP0 : ∀ x ∈ P0, x ∣ B ∧ x < B)
    (hcov0 : Covered P0 lo hiB)
    (hstep : lo * q + lo ≤ hiB + 1) :
    ∀ f : ℕ, 1 ≤ f →
      ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ B * q ^ f ∧ x < B * q ^ f) ∧
        Covered P lo (hiB * q ^ f) := by
  intro f hf
  induction f with
  | zero => omega
  | succ f ih =>
    have hprev : ∃ Pp : Finset ℕ, (∀ x ∈ Pp, x ∣ B * q ^ f ∧ x < B * q ^ f) ∧ Covered Pp lo (hiB * q ^ f) := by
      cases f with
      | zero => exact ⟨P0, by simpa using hP0, by simpa using hcov0⟩
      | succ f' => exact ih (by omega)
    obtain ⟨Pp, hPp, hcovp⟩ := hprev
    have hndvd : ¬ q ^ (f + 1) ∣ B * q ^ f := by
      intro hd
      have : q ^ f * q ∣ q ^ f * B := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hd
      have hqB : q ∣ B := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hq.pos)).mp this
      exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB))
    have hstep_f : lo * q ^ (f + 1) + lo ≤ hiB * q ^ f + 1 := by
      have h1 : (lo * q + lo) * q ^ f ≤ (hiB + 1) * q ^ f := Nat.mul_le_mul_right _ hstep
      have hqf : 1 ≤ q ^ f := Nat.one_le_pow f q hq.pos
      have : lo * q ^ (f + 1) = lo * q * q ^ f := by ring
      nlinarith
    obtain ⟨hPm_ok, hPm_cov⟩ := cov_add_qmul_set hPp hP0 hlo0 (Nat.one_lt_pow (by omega) hq.one_lt) hndvd
      hcovp hcov0 hlo_hi hstep_f
      (S_new := B * q ^ (f + 1)) (mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ f)))
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos (Nat.le_succ f)))
      (by ring)
    refine ⟨Pp ∪ P0.image (q ^ (f + 1) * ·), hPm_ok, fun s h1 h2 => hPm_cov s h1 ?_⟩
    have : hiB * q ^ (f + 1) = q ^ (f + 1) * hiB := by ring
    omega

private def dpMask : List ℕ → ℕ
  | [] => 1
  | x :: xs =>
    let m := dpMask xs
    m ||| (m <<< x)

private lemma dpMask_sound : ∀ (l : List ℕ) (s : ℕ),
    l.Nodup → (dpMask l).testBit s = true → ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = s
  | [], s, _, h => by
    have hs : s = 0 := by
      simp only [dpMask, show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.symm
    subst hs; exact ⟨∅, Finset.empty_subset _, by simp⟩
  | x :: xs, s, hnd, h => by
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    simp only [dpMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h1 | ⟨hxs, h2⟩
    · obtain ⟨t, ht, hsum⟩ := dpMask_sound xs s hnd_xs h1
      exact ⟨t, ht.trans (by intro y hy; exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hy))), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := dpMask_sound xs (s - x) hnd_xs h2
      have hxt : x ∉ t := fun hm => hx_not (List.mem_toFinset.mp (ht hm))
      refine ⟨insert x t, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (ht hyt)))
      · rw [Finset.sum_insert hxt, hsum]; omega

private lemma cov_of_dpMask (l : List ℕ) (lo hi : ℕ)
    (hnd : l.Nodup)
    (hbits : ((dpMask l >>> lo) &&& ((1 <<< (hi - lo + 1)) - 1)) = (1 <<< (hi - lo + 1)) - 1) :
    Covered l.toFinset lo hi := by
  intro s hlo hhi
  apply dpMask_sound l s hnd
  have hlt : s - lo < hi - lo + 1 := by omega
  have h1s : (1 <<< (hi - lo + 1)) - 1 = 2 ^ (hi - lo + 1) - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1s] at hbits
  have ht := congrArg (fun n => n.testBit (s - lo)) hbits
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hlt, decide_true, Bool.and_true] at ht
  rwa [show lo + (s - lo) = s by omega] at ht

private lemma cov_mod12_of_dpMask (l : List ℕ) (hi : ℕ)
    (hnd : l.Nodup)
    (hall : ∀ k ∈ List.range (hi / 12 + 1), (dpMask l).testBit (12 * k + 6) = true) :
    ∀ s, s ≤ hi → s % 12 = 6 → ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = s := by
  intro s hhi hmod
  have hseq : s = 12 * (s / 12) + 6 := by omega
  rw [hseq]
  exact dpMask_sound l (12 * (s / 12) + 6) hnd (hall (s / 12) (List.mem_range.mpr (by omega)))

private lemma not_weird_315_mul_q3 {B2 q3 hi2 : ℕ} {P2 Psm : Finset ℕ}
    (hB2_pos : 0 < B2) (hB2_def : B2.Deficient) (h2_sB2 : 2 ∣ ∑ d ∈ B2.divisors, d)
    (hq3 : q3.Prime) (hq3_lo : 300 ≤ q3) (hcop : q3.Coprime B2)
    (hP2 : ∀ x ∈ P2, x ∣ B2 ∧ x < B2) (hcov2 : Covered P2 630 hi2)
    (hhi2_big : 9 * B2 ≤ 10 * hi2) (hB2_big : 10 ^ 7 ≤ B2)
    (hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2)
    (hPsm : ∀ x ∈ Psm, x ∣ B2 ∧ x < B2)
    (hmod : ∀ s, s ≤ 630 → s % 12 = 6 → ∃ t ⊆ Psm, ∑ d ∈ t, d = s)
    (h315_dvd : 315 ∣ B2)
    (h12_sig : 12 ∣ ∑ d ∈ (B2 * q3).divisors, d)
    (h3_B2 : 3 ∣ B2) (hodd_B2 : Odd B2)
    (hq3_big_cond : hi2 + 1 < 630 * q3 + 630)
    (hweird : (B2 * q3).Weird) : False := by
  have hsig_mul : ∑ d ∈ (B2 * q3).divisors, d = (∑ d ∈ B2.divisors, d) * (q3 + 1) := by
    have hsq : ∑ d ∈ q3.divisors, d = q3 + 1 := by
      have := sum_divisors_prime_pow_eq_sigmaPE hq3 1
      simp only [pow_one, sigmaPE] at this; rw [this]; ring
    rw [sum_divisors_mul_coprime hcop.symm, hsq]
  set sB2 := ∑ d ∈ B2.divisors, d
  have hsB2_lt : sB2 < 2 * B2 := def_sig hB2_pos hB2_def
  set dv := 2 * B2 - sB2
  have hdv_eq : sB2 + dv = 2 * B2 := by omega
  have hdv_even : 2 ∣ dv := (Nat.dvd_sub_iff_left hsB2_lt.le h2_sB2).mpr (dvd_mul_right 2 B2)
  have hdv_ge2 : 2 ≤ dv := Nat.le_of_dvd (by omega) hdv_even
  set e := (∑ d ∈ (B2 * q3).divisors, d) - 2 * (B2 * q3)
  have hsig_gt : 2 * (B2 * q3) < sB2 * (q3 + 1) := by
    rw [← hsig_mul]; exact Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_eq : e + dv * q3 = sB2 := by
    have hmul : sB2 * (q3 + 1) + dv * q3 = 2 * (B2 * q3) + sB2 := by
      have h1 : sB2 * (q3 + 1) = sB2 * q3 + sB2 := by ring
      have h2 : sB2 * q3 + dv * q3 = 2 * (B2 * q3) := by
        calc sB2 * q3 + dv * q3 = (sB2 + dv) * q3 := by ring
          _ = 2 * B2 * q3 := by rw [hdv_eq]
          _ = 2 * (B2 * q3) := by ring
      omega
    have he_def : e + 2 * (B2 * q3) = sB2 * (q3 + 1) := by
      dsimp [e]; rw [hsig_mul]; exact Nat.sub_add_cancel (le_of_lt hsig_gt)
    omega
  have hodd_n : Odd (B2 * q3) := hodd_B2.mul (hq3.odd_of_ne_two (by omega))
  have he_mod12 : e % 12 = 6 := by
    have h12 : (∑ d ∈ (B2 * q3).divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig
    have h3 : (B2 * q3) % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_B2.trans (dvd_mul_right B2 q3))
    have h2 : (B2 * q3) % 2 = 1 := Nat.odd_iff.mp hodd_n
    have he_def : e + 2 * (B2 * q3) = ∑ d ∈ (B2 * q3).divisors, d :=
      Nat.sub_add_cancel (le_of_lt (Nat.abundant_iff_sum_divisors.mp hweird.1))
    omega
  have hn_pos : 0 < B2 * q3 := Nat.mul_pos hB2_pos hq3.pos
  have hq3_lt_B2 : q3 < B2 := by nlinarith
  have hpp : (B2 * q3).Pseudoperfect := by
    by_cases h0 : e ≤ 630
    · obtain ⟨t, ht, hsum⟩ := hmod e h0 he_mod12
      exact pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 q3) hn_pos)) hsum
    · by_cases h1 : e ≤ hi2
      · obtain ⟨t, ht, hsum⟩ := hcov2 e (by omega) h1
        exact pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP2 (dvd_mul_right B2 q3) hn_pos)) hsum
      · have hadd_mq : ∀ m : ℕ, m ∣ 315 → m * q3 ≤ e - 630 → e ≤ hi2 + m * q3 →
            (B2 * q3).Pseudoperfect := by
          intro m hm hlo_m hhi_m
          obtain ⟨t, ht, hsum⟩ := hcov2 (e - m * q3) (by omega) (by omega)
          have hmq_not : m * q3 ∉ t := by
            intro hmem
            have hd : m * q3 ∣ B2 := (hP2 _ (ht hmem)).1
            have hqB : q3 ∣ B2 := dvd_trans (dvd_mul_left q3 m) hd
            exact hq3.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q3) hqB))
          have hmq_prop : m * q3 ∈ (B2 * q3).properDivisors := by
            refine Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right (hm.trans h315_dvd) q3, ?_⟩
            have hm_lt : m < B2 := lt_of_le_of_lt (Nat.le_of_dvd (by decide) hm) (by omega)
            exact Nat.mul_lt_mul_of_pos_right hm_lt hq3.pos
          have hsub : insert (m * q3) t ⊆ (B2 * q3).properDivisors :=
            Finset.insert_subset hmq_prop (ht.trans (prop_subset_of_dvd hP2 (dvd_mul_right B2 q3) hn_pos))
          refine pseudoperfect_of_excess_subset hweird.1 hsub ?_
          rw [Finset.sum_insert hmq_not, hsum]; omega
        by_cases h3 : B2 + 630 ≤ e
        · have he_sub_hi : e - B2 ≤ hi2 := by
            have h2q3_le : 2 * q3 ≤ dv * q3 := Nat.mul_le_mul_right q3 hdv_ge2
            have hB2_le_q3 : B2 ≤ 750 * q3 := by omega
            have hgap_lt : sB2 - (B2 + hi2) ≤ 2 * q3 := by
              have : 20000 * (sB2 - (B2 + hi2)) ≤ 750 * q3 := le_trans hgap_small hB2_le_q3
              omega
            omega
          obtain ⟨t, ht, hsum⟩ := hcov2 (e - B2) (by omega) he_sub_hi
          have hB2_not : B2 ∉ t := fun h => lt_irrefl B2 (hP2 B2 (ht h)).2
          have hsub : insert B2 t ⊆ (B2 * q3).properDivisors :=
            Finset.insert_subset (Nat.mem_properDivisors.mpr ⟨dvd_mul_right B2 q3, lt_mul_of_one_lt_right hB2_pos hq3.one_lt⟩)
              (ht.trans (prop_subset_of_dvd hP2 (dvd_mul_right B2 q3) hn_pos))
          refine pseudoperfect_of_excess_subset hweird.1 hsub ?_
          rw [Finset.sum_insert hB2_not, hsum]; omega
        · by_cases hq_big : 5 * q3 ≤ 3 * B2
          · have hq_range : ∃ m : ℕ, m ∣ 315 ∧ B2 ≤ 5 * (m * q3) ∧ 5 * (m * q3) ≤ 3 * B2 := by
              by_cases hc1 : B2 ≤ 5 * q3
              · exact ⟨1, by decide, by omega, by omega⟩
              by_cases hc3 : B2 ≤ 5 * (3 * q3)
              · exact ⟨3, by decide, hc3, by omega⟩
              by_cases hc9 : B2 ≤ 5 * (9 * q3)
              · exact ⟨9, by decide, hc9, by omega⟩
              by_cases hc21 : B2 ≤ 5 * (21 * q3)
              · exact ⟨21, by decide, hc21, by omega⟩
              by_cases hc63 : B2 ≤ 5 * (63 * q3)
              · exact ⟨63, by decide, hc63, by omega⟩
              by_cases hc105 : B2 ≤ 5 * (105 * q3)
              · exact ⟨105, by decide, hc105, by omega⟩
              · refine ⟨315, by decide, ?_, ?_⟩ <;> omega
            obtain ⟨m, hm, hmlo, hmhi⟩ := hq_range
            exact hadd_mq m hm (by omega) (by omega)
          · have hdv_eq2 : dv = 2 := by
              have hdv_lt4 : dv < 4 := by
                have h1 : dv * (3 * B2) < dv * (5 * q3) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
                have h2 : dv * (5 * q3) = 5 * (dv * q3) := by ring
                have h3 : dv * q3 < 2 * B2 := by omega
                have h4 : dv * (3 * B2) < 4 * (3 * B2) := by omega
                exact Nat.lt_of_mul_lt_mul_right h4
              rcases hdv_even with ⟨k, hk⟩; omega
            have he2q : e + 2 * q3 = sB2 := by rw [hdv_eq2] at he_eq; exact he_eq
            exfalso; omega
  exact hweird.2 hpp


private lemma sigmaPE_ratio_mono_c4 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * sigmaPE p e := by
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [sigmaPE]; ring_nf; omega
    | succ k' =>
      have hk := ih (by omega)
      have hs : sigmaPE p (k' + 2) = sigmaPE p (k' + 1) + p ^ (k' + 2) := rfl
      rw [hs]
      have h1 : (p + 1) * p ^ (k' + 2) = p * ((p + 1) * p ^ (k' + 1)) := by ring
      have h2 : p * (sigmaPE p (k' + 1) + p ^ (k' + 2)) = p * sigmaPE p (k' + 1) + p * p ^ (k' + 2) := by ring
      rw [h1, h2]
      calc p * ((p + 1) * p ^ (k' + 1))
          ≤ p * (p * sigmaPE p (k' + 1)) := Nat.mul_le_mul_left p hk
        _ ≤ p * sigmaPE p (k' + 1) + p * p ^ (k' + 2) := by
          have hlt : (p - 1) * sigmaPE p (k' + 1) ≤ p ^ (k' + 2) := by
            clear ih hk h1 h2
            suffices h : ∀ r : ℕ, (p - 1) * sigmaPE p r ≤ p ^ (r + 1) from h (k' + 1)
            intro r; induction r with
            | zero => simp [sigmaPE]
            | succ m ihm =>
              have hm : sigmaPE p (m + 1) = sigmaPE p m + p ^ (m + 1) := rfl
              rw [hm, Nat.mul_add]
              calc (p - 1) * sigmaPE p m + (p - 1) * p ^ (m + 1)
                  ≤ p ^ (m + 1) + (p - 1) * p ^ (m + 1) := Nat.add_le_add_right ihm _
                _ = p * p ^ (m + 1) := by zify [hp.pos]; ring
                _ = p ^ (m + 2) := by ring
          have := Nat.mul_le_mul_left p hlt
          have hsplit : p * (p * sigmaPE p (k' + 1)) = p * sigmaPE p (k' + 1) + p * ((p - 1) * sigmaPE p (k' + 1)) := by
            zify [hp.pos]; ring
          linarith

private lemma def_lt_2n {m : ℕ} (hm : 0 < m) (hd : m.Deficient) : ∑ d ∈ m.divisors, d < 2 * m := by
  exact def_sig hm hd

private lemma not_def_of_ratio_ge2 {p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 n : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hlt12 : p1 < p2) (hlt23 : p2 < p3) (hlt34 : p3 < p4) (hlt45 : p4 < p5)
    (hlt56 : p5 < p6) (hlt67 : p6 < p7) (hlt78 : p7 < p8)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdvd : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) ∣ n)
    (hlt : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hr : 2 * (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8) ≤
      (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) * (p8 + 1)) : False := by
  set m := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  have cop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → ∀ i j : ℕ, (a ^ i).Coprime (b ^ j) :=
    fun a b ha hb hlt i j => ((Nat.coprime_primes ha hb).mpr (ne_of_lt hlt)).pow i j
  have hs : ∑ d ∈ m.divisors, d = sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 *
      sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8 := by
    dsimp [m]
    rw [sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop p1 p8 hp1 hp8 (by omega) e1 e8) (cop p2 p8 hp2 hp8 (by omega) e2 e8)) (cop p3 p8 hp3 hp8 (by omega) e3 e8)) (cop p4 p8 hp4 hp8 (by omega) e4 e8)) (cop p5 p8 hp5 hp8 (by omega) e5 e8)) (cop p6 p8 hp6 hp8 (by omega) e6 e8)) (cop p7 p8 hp7 hp8 (by omega) e7 e8)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop p1 p7 hp1 hp7 (by omega) e1 e7) (cop p2 p7 hp2 hp7 (by omega) e2 e7)) (cop p3 p7 hp3 hp7 (by omega) e3 e7)) (cop p4 p7 hp4 hp7 (by omega) e4 e7)) (cop p5 p7 hp5 hp7 (by omega) e5 e7)) (cop p6 p7 hp6 hp7 (by omega) e6 e7)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop p1 p6 hp1 hp6 (by omega) e1 e6) (cop p2 p6 hp2 hp6 (by omega) e2 e6)) (cop p3 p6 hp3 hp6 (by omega) e3 e6)) (cop p4 p6 hp4 hp6 (by omega) e4 e6)) (cop p5 p6 hp5 hp6 (by omega) e5 e6)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop p1 p5 hp1 hp5 (by omega) e1 e5) (cop p2 p5 hp2 hp5 (by omega) e2 e5)) (cop p3 p5 hp3 hp5 (by omega) e3 e5)) (cop p4 p5 hp4 hp5 (by omega) e4 e5)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop p1 p4 hp1 hp4 (by omega) e1 e4) (cop p2 p4 hp2 hp4 (by omega) e2 e4)) (cop p3 p4 hp3 hp4 (by omega) e3 e4)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (cop p1 p3 hp1 hp3 (by omega) e1 e3) (cop p2 p3 hp2 hp3 (by omega) e2 e3)),
        sum_divisors_mul_coprime (cop p1 p2 hp1 hp2 (by omega) e1 e2),
        sum_divisors_prime_pow_eq_sigmaPE hp1, sum_divisors_prime_pow_eq_sigmaPE hp2,
        sum_divisors_prime_pow_eq_sigmaPE hp3, sum_divisors_prime_pow_eq_sigmaPE hp4,
        sum_divisors_prime_pow_eq_sigmaPE hp5, sum_divisors_prime_pow_eq_sigmaPE hp6,
        sum_divisors_prime_pow_eq_sigmaPE hp7, sum_divisors_prime_pow_eq_sigmaPE hp8]
  have hm_pos : 0 < m := by
    have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos
    have := hp5.pos; have := hp6.pos; have := hp7.pos; have := hp8.pos
    dsimp [m]; positivity
  have hlt2 := def_lt_2n hm_pos (hdef m (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  rw [hs] at hlt2
  have hP := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigmaPE_ratio_mono_c4 hp1 he1) (sigmaPE_ratio_mono_c4 hp2 he2)) (sigmaPE_ratio_mono_c4 hp3 he3)) (sigmaPE_ratio_mono_c4 hp4 he4)) (sigmaPE_ratio_mono_c4 hp5 he5)) (sigmaPE_ratio_mono_c4 hp6 he6)) (sigmaPE_ratio_mono_c4 hp7 he7)) (sigmaPE_ratio_mono_c4 hp8 he8)
  have hlt3 := Nat.mul_lt_mul_of_pos_left hlt2 (by have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; have := hp7.pos; have := hp8.pos; positivity : 0 < p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8)
  have hge3 : (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8) * (2 * m) ≤ ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) * (p8 + 1)) * m := by
    calc _ = (2 * (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8)) * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right m hr
  have hmid : ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) * (p8 + 1)) * m ≤
      (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8) * (sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 * sigmaPE p8 e8) := by
    dsimp [m]; linarith [hP]
  omega

private lemma not_def_B4_bump {e3 e4 e5 e6 e7 n : ℕ}
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hbump : 2 ≤ e3 ∨ 2 ≤ e4 ∨ 2 ≤ e5 ∨ 2 ≤ e6 ∨ 2 ≤ e7)
    (hdvd : (3 * 5 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) ∣ n)
    (hlt : (3 * 5 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  set m := 3 * 5 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have cop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → ∀ i j : ℕ, (a ^ i).Coprime (b ^ j) :=
    fun a b ha hb hlt i j => ((Nat.coprime_primes ha hb).mpr (ne_of_lt hlt)).pow i j
  have hs : ∑ d ∈ m.divisors, d = 4 * 6 * sigmaPE 13 e3 * sigmaPE 19 e4 * sigmaPE 23 e5 * sigmaPE 31 e6 * sigmaPE 43 e7 := by
    have hm1 : m = 3 ^ 1 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7 := by dsimp [m]
    rw [hm1]
    rw [sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop 3 43 (by norm_num) (by norm_num) (by decide) 1 e7) (cop 5 43 (by norm_num) (by norm_num) (by decide) 1 e7)) (cop 13 43 (by norm_num) (by norm_num) (by decide) e3 e7)) (cop 19 43 (by norm_num) (by norm_num) (by decide) e4 e7)) (cop 23 43 (by norm_num) (by norm_num) (by decide) e5 e7)) (cop 31 43 (by norm_num) (by norm_num) (by decide) e6 e7)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop 3 31 (by norm_num) (by norm_num) (by decide) 1 e6) (cop 5 31 (by norm_num) (by norm_num) (by decide) 1 e6)) (cop 13 31 (by norm_num) (by norm_num) (by decide) e3 e6)) (cop 19 31 (by norm_num) (by norm_num) (by decide) e4 e6)) (cop 23 31 (by norm_num) (by norm_num) (by decide) e5 e6)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop 3 23 (by norm_num) (by norm_num) (by decide) 1 e5) (cop 5 23 (by norm_num) (by norm_num) (by decide) 1 e5)) (cop 13 23 (by norm_num) (by norm_num) (by decide) e3 e5)) (cop 19 23 (by norm_num) (by norm_num) (by decide) e4 e5)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop 3 19 (by norm_num) (by norm_num) (by decide) 1 e4) (cop 5 19 (by norm_num) (by norm_num) (by decide) 1 e4)) (cop 13 19 (by norm_num) (by norm_num) (by decide) e3 e4)),
        sum_divisors_mul_coprime (Nat.Coprime.mul_left (cop 3 13 (by norm_num) (by norm_num) (by decide) 1 e3) (cop 5 13 (by norm_num) (by norm_num) (by decide) 1 e3)),
        sum_divisors_mul_coprime (cop 3 5 (by norm_num) (by norm_num) (by decide) 1 1),
        sum_divisors_prime_pow_eq_sigmaPE (by norm_num), sum_divisors_prime_pow_eq_sigmaPE (by norm_num),
        sum_divisors_prime_pow_eq_sigmaPE (by norm_num), sum_divisors_prime_pow_eq_sigmaPE (by norm_num),
        sum_divisors_prime_pow_eq_sigmaPE (by norm_num), sum_divisors_prime_pow_eq_sigmaPE (by norm_num),
        sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
    norm_num [sigmaPE]
  have hlt2 := def_lt_2n hm_pos (hdef m (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  rw [hs] at hlt2
  have hmono2 : ∀ p e : ℕ, p.Prime → 2 ≤ e → (p ^ 2 + p + 1) * p ^ e ≤ p ^ 2 * sigmaPE p e := by
    intro p e hp he
    induction e with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => simp [sigmaPE]; ring_nf; omega
        | succ m =>
          have hk := ih (by omega)
          have hstep : sigmaPE p (m + 3) = sigmaPE p (m + 2) + p ^ (m + 3) := rfl
          have hlin : (p - 1) * sigmaPE p (m + 2) ≤ p ^ (m + 3) := by
            clear ih hk hstep
            suffices h : ∀ r : ℕ, (p - 1) * sigmaPE p r ≤ p ^ (r + 1) from h (m + 2)
            intro r; induction r with
            | zero => simp [sigmaPE]
            | succ t iht =>
              have ht : sigmaPE p (t + 1) = sigmaPE p t + p ^ (t + 1) := rfl
              rw [ht, Nat.mul_add]
              calc (p - 1) * sigmaPE p t + (p - 1) * p ^ (t + 1)
                  ≤ p ^ (t + 1) + (p - 1) * p ^ (t + 1) := Nat.add_le_add_right iht _
                _ = p ^ (t + 2) := by zify [hp.pos]; ring
          have hsplit : p ^ 2 * (p * sigmaPE p (m + 2)) = p ^ 2 * sigmaPE p (m + 2) + p ^ 2 * ((p - 1) * sigmaPE p (m + 2)) := by
            zify [hp.pos]; ring
          rw [hstep]
          calc (p ^ 2 + p + 1) * p ^ (m + 3) = p * ((p ^ 2 + p + 1) * p ^ (m + 2)) := by ring
            _ ≤ p * (p ^ 2 * sigmaPE p (m + 2)) := Nat.mul_le_mul_left p hk
            _ = p ^ 2 * (p * sigmaPE p (m + 2)) := by ring
            _ = p ^ 2 * sigmaPE p (m + 2) + p ^ 2 * ((p - 1) * sigmaPE p (m + 2)) := hsplit
            _ ≤ p ^ 2 * sigmaPE p (m + 2) + p ^ 2 * p ^ (m + 3) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hlin) _
            _ = p ^ 2 * (sigmaPE p (m + 2) + p ^ (m + 3)) := by ring
  have m3 := sigmaPE_ratio_mono_c4 (p := 13) (e := e3) (by norm_num) he3
  have m4 := sigmaPE_ratio_mono_c4 (p := 19) (e := e4) (by norm_num) he4
  have m5 := sigmaPE_ratio_mono_c4 (p := 23) (e := e5) (by norm_num) he5
  have m6 := sigmaPE_ratio_mono_c4 (p := 31) (e := e6) (by norm_num) he6
  have m7 := sigmaPE_ratio_mono_c4 (p := 43) (e := e7) (by norm_num) he7
  have hlt2' : 24 * (sigmaPE 13 e3 * sigmaPE 19 e4 * sigmaPE 23 e5 * sigmaPE 31 e6 * sigmaPE 43 e7) <
      2 * (15 * (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7)) := by
    dsimp [m] at hlt2; linarith
  rcases hbump with h3 | h4 | h5 | h6 | h7
  · exact absurd (Nat.le_of_mul_le_mul_right (by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hmono2 13 e3 (by norm_num) h3) m4) m5) m6) m7
      have hconst : 2 * (15 * (13 ^ 2 * 19 * 23 * 31 * 43)) ≤ 24 * ((13 ^ 2 + 13 + 1) * 20 * 24 * 32 * 44) := by norm_num
      have := Nat.mul_le_mul_left 24 h1; have := Nat.mul_le_mul_right (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) hconst
      linarith : (2 * (15 * (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7))) * (13 ^ 2 * 19 * 23 * 31 * 43) ≤
        (24 * (sigmaPE 13 e3 * sigmaPE 19 e4 * sigmaPE 23 e5 * sigmaPE 31 e6 * sigmaPE 43 e7)) * (13 ^ 2 * 19 * 23 * 31 * 43)) (by norm_num)) (not_le_of_gt hlt2')
  · exact absurd (Nat.le_of_mul_le_mul_right (by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m3 (hmono2 19 e4 (by norm_num) h4)) m5) m6) m7
      have hconst : 2 * (15 * (13 * 19 ^ 2 * 23 * 31 * 43)) ≤ 24 * (14 * (19 ^ 2 + 19 + 1) * 24 * 32 * 44) := by norm_num
      have := Nat.mul_le_mul_left 24 h1; have := Nat.mul_le_mul_right (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) hconst
      linarith : (2 * (15 * (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7))) * (13 * 19 ^ 2 * 23 * 31 * 43) ≤
        (24 * (sigmaPE 13 e3 * sigmaPE 19 e4 * sigmaPE 23 e5 * sigmaPE 31 e6 * sigmaPE 43 e7)) * (13 * 19 ^ 2 * 23 * 31 * 43)) (by norm_num)) (not_le_of_gt hlt2')
  · exact absurd (Nat.le_of_mul_le_mul_right (by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m3 m4) (hmono2 23 e5 (by norm_num) h5)) m6) m7
      have hconst : 2 * (15 * (13 * 19 * 23 ^ 2 * 31 * 43)) ≤ 24 * (14 * 20 * (23 ^ 2 + 23 + 1) * 32 * 44) := by norm_num
      have := Nat.mul_le_mul_left 24 h1; have := Nat.mul_le_mul_right (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) hconst
      linarith : (2 * (15 * (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7))) * (13 * 19 * 23 ^ 2 * 31 * 43) ≤
        (24 * (sigmaPE 13 e3 * sigmaPE 19 e4 * sigmaPE 23 e5 * sigmaPE 31 e6 * sigmaPE 43 e7)) * (13 * 19 * 23 ^ 2 * 31 * 43)) (by norm_num)) (not_le_of_gt hlt2')
  · exact absurd (Nat.le_of_mul_le_mul_right (by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m3 m4) m5) (hmono2 31 e6 (by norm_num) h6)) m7
      have hconst : 2 * (15 * (13 * 19 * 23 * 31 ^ 2 * 43)) ≤ 24 * (14 * 20 * 24 * (31 ^ 2 + 31 + 1) * 44) := by norm_num
      have := Nat.mul_le_mul_left 24 h1; have := Nat.mul_le_mul_right (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) hconst
      linarith : (2 * (15 * (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7))) * (13 * 19 * 23 * 31 ^ 2 * 43) ≤
        (24 * (sigmaPE 13 e3 * sigmaPE 19 e4 * sigmaPE 23 e5 * sigmaPE 31 e6 * sigmaPE 43 e7)) * (13 * 19 * 23 * 31 ^ 2 * 43)) (by norm_num)) (not_le_of_gt hlt2')
  · exact absurd (Nat.le_of_mul_le_mul_right (by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m3 m4) m5) m6) (hmono2 43 e7 (by norm_num) h7)
      have hconst : 2 * (15 * (13 * 19 * 23 * 31 * 43 ^ 2)) ≤ 24 * (14 * 20 * 24 * 32 * (43 ^ 2 + 43 + 1)) := by norm_num
      have := Nat.mul_le_mul_left 24 h1; have := Nat.mul_le_mul_right (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) hconst
      linarith : (2 * (15 * (13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7))) * (13 * 19 * 23 * 31 * 43 ^ 2) ≤
        (24 * (sigmaPE 13 e3 * sigmaPE 19 e4 * sigmaPE 23 e5 * sigmaPE 31 e6 * sigmaPE 43 e7)) * (13 * 19 * 23 * 31 * 43 ^ 2)) (by norm_num)) (not_le_of_gt hlt2')

private def B4_small : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 43, 57, 65, 69, 93, 95, 115, 129, 155, 195]
private def B4_rest : List ℕ := [215, 247, 285, 299, 345, 403, 437, 465, 559, 589, 645, 713, 741, 817, 897, 989, 1209, 1235, 1311, 1333, 1495, 1677, 1767, 2015, 2139, 2185, 2451, 2795, 2945, 2967, 3565, 3705, 3999, 4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8385, 8835, 9269, 10621, 10695, 12255, 12857, 13547, 14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405, 30659, 31863, 38285, 38571, 40641, 46345, 51987, 53105, 56373, 64285, 67735, 75981, 85215, 86645, 91977, 93955, 114855, 126635, 139035, 153295, 159315, 176111, 192855, 203205, 244283, 259935, 281865, 329251, 379905, 398567, 459885, 528333, 582521, 732849, 880555, 987753, 1195701, 1221415, 1646255, 1747563, 1992835, 2641665, 2912605, 3664245, 4938765, 5978505, 7572773, 8737815, 22718319, 37863865]
private def B4_all : List ℕ := B4_small ++ B4_rest

private lemma B4_small_cov : Covered B4_small.toFinset 32 1134 :=
  cov_of_dpMask B4_small 32 1134 (by decide) (by decide +kernel)

private lemma cov_chain_nat {lo : ℕ} :
    ∀ (vs : List ℕ) (D : Finset ℕ) (hi : ℕ),
      vs.Nodup → (∀ v ∈ vs, v ∉ D) → Covered D lo hi → lo ≤ hi →
      (vs.foldl (fun (acc : ℕ × Bool) v => (acc.1 + v, acc.2 && decide (v ≤ acc.1 - lo + 1))) (hi, true)).2 = true →
      Covered (D ∪ vs.toFinset) lo (hi + vs.sum)
  | [], D, hi, _, _, hcov, _, _ => by simpa using hcov
  | v :: vs, D, hi, hnod, hdisj, hcov, hle, hok => by
    have hnod' := List.nodup_cons.mp hnod
    have hvn : v ∉ D := hdisj v List.mem_cons_self
    have hv_step : v ≤ hi - lo + 1 := by
      have hfold : ∀ (ws : List ℕ) (a : ℕ) (b : Bool),
          (ws.foldl (fun (acc : ℕ × Bool) w => (acc.1 + w, acc.2 && decide (w ≤ acc.1 - lo + 1))) (a, b)).2 = true → b = true := by
        intro ws; induction ws with
        | nil => intro a b h; exact h
        | cons w ws ih => intro a b h; have := ih _ _ h; simp only [Bool.and_eq_true] at this; exact this.1
      have h1 := hfold vs (hi + v) (true && decide (v ≤ hi - lo + 1)) hok
      simpa using h1
    have hcov' := cov_insert hvn hcov hv_step hle
    have hdisj' : ∀ w ∈ vs, w ∉ insert v D := fun w hw hm =>
      (Finset.mem_insert.mp hm).elim (fun h => hnod'.1 (h ▸ hw)) (hdisj w (List.mem_cons_of_mem _ hw))
    have hok' : (vs.foldl (fun (acc : ℕ × Bool) w => (acc.1 + w, acc.2 && decide (w ≤ acc.1 - lo + 1))) (hi + v, true)).2 = true := by
      have hs : (v :: vs).foldl (fun (acc : ℕ × Bool) w => (acc.1 + w, acc.2 && decide (w ≤ acc.1 - lo + 1))) (hi, true) =
          vs.foldl (fun (acc : ℕ × Bool) w => (acc.1 + w, acc.2 && decide (w ≤ acc.1 - lo + 1))) (hi + v, true) := by
        simp [hv_step]
      rw [← hs]; exact hok
    have hres := cov_chain_nat vs (insert v D) (hi + v) hnod'.2 hdisj' hcov' (by omega) hok'
    have hu : insert v D ∪ vs.toFinset = D ∪ (v :: vs).toFinset := by ext x; simp
    rw [hu] at hres
    simpa [List.sum_cons, add_assoc] using hres

private lemma B4_all_ok : ∀ x ∈ B4_all.toFinset, x ∣ 113591595 ∧ x < 113591595 := by decide +kernel
private lemma B4_all_cov : Covered B4_all.toFinset 32 113490614 := by
  have hc := cov_chain_nat (lo := 32) B4_rest B4_small.toFinset 1134
    (by decide +kernel) (by decide +kernel) B4_small_cov (by decide) (by decide +kernel)
  have hu : B4_small.toFinset ∪ B4_rest.toFinset = B4_all.toFinset := by decide +kernel
  have hsum : 1134 + B4_rest.sum = 113490614 := by decide +kernel
  rw [hu, hsum] at hc
  exact hc

private lemma e_gt30_amgm2 {M sM Pmax q1 q2 : ℕ}
    (hs31 : 31 ≤ sM) (h2M : sM ≤ 2 * M) (hP : q1 * q2 ≤ Pmax) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hcond : (2 * M - sM) * Pmax + 31 ≥ 0 → ((2 * M - sM) * Pmax + 31) ^ 2 < 4 * sM ^ 2 * Pmax)
    (hineq : 2 * M * (q1 * q2) < sM * ((q1 + 1) * (q2 + 1))) :
    31 ≤ sM * ((q1 + 1) * (q2 + 1)) - 2 * M * (q1 * q2) := by
  by_contra hlt
  push Not at hlt
  set P := q1 * q2
  have hP_pos : 0 < P := Nat.mul_pos hq1 hq2
  have h1 : sM * (P + q1 + q2 + 1) ≤ 2 * M * P + 30 := by
    have : sM * ((q1 + 1) * (q2 + 1)) = sM * (P + q1 + q2 + 1) := by dsimp [P]; ring
    omega
  have h2 : sM * (q1 + q2) < (2 * M - sM) * P + 31 := by
    have hsplit : sM * (P + q1 + q2 + 1) = sM * P + sM * (q1 + q2) + sM := by ring
    zify [h2M] at h1 hsplit ⊢; linarith
  have hsq : 4 * P ≤ (q1 + q2) ^ 2 := by zify [show P = q1 * q2 from rfl]; nlinarith [sq_nonneg ((q1 : ℤ) - q2)]
  have h3 : 4 * sM ^ 2 * P ≤ (sM * (q1 + q2)) ^ 2 := by
    calc 4 * sM ^ 2 * P = sM ^ 2 * (4 * P) := by ring
      _ ≤ sM ^ 2 * (q1 + q2) ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = (sM * (q1 + q2)) ^ 2 := by ring
  have h4 : (sM * (q1 + q2)) ^ 2 < ((2 * M - sM) * P + 31) ^ 2 := Nat.pow_lt_pow_left h2 (by decide)
  have h5 : 4 * sM ^ 2 * P < ((2 * M - sM) * P + 31) ^ 2 := lt_of_le_of_lt h3 h4
  have hmono : ((2 * M - sM) * P + 31) ^ 2 * Pmax ≤ ((2 * M - sM) * Pmax + 31) ^ 2 * P := by
    by_cases h31 : 31 ≤ (2 * M - sM) * P
    · zify [h2M] at h31 ⊢
      have hdiff : ((2 * (M : ℤ) - sM) * Pmax + 31) ^ 2 * P - ((2 * (M : ℤ) - sM) * P + 31) ^ 2 * Pmax =
          ((Pmax : ℤ) - P) * (((2 * (M : ℤ) - sM) * P) * ((2 * (M : ℤ) - sM) * Pmax) - 31 ^ 2) := by ring
      have hPmax_ge : (2 * (M : ℤ) - sM) * P ≤ (2 * (M : ℤ) - sM) * Pmax :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hP) (by omega)
      have h31z : (31 : ℤ) ≤ (2 * (M : ℤ) - sM) * P := by exact_mod_cast h31
      have hsq_ge : (31 : ℤ) ^ 2 ≤ ((2 * (M : ℤ) - sM) * P) * ((2 * (M : ℤ) - sM) * Pmax) := by
        have hm := mul_le_mul h31z (le_trans h31z hPmax_ge) (by norm_num : (0 : ℤ) ≤ 31) (by linarith)
        linarith [show (31 : ℤ) * 31 = 31 ^ 2 by ring]
      have hnn : 0 ≤ ((Pmax : ℤ) - P) * (((2 * (M : ℤ) - sM) * P) * ((2 * (M : ℤ) - sM) * Pmax) - 31 ^ 2) :=
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hP)) (sub_nonneg.mpr hsq_ge)
      linarith
    · exfalso
      have hsmall : (2 * M - sM) * P + 31 ≤ 61 := by omega
      have h4_le : 4 * sM ^ 2 * P < 61 ^ 2 := lt_of_lt_of_le h5 (Nat.pow_le_pow_left hsmall 2)
      nlinarith
  have h6 : 4 * sM ^ 2 * P * Pmax < ((2 * M - sM) * Pmax + 31) ^ 2 * P := by
    calc 4 * sM ^ 2 * P * Pmax < ((2 * M - sM) * P + 31) ^ 2 * Pmax := Nat.mul_lt_mul_of_pos_right h5 (by omega)
      _ ≤ ((2 * M - sM) * Pmax + 31) ^ 2 * P := hmono
  have h7 : 4 * sM ^ 2 * Pmax < ((2 * M - sM) * Pmax + 31) ^ 2 := by
    have : (4 * sM ^ 2 * Pmax) * P < ((2 * M - sM) * Pmax + 31) ^ 2 * P := by linarith
    exact (Nat.mul_lt_mul_right hP_pos).mp this
  exact not_lt_of_ge (le_of_lt (hcond (Nat.zero_le _))) h7

private lemma zmod_ne_one_nat {p k : ℕ} (hk : 1 < k) (hlt : k < p) : (k : ZMod p) ≠ 1 := by
  intro h
  haveI : NeZero p := ⟨by omega⟩
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at this
  have h1 : (1 : ZMod p).val = 1 := by
    have hp1 : 1 < p := by omega
    rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from by simp, ZMod.val_natCast, Nat.mod_eq_of_lt hp1]
  omega

private def subprods : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => subprods ps ++ (subprods ps).map (· * p)

private lemma dvd_subprods_mem : ∀ (ps : List ℕ) (d : ℕ),
    (∀ p ∈ ps, p.Prime) → d ∣ ps.prod → d ∈ subprods ps
  | [], d, _, hd => by simp [subprods] at hd ⊢; exact hd
  | p :: ps, d, hps, hd => by
    have hp : p.Prime := hps p (by simp)
    have hrest : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    rw [List.prod_cons] at hd
    change d ∈ subprods ps ++ (subprods ps).map (· * p)
    by_cases hpd : p ∣ d
    · obtain ⟨k, rfl⟩ := hpd
      have hk : k ∣ ps.prod := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k, dvd_subprods_mem ps k hrest hk, mul_comm k p⟩)
    · have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      exact List.mem_append_left _ (dvd_subprods_mem ps d hrest (hcop.dvd_of_dvd_mul_left hd))

private lemma pr_2 : Nat.Prime 2 := by norm_num
private lemma pr_3 : Nat.Prime 3 := by norm_num
private lemma pr_5 : Nat.Prime 5 := by norm_num
private lemma pr_7 : Nat.Prime 7 := by norm_num
private lemma pr_13 : Nat.Prime 13 := by norm_num
private lemma pr_17 : Nat.Prime 17 := by norm_num
private lemma pr_29 : Nat.Prime 29 := by norm_num
private lemma pr_47 : Nat.Prime 47 := by norm_num
private lemma pr_53 : Nat.Prime 53 := by norm_num
private lemma pr_71 : Nat.Prime 71 := by norm_num
private lemma pr_97 : Nat.Prime 97 := by norm_num
private lemma pr_113 : Nat.Prime 113 := by norm_num
private lemma pr_139 : Nat.Prime 139 := by norm_num
private lemma pr_307 : Nat.Prime 307 := by norm_num
private lemma pr_389 : Nat.Prime 389 := by norm_num
private lemma pr_1601 : Nat.Prime 1601 := by norm_num
private lemma pr_1873 : Nat.Prime 1873 := by norm_num
private lemma pr_2281 : Nat.Prime 2281 := by norm_num
private lemma pr_3203 : Nat.Prime 3203 := by norm_num
private lemma pr_3701 : Nat.Prime 3701 := by norm_num
private lemma pr_6373 : Nat.Prime 6373 := by norm_num
private lemma pr_20809 : Nat.Prime 20809 := by norm_num
private lemma pr_61561 : Nat.Prime 61561 := by norm_num
private lemma pr_204377 : Nat.Prime 204377 := by norm_num
private lemma pr_684157 : Nat.Prime 684157 := by norm_num
private lemma pr_870413 : Nat.Prime 870413 := by norm_num
private lemma pr_904759 : Nat.Prime 904759 := by norm_num
private lemma pr_911293 : Nat.Prime 911293 := by norm_num
private lemma pr_3619037 : Nat.Prime 3619037 := by
  refine lucas_primality 3619037 (2 : ZMod 3619037) ?_ (fun q hq hd => ?_)
  · rw [show 3619037 - 1 = 3619036 from by norm_num]; reduce_mod_char
  · have he : 3619037 - 1 = [2 ^ 2, 904759 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3619037 - 1) / 2 = 1809518 from by norm_num]
      have h2 : (2 : ZMod 3619037) ^ 1809518 = ((3619036 : ℕ) : ZMod 3619037) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_904759).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3619037 - 1) / 904759 = 4 from by norm_num]
      have h2 : (2 : ZMod 3619037) ^ 4 = ((16 : ℕ) : ZMod 3619037) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_1933733899 : Nat.Prime 1933733899 := by
  refine lucas_primality 1933733899 (2 : ZMod 1933733899) ?_ (fun q hq hd => ?_)
  · rw [show 1933733899 - 1 = 1933733898 from by norm_num]; reduce_mod_char
  · have he : 1933733899 - 1 = [2 ^ 1, 3 ^ 4, 1873 ^ 1, 6373 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1933733899 - 1) / 2 = 966866949 from by norm_num]
      have h2 : (2 : ZMod 1933733899) ^ 966866949 = ((1933733898 : ℕ) : ZMod 1933733899) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1933733899 - 1) / 3 = 644577966 from by norm_num]
      have h2 : (2 : ZMod 1933733899) ^ 644577966 = ((1267022420 : ℕ) : ZMod 1933733899) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_1873).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1933733899 - 1) / 1873 = 1032426 from by norm_num]
      have h2 : (2 : ZMod 1933733899) ^ 1032426 = ((26876404 : ℕ) : ZMod 1933733899) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_6373).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1933733899 - 1) / 6373 = 303426 from by norm_num]
      have h2 : (2 : ZMod 1933733899) ^ 303426 = ((1919024328 : ℕ) : ZMod 1933733899) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_17729269 : Nat.Prime 17729269 := by
  refine lucas_primality 17729269 (6 : ZMod 17729269) ?_ (fun q hq hd => ?_)
  · rw [show 17729269 - 1 = 17729268 from by norm_num]; reduce_mod_char
  · have he : 17729269 - 1 = [2 ^ 2, 3 ^ 1, 71 ^ 1, 20809 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17729269 - 1) / 2 = 8864634 from by norm_num]
      have h2 : (6 : ZMod 17729269) ^ 8864634 = ((17729268 : ℕ) : ZMod 17729269) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17729269 - 1) / 3 = 5909756 from by norm_num]
      have h2 : (6 : ZMod 17729269) ^ 5909756 = ((10125871 : ℕ) : ZMod 17729269) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_71).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17729269 - 1) / 71 = 249708 from by norm_num]
      have h2 : (6 : ZMod 17729269) ^ 249708 = ((11436704 : ℕ) : ZMod 17729269) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_20809).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17729269 - 1) / 20809 = 852 from by norm_num]
      have h2 : (6 : ZMod 17729269) ^ 852 = ((8850361 : ℕ) : ZMod 17729269) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_179313826667 : Nat.Prime 179313826667 := by
  refine lucas_primality 179313826667 (2 : ZMod 179313826667) ?_ (fun q hq hd => ?_)
  · rw [show 179313826667 - 1 = 179313826666 from by norm_num]; reduce_mod_char
  · have he : 179313826667 - 1 = [2 ^ 1, 13 ^ 1, 389 ^ 1, 17729269 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (179313826667 - 1) / 2 = 89656913333 from by norm_num]
      have h2 : (2 : ZMod 179313826667) ^ 89656913333 = ((179313826666 : ℕ) : ZMod 179313826667) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (179313826667 - 1) / 13 = 13793371282 from by norm_num]
      have h2 : (2 : ZMod 179313826667) ^ 13793371282 = ((81963397146 : ℕ) : ZMod 179313826667) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_389).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (179313826667 - 1) / 389 = 460960994 from by norm_num]
      have h2 : (2 : ZMod 179313826667) ^ 460960994 = ((174976569093 : ℕ) : ZMod 179313826667) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_17729269).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (179313826667 - 1) / 17729269 = 10114 from by norm_num]
      have h2 : (2 : ZMod 179313826667) ^ 10114 = ((70911612698 : ℕ) : ZMod 179313826667) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_1536961 : Nat.Prime 1536961 := by
  refine lucas_primality 1536961 (7 : ZMod 1536961) ?_ (fun q hq hd => ?_)
  · rw [show 1536961 - 1 = 1536960 from by norm_num]; reduce_mod_char
  · have he : 1536961 - 1 = [2 ^ 6, 3 ^ 1, 5 ^ 1, 1601 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1536961 - 1) / 2 = 768480 from by norm_num]
      have h2 : (7 : ZMod 1536961) ^ 768480 = ((1536960 : ℕ) : ZMod 1536961) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1536961 - 1) / 3 = 512320 from by norm_num]
      have h2 : (7 : ZMod 1536961) ^ 512320 = ((199675 : ℕ) : ZMod 1536961) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1536961 - 1) / 5 = 307392 from by norm_num]
      have h2 : (7 : ZMod 1536961) ^ 307392 = ((1071639 : ℕ) : ZMod 1536961) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_1601).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1536961 - 1) / 1601 = 960 from by norm_num]
      have h2 : (7 : ZMod 1536961) ^ 960 = ((1483481 : ℕ) : ZMod 1536961) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_63104544739 : Nat.Prime 63104544739 := by
  refine lucas_primality 63104544739 (2 : ZMod 63104544739) ?_ (fun q hq hd => ?_)
  · rw [show 63104544739 - 1 = 63104544738 from by norm_num]; reduce_mod_char
  · have he : 63104544739 - 1 = [2 ^ 1, 3 ^ 2, 2281 ^ 1, 1536961 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63104544739 - 1) / 2 = 31552272369 from by norm_num]
      have h2 : (2 : ZMod 63104544739) ^ 31552272369 = ((63104544738 : ℕ) : ZMod 63104544739) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63104544739 - 1) / 3 = 21034848246 from by norm_num]
      have h2 : (2 : ZMod 63104544739) ^ 21034848246 = ((58152695126 : ℕ) : ZMod 63104544739) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2281).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63104544739 - 1) / 2281 = 27665298 from by norm_num]
      have h2 : (2 : ZMod 63104544739) ^ 27665298 = ((35159609433 : ℕ) : ZMod 63104544739) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_1536961).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63104544739 - 1) / 1536961 = 41058 from by norm_num]
      have h2 : (2 : ZMod 63104544739) ^ 41058 = ((16693939378 : ℕ) : ZMod 63104544739) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_4038690863297 : Nat.Prime 4038690863297 := by
  refine lucas_primality 4038690863297 (3 : ZMod 4038690863297) ?_ (fun q hq hd => ?_)
  · rw [show 4038690863297 - 1 = 4038690863296 from by norm_num]; reduce_mod_char
  · have he : 4038690863297 - 1 = [2 ^ 6, 63104544739 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4038690863297 - 1) / 2 = 2019345431648 from by norm_num]
      have h2 : (3 : ZMod 4038690863297) ^ 2019345431648 = ((4038690863296 : ℕ) : ZMod 4038690863297) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_63104544739).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4038690863297 - 1) / 63104544739 = 64 from by norm_num]
      have h2 : (3 : ZMod 4038690863297) ^ 64 = ((868389481330 : ℕ) : ZMod 4038690863297) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_10946513 : Nat.Prime 10946513 := by
  refine lucas_primality 10946513 (3 : ZMod 10946513) ?_ (fun q hq hd => ?_)
  · rw [show 10946513 - 1 = 10946512 from by norm_num]; reduce_mod_char
  · have he : 10946513 - 1 = [2 ^ 4, 684157 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10946513 - 1) / 2 = 5473256 from by norm_num]
      have h2 : (3 : ZMod 10946513) ^ 5473256 = ((10946512 : ℕ) : ZMod 10946513) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_684157).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10946513 - 1) / 684157 = 16 from by norm_num]
      have h2 : (3 : ZMod 10946513) ^ 16 = ((10207182 : ℕ) : ZMod 10946513) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_203028179 : Nat.Prime 203028179 := by
  refine lucas_primality 203028179 (2 : ZMod 203028179) ?_ (fun q hq hd => ?_)
  · rw [show 203028179 - 1 = 203028178 from by norm_num]; reduce_mod_char
  · have he : 203028179 - 1 = [2 ^ 1, 17 ^ 1, 97 ^ 1, 61561 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (203028179 - 1) / 2 = 101514089 from by norm_num]
      have h2 : (2 : ZMod 203028179) ^ 101514089 = ((203028178 : ℕ) : ZMod 203028179) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_17).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (203028179 - 1) / 17 = 11942834 from by norm_num]
      have h2 : (2 : ZMod 203028179) ^ 11942834 = ((113950319 : ℕ) : ZMod 203028179) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_97).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (203028179 - 1) / 97 = 2093074 from by norm_num]
      have h2 : (2 : ZMod 203028179) ^ 2093074 = ((62381072 : ℕ) : ZMod 203028179) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_61561).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (203028179 - 1) / 61561 = 3298 from by norm_num]
      have h2 : (2 : ZMod 203028179) ^ 3298 = ((17646583 : ℕ) : ZMod 203028179) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_106677628837911697 : Nat.Prime 106677628837911697 := by
  refine lucas_primality 106677628837911697 (5 : ZMod 106677628837911697) ?_ (fun q hq hd => ?_)
  · rw [show 106677628837911697 - 1 = 106677628837911696 from by norm_num]; reduce_mod_char
  · have he : 106677628837911697 - 1 = [2 ^ 4, 3 ^ 1, 10946513 ^ 1, 203028179 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106677628837911697 - 1) / 2 = 53338814418955848 from by norm_num]
      have h2 : (5 : ZMod 106677628837911697) ^ 53338814418955848 = ((106677628837911696 : ℕ) : ZMod 106677628837911697) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106677628837911697 - 1) / 3 = 35559209612637232 from by norm_num]
      have h2 : (5 : ZMod 106677628837911697) ^ 35559209612637232 = ((651277976666207 : ℕ) : ZMod 106677628837911697) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_10946513).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106677628837911697 - 1) / 10946513 = 9745352592 from by norm_num]
      have h2 : (5 : ZMod 106677628837911697) ^ 9745352592 = ((34348816818525309 : ℕ) : ZMod 106677628837911697) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_203028179).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106677628837911697 - 1) / 203028179 = 525432624 from by norm_num]
      have h2 : (5 : ZMod 106677628837911697) ^ 525432624 = ((2578157218040295 : ℕ) : ZMod 106677628837911697) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_10935517 : Nat.Prime 10935517 := by
  refine lucas_primality 10935517 (11 : ZMod 10935517) ?_ (fun q hq hd => ?_)
  · rw [show 10935517 - 1 = 10935516 from by norm_num]; reduce_mod_char
  · have he : 10935517 - 1 = [2 ^ 2, 3 ^ 1, 911293 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10935517 - 1) / 2 = 5467758 from by norm_num]
      have h2 : (11 : ZMod 10935517) ^ 5467758 = ((10935516 : ℕ) : ZMod 10935517) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10935517 - 1) / 3 = 3645172 from by norm_num]
      have h2 : (11 : ZMod 10935517) ^ 3645172 = ((2681377 : ℕ) : ZMod 10935517) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_911293).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10935517 - 1) / 911293 = 12 from by norm_num]
      have h2 : (11 : ZMod 10935517) ^ 12 = ((610823 : ℕ) : ZMod 10935517) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_65613103 : Nat.Prime 65613103 := by
  refine lucas_primality 65613103 (3 : ZMod 65613103) ?_ (fun q hq hd => ?_)
  · rw [show 65613103 - 1 = 65613102 from by norm_num]; reduce_mod_char
  · have he : 65613103 - 1 = [2 ^ 1, 3 ^ 1, 10935517 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65613103 - 1) / 2 = 32806551 from by norm_num]
      have h2 : (3 : ZMod 65613103) ^ 32806551 = ((65613102 : ℕ) : ZMod 65613103) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65613103 - 1) / 3 = 21871034 from by norm_num]
      have h2 : (3 : ZMod 65613103) ^ 21871034 = ((21161410 : ℕ) : ZMod 65613103) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_10935517).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65613103 - 1) / 10935517 = 6 from by norm_num]
      have h2 : (3 : ZMod 65613103) ^ 6 = ((729 : ℕ) : ZMod 65613103) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_6347674036633 : Nat.Prime 6347674036633 := by
  refine lucas_primality 6347674036633 (5 : ZMod 6347674036633) ?_ (fun q hq hd => ?_)
  · rw [show 6347674036633 - 1 = 6347674036632 from by norm_num]; reduce_mod_char
  · have he : 6347674036633 - 1 = [2 ^ 3, 3 ^ 1, 29 ^ 1, 139 ^ 1, 65613103 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6347674036633 - 1) / 2 = 3173837018316 from by norm_num]
      have h2 : (5 : ZMod 6347674036633) ^ 3173837018316 = ((6347674036632 : ℕ) : ZMod 6347674036633) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6347674036633 - 1) / 3 = 2115891345544 from by norm_num]
      have h2 : (5 : ZMod 6347674036633) ^ 2115891345544 = ((5882289475046 : ℕ) : ZMod 6347674036633) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_29).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6347674036633 - 1) / 29 = 218885311608 from by norm_num]
      have h2 : (5 : ZMod 6347674036633) ^ 218885311608 = ((2115226303318 : ℕ) : ZMod 6347674036633) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_139).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6347674036633 - 1) / 139 = 45666719688 from by norm_num]
      have h2 : (5 : ZMod 6347674036633) ^ 45666719688 = ((983212283923 : ℕ) : ZMod 6347674036633) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_65613103).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6347674036633 - 1) / 65613103 = 96744 from by norm_num]
      have h2 : (5 : ZMod 6347674036633) ^ 96744 = ((5439977814338 : ℕ) : ZMod 6347674036633) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
private lemma pr_11840341771227681433 : Nat.Prime 11840341771227681433 := by
  refine lucas_primality 11840341771227681433 (5 : ZMod 11840341771227681433) ?_ (fun q hq hd => ?_)
  · rw [show 11840341771227681433 - 1 = 11840341771227681432 from by norm_num]; reduce_mod_char
  · have he : 11840341771227681433 - 1 = [2 ^ 3, 3 ^ 2, 7 ^ 1, 3701 ^ 1, 6347674036633 ^ 1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11840341771227681433 - 1) / 2 = 5920170885613840716 from by norm_num]
      have h2 : (5 : ZMod 11840341771227681433) ^ 5920170885613840716 = ((11840341771227681432 : ℕ) : ZMod 11840341771227681433) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11840341771227681433 - 1) / 3 = 3946780590409227144 from by norm_num]
      have h2 : (5 : ZMod 11840341771227681433) ^ 3946780590409227144 = ((8551791054155440293 : ℕ) : ZMod 11840341771227681433) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11840341771227681433 - 1) / 7 = 1691477395889668776 from by norm_num]
      have h2 : (5 : ZMod 11840341771227681433) ^ 1691477395889668776 = ((10219395357956215240 : ℕ) : ZMod 11840341771227681433) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_3701).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11840341771227681433 - 1) / 3701 = 3199227714463032 from by norm_num]
      have h2 : (5 : ZMod 11840341771227681433) ^ 3199227714463032 = ((10563355644702950115 : ℕ) : ZMod 11840341771227681433) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr_6347674036633).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11840341771227681433 - 1) / 6347674036633 = 1865304 from by norm_num]
      have h2 : (5 : ZMod 11840341771227681433) ^ 1865304 = ((347085158390489446 : ℕ) : ZMod 11840341771227681433) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one_nat (by norm_num) (by norm_num)

private lemma e_ne30_2437 {q1 q2 : ℕ} (_hq1 : q1.Prime) (_hq1_lo : 2439 ≤ q1) (_hq2_lo : q1 + 2 ≤ q2)
    (_hP : q1 * q2 ≤ 3612420291) (he30 : 553626501120 * ((q1 + 1) * (q2 + 1)) = 2 * 276822717015 * (q1 * q2) + 30) : False := by
  have h1 : 690 ∣ 553626501120 * ((q1 + 1) * (q2 + 1)) := dvd_mul_of_dvd_left (by norm_num) _
  have h2 : 690 ∣ 2 * 276822717015 * (q1 * q2) := dvd_mul_of_dvd_left (by norm_num) _
  have h3 : 690 ∣ 30 := (Nat.dvd_add_right h2).mp (he30 ▸ h1)
  norm_num at h3


private lemma e_ne30_2441 {q1 q2 : ℕ} (_hq1 : q1.Prime) (_hq1_lo : 2443 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hP : q1 * q2 ≤ 3606500716) (he30 : 554534830080 * ((q1 + 1) * (q2 + 1)) = 2 * 277277083395 * (q1 * q2) + 30) : False := by
  have hred : 18484494336 * (q1 + 1) = (644557 * q1 - 18484494336) * q2 + 1 := by
    have h1 : 30 * (18484494336 * ((q1 + 1) * (q2 + 1))) = 30 * (18485138893 * (q1 * q2) + 1) := by
      have hm : 2 * 277277083395 = 30 * 18485138893 := by norm_num
      have hs : 554534830080 = 30 * 18484494336 := by norm_num
      linarith
    have h2 : 18484494336 * ((q1 + 1) * (q2 + 1)) = 18485138893 * (q1 * q2) + 1 :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 30) h1
    have hds : 644557 + 18484494336 = 18485138893 := by norm_num
    have hstep : 18484494336 * (q1 + 1) + 18484494336 * q1 * q2 + 18484494336 * q2 = 644557 * q1 * q2 + 18484494336 * q1 * q2 + 1 := by
      have := congrArg (· * (q1 * q2)) hds; linarith
    by_cases hle : 644557 * q1 ≤ 18484494336
    · exfalso
      have hlt : (644557 * q1) * q2 ≤ 18484494336 * q2 := Nat.mul_le_mul_right q2 hle
      have hle1 : 18484494336 * (q1 + 1) ≤ 1 := by linarith
      have : 18484494336 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18484494336 (Nat.succ_pos q1)) hle1
      norm_num at this
    · have hsub : (644557 * q1 - 18484494336) * q2 = 644557 * q1 * q2 - 18484494336 * q2 := Nat.sub_mul _ _ _
      have hge : 18484494336 * q2 ≤ 644557 * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.le_of_lt (Nat.lt_of_not_ge hle))
      have hadd_eq : 18484494336 * (q1 + 1) + 18484494336 * q2 = 644557 * q1 * q2 + 1 := by linarith
      rw [hsub]; zify [hge] at hadd_eq ⊢; linarith
  have hqd : 28678 ≤ q1 := by
    by_contra hlt
    have hq_le : q1 ≤ 28677 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hle : 644557 * q1 ≤ 18484494336 := le_trans (Nat.mul_le_mul_left 644557 hq_le) (by norm_num)
    have hzero : 644557 * q1 - 18484494336 = 0 := Nat.sub_eq_zero_of_le hle
    have h1 : 18484494336 * (q1 + 1) = 1 := by rw [hzero, zero_mul, zero_add] at hred; exact hred
    have : 18484494336 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18484494336 (Nat.succ_pos q1)) (le_of_eq h1)
    norm_num at this
  have hq1_le : q1 ≤ 60054 := by
    by_contra hgt
    have h1 : 60055 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have h2 : 60055 * 60055 ≤ q1 * q2 := Nat.mul_le_mul h1 (le_trans h1 (le_trans (Nat.le_add_right q1 2) hq2_lo))
    exact not_lt_of_ge (le_trans (by norm_num : 3606500716 + 1 ≤ 60055 * 60055) h2) (Nat.lt_succ_of_le hP)
  set dv := 644557 * q1 - 18484494336
  have hdv_lo : 111310 ≤ dv := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 644557 hqd) 18484494336
  have hdv_pos : 0 < dv := lt_of_lt_of_le (by norm_num : 0 < 111310) hdv_lo
  have hdv_hi : dv ≤ 20223731742 := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 644557 hq1_le) 18484494336
  have hdv_eq : dv + 18484494336 = 644557 * q1 :=
    Nat.sub_add_cancel (le_trans (by norm_num : 18484494336 ≤ 644557 * 28678) (Nat.mul_le_mul_left 644557 hqd))
  have hC_dvd : dv ∣ ([3203, 106677628837911697] : List ℕ).prod := by
    have hprod_C : ([3203, 106677628837911697] : List ℕ).prod = 341688445167831165491 := by norm_num
    rw [hprod_C]
    have hmul : 644557 * (18484494336 * (q1 + 1)) = 644557 * (dv * q2 + 1) := congrArg (644557 * ·) hred
    have hlhs : 644557 * (18484494336 * (q1 + 1)) = dv * 18484494336 + 18484494336 * (18484494336 + 644557) := by
      calc 644557 * (18484494336 * (q1 + 1)) = 18484494336 * (644557 * q1) + 18484494336 * 644557 := by ring
        _ = 18484494336 * (dv + 18484494336) + 18484494336 * 644557 := by rw [hdv_eq.symm]
        _ = dv * 18484494336 + 18484494336 * (18484494336 + 644557) := by ring
    have hrhs : 644557 * (dv * q2 + 1) = dv * (644557 * q2) + 644557 := by ring
    have hC_add : 341688445167831165491 + 644557 = 18484494336 * (18484494336 + 644557) := by norm_num
    have heq_C : dv * 18484494336 + 341688445167831165491 = dv * (644557 * q2) := by linarith
    refine ⟨644557 * q2 - 18484494336, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    exact Nat.eq_sub_of_add_eq' heq_C
  have hmem := dvd_subprods_mem [3203, 106677628837911697] dv (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_3203 | exact pr_106677628837911697) hC_dvd
  have hcheck : ∀ x ∈ subprods [3203, 106677628837911697],
      111310 ≤ x → x ≤ 20223731742 → (x + 18484494336) % 644557 ≠ 0 := by
    intro x hx hlo hhi
    simp only [subprods, List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | (norm_num at hlo; done) | (norm_num at hhi; done) | (norm_num; done)
  exact hcheck dv hmem hdv_lo hdv_hi (by rw [hdv_eq]; exact Nat.mul_mod_right 644557 q1)


private lemma e_ne30_2447 {q1 q2 : ℕ} (_hq1 : q1.Prime) (_hq1_lo : 2449 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hP : q1 * q2 ≤ 3597657641) (he30 : 555897323520 * ((q1 + 1) * (q2 + 1)) = 2 * 277958632965 * (q1 * q2) + 30) : False := by
  have hred : 18529910784 * (q1 + 1) = (664747 * q1 - 18529910784) * q2 + 1 := by
    have h1 : 30 * (18529910784 * ((q1 + 1) * (q2 + 1))) = 30 * (18530575531 * (q1 * q2) + 1) := by
      have hm : 2 * 277958632965 = 30 * 18530575531 := by norm_num
      have hs : 555897323520 = 30 * 18529910784 := by norm_num
      linarith
    have h2 : 18529910784 * ((q1 + 1) * (q2 + 1)) = 18530575531 * (q1 * q2) + 1 :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 30) h1
    have hds : 664747 + 18529910784 = 18530575531 := by norm_num
    have hstep : 18529910784 * (q1 + 1) + 18529910784 * q1 * q2 + 18529910784 * q2 = 664747 * q1 * q2 + 18529910784 * q1 * q2 + 1 := by
      have := congrArg (· * (q1 * q2)) hds; linarith
    by_cases hle : 664747 * q1 ≤ 18529910784
    · exfalso
      have hlt : (664747 * q1) * q2 ≤ 18529910784 * q2 := Nat.mul_le_mul_right q2 hle
      have hle1 : 18529910784 * (q1 + 1) ≤ 1 := by linarith
      have : 18529910784 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18529910784 (Nat.succ_pos q1)) hle1
      norm_num at this
    · have hsub : (664747 * q1 - 18529910784) * q2 = 664747 * q1 * q2 - 18529910784 * q2 := Nat.sub_mul _ _ _
      have hge : 18529910784 * q2 ≤ 664747 * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.le_of_lt (Nat.lt_of_not_ge hle))
      have hadd_eq : 18529910784 * (q1 + 1) + 18529910784 * q2 = 664747 * q1 * q2 + 1 := by linarith
      rw [hsub]; zify [hge] at hadd_eq ⊢; linarith
  have hqd : 27876 ≤ q1 := by
    by_contra hlt
    have hq_le : q1 ≤ 27875 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hle : 664747 * q1 ≤ 18529910784 := le_trans (Nat.mul_le_mul_left 664747 hq_le) (by norm_num)
    have hzero : 664747 * q1 - 18529910784 = 0 := Nat.sub_eq_zero_of_le hle
    have h1 : 18529910784 * (q1 + 1) = 1 := by rw [hzero, zero_mul, zero_add] at hred; exact hred
    have : 18529910784 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18529910784 (Nat.succ_pos q1)) (le_of_eq h1)
    norm_num at this
  have hq1_le : q1 ≤ 59980 := by
    by_contra hgt
    have h1 : 59981 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have h2 : 59981 * 59981 ≤ q1 * q2 := Nat.mul_le_mul h1 (le_trans h1 (le_trans (Nat.le_add_right q1 2) hq2_lo))
    exact not_lt_of_ge (le_trans (by norm_num : 3597657641 + 1 ≤ 59981 * 59981) h2) (Nat.lt_succ_of_le hP)
  set dv := 664747 * q1 - 18529910784
  have hdv_lo : 576588 ≤ dv := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 664747 hqd) 18529910784
  have hdv_pos : 0 < dv := lt_of_lt_of_le (by norm_num : 0 < 576588) hdv_lo
  have hdv_hi : dv ≤ 21341614276 := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 664747 hq1_le) 18529910784
  have hdv_eq : dv + 18529910784 = 664747 * q1 :=
    Nat.sub_add_cancel (le_trans (by norm_num : 18529910784 ≤ 664747 * 27876) (Nat.mul_le_mul_left 664747 hqd))
  have hC_dvd : dv ∣ ([29, 11840341771227681433] : List ℕ).prod := by
    have hprod_C : ([29, 11840341771227681433] : List ℕ).prod = 343369911365602761557 := by norm_num
    rw [hprod_C]
    have hmul : 664747 * (18529910784 * (q1 + 1)) = 664747 * (dv * q2 + 1) := congrArg (664747 * ·) hred
    have hlhs : 664747 * (18529910784 * (q1 + 1)) = dv * 18529910784 + 18529910784 * (18529910784 + 664747) := by
      calc 664747 * (18529910784 * (q1 + 1)) = 18529910784 * (664747 * q1) + 18529910784 * 664747 := by ring
        _ = 18529910784 * (dv + 18529910784) + 18529910784 * 664747 := by rw [hdv_eq.symm]
        _ = dv * 18529910784 + 18529910784 * (18529910784 + 664747) := by ring
    have hrhs : 664747 * (dv * q2 + 1) = dv * (664747 * q2) + 664747 := by ring
    have hC_add : 343369911365602761557 + 664747 = 18529910784 * (18529910784 + 664747) := by norm_num
    have heq_C : dv * 18529910784 + 343369911365602761557 = dv * (664747 * q2) := by linarith
    refine ⟨664747 * q2 - 18529910784, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    exact Nat.eq_sub_of_add_eq' heq_C
  have hmem := dvd_subprods_mem [29, 11840341771227681433] dv (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_29 | exact pr_11840341771227681433) hC_dvd
  have hcheck : ∀ x ∈ subprods [29, 11840341771227681433],
      576588 ≤ x → x ≤ 21341614276 → (x + 18529910784) % 664747 ≠ 0 := by
    intro x hx hlo hhi
    simp only [subprods, List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | (norm_num at hlo; done) | (norm_num at hhi; done) | (norm_num; done)
  exact hcheck dv hmem hdv_lo hdv_hi (by rw [hdv_eq]; exact Nat.mul_mod_right 664747 q1)


private lemma e_ne30_2459 {q1 q2 : ℕ} (_hq1 : q1.Prime) (_hq1_lo : 2461 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hP : q1 * q2 ≤ 3580100955) (he30 : 558622310400 * ((q1 + 1) * (q2 + 1)) = 2 * 279321732105 * (q1 * q2) + 30) : False := by
  have hred : 18620743680 * (q1 + 1) = (705127 * q1 - 18620743680) * q2 + 1 := by
    have h1 : 30 * (18620743680 * ((q1 + 1) * (q2 + 1))) = 30 * (18621448807 * (q1 * q2) + 1) := by
      have hm : 2 * 279321732105 = 30 * 18621448807 := by norm_num
      have hs : 558622310400 = 30 * 18620743680 := by norm_num
      linarith
    have h2 : 18620743680 * ((q1 + 1) * (q2 + 1)) = 18621448807 * (q1 * q2) + 1 :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 30) h1
    have hds : 705127 + 18620743680 = 18621448807 := by norm_num
    have hstep : 18620743680 * (q1 + 1) + 18620743680 * q1 * q2 + 18620743680 * q2 = 705127 * q1 * q2 + 18620743680 * q1 * q2 + 1 := by
      have := congrArg (· * (q1 * q2)) hds; linarith
    by_cases hle : 705127 * q1 ≤ 18620743680
    · exfalso
      have hlt : (705127 * q1) * q2 ≤ 18620743680 * q2 := Nat.mul_le_mul_right q2 hle
      have hle1 : 18620743680 * (q1 + 1) ≤ 1 := by linarith
      have : 18620743680 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18620743680 (Nat.succ_pos q1)) hle1
      norm_num at this
    · have hsub : (705127 * q1 - 18620743680) * q2 = 705127 * q1 * q2 - 18620743680 * q2 := Nat.sub_mul _ _ _
      have hge : 18620743680 * q2 ≤ 705127 * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.le_of_lt (Nat.lt_of_not_ge hle))
      have hadd_eq : 18620743680 * (q1 + 1) + 18620743680 * q2 = 705127 * q1 * q2 + 1 := by linarith
      rw [hsub]; zify [hge] at hadd_eq ⊢; linarith
  have hqd : 26408 ≤ q1 := by
    by_contra hlt
    have hq_le : q1 ≤ 26407 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hle : 705127 * q1 ≤ 18620743680 := le_trans (Nat.mul_le_mul_left 705127 hq_le) (by norm_num)
    have hzero : 705127 * q1 - 18620743680 = 0 := Nat.sub_eq_zero_of_le hle
    have h1 : 18620743680 * (q1 + 1) = 1 := by rw [hzero, zero_mul, zero_add] at hred; exact hred
    have : 18620743680 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18620743680 (Nat.succ_pos q1)) (le_of_eq h1)
    norm_num at this
  have hq1_le : q1 ≤ 59833 := by
    by_contra hgt
    have h1 : 59834 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have h2 : 59834 * 59834 ≤ q1 * q2 := Nat.mul_le_mul h1 (le_trans h1 (le_trans (Nat.le_add_right q1 2) hq2_lo))
    exact not_lt_of_ge (le_trans (by norm_num : 3580100955 + 1 ≤ 59834 * 59834) h2) (Nat.lt_succ_of_le hP)
  set dv := 705127 * q1 - 18620743680
  have hdv_lo : 250136 ≤ dv := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 705127 hqd) 18620743680
  have hdv_pos : 0 < dv := lt_of_lt_of_le (by norm_num : 0 < 250136) hdv_lo
  have hdv_hi : dv ≤ 23569120111 := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 705127 hq1_le) 18620743680
  have hdv_eq : dv + 18620743680 = 705127 * q1 :=
    Nat.sub_add_cancel (le_trans (by norm_num : 18620743680 ≤ 705127 * 26408) (Nat.mul_le_mul_left 705127 hqd))
  have hC_dvd : dv ∣ ([1933733899, 179313826667] : List ℕ).prod := by
    have hprod_C : ([1933733899, 179313826667] : List ℕ).prod = 346745225185388084633 := by norm_num
    rw [hprod_C]
    have hmul : 705127 * (18620743680 * (q1 + 1)) = 705127 * (dv * q2 + 1) := congrArg (705127 * ·) hred
    have hlhs : 705127 * (18620743680 * (q1 + 1)) = dv * 18620743680 + 18620743680 * (18620743680 + 705127) := by
      calc 705127 * (18620743680 * (q1 + 1)) = 18620743680 * (705127 * q1) + 18620743680 * 705127 := by ring
        _ = 18620743680 * (dv + 18620743680) + 18620743680 * 705127 := by rw [hdv_eq.symm]
        _ = dv * 18620743680 + 18620743680 * (18620743680 + 705127) := by ring
    have hrhs : 705127 * (dv * q2 + 1) = dv * (705127 * q2) + 705127 := by ring
    have hC_add : 346745225185388084633 + 705127 = 18620743680 * (18620743680 + 705127) := by norm_num
    have heq_C : dv * 18620743680 + 346745225185388084633 = dv * (705127 * q2) := by linarith
    refine ⟨705127 * q2 - 18620743680, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    exact Nat.eq_sub_of_add_eq' heq_C
  have hmem := dvd_subprods_mem [1933733899, 179313826667] dv (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_1933733899 | exact pr_179313826667) hC_dvd
  have hcheck : ∀ x ∈ subprods [1933733899, 179313826667],
      250136 ≤ x → x ≤ 23569120111 → (x + 18620743680) % 705127 ≠ 0 := by
    intro x hx hlo hhi
    simp only [subprods, List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | (norm_num at hlo; done) | (norm_num at hhi; done) | (norm_num; done)
  exact hcheck dv hmem hdv_lo hdv_hi (by rw [hdv_eq]; exact Nat.mul_mod_right 705127 q1)


private lemma e_ne30_2467 {q1 q2 : ℕ} (_hq1 : q1.Prime) (_hq1_lo : 2469 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hP : q1 * q2 ≤ 3568491386) (he30 : 560438968320 * ((q1 + 1) * (q2 + 1)) = 2 * 280230464865 * (q1 * q2) + 30) : False := by
  have hred : 18681298944 * (q1 + 1) = (732047 * q1 - 18681298944) * q2 + 1 := by
    have h1 : 30 * (18681298944 * ((q1 + 1) * (q2 + 1))) = 30 * (18682030991 * (q1 * q2) + 1) := by
      have hm : 2 * 280230464865 = 30 * 18682030991 := by norm_num
      have hs : 560438968320 = 30 * 18681298944 := by norm_num
      linarith
    have h2 : 18681298944 * ((q1 + 1) * (q2 + 1)) = 18682030991 * (q1 * q2) + 1 :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 30) h1
    have hds : 732047 + 18681298944 = 18682030991 := by norm_num
    have hstep : 18681298944 * (q1 + 1) + 18681298944 * q1 * q2 + 18681298944 * q2 = 732047 * q1 * q2 + 18681298944 * q1 * q2 + 1 := by
      have := congrArg (· * (q1 * q2)) hds; linarith
    by_cases hle : 732047 * q1 ≤ 18681298944
    · exfalso
      have hlt : (732047 * q1) * q2 ≤ 18681298944 * q2 := Nat.mul_le_mul_right q2 hle
      have hle1 : 18681298944 * (q1 + 1) ≤ 1 := by linarith
      have : 18681298944 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18681298944 (Nat.succ_pos q1)) hle1
      norm_num at this
    · have hsub : (732047 * q1 - 18681298944) * q2 = 732047 * q1 * q2 - 18681298944 * q2 := Nat.sub_mul _ _ _
      have hge : 18681298944 * q2 ≤ 732047 * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.le_of_lt (Nat.lt_of_not_ge hle))
      have hadd_eq : 18681298944 * (q1 + 1) + 18681298944 * q2 = 732047 * q1 * q2 + 1 := by linarith
      rw [hsub]; zify [hge] at hadd_eq ⊢; linarith
  have hqd : 25520 ≤ q1 := by
    by_contra hlt
    have hq_le : q1 ≤ 25519 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hle : 732047 * q1 ≤ 18681298944 := le_trans (Nat.mul_le_mul_left 732047 hq_le) (by norm_num)
    have hzero : 732047 * q1 - 18681298944 = 0 := Nat.sub_eq_zero_of_le hle
    have h1 : 18681298944 * (q1 + 1) = 1 := by rw [hzero, zero_mul, zero_add] at hred; exact hred
    have : 18681298944 ≤ 1 := le_trans (Nat.le_mul_of_pos_right 18681298944 (Nat.succ_pos q1)) (le_of_eq h1)
    norm_num at this
  have hq1_le : q1 ≤ 59736 := by
    by_contra hgt
    have h1 : 59737 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have h2 : 59737 * 59737 ≤ q1 * q2 := Nat.mul_le_mul h1 (le_trans h1 (le_trans (Nat.le_add_right q1 2) hq2_lo))
    exact not_lt_of_ge (le_trans (by norm_num : 3568491386 + 1 ≤ 59737 * 59737) h2) (Nat.lt_succ_of_le hP)
  set dv := 732047 * q1 - 18681298944
  have hdv_lo : 540496 ≤ dv := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 732047 hqd) 18681298944
  have hdv_pos : 0 < dv := lt_of_lt_of_le (by norm_num : 0 < 540496) hdv_lo
  have hdv_hi : dv ≤ 25048260648 := by
    dsimp [dv]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 732047 hq1_le) 18681298944
  have hdv_eq : dv + 18681298944 = 732047 * q1 :=
    Nat.sub_add_cancel (le_trans (by norm_num : 18681298944 ≤ 732047 * 25520) (Nat.mul_le_mul_left 732047 hqd))
  have hC_dvd : dv ∣ ([47, 53, 113, 307, 4038690863297] : List ℕ).prod := by
    have hprod_C : ([47, 53, 113, 307, 4038690863297] : List ℕ).prod = 349004605823942841457 := by norm_num
    rw [hprod_C]
    have hmul : 732047 * (18681298944 * (q1 + 1)) = 732047 * (dv * q2 + 1) := congrArg (732047 * ·) hred
    have hlhs : 732047 * (18681298944 * (q1 + 1)) = dv * 18681298944 + 18681298944 * (18681298944 + 732047) := by
      calc 732047 * (18681298944 * (q1 + 1)) = 18681298944 * (732047 * q1) + 18681298944 * 732047 := by ring
        _ = 18681298944 * (dv + 18681298944) + 18681298944 * 732047 := by rw [hdv_eq.symm]
        _ = dv * 18681298944 + 18681298944 * (18681298944 + 732047) := by ring
    have hrhs : 732047 * (dv * q2 + 1) = dv * (732047 * q2) + 732047 := by ring
    have hC_add : 349004605823942841457 + 732047 = 18681298944 * (18681298944 + 732047) := by norm_num
    have heq_C : dv * 18681298944 + 349004605823942841457 = dv * (732047 * q2) := by linarith
    refine ⟨732047 * q2 - 18681298944, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    exact Nat.eq_sub_of_add_eq' heq_C
  have hmem := dvd_subprods_mem [47, 53, 113, 307, 4038690863297] dv (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_47 | exact pr_53 | exact pr_113 | exact pr_307 | exact pr_4038690863297) hC_dvd
  have hcheck : ∀ x ∈ subprods [47, 53, 113, 307, 4038690863297],
      540496 ≤ x → x ≤ 25048260648 → (x + 18681298944) % 732047 ≠ 0 := by
    intro x hx hlo hhi
    simp only [subprods, List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (norm_num at hlo; done) | (norm_num at hhi; done) | (norm_num; done)
  exact hcheck dv hmem hdv_lo hdv_hi (by rw [hdv_eq]; exact Nat.mul_mod_right 732047 q1)


private lemma prime_2424_2471 {p : ℕ} (hp : p.Prime) (hlo : 2424 ≤ p) (hhi : p ≤ 2471) :
    p = 2437 ∨ p = 2441 ∨ p = 2447 ∨ p = 2459 ∨ p = 2467 := by
  interval_cases p
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | exact absurd hp (by norm_num)

private lemma e_gt30_B4 {p q1 q2 : ℕ} (hp : p.Prime) (hq1 : q1.Prime)
    (hp_lo : 2251 ≤ p) (hp_hi : p ≤ 2471) (hq1m : p + 2 ≤ q1) (hq2m : q1 + 2 ≤ q2)
    (hbound : 113591595 * p * q1 * q2 < 10 ^ 21)
    (hab : 2 * (113591595 * p) * (q1 * q2) < (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)))
    (hmod30 : ((227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) - 2 * (113591595 * p) * (q1 * q2)) % 60 = 30) :
    32 ≤ (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) - 2 * (113591595 * p) * (q1 * q2) := by
  set e := (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) - 2 * (113591595 * p) * (q1 * q2)
  suffices hne30 : e ≠ 30 by omega
  intro he30_eq
  have he30 : (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) = 2 * (113591595 * p) * (q1 * q2) + 30 := by
    dsimp [e] at he30_eq; omega
  have hM_le : 227082240 * (p + 1) ≤ 2 * (113591595 * p) := by nlinarith
  have hPmax_gen : q1 * q2 ≤ (10 ^ 21 - 1) / (113591595 * p) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have h1 : q1 * q2 * (113591595 * p) = 113591595 * p * q1 * q2 := by ring
      rw [h1]; exact Nat.le_sub_one_of_lt hbound)
  by_cases hfp : p = 2437 ∨ p = 2441 ∨ p = 2447 ∨ p = 2459 ∨ p = 2467
  · rcases hfp with rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_2437 hq1 (by omega) hq2m (by omega) he30
    · exact e_ne30_2441 hq1 (by omega) hq2m (by omega) he30
    · exact e_ne30_2447 hq1 (by omega) hq2m (by omega) he30
    · exact e_ne30_2459 hq1 (by omega) hq2m (by omega) he30
    · exact e_ne30_2467 hq1 (by omega) hq2m (by omega) he30
  · have hP2423 : (2 * (113591595 * p) - 227082240 * (p + 1)) * ((10 ^ 21 - 1) / (113591595 * p)) + 31 < 0 ∨
        ((2 * (113591595 * p) - 227082240 * (p + 1)) * ((10 ^ 21 - 1) / (113591595 * p)) + 31) ^ 2 < 4 * (227082240 * (p + 1)) ^ 2 * ((10 ^ 21 - 1) / (113591595 * p)) := by
      right
      have hsub : 2 * (113591595 * p) - 227082240 * (p + 1) = 100950 * p - 227082240 := by
        have h1 : 2 * (113591595 * p) = 2 * 113591595 * p := by ring
        have h2 : 227082240 * (p + 1) = 227082240 * p + 227082240 := by ring
        have h3 : 2 * 113591595 - 227082240 = 100950 := by norm_num
        have h4 : 227082240 ≤ 2 * 113591595 := by norm_num
        have h5 : 227082240 ≤ 100950 * p := by
          calc 227082240 ≤ 100950 * 2251 := by norm_num
            _ ≤ 100950 * p := Nat.mul_le_mul_left _ hp_lo
        zify [hM_le, h4, h5] at h1 h2 h3 ⊢; linarith
      have hp_le2423 : p ≤ 2423 := by
        by_contra hgt
        exact hfp (prime_2424_2471 hp (by omega) hp_hi)
      have hPm_le : (10 ^ 21 - 1) / (113591595 * p) ≤ 3911000000 :=
        Nat.div_le_of_le_mul (le_trans (by norm_num : 10 ^ 21 - 1 ≤ (113591595 * 2251) * 3911000000) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp_lo)))
      have hPm_ge : 3562000000 ≤ (10 ^ 21 - 1) / (113591595 * p) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp_hi)) (by norm_num : 3562000000 * (113591595 * 2471) ≤ 10 ^ 21 - 1))
      rw [hsub]
      have hslope : (100950 * p - 227082240) * 2424 ≤ (100950 * 2423 - 227082240) * (p + 1) := by
        have hs_p : 227082240 ≤ 100950 * p := le_trans (by norm_num : 227082240 ≤ 100950 * 2251) (Nat.mul_le_mul_left _ hp_lo)
        have hs_2423 : 227082240 ≤ 100950 * 2423 := by norm_num
        zify [hs_p, hs_2423]
        have hdiff : ((100950 * 2423 - 227082240 : ℤ) * (p + 1)) - ((100950 * p - 227082240 : ℤ) * 2424) =
            (2423 - p) * (100950 + 227082240) := by ring
        have hnn : 0 ≤ (2423 - (p : ℤ)) * (100950 + 227082240) :=
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hp_le2423)) (by norm_num)
        linarith
      set P0 := (10 ^ 21 - 1) / (113591595 * p)
      have hLHS : ((100950 * p - 227082240) * P0 + 31) * 2424 ≤ (100950 * 2423 - 227082240) * (p + 1) * P0 + 31 * 2424 := by
        calc ((100950 * p - 227082240) * P0 + 31) * 2424 = ((100950 * p - 227082240) * 2424) * P0 + 31 * 2424 := by ring
          _ ≤ ((100950 * 2423 - 227082240) * (p + 1)) * P0 + 31 * 2424 := Nat.add_le_add_right (Nat.mul_le_mul_right P0 hslope) _
          _ = (100950 * 2423 - 227082240) * (p + 1) * P0 + 31 * 2424 := by ring
      have h1_sq : (((100950 * p - 227082240) * P0 + 31) * 2424) ^ 2 ≤ ((100950 * 2423 - 227082240) * P0 + 34) ^ 2 * (p + 1) ^ 2 := by
        have h31 : 31 * 2424 ≤ 34 * (p + 1) := by
          calc 31 * 2424 ≤ 34 * 2252 := by norm_num
            _ ≤ 34 * (p + 1) := Nat.mul_le_mul_left 34 (Nat.succ_le_succ hp_lo)
        have hle1 : (100950 * 2423 - 227082240) * (p + 1) * P0 + 31 * 2424 ≤ ((100950 * 2423 - 227082240) * P0 + 34) * (p + 1) := by
          have hr : ((100950 * 2423 - 227082240) * P0 + 34) * (p + 1) = (100950 * 2423 - 227082240) * (p + 1) * P0 + 34 * (p + 1) := by ring
          rw [hr]; exact Nat.add_le_add_left h31 _
        simpa [mul_pow] using Nat.pow_le_pow_left (le_trans hLHS hle1) 2
      have h2_sc : ((100950 * 2423 - 227082240) * P0 + 34) ^ 2 < 4 * (2424 * 227082240) ^ 2 * P0 := by
        have hL : (3562000000 : ℤ) ≤ P0 := by exact_mod_cast hPm_ge
        have hU : (P0 : ℤ) ≤ 3911000000 := by exact_mod_cast hPm_le
        set a : ℤ := 100950 * 2423 - 227082240
        set c : ℤ := 4 * (2424 * 227082240) ^ 2
        have hconv : ((3911000000 : ℤ) - 3562000000) * ((a * P0 + 34) ^ 2 - c * P0) =
            (P0 - 3562000000) * ((a * 3911000000 + 34) ^ 2 - c * 3911000000) +
            (3911000000 - P0) * ((a * 3562000000 + 34) ^ 2 - c * 3562000000) -
            a ^ 2 * ((3911000000 : ℤ) - 3562000000) * (P0 - 3562000000) * (3911000000 - P0) := by ring
        have hfL : (a * 3562000000 + 34) ^ 2 - c * 3562000000 < 0 := by dsimp [a, c]; norm_num
        have hfU : (a * 3911000000 + 34) ^ 2 - c * 3911000000 < 0 := by dsimp [a, c]; norm_num
        have hmax : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → 0 < x + y → ∀ f1 f2 : ℤ, f1 < 0 → f2 < 0 → x * f1 + y * f2 < 0 := by
          intro x y hx hy hxy f1 f2 h1 h2
          rcases lt_or_eq_of_le hx with hxp | rfl
          · linarith [mul_neg_of_pos_of_neg hxp h1, mul_nonpos_of_nonneg_of_nonpos hy (le_of_lt h2)]
          · simp at hxy ⊢; exact mul_neg_of_pos_of_neg hxy h2
        have hpos_sum := hmax (P0 - 3562000000) (3911000000 - P0) (sub_nonneg.mpr hL) (sub_nonneg.mpr hU) (by linarith) _ _ hfU hfL
        have ht3 : 0 ≤ a ^ 2 * ((3911000000 : ℤ) - 3562000000) * (P0 - 3562000000) * (3911000000 - P0) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) (by norm_num)) (sub_nonneg.mpr hL)) (sub_nonneg.mpr hU)
        have hprod_neg : ((3911000000 : ℤ) - 3562000000) * ((a * P0 + 34) ^ 2 - c * P0) < 0 := by linarith
        have hneg : ((a * P0 + 34) ^ 2 - c * P0 : ℤ) < 0 := by
          by_contra hnn; push Not at hnn
          exact not_le_of_gt hprod_neg (mul_nonneg (by norm_num) hnn)
        have hcast : ((100950 * 2423 - 227082240) * P0 + 34) ^ 2 < 4 * (2424 * 227082240) ^ 2 * P0 := by
          have hz : ((100950 * 2423 - 227082240 : ℕ) : ℤ) = a := by dsimp [a]
          have hltz : (((100950 * 2423 - 227082240) * P0 + 34) ^ 2 : ℕ) < (4 * (2424 * 227082240) ^ 2 * P0 : ℕ) := by
            refine Nat.lt_of_not_ge fun hge => ?_
            have hgez : ((4 * (2424 * 227082240) ^ 2 * P0 : ℕ) : ℤ) ≤ (((100950 * 2423 - 227082240) * P0 + 34) ^ 2 : ℕ) := by exact_mod_cast hge
            push_cast [hz] at hgez
            dsimp [a, c] at hneg
            linarith
          exact hltz
        exact hcast
      have h3_fin := Nat.mul_lt_mul_of_pos_right h2_sc (by positivity : 0 < (p + 1) ^ 2)
      have h4_eq : (((100950 * p - 227082240) * P0 + 31) ^ 2) * 2424 ^ 2 < (4 * (227082240 * (p + 1)) ^ 2 * P0) * 2424 ^ 2 := by
        have hL : (((100950 * p - 227082240) * P0 + 31) * 2424) ^ 2 = (((100950 * p - 227082240) * P0 + 31) ^ 2) * 2424 ^ 2 := by ring
        have hR : 4 * (2424 * 227082240) ^ 2 * P0 * (p + 1) ^ 2 = (4 * (227082240 * (p + 1)) ^ 2 * P0) * 2424 ^ 2 := by ring
        rw [← hL, ← hR]; exact lt_of_le_of_lt h1_sq h3_fin
      exact Nat.lt_of_mul_lt_mul_right h4_eq
    have hge31 := e_gt30_amgm2 (le_trans (by norm_num : 31 ≤ 227082240) (Nat.le_mul_of_pos_right _ (by omega))) hM_le hPmax_gen (by omega) (by omega)
      (fun _ => hP2423.resolve_left (by omega)) hab
    omega

private lemma close_C4_mid {p ep q1 f1 q2 f2 : ℕ}
    (hp : p.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hp_lo : 2251 ≤ p) (hp_hi : p ≤ 2471)
    (hq1m : p + 2 ≤ q1) (hq2m : q1 + 2 ≤ q2)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hbound : 113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) : False := by
  have hep1 : ep = 1 := by
    by_contra h
    have h2 : 2 ≤ ep := by omega
    have hge : 10 ^ 21 ≤ 113591595 * 2251 ^ 2 * 2253 * 2255 := by norm_num
    have hle : 113591595 * 2251 ^ 2 * 2253 * 2255 ≤ 113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hp_lo 2) (Nat.pow_le_pow_right hp.pos h2))) (le_trans (by omega) (Nat.le_self_pow (by omega) q1))) (le_trans (by omega) (Nat.le_self_pow (by omega) q2))
    omega
  have hf1_1 : f1 = 1 := by
    by_contra h
    have h2 : 2 ≤ f1 := by omega
    have hge : 10 ^ 21 ≤ 113591595 * 2251 * 2253 ^ 2 * 2255 := by norm_num
    have hle : 113591595 * 2251 * 2253 ^ 2 * 2255 ≤ 113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hp_lo (Nat.le_self_pow (by omega) p))) (le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq1.pos h2))) (le_trans (by omega) (Nat.le_self_pow (by omega) q2))
    omega
  have hf2_1 : f2 = 1 := by
    by_contra h
    have h2 : 2 ≤ f2 := by omega
    have hge : 10 ^ 21 ≤ 113591595 * 2251 * 2253 * 2255 ^ 2 := by norm_num
    have hle : 113591595 * 2251 * 2253 * 2255 ^ 2 ≤ 113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hp_lo (Nat.le_self_pow (by omega) p))) (le_trans (by omega) (Nat.le_self_pow (by omega) q1))) (le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq2.pos h2))
    omega
  subst hep1; subst hf1_1; subst hf2_1
  simp only [pow_one] at hbound hweird hdef
  set B1 := 113591595 * p
  set B2 := B1 * q1
  set n := B2 * q2
  have hn_eq : 113591595 * p * q1 * q2 = n := rfl
  have hcopB4 : ∀ r : ℕ, r.Prime → 45 ≤ r → r.Coprime 113591595 := fun r hr hr45 =>
    hr.coprime_iff_not_dvd.mpr fun hd => by
      have : r ∣ 3 * 5 * 13 * 19 * 23 * 31 * 43 := hd
      rcases hr.dvd_mul.mp this with h1 | h43
      · rcases hr.dvd_mul.mp h1 with h2 | h31
        · rcases hr.dvd_mul.mp h2 with h3 | h23
          · rcases hr.dvd_mul.mp h3 with h4 | h19
            · rcases hr.dvd_mul.mp h4 with h5 | h13
              · rcases hr.dvd_mul.mp h5 with h6 | h5'
                · have := Nat.le_of_dvd (by decide) h6; omega
                · have := Nat.le_of_dvd (by decide) h5'; omega
              · have := Nat.le_of_dvd (by decide) h13; omega
            · have := Nat.le_of_dvd (by decide) h19; omega
          · have := Nat.le_of_dvd (by decide) h23; omega
        · have := Nat.le_of_dvd (by decide) h31; omega
      · have := Nat.le_of_dvd (by decide) h43; omega
  have hp_c : p.Coprime 113591595 := hcopB4 p hp (by omega)
  have hq1_c : q1.Coprime B1 := (hcopB4 q1 hq1 (by omega)).mul_right ((Nat.coprime_primes hq1 hp).mpr (by omega))
  have hq2_c : q2.Coprime B2 := ((hcopB4 q2 hq2 (by omega)).mul_right ((Nat.coprime_primes hq2 hp).mpr (by omega))).mul_right ((Nat.coprime_primes hq2 hq1).mpr (by omega))
  have hsB4 : ∑ d ∈ (113591595 : ℕ).divisors, d = 227082240 := by
    have : (113591595 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 * 31 ^ 1 * 43 ^ 1 := by norm_num
    rw [this]
    have cop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb h => (Nat.coprime_primes ha hb).mpr (ne_of_lt h)
    rw [sum_divisors_mul_coprime (by norm_num), sum_divisors_mul_coprime (by norm_num),
        sum_divisors_mul_coprime (by norm_num), sum_divisors_mul_coprime (by norm_num),
        sum_divisors_mul_coprime (by norm_num), sum_divisors_mul_coprime (by norm_num)]
    norm_num
  have hs_n : ∑ d ∈ n.divisors, d = (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) := by
    dsimp [n, B2, B1]
    rw [sum_divisors_mul_coprime hq2_c.symm, sum_divisors_mul_coprime hq1_c.symm,
        sum_divisors_mul_coprime hp_c.symm, hsB4,
        show ∑ d ∈ p.divisors, d = p + 1 by rw [← pow_one p, sum_divisors_prime_pow_eq_sigmaPE hp 1]; simp [sigmaPE]; ring,
        show ∑ d ∈ q1.divisors, d = q1 + 1 by rw [← pow_one q1, sum_divisors_prime_pow_eq_sigmaPE hq1 1]; simp [sigmaPE]; ring,
        show ∑ d ∈ q2.divisors, d = q2 + 1 by rw [← pow_one q2, sum_divisors_prime_pow_eq_sigmaPE hq2 1]; simp [sigmaPE]; ring]
    ring
  have habund := Nat.abundant_iff_sum_divisors.mp hweird.1
  have hab : 2 * (113591595 * p) * (q1 * q2) < (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) := by
    rw [hs_n] at habund; dsimp [n, B2, B1] at habund; linarith
  have hodd_n : Odd n := by
    dsimp [n, B2, B1]
    exact (((by decide : Odd 113591595).mul (hp.odd_of_ne_two (by omega))).mul (hq1.odd_of_ne_two (by omega))).mul (hq2.odd_of_ne_two (by omega))
  have hmod30 : ((227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) - 2 * (113591595 * p) * (q1 * q2)) % 60 = 30 := by
    have h60 : ((227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1))) % 60 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 60 ∣ 227082240) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    have h15 : (113591595 * p * (q1 * q2)) % 15 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 15 ∣ 113591595) _) _)
    have h2 : (113591595 * p * (q1 * q2)) % 2 = 1 := Nat.odd_iff.mp (by simpa [n, B2, B1, mul_assoc] using hodd_n)
    have h30 : (2 * (113591595 * p) * (q1 * q2)) % 60 = 30 := by
      have hm : (113591595 * p * (q1 * q2)) % 30 = 15 := by omega
      have hrew : 2 * (113591595 * p) * (q1 * q2) = 2 * (113591595 * p * (q1 * q2)) := by ring
      rw [hrew]; omega
    omega
  have he32 := e_gt30_B4 hp hq1 hp_lo hp_hi hq1m hq2m hbound hab hmod30
  have hB1_pos : 0 < B1 := by dsimp [B1]; exact Nat.mul_pos (by norm_num) hp.pos
  have hB2_pos : 0 < B2 := by dsimp [B2]; exact Nat.mul_pos hB1_pos hq1.pos
  have hn_pos : 0 < n := by dsimp [n]; exact Nat.mul_pos hB2_pos hq2.pos
  have hstep1 : 32 * p + 32 ≤ 113490614 + 1 := by omega
  obtain ⟨P1, hP1, hc1⟩ := cov_mul_qpow (lo := 32) hp hp_c (by decide) (by omega) B4_all_ok B4_all_cov hstep1 1 (le_refl 1)
  have hP1' : ∀ x ∈ P1, x ∣ B1 ∧ x < B1 := by simpa [B1, pow_one] using hP1
  have hc1' : Covered P1 32 (113490614 * p) := by simpa [pow_one] using hc1
  have hstep2 : 32 * q1 + 32 ≤ 113490614 * p + 1 := by
    have h1 : 113591595 * p * q1 * (q1 + 2) < 10 ^ 21 := by
      have : 113591595 * p * q1 * (q1 + 2) ≤ n := Nat.mul_le_mul_left _ hq2m
      exact lt_of_le_of_lt this hbound
    have hq1_ub : q1 ≤ 440000 := by
      by_contra hgt
      have hq1_g : 440001 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hm : 113591595 * 2251 * 440001 * 440003 ≤ 113591595 * p * q1 * (q1 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp_lo) hq1_g) (Nat.add_le_add_right hq1_g 2)
      exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 113591595 * 2251 * 440001 * 440003) hm) h1
    nlinarith
  obtain ⟨P2, hP2, hc2⟩ := cov_mul_qpow (lo := 32) hq1 hq1_c (by decide) (by nlinarith) hP1' hc1' hstep2 1 (le_refl 1)
  have hP2' : ∀ x ∈ P2, x ∣ B2 ∧ x < B2 := by simpa [B2, pow_one] using hP2
  have hc2' : Covered P2 32 (113490614 * p * q1) := by simpa [pow_one] using hc2
  -- Even stronger: lift P1 through q1 with cov_mul_qpow_full? Even simpler:
  -- Wait: hiB4 * p * q1 = 0.999111 * B2, and we only need e <= hiB4 * p * q1 * q2!
  have hB2_def : B2.Deficient := hdef B2 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos hq2.one_lt⟩)
  have hstep3 : 32 * q2 + 32 ≤ 113490614 * p * q1 + 1 := by
    have hq2_ub : q2 ≤ 1800000 := by
      by_contra hgt
      have hq2_g : 1800001 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hq1_g : 2253 ≤ q1 := le_trans (Nat.add_le_add_right hp_lo 2) hq1m
      have hm : 113591595 * 2251 * 2253 * 1800001 ≤ n := by
        dsimp [n, B2, B1]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 hp_lo) hq1_g) hq2_g
      exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 113591595 * 2251 * 2253 * 1800001) hm) hbound
    nlinarith
  obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow (lo := 32) hq2 hq2_c (by decide) (by nlinarith) hP2' hc2' hstep3 1 (le_refl 1)
  have hP3' : ∀ x ∈ P3, x ∣ n ∧ x < n := by simpa [n, pow_one] using hP3
  have hc3' : Covered P3 32 (113490614 * p * q1 * q2) := by simpa [pow_one] using hc3
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_eq : e = (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) - 2 * (113591595 * p) * (q1 * q2) := by
    dsimp [e]; rw [hs_n]; dsimp [n, B2, B1]; ring_nf
  have he_hi : e ≤ 113490614 * p * q1 * q2 := by
    have h1 : ∑ d ∈ n.divisors, d = (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) := hs_n
    have h2 : (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) ≤ 2 * n + 113490614 * p * q1 * q2 := by
      have : 2 * n = 2 * 113591595 * p * q1 * q2 := by dsimp [n, B2, B1]; ring
      rw [this]
      -- (227082240*(p+1)*(q1+1)*(q2+1)) <= (2*113591595+113490614)*p*q1*q2!
      -- Check: sB4/B4 = 1.999111, (p+1)/p * (q1+1)/q1 * (q2+1)/q2 <= 2252/2251 * 2254/2253 * 2256/2255 = 1.001333 -> prod = 2.001776 < 2 + 0.999111!
      have hp1 : (p + 1) * 2251 ≤ 2252 * p := by linarith
      have hq1_1 : (q1 + 1) * 2253 ≤ 2254 * q1 := by
        have : 2253 ≤ q1 := le_trans (Nat.add_le_add_right hp_lo 2) hq1m; linarith
      have hq2_1 : (q2 + 1) * 2255 ≤ 2256 * q2 := by
        have : 2255 ≤ q2 := le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right hp_lo 2) hq1m) 2) hq2m; linarith
      have hprod : (p + 1) * (q1 + 1) * (q2 + 1) * (2251 * 2253 * 2255) ≤ (2252 * 2254 * 2256) * (p * q1 * q2) := by
        calc _ = ((p + 1) * 2251) * ((q1 + 1) * 2253) * ((q2 + 1) * 2255) := by ring
          _ ≤ (2252 * p) * (2254 * q1) * (2256 * q2) := Nat.mul_le_mul (Nat.mul_le_mul hp1 hq1_1) hq2_1
          _ = _ := by ring
      have hc : 227082240 * (2252 * 2254 * 2256) ≤ (2 * 113591595 + 113490614) * (2251 * 2253 * 2255) := by norm_num
      have hfin : (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) * (2251 * 2253 * 2255) ≤ (2 * 113591595 + 113490614) * (p * q1 * q2) * (2251 * 2253 * 2255) := by
        calc _ = 227082240 * ((p + 1) * (q1 + 1) * (q2 + 1) * (2251 * 2253 * 2255)) := by ring
          _ ≤ 227082240 * ((2252 * 2254 * 2256) * (p * q1 * q2)) := Nat.mul_le_mul_left _ hprod
          _ = (227082240 * (2252 * 2254 * 2256)) * (p * q1 * q2) := by ring
          _ ≤ ((2 * 113591595 + 113490614) * (2251 * 2253 * 2255)) * (p * q1 * q2) := Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right (by linarith) (by norm_num : 0 < 2251 * 2253 * 2255)
    dsimp [e]; omega
  obtain ⟨t, ht, hsum⟩ := hc3' e (by omega) he_hi
  exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3' (dvd_refl _) hn_pos)) hsum)

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1
  dsimp only
  intro ⟨h2473, h2475⟩ xs ys ⟨hxs, hys, hlen⟩ ⟨hall, hpw⟩ hbound hweird hdef
  have hxsl : xs.length = 7 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at hxsl)
  rcases hxs with _ | ⟨⟨_, h1a, h1b, h1c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h2a, h2b, h2c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h3a, h3b, _⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h4a, h4b, _⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h5a, h5b, _⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h6a, h6b, _⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h7a, h7b, _⟩, _⟩
  dsimp only at h1a h1b h1c h2a h2b h2c h3a h3b h4a h4b h5a h5b h6a h6b h7a h7b
  subst h1a; subst h2a; subst h3a; subst h4a; subst h5a; subst h6a; subst h7a
  have he1 : e1 = 1 := (h1c rfl).symm
  have he2 : e2 = 1 := (h2c rfl).symm
  subst he1; subst he2
  rcases ys with _ | ⟨⟨q0, f0⟩, _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | _⟩⟩⟩
  all_goals try (exfalso; simp at hlen)
  dsimp only [List.foldr] at hys
  rcases hys with ⟨hq0_lo, _, hq0, _, hf0, hq1_lo, _, hq1, _, hf1, hq2_lo, _, hq2, _, hf2, _⟩
  have hn_eq : (([(3, 1), (5, 1), (13, e3), (19, e4), (23, e5), (31, e6), (43, e7)] ++ [(q0, f0), (q1, f1), (q2, f2)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod =
      (3 * 5 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7) * (q0 ^ f0 * (q1 ^ f1 * q2 ^ f2)) := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  rw [hn_eq] at hbound hweird hdef
  have hno_bump : e3 = 1 ∧ e4 = 1 ∧ e5 = 1 ∧ e6 = 1 ∧ e7 = 1 := by
    by_contra hnb
    have hbump : 2 ≤ e3 ∨ 2 ≤ e4 ∨ 2 ≤ e5 ∨ 2 ≤ e6 ∨ 2 ≤ e7 := by omega
    have hpos : 0 < 3 * 5 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5 * 31 ^ e6 * 43 ^ e7 := by positivity
    have hgt1 : 1 < q0 ^ f0 * (q1 ^ f1 * q2 ^ f2) := by
      have hq0_gt : 1 < q0 ^ f0 := Nat.one_lt_pow (by omega) hq0.one_lt
      have hq1_ge : 1 ≤ q1 ^ f1 := Nat.one_le_pow _ _ hq1.pos
      have hq2_ge : 1 ≤ q2 ^ f2 := Nat.one_le_pow _ _ hq2.pos
      exact lt_of_lt_of_le hq0_gt (Nat.le_mul_of_pos_right _ (Nat.mul_pos hq1_ge hq2_ge))
    exact not_def_B4_bump h3b h4b h5b h6b h7b hbump (dvd_mul_right _ _) (lt_mul_of_one_lt_right hpos hgt1) hdef
  rcases hno_bump with ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hxs_ok : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true)]
      [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1)] := by
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
    exact List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ List.Forall₂.nil
  by_cases hge2475 : 2475 ≤ q0
  · rw [← hn_eq] at hbound hweird hdef
    exact h2475 [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1)] [(q0, f0), (q1, f1), (q2, f2)]
      ⟨hxs_ok, ⟨hge2475, by omega, hq0, hq0.odd_of_ne_two (by omega), hf0, hq1_lo, by omega, hq1, hq1.odd_of_ne_two (by omega), hf1, hq2_lo, by omega, hq2, hq2.odd_of_ne_two (by omega), hf2, trivial⟩, rfl⟩
      ⟨hall, hpw⟩ hbound hweird hdef
  by_cases heq2473 : q0 = 2473
  · subst heq2473
    rw [← hn_eq] at hbound hweird hdef
    exact h2473 [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (2473, f0)] [(q1, f1), (q2, f2)]
      ⟨by
        refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ ?_
        exact List.Forall₂.cons ⟨by norm_num, rfl, hf0, fun h => by cases h⟩ List.Forall₂.nil,
       ⟨by omega, by omega, hq1, hq1.odd_of_ne_two (by omega), hf1, hq2_lo, by omega, hq2, hq2.odd_of_ne_two (by omega), hf2, trivial⟩, rfl⟩
      ⟨by simpa using hall, by simpa using hpw⟩ (by simpa using hbound) (by simpa using hweird) (by simpa using hdef)
  have hq0_le2471 : q0 ≤ 2471 := by rcases hq0.eq_two_or_odd with rfl | _ <;> omega
  by_cases hle2249 : q0 ≤ 2249
  · have hprod_eq : (3 * 5 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 * 31 ^ 1 * 43 ^ 1) * (q0 ^ f0 * (q1 ^ f1 * q2 ^ f2)) =
        (3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 * 31 ^ 1 * 43 ^ 1 * q0 ^ f0) * (q1 ^ f1 * q2 ^ f2) := by ring
    rw [hprod_eq] at hdef
    have hpos : 0 < 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 * 31 ^ 1 * 43 ^ 1 * q0 ^ f0 := by positivity
    have hgt1 : 1 < q1 ^ f1 * q2 ^ f2 := by
      have : 1 < q1 ^ f1 := Nat.one_lt_pow (by omega) hq1.one_lt
      have : 1 ≤ q2 ^ f2 := Nat.one_le_pow _ _ hq2.pos
      nlinarith
    exact not_def_of_ratio_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hq0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1) hf0
      (dvd_mul_right _ _) (lt_mul_of_one_lt_right hpos hgt1) hdef (by nlinarith)
  · have hq0_ge2251 : 2251 ≤ q0 := by rcases hq0.eq_two_or_odd with rfl | _ <;> omega
    have hrw : (3 * 5 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 * 31 ^ 1 * 43 ^ 1) * (q0 ^ f0 * (q1 ^ f1 * q2 ^ f2)) =
        113591595 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := by norm_num; ring
    rw [hrw] at hbound hweird hdef
    exact close_C4_mid hq0 hq1 hq2 hq0_ge2251 hq0_le2471 hq1_lo hq2_lo hf0 hf1 hf2 hbound hweird hdef

end E470_C4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := E470_C4.main_proof

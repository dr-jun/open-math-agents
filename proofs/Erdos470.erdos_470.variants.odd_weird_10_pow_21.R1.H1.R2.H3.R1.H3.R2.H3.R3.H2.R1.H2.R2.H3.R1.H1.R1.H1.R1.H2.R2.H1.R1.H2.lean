import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1
import Mathlib

namespace E470_1155_1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2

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



private lemma sum_div_1155 : ∑ d ∈ (1155 : ℕ).divisors, d = 2304 := by
  have h1 : (1155 : ℕ) = 3 ^ 1 * (5 ^ 1 * (7 ^ 1 * 11 ^ 1)) := by norm_num
  rw [h1]
  rw [sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide)]
  simp only [sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3),
             sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 5),
             sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 7),
             sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 11)]
  norm_num [sigmaPE]

private lemma not_weird_1155_mul_q2 {B2 q2 hi2 : ℕ} {P2 Psm : Finset ℕ}
    (hB2_pos : 0 < B2) (hB2_def : B2.Deficient) (h2_sB2 : 2 ∣ ∑ d ∈ B2.divisors, d)
    (hq2 : q2.Prime) (hq2_lo : 1000 ≤ q2) (hcop : q2.Coprime B2)
    (hP2 : ∀ x ∈ P2, x ∣ B2 ∧ x < B2) (hcov2 : Covered P2 1158 hi2)
    (hhi2_big : 9 * B2 ≤ 10 * hi2) (hB2_big : 10 ^ 9 ≤ B2)
    (hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2)
    (hPsm : ∀ x ∈ Psm, x ∣ B2 ∧ x < B2)
    (hmod : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ Psm, ∑ d ∈ t, d = s)
    (h1155_dvd : 1155 ∣ B2)
    (h12_sig : 12 ∣ ∑ d ∈ (B2 * q2).divisors, d)
    (h3_B2 : 3 ∣ B2) (hodd_B2 : Odd B2)
    (hq2_big_cond : hi2 + 1 < 1158 * q2 + 1158)
    (hweird : (B2 * q2).Weird) : False := by
  have hsig_mul : ∑ d ∈ (B2 * q2).divisors, d = (∑ d ∈ B2.divisors, d) * (q2 + 1) := by
    have hsq : ∑ d ∈ q2.divisors, d = q2 + 1 := by
      have := sum_divisors_prime_pow_eq_sigmaPE hq2 1
      simp only [pow_one, sigmaPE] at this; rw [this]; ring
    rw [sum_divisors_mul_coprime hcop.symm, hsq]
  set sB2 := ∑ d ∈ B2.divisors, d
  have hsB2_lt : sB2 < 2 * B2 := def_sig hB2_pos hB2_def
  set dv := 2 * B2 - sB2
  have hdv_eq : sB2 + dv = 2 * B2 := by omega
  have hdv_even : 2 ∣ dv := (Nat.dvd_sub_iff_left hsB2_lt.le h2_sB2).mpr (dvd_mul_right 2 B2)
  have hdv_ge2 : 2 ≤ dv := Nat.le_of_dvd (by omega) hdv_even
  set e := (∑ d ∈ (B2 * q2).divisors, d) - 2 * (B2 * q2)
  have hsig_gt : 2 * (B2 * q2) < sB2 * (q2 + 1) := by
    rw [← hsig_mul]; exact Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_eq : e + dv * q2 = sB2 := by
    have hmul : sB2 * (q2 + 1) + dv * q2 = 2 * (B2 * q2) + sB2 := by
      have h1 : sB2 * (q2 + 1) = sB2 * q2 + sB2 := by ring
      have h2 : sB2 * q2 + dv * q2 = 2 * (B2 * q2) := by
        calc sB2 * q2 + dv * q2 = (sB2 + dv) * q2 := by ring
          _ = 2 * B2 * q2 := by rw [hdv_eq]
          _ = 2 * (B2 * q2) := by ring
      omega
    have he_def : e + 2 * (B2 * q2) = sB2 * (q2 + 1) := by
      dsimp [e]; rw [hsig_mul]; exact Nat.sub_add_cancel (le_of_lt hsig_gt)
    omega
  have hodd_n : Odd (B2 * q2) := hodd_B2.mul (hq2.odd_of_ne_two (by omega))
  have he_mod12 : e % 12 = 6 := by
    have h12 : (∑ d ∈ (B2 * q2).divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig
    have h3 : (B2 * q2) % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_B2.trans (dvd_mul_right B2 q2))
    have h2 : (B2 * q2) % 2 = 1 := Nat.odd_iff.mp hodd_n
    have he_def : e + 2 * (B2 * q2) = ∑ d ∈ (B2 * q2).divisors, d :=
      Nat.sub_add_cancel (le_of_lt (Nat.abundant_iff_sum_divisors.mp hweird.1))
    omega
  have hn_pos : 0 < B2 * q2 := Nat.mul_pos hB2_pos hq2.pos
  have hq2_lt_B2 : q2 < B2 := by nlinarith
  have hpp : (B2 * q2).Pseudoperfect := by
    by_cases h0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := hmod e h0 he_mod12
      exact pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 q2) hn_pos)) hsum
    · by_cases h1 : e ≤ hi2
      · obtain ⟨t, ht, hsum⟩ := hcov2 e (by omega) h1
        exact pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP2 (dvd_mul_right B2 q2) hn_pos)) hsum
      · have hadd_mq : ∀ m : ℕ, m ∣ 1155 → m * q2 ≤ e - 1158 → e ≤ hi2 + m * q2 →
            (B2 * q2).Pseudoperfect := by
          intro m hm hlo_m hhi_m
          obtain ⟨t, ht, hsum⟩ := hcov2 (e - m * q2) (by omega) (by omega)
          have hmq_not : m * q2 ∉ t := by
            intro hmem
            have hd : m * q2 ∣ B2 := (hP2 _ (ht hmem)).1
            have hqB : q2 ∣ B2 := dvd_trans (dvd_mul_left q2 m) hd
            exact hq2.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q2) hqB))
          have hmq_prop : m * q2 ∈ (B2 * q2).properDivisors := by
            refine Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right (hm.trans h1155_dvd) q2, ?_⟩
            have hm_lt : m < B2 := lt_of_le_of_lt (Nat.le_of_dvd (by decide) hm) (by omega)
            exact Nat.mul_lt_mul_of_pos_right hm_lt hq2.pos
          have hsub : insert (m * q2) t ⊆ (B2 * q2).properDivisors :=
            Finset.insert_subset hmq_prop (ht.trans (prop_subset_of_dvd hP2 (dvd_mul_right B2 q2) hn_pos))
          refine pseudoperfect_of_excess_subset hweird.1 hsub ?_
          rw [Finset.sum_insert hmq_not, hsum]; omega
        by_cases h3 : B2 + 1158 ≤ e
        · have he_sub_hi : e - B2 ≤ hi2 := by
            have h2q2_le : 2 * q2 ≤ dv * q2 := Nat.mul_le_mul_right q2 hdv_ge2
            have hB2_le_q2 : B2 ≤ 1350 * q2 := by omega
            have hgap_lt : sB2 - (B2 + hi2) ≤ 2 * q2 := by
              have : 20000 * (sB2 - (B2 + hi2)) ≤ 1350 * q2 := le_trans hgap_small hB2_le_q2
              omega
            omega
          obtain ⟨t, ht, hsum⟩ := hcov2 (e - B2) (by omega) he_sub_hi
          have hB2_not : B2 ∉ t := fun h => lt_irrefl B2 (hP2 B2 (ht h)).2
          have hsub : insert B2 t ⊆ (B2 * q2).properDivisors :=
            Finset.insert_subset (Nat.mem_properDivisors.mpr ⟨dvd_mul_right B2 q2, lt_mul_of_one_lt_right hB2_pos hq2.one_lt⟩)
              (ht.trans (prop_subset_of_dvd hP2 (dvd_mul_right B2 q2) hn_pos))
          refine pseudoperfect_of_excess_subset hweird.1 hsub ?_
          rw [Finset.sum_insert hB2_not, hsum]; omega
        · by_cases hq_big : 5 * q2 ≤ 3 * B2
          · have hq_range : ∃ m : ℕ, m ∣ 1155 ∧ B2 ≤ 5 * (m * q2) ∧ 5 * (m * q2) ≤ 3 * B2 := by
              by_cases hc1 : B2 ≤ 5 * q2
              · exact ⟨1, by decide, by omega, by omega⟩
              by_cases hc3 : B2 ≤ 5 * (3 * q2)
              · exact ⟨3, by decide, hc3, by omega⟩
              by_cases hc5 : B2 ≤ 5 * (5 * q2)
              · exact ⟨5, by decide, hc5, by omega⟩
              by_cases hc7 : B2 ≤ 5 * (7 * q2)
              · exact ⟨7, by decide, hc7, by omega⟩
              by_cases hc11 : B2 ≤ 5 * (11 * q2)
              · exact ⟨11, by decide, hc11, by omega⟩
              by_cases hc15 : B2 ≤ 5 * (15 * q2)
              · exact ⟨15, by decide, hc15, by omega⟩
              by_cases hc21 : B2 ≤ 5 * (21 * q2)
              · exact ⟨21, by decide, hc21, by omega⟩
              by_cases hc33 : B2 ≤ 5 * (33 * q2)
              · exact ⟨33, by decide, hc33, by omega⟩
              by_cases hc35 : B2 ≤ 5 * (35 * q2)
              · exact ⟨35, by decide, hc35, by omega⟩
              by_cases hc55 : B2 ≤ 5 * (55 * q2)
              · exact ⟨55, by decide, hc55, by omega⟩
              by_cases hc77 : B2 ≤ 5 * (77 * q2)
              · exact ⟨77, by decide, hc77, by omega⟩
              by_cases hc105 : B2 ≤ 5 * (105 * q2)
              · exact ⟨105, by decide, hc105, by omega⟩
              by_cases hc165 : B2 ≤ 5 * (165 * q2)
              · exact ⟨165, by decide, hc165, by omega⟩
              by_cases hc231 : B2 ≤ 5 * (231 * q2)
              · exact ⟨231, by decide, hc231, by omega⟩
              by_cases hc385 : B2 ≤ 5 * (385 * q2)
              · exact ⟨385, by decide, hc385, by omega⟩
              · refine ⟨1155, by decide, ?_, ?_⟩ <;> omega
            obtain ⟨m, hm, hmlo, hmhi⟩ := hq_range
            exact hadd_mq m hm (by omega) (by omega)
          · have hdv_eq2 : dv = 2 := by
              have hdv_lt4 : dv < 4 := by
                have h1 : dv * (3 * B2) < dv * (5 * q2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
                have h2 : dv * (5 * q2) = 5 * (dv * q2) := by ring
                have h3 : dv * q2 < 2 * B2 := by omega
                have h4 : dv * (3 * B2) < 4 * (3 * B2) := by omega
                exact Nat.lt_of_mul_lt_mul_right h4
              rcases hdv_even with ⟨k, hk⟩; omega
            have he2q : e + 2 * q2 = sB2 := by rw [hdv_eq2] at he_eq; exact he_eq
            exfalso; omega
  exact hweird.2 hpp


private lemma base_cov_1153_1187 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset 1158 22211 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] 1158 22211 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1187 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1187_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1580745705 ∧ x < 1580745705) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1580745705 ≤ 10 * hi ∧ hi < 1580745705 ∧ 3158673408 ≤ 1580745705 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, x ∣ 1580745705 ∧ x < 1580745705 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, ∀ v ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 4105833, 6843055, 9580277, 15054721, 20529165, 28740831, 45164163, 47901385, 75273605, 105383047, 143704155, 225820815, 316149141, 526915235] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, y ≤ 5935) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 4105833, 6843055, 9580277, 15054721, 20529165, 28740831, 45164163, 47901385, 75273605, 105383047, 143704155, 225820815, 316149141, 526915235] : List ℕ), 5935 < w) v hv)
  have hpw : ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 4105833, 6843055, 9580277, 15054721, 20529165, 28740831, 45164163, 47901385, 75273605, 105383047, 143704155, 225820815, 316149141, 526915235] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 4105833, 6843055, 9580277, 15054721, 20529165, 28740831, 45164163, 47901385, 75273605, 105383047, 143704155, 225820815, 316149141, 526915235] : List ℕ), v ∣ 1580745705 ∧ v < 1580745705 := by decide +kernel
  have hch : chainEnd 1158 22211 [8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 4105833, 6843055, 9580277, 15054721, 20529165, 28740831, 45164163, 47901385, 75273605, 105383047, 143704155, 225820815, 316149141, 526915235] = some 1577926550 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 4105833, 6843055, 9580277, 15054721, 20529165, 28740831, 45164163, 47901385, 75273605, 105383047, 143704155, 225820815, 316149141, 526915235] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset 22211 1577926550 hP0 base_cov_1153_1187 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1577926550, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1187_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1876345151835 ∧ x < 1876345151835) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1876345151835 ≤ 10 * hi ∧ hi < 1876345151835 ∧ 3749347994112 ≤ 1876345151835 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, x ∣ 1876345151835 ∧ x < 1876345151835 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, ∀ v ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 1408969, 4105833, 4226907, 6843055, 7044845, 9580277, 9862783, 15054721, 15498659, 20529165, 21134535, 28740831, 29588349, 45164163, 46495977, 47901385, 49313915, 75273605, 77493295, 105383047, 108490613, 143704155, 147941745, 225820815, 232479885, 316149141, 325471839, 526915235, 542453065, 1580745705, 1624541257, 1627359195, 4873623771, 8122706285, 11371788799, 17869953827, 24368118855, 34115366397, 53609861481, 56858943995, 89349769135, 125089676789, 170576831985, 268049307405, 375269030367, 625448383945] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, y ≤ 5935) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 1408969, 4105833, 4226907, 6843055, 7044845, 9580277, 9862783, 15054721, 15498659, 20529165, 21134535, 28740831, 29588349, 45164163, 46495977, 47901385, 49313915, 75273605, 77493295, 105383047, 108490613, 143704155, 147941745, 225820815, 232479885, 316149141, 325471839, 526915235, 542453065, 1580745705, 1624541257, 1627359195, 4873623771, 8122706285, 11371788799, 17869953827, 24368118855, 34115366397, 53609861481, 56858943995, 89349769135, 125089676789, 170576831985, 268049307405, 375269030367, 625448383945] : List ℕ), 5935 < w) v hv)
  have hpw : ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 1408969, 4105833, 4226907, 6843055, 7044845, 9580277, 9862783, 15054721, 15498659, 20529165, 21134535, 28740831, 29588349, 45164163, 46495977, 47901385, 49313915, 75273605, 77493295, 105383047, 108490613, 143704155, 147941745, 225820815, 232479885, 316149141, 325471839, 526915235, 542453065, 1580745705, 1624541257, 1627359195, 4873623771, 8122706285, 11371788799, 17869953827, 24368118855, 34115366397, 53609861481, 56858943995, 89349769135, 125089676789, 170576831985, 268049307405, 375269030367, 625448383945] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 1408969, 4105833, 4226907, 6843055, 7044845, 9580277, 9862783, 15054721, 15498659, 20529165, 21134535, 28740831, 29588349, 45164163, 46495977, 47901385, 49313915, 75273605, 77493295, 105383047, 108490613, 143704155, 147941745, 225820815, 232479885, 316149141, 325471839, 526915235, 542453065, 1580745705, 1624541257, 1627359195, 4873623771, 8122706285, 11371788799, 17869953827, 24368118855, 34115366397, 53609861481, 56858943995, 89349769135, 125089676789, 170576831985, 268049307405, 375269030367, 625448383945] : List ℕ), v ∣ 1876345151835 ∧ v < 1876345151835 := by decide +kernel
  have hch : chainEnd 1158 22211 [8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 1408969, 4105833, 4226907, 6843055, 7044845, 9580277, 9862783, 15054721, 15498659, 20529165, 21134535, 28740831, 29588349, 45164163, 46495977, 47901385, 49313915, 75273605, 77493295, 105383047, 108490613, 143704155, 147941745, 225820815, 232479885, 316149141, 325471839, 526915235, 542453065, 1580745705, 1624541257, 1627359195, 4873623771, 8122706285, 11371788799, 17869953827, 24368118855, 34115366397, 53609861481, 56858943995, 89349769135, 125089676789, 170576831985, 268049307405, 375269030367, 625448383945] = some 1873002841124 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1331715, 1368611, 1370985, 1408969, 4105833, 4226907, 6843055, 7044845, 9580277, 9862783, 15054721, 15498659, 20529165, 21134535, 28740831, 29588349, 45164163, 46495977, 47901385, 49313915, 75273605, 77493295, 105383047, 108490613, 143704155, 147941745, 225820815, 232479885, 316149141, 325471839, 526915235, 542453065, 1580745705, 1624541257, 1627359195, 4873623771, 8122706285, 11371788799, 17869953827, 24368118855, 34115366397, 53609861481, 56858943995, 89349769135, 125089676789, 170576831985, 268049307405, 375269030367, 625448383945] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset 22211 1873002841124 hP0 base_cov_1153_1187 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1873002841124, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1187_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1822599797865 ∧ x < 1822599797865) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1822599797865 ≤ 10 * hi ∧ hi < 1822599797865 ∧ 3641953176576 ≤ 1822599797865 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, x ∣ 1822599797865 ∧ x < 1822599797865 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, ∀ v ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1329409, 1331715, 1368611, 1370985, 3988227, 4105833, 6647045, 6843055, 9305863, 9580277, 14623499, 15054721, 19941135, 20529165, 27917589, 28740831, 43870497, 45164163, 46529315, 47901385, 73117495, 75273605, 102364493, 105383047, 139587945, 143704155, 219352485, 225820815, 307093479, 316149141, 511822465, 526915235, 1535467395, 1578008483, 1580745705, 4734025449, 7890042415, 11046059381, 17358093313, 23670127245, 33138178143, 52074279939, 55230296905, 86790466565, 121506653191, 165690890715, 260371399695, 364519959573, 607533265955] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, y ≤ 5935) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1329409, 1331715, 1368611, 1370985, 3988227, 4105833, 6647045, 6843055, 9305863, 9580277, 14623499, 15054721, 19941135, 20529165, 27917589, 28740831, 43870497, 45164163, 46529315, 47901385, 73117495, 75273605, 102364493, 105383047, 139587945, 143704155, 219352485, 225820815, 307093479, 316149141, 511822465, 526915235, 1535467395, 1578008483, 1580745705, 4734025449, 7890042415, 11046059381, 17358093313, 23670127245, 33138178143, 52074279939, 55230296905, 86790466565, 121506653191, 165690890715, 260371399695, 364519959573, 607533265955] : List ℕ), 5935 < w) v hv)
  have hpw : ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1329409, 1331715, 1368611, 1370985, 3988227, 4105833, 6647045, 6843055, 9305863, 9580277, 14623499, 15054721, 19941135, 20529165, 27917589, 28740831, 43870497, 45164163, 46529315, 47901385, 73117495, 75273605, 102364493, 105383047, 139587945, 143704155, 219352485, 225820815, 307093479, 316149141, 511822465, 526915235, 1535467395, 1578008483, 1580745705, 4734025449, 7890042415, 11046059381, 17358093313, 23670127245, 33138178143, 52074279939, 55230296905, 86790466565, 121506653191, 165690890715, 260371399695, 364519959573, 607533265955] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1329409, 1331715, 1368611, 1370985, 3988227, 4105833, 6647045, 6843055, 9305863, 9580277, 14623499, 15054721, 19941135, 20529165, 27917589, 28740831, 43870497, 45164163, 46529315, 47901385, 73117495, 75273605, 102364493, 105383047, 139587945, 143704155, 219352485, 225820815, 307093479, 316149141, 511822465, 526915235, 1535467395, 1578008483, 1580745705, 4734025449, 7890042415, 11046059381, 17358093313, 23670127245, 33138178143, 52074279939, 55230296905, 86790466565, 121506653191, 165690890715, 260371399695, 364519959573, 607533265955] : List ℕ), v ∣ 1822599797865 ∧ v < 1822599797865 := by decide +kernel
  have hch : chainEnd 1158 22211 [8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1329409, 1331715, 1368611, 1370985, 3988227, 4105833, 6647045, 6843055, 9305863, 9580277, 14623499, 15054721, 19941135, 20529165, 27917589, 28740831, 43870497, 45164163, 46529315, 47901385, 73117495, 75273605, 102364493, 105383047, 139587945, 143704155, 219352485, 225820815, 307093479, 316149141, 511822465, 526915235, 1535467395, 1578008483, 1580745705, 4734025449, 7890042415, 11046059381, 17358093313, 23670127245, 33138178143, 52074279939, 55230296905, 86790466565, 121506653191, 165690890715, 260371399695, 364519959573, 607533265955] = some 1819353377558 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8309, 12683, 13057, 17295, 17805, 24213, 24927, 38049, 39171, 40355, 41545, 63415, 65285, 88781, 91399, 121065, 124635, 190245, 195855, 266343, 274197, 443905, 456995, 1329409, 1331715, 1368611, 1370985, 3988227, 4105833, 6647045, 6843055, 9305863, 9580277, 14623499, 15054721, 19941135, 20529165, 27917589, 28740831, 43870497, 45164163, 46529315, 47901385, 73117495, 75273605, 102364493, 105383047, 139587945, 143704155, 219352485, 225820815, 307093479, 316149141, 511822465, 526915235, 1535467395, 1578008483, 1580745705, 4734025449, 7890042415, 11046059381, 17358093313, 23670127245, 33138178143, 52074279939, 55230296905, 86790466565, 121506653191, 165690890715, 260371399695, 364519959573, 607533265955] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset 22211 1819353377558 hP0 base_cov_1153_1187 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1819353377558, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1187 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1187 ^ f * (1189 * 1191) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1187 ^ f ∧ x < 1155 * 1153 ^ e * 1187 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1187 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1187 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1187 f ≤ 1155 * 1153 ^ e * 1187 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1187_1_1
  · simpa [sigmaPE] using cov_1153_1187_1_2
  · simpa [sigmaPE] using cov_1153_1187_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1187 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1189 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1187 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1187 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1187 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1187 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1187 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1187 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
  rw [hn_eq] at hn hweird hdef
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hcop_1155 : ∀ q : ℕ, q.Prime → 13 ≤ q → q.Coprime 1155 := fun q hq hqlo =>
    hq.coprime_iff_not_dvd.mpr fun h => by
      rcases hq.dvd_mul.mp (by simpa using h : q ∣ 3 * 5 * 7 * 11) with h1 | h11
      · rcases hq.dvd_mul.mp h1 with h2 | h7
        · rcases hq.dvd_mul.mp h2 with h3 | h5
          · have := Nat.le_of_dvd (by decide) h3; omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h7; omega
      · have := Nat.le_of_dvd (by decide) h11; omega
  have hq1_B1 : q1.Coprime B1 := by
    dsimp [B1]
    exact ((hcop_1155 q1 hq1 (by omega)).mul_right (((Nat.coprime_primes hq1 hp5).mpr (by omega)).pow_right e5)).mul_right (((Nat.coprime_primes hq1 hp6).mpr (by omega)).pow_right e6)
  have hq2_B2 : q2.Coprime B2 := by
    dsimp [B2, B1]
    exact (((hcop_1155 q2 hq2 (by omega)).mul_right (((Nat.coprime_primes hq2 hp5).mpr (by omega)).pow_right e5)).mul_right (((Nat.coprime_primes hq2 hp6).mpr (by omega)).pow_right e6)).mul_right (((Nat.coprime_primes hq2 hq1).mpr (by omega)).pow_right f1)
  have hB2_def : B2.Deficient := hdef B2 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq2.one_lt)⟩)
  have h12_sig_1155 : 12 ∣ ∑ d ∈ (1155 : ℕ).divisors, d := by rw [sum_div_1155]; decide
  have h12_sig_B2 : 12 ∣ ∑ d ∈ B2.divisors, d := by
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1187 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1187 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1187 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1187).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1187 ^ e6 * (1189 * 1191) < 10 ^ 21 := by
    have hq1g : 1189 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1191 ≤ q2 ^ f2 := le_trans (by omega : 1191 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1187 ^ e6 * (1189 * 1191)
        = B1 * (1189 * 1191) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1189 * 1191) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1187 ^ 1 * (1189 * 1191) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1189 * 1191) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1187 ^ 3 * (1189 * 1191) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1187 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1187 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1187 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1187 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1580745705 ≤ B1 := by
    dsimp [B1]
    calc 1580745705 = 1155 * (1153 * 1187) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1187 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1187))
      _ = 1155 * 1153 ^ e5 * 1187 ^ e6 := by ring
  have hq1_ub : q1 ≤ 795368 := by
    by_contra hnot
    have h1 : 795369 ≤ q1 := by omega
    have h2 : 795371 ≤ q2 := by omega
    have hq1g : 795369 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 795371 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1580745705 * (795369 * 795371) := by norm_num
        _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul hB1_big (Nat.mul_le_mul hq1g hq2g)
        _ = n := by dsimp [n, B2]; ring
    exact not_lt_of_ge hbig hn
  have hstep_q1 : 1158 * q1 + 1158 ≤ hi1 + 1 := by omega
  obtain ⟨P2, hP2, hc2⟩ := cov_mul_qpow_full hq1 hq1_B1 hB1_pos (by decide) (by omega) hratio1 hP1 hc1 hstep_q1 f1 hf1
  set hi2 := hi1 * sigmaPE q1 f1 + B1 * sigmaPE q1 (f1 - 1)
  have hsig_ge_q1 : q1 ^ f1 ≤ sigmaPE q1 f1 := by
    have hf1_eq : f1 = (f1 - 1) + 1 := by omega
    have h1 : sigmaPE q1 ((f1 - 1) + 1) = sigmaPE q1 (f1 - 1) + q1 ^ ((f1 - 1) + 1) := rfl
    rw [← hf1_eq] at h1; omega
  have hhi2_big : 9 * B2 ≤ 10 * hi2 := by
    dsimp [B2, hi2]
    calc 9 * (B1 * q1 ^ f1) = (9 * B1) * q1 ^ f1 := by ring
      _ ≤ (10 * hi1) * sigmaPE q1 f1 := Nat.mul_le_mul hratio1 hsig_ge_q1
      _ = 10 * (hi1 * sigmaPE q1 f1) := by ring
      _ ≤ 10 * (hi1 * sigmaPE q1 f1 + B1 * sigmaPE q1 (f1 - 1)) := Nat.mul_le_mul_left 10 (Nat.le_add_right _ _)
  have hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2 := by
    have hsB2_eq : ∑ d ∈ B2.divisors, d = (∑ d ∈ B1.divisors, d) * sigmaPE q1 f1 := by
      dsimp [B2]; rw [sum_divisors_mul_coprime (hq1_B1.symm.pow_right f1), sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hB2_hi2 : B2 + hi2 = (B1 + hi1) * sigmaPE q1 f1 := by
      have hf1_eq : f1 = (f1 - 1) + 1 := by omega
      have hs : sigmaPE q1 f1 = sigmaPE q1 (f1 - 1) + q1 ^ f1 := by
        have h1 : sigmaPE q1 ((f1 - 1) + 1) = sigmaPE q1 (f1 - 1) + q1 ^ ((f1 - 1) + 1) := rfl
        rwa [← hf1_eq] at h1
      dsimp [B2, hi2]; rw [hs]; ring
    have hdiff_le : (∑ d ∈ B2.divisors, d) - (B2 + hi2) ≤ 25000 * sigmaPE q1 f1 := by
      rw [hsB2_eq, hB2_hi2]
      have : (∑ d ∈ B1.divisors, d) * sigmaPE q1 f1 ≤ (B1 + hi1 + 25000) * sigmaPE q1 f1 := Nat.mul_le_mul_right _ hslack1
      have : (B1 + hi1 + 25000) * sigmaPE q1 f1 = (B1 + hi1) * sigmaPE q1 f1 + 25000 * sigmaPE q1 f1 := by ring
      omega
    have hsig_lt : sigmaPE q1 f1 < 2 * q1 ^ f1 := sigmaPE_lt_two_mul_pow hq1.two_le
    calc 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2))
        ≤ 20000 * (25000 * sigmaPE q1 f1) := Nat.mul_le_mul_left _ hdiff_le
      _ ≤ 20000 * (25000 * (2 * q1 ^ f1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsig_lt.le)
      _ = 1000000000 * q1 ^ f1 := by ring
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1580745705) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1580745705) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1580745705 ∧ x < 1580745705 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1187, 3459, 3561, 5765, 5935] : List ℕ).toFinset, y ∣ 1580745705 ∧ y < 1580745705) x hx
    have hd1 : 1580745705 ∣ B1 := by
      dsimp [B1]
      calc 1580745705 = 1155 * 1153 ^ 1 * 1187 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1187 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1187 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1187 e he0 he_mod12
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 _) hn_pos)) hsum)
    · have he_hi : e ≤ hi2 * q2 ^ f2 := by
        have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ B2.divisors, d) * sigmaPE q2 f2 := by
          dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2), sum_divisors_prime_pow_eq_sigmaPE hq2 f2]
        have hlt2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
        have hsB2_lt := def_sig hB2_pos hB2_def
        have hq2_mul : (q2 - 1) * ∑ d ∈ n.divisors, d ≤ 2 * B2 * q2 * q2 ^ f2 := by
          rw [hsig_n_eq]
          calc (q2 - 1) * ((∑ d ∈ B2.divisors, d) * sigmaPE q2 f2)
              = (∑ d ∈ B2.divisors, d) * ((q2 - 1) * sigmaPE q2 f2) := by ring
            _ ≤ (2 * B2) * (q2 * q2 ^ f2) := Nat.mul_le_mul hsB2_lt.le hlt2.le
            _ = 2 * B2 * q2 * q2 ^ f2 := by ring
        have h2n_eq : (q2 - 1) * (2 * n) = 2 * B2 * (q2 - 1) * q2 ^ f2 := by dsimp [n]; ring
        have hsub_n : (q2 - 1) * e ≤ 2 * B2 * q2 ^ f2 := by
          dsimp [e]; rw [Nat.mul_sub_left_distrib, h2n_eq]
          have : 2 * B2 * q2 * q2 ^ f2 = 2 * B2 * (q2 - 1) * q2 ^ f2 + 2 * B2 * q2 ^ f2 := by
            zify [show 1 ≤ q2 by omega]; ring
          omega
        have h2b_hi : 2 * B2 ≤ (q2 - 1) * hi2 := by
          have hq2_ge : 999 ≤ q2 - 1 := by omega
          have h10 : (2 * B2) * 10 ≤ ((q2 - 1) * hi2) * 10 := by
            calc (2 * B2) * 10 = 20 * B2 := by ring
              _ ≤ 999 * (9 * B2) := by omega
              _ ≤ (q2 - 1) * (10 * hi2) := Nat.mul_le_mul hq2_ge hhi2_big
              _ = ((q2 - 1) * hi2) * 10 := by ring
          exact Nat.le_of_mul_le_mul_right h10 (by decide)
        exact Nat.le_of_mul_le_mul_left (by
          calc (q2 - 1) * e ≤ 2 * B2 * q2 ^ f2 := hsub_n
            _ ≤ ((q2 - 1) * hi2) * q2 ^ f2 := Nat.mul_le_mul_right _ h2b_hi
            _ = (q2 - 1) * (hi2 * q2 ^ f2) := by ring) (by omega)
      obtain ⟨t, ht, hsum⟩ := hc3 e (by omega) he_hi
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3 (dvd_refl _) hn_pos)) hsum)
  · have hf2_eq1 : f2 = 1 := by
      by_contra hne; have hf2_ge2 : 2 ≤ f2 := by omega
      have hB2_huge : 1580745705 * 1189 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1580745705 * 1189) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1580745705 * 1189) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1187
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1187 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1187, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1189) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hbound hweird hdef
  have hxsl : xs.length = 6 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5', e5'⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p11, e11⟩, _ | ⟨⟨pp5, ep5⟩, _ | ⟨⟨pp6, ep6⟩, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at hxsl)
  rcases hxs with _ | ⟨⟨_, h3a, _, h3c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h5a, _, h5c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h7a, _, h7c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h11a, _, h11c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, hp5a, hp5b, _⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, hp6a, hp6b, _⟩, hxs⟩
  dsimp at h3a h3c h5a h5c h7a h7c h11a h11c hp5a hp5b hp6a hp6b
  subst h3a; subst h5a; subst h7a; subst h11a; subst hp5a; subst hp6a
  have he3 : e3 = 1 := (h3c rfl).symm
  have he5 : e5' = 1 := (h5c rfl).symm
  have he7 : e7 = 1 := (h7c rfl).symm
  have he11 : e11 = 1 := (h11c rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | _⟩⟩
  all_goals try (exfalso; simp at hlen)
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, _, hf1_pos, hq2_lo, _, hq2_p, _, hf2_pos⟩ := hys
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1187 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1187 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef


private lemma base_cov_1153_1193 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset 1158 22265 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] 1158 22265 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1193 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1193_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1588735995 ∧ x < 1588735995) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1588735995 ≤ 10 * hi ∧ hi < 1588735995 ∧ 3174626304 ≤ 1588735995 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, x ∣ 1588735995 ∧ x < 1588735995 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, ∀ v ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 4126587, 6877645, 9628703, 15130819, 20632935, 28886109, 45392457, 48143515, 75654095, 105915733, 144430545, 226962285, 317747199, 529578665] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, y ≤ 5965) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 4126587, 6877645, 9628703, 15130819, 20632935, 28886109, 45392457, 48143515, 75654095, 105915733, 144430545, 226962285, 317747199, 529578665] : List ℕ), 5965 < w) v hv)
  have hpw : ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 4126587, 6877645, 9628703, 15130819, 20632935, 28886109, 45392457, 48143515, 75654095, 105915733, 144430545, 226962285, 317747199, 529578665] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 4126587, 6877645, 9628703, 15130819, 20632935, 28886109, 45392457, 48143515, 75654095, 105915733, 144430545, 226962285, 317747199, 529578665] : List ℕ), v ∣ 1588735995 ∧ v < 1588735995 := by decide +kernel
  have hch : chainEnd 1158 22265 [8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 4126587, 6877645, 9628703, 15130819, 20632935, 28886109, 45392457, 48143515, 75654095, 105915733, 144430545, 226962285, 317747199, 529578665] = some 1585889156 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 4126587, 6877645, 9628703, 15130819, 20632935, 28886109, 45392457, 48143515, 75654095, 105915733, 144430545, 226962285, 317747199, 529578665] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset 22265 1585889156 hP0 base_cov_1153_1193 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1585889156, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1193_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1895362042035 ∧ x < 1895362042035) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1895362042035 ≤ 10 * hi ∧ hi < 1895362042035 ∧ 3787331839488 ≤ 1895362042035 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, x ∣ 1895362042035 ∧ x < 1895362042035 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, ∀ v ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 1423249, 4126587, 4269747, 6877645, 7116245, 9628703, 9962743, 15130819, 15655739, 20632935, 21348735, 28886109, 29888229, 45392457, 46967217, 48143515, 49813715, 75654095, 78278695, 105915733, 109590173, 144430545, 149441145, 226962285, 234836085, 317747199, 328770519, 529578665, 547950865, 1588735995, 1641006097, 1643852595, 4923018291, 8205030485, 11487042679, 18051067067, 24615091455, 34461128037, 54153201201, 57435213395, 90255335335, 126357469469, 172305640185, 270766006005, 379072408407, 631787347345] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, y ≤ 5965) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 1423249, 4126587, 4269747, 6877645, 7116245, 9628703, 9962743, 15130819, 15655739, 20632935, 21348735, 28886109, 29888229, 45392457, 46967217, 48143515, 49813715, 75654095, 78278695, 105915733, 109590173, 144430545, 149441145, 226962285, 234836085, 317747199, 328770519, 529578665, 547950865, 1588735995, 1641006097, 1643852595, 4923018291, 8205030485, 11487042679, 18051067067, 24615091455, 34461128037, 54153201201, 57435213395, 90255335335, 126357469469, 172305640185, 270766006005, 379072408407, 631787347345] : List ℕ), 5965 < w) v hv)
  have hpw : ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 1423249, 4126587, 4269747, 6877645, 7116245, 9628703, 9962743, 15130819, 15655739, 20632935, 21348735, 28886109, 29888229, 45392457, 46967217, 48143515, 49813715, 75654095, 78278695, 105915733, 109590173, 144430545, 149441145, 226962285, 234836085, 317747199, 328770519, 529578665, 547950865, 1588735995, 1641006097, 1643852595, 4923018291, 8205030485, 11487042679, 18051067067, 24615091455, 34461128037, 54153201201, 57435213395, 90255335335, 126357469469, 172305640185, 270766006005, 379072408407, 631787347345] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 1423249, 4126587, 4269747, 6877645, 7116245, 9628703, 9962743, 15130819, 15655739, 20632935, 21348735, 28886109, 29888229, 45392457, 46967217, 48143515, 49813715, 75654095, 78278695, 105915733, 109590173, 144430545, 149441145, 226962285, 234836085, 317747199, 328770519, 529578665, 547950865, 1588735995, 1641006097, 1643852595, 4923018291, 8205030485, 11487042679, 18051067067, 24615091455, 34461128037, 54153201201, 57435213395, 90255335335, 126357469469, 172305640185, 270766006005, 379072408407, 631787347345] : List ℕ), v ∣ 1895362042035 ∧ v < 1895362042035 := by decide +kernel
  have hch : chainEnd 1158 22265 [8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 1423249, 4126587, 4269747, 6877645, 7116245, 9628703, 9962743, 15130819, 15655739, 20632935, 21348735, 28886109, 29888229, 45392457, 46967217, 48143515, 49813715, 75654095, 78278695, 105915733, 109590173, 144430545, 149441145, 226962285, 234836085, 317747199, 328770519, 529578665, 547950865, 1588735995, 1641006097, 1643852595, 4923018291, 8205030485, 11487042679, 18051067067, 24615091455, 34461128037, 54153201201, 57435213395, 90255335335, 126357469469, 172305640185, 270766006005, 379072408407, 631787347345] = some 1891969796300 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1331715, 1375529, 1377915, 1423249, 4126587, 4269747, 6877645, 7116245, 9628703, 9962743, 15130819, 15655739, 20632935, 21348735, 28886109, 29888229, 45392457, 46967217, 48143515, 49813715, 75654095, 78278695, 105915733, 109590173, 144430545, 149441145, 226962285, 234836085, 317747199, 328770519, 529578665, 547950865, 1588735995, 1641006097, 1643852595, 4923018291, 8205030485, 11487042679, 18051067067, 24615091455, 34461128037, 54153201201, 57435213395, 90255335335, 126357469469, 172305640185, 270766006005, 379072408407, 631787347345] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset 22265 1891969796300 hP0 base_cov_1153_1193 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1891969796300, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1193_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1831812602235 ∧ x < 1831812602235) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1831812602235 ≤ 10 * hi ∧ hi < 1831812602235 ∧ 3660346879488 ≤ 1831812602235 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, x ∣ 1831812602235 ∧ x < 1831812602235 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, ∀ v ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1329409, 1331715, 1375529, 1377915, 3988227, 4126587, 6647045, 6877645, 9305863, 9628703, 14623499, 15130819, 19941135, 20632935, 27917589, 28886109, 43870497, 45392457, 46529315, 48143515, 73117495, 75654095, 102364493, 105915733, 139587945, 144430545, 219352485, 226962285, 307093479, 317747199, 511822465, 529578665, 1535467395, 1585984937, 1588735995, 4757954811, 7929924685, 11101894559, 17445834307, 23789774055, 33305683677, 52337502921, 55509472795, 87229171535, 122120840149, 166528418385, 261687514605, 366362520447, 610604200745] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, y ≤ 5965) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1329409, 1331715, 1375529, 1377915, 3988227, 4126587, 6647045, 6877645, 9305863, 9628703, 14623499, 15130819, 19941135, 20632935, 27917589, 28886109, 43870497, 45392457, 46529315, 48143515, 73117495, 75654095, 102364493, 105915733, 139587945, 144430545, 219352485, 226962285, 307093479, 317747199, 511822465, 529578665, 1535467395, 1585984937, 1588735995, 4757954811, 7929924685, 11101894559, 17445834307, 23789774055, 33305683677, 52337502921, 55509472795, 87229171535, 122120840149, 166528418385, 261687514605, 366362520447, 610604200745] : List ℕ), 5965 < w) v hv)
  have hpw : ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1329409, 1331715, 1375529, 1377915, 3988227, 4126587, 6647045, 6877645, 9305863, 9628703, 14623499, 15130819, 19941135, 20632935, 27917589, 28886109, 43870497, 45392457, 46529315, 48143515, 73117495, 75654095, 102364493, 105915733, 139587945, 144430545, 219352485, 226962285, 307093479, 317747199, 511822465, 529578665, 1535467395, 1585984937, 1588735995, 4757954811, 7929924685, 11101894559, 17445834307, 23789774055, 33305683677, 52337502921, 55509472795, 87229171535, 122120840149, 166528418385, 261687514605, 366362520447, 610604200745] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1329409, 1331715, 1375529, 1377915, 3988227, 4126587, 6647045, 6877645, 9305863, 9628703, 14623499, 15130819, 19941135, 20632935, 27917589, 28886109, 43870497, 45392457, 46529315, 48143515, 73117495, 75654095, 102364493, 105915733, 139587945, 144430545, 219352485, 226962285, 307093479, 317747199, 511822465, 529578665, 1535467395, 1585984937, 1588735995, 4757954811, 7929924685, 11101894559, 17445834307, 23789774055, 33305683677, 52337502921, 55509472795, 87229171535, 122120840149, 166528418385, 261687514605, 366362520447, 610604200745] : List ℕ), v ∣ 1831812602235 ∧ v < 1831812602235 := by decide +kernel
  have hch : chainEnd 1158 22265 [8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1329409, 1331715, 1375529, 1377915, 3988227, 4126587, 6647045, 6877645, 9305863, 9628703, 14623499, 15130819, 19941135, 20632935, 27917589, 28886109, 43870497, 45392457, 46529315, 48143515, 73117495, 75654095, 102364493, 105915733, 139587945, 144430545, 219352485, 226962285, 307093479, 317747199, 511822465, 529578665, 1535467395, 1585984937, 1588735995, 4757954811, 7929924685, 11101894559, 17445834307, 23789774055, 33305683677, 52337502921, 55509472795, 87229171535, 122120840149, 166528418385, 261687514605, 366362520447, 610604200745] = some 1828534276100 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8351, 12683, 13123, 17295, 17895, 24213, 25053, 38049, 39369, 40355, 41755, 63415, 65615, 88781, 91861, 121065, 125265, 190245, 196845, 266343, 275583, 443905, 459305, 1329409, 1331715, 1375529, 1377915, 3988227, 4126587, 6647045, 6877645, 9305863, 9628703, 14623499, 15130819, 19941135, 20632935, 27917589, 28886109, 43870497, 45392457, 46529315, 48143515, 73117495, 75654095, 102364493, 105915733, 139587945, 144430545, 219352485, 226962285, 307093479, 317747199, 511822465, 529578665, 1535467395, 1585984937, 1588735995, 4757954811, 7929924685, 11101894559, 17445834307, 23789774055, 33305683677, 52337502921, 55509472795, 87229171535, 122120840149, 166528418385, 261687514605, 366362520447, 610604200745] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset 22265 1828534276100 hP0 base_cov_1153_1193 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1828534276100, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1193 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1193 ^ f * (1195 * 1197) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1193 ^ f ∧ x < 1155 * 1153 ^ e * 1193 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1193 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1193 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1193 f ≤ 1155 * 1153 ^ e * 1193 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1193_1_1
  · simpa [sigmaPE] using cov_1153_1193_1_2
  · simpa [sigmaPE] using cov_1153_1193_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1193 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1195 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1193 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1193 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1193 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1193 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1193 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1193 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
  rw [hn_eq] at hn hweird hdef
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hcop_1155 : ∀ q : ℕ, q.Prime → 13 ≤ q → q.Coprime 1155 := fun q hq hqlo =>
    hq.coprime_iff_not_dvd.mpr fun h => by
      rcases hq.dvd_mul.mp (by simpa using h : q ∣ 3 * 5 * 7 * 11) with h1 | h11
      · rcases hq.dvd_mul.mp h1 with h2 | h7
        · rcases hq.dvd_mul.mp h2 with h3 | h5
          · have := Nat.le_of_dvd (by decide) h3; omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h7; omega
      · have := Nat.le_of_dvd (by decide) h11; omega
  have hq1_B1 : q1.Coprime B1 := by
    dsimp [B1]
    exact ((hcop_1155 q1 hq1 (by omega)).mul_right (((Nat.coprime_primes hq1 hp5).mpr (by omega)).pow_right e5)).mul_right (((Nat.coprime_primes hq1 hp6).mpr (by omega)).pow_right e6)
  have hq2_B2 : q2.Coprime B2 := by
    dsimp [B2, B1]
    exact (((hcop_1155 q2 hq2 (by omega)).mul_right (((Nat.coprime_primes hq2 hp5).mpr (by omega)).pow_right e5)).mul_right (((Nat.coprime_primes hq2 hp6).mpr (by omega)).pow_right e6)).mul_right (((Nat.coprime_primes hq2 hq1).mpr (by omega)).pow_right f1)
  have hB2_def : B2.Deficient := hdef B2 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq2.one_lt)⟩)
  have h12_sig_1155 : 12 ∣ ∑ d ∈ (1155 : ℕ).divisors, d := by rw [sum_div_1155]; decide
  have h12_sig_B2 : 12 ∣ ∑ d ∈ B2.divisors, d := by
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1193 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1193 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1193 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1193).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1193 ^ e6 * (1195 * 1197) < 10 ^ 21 := by
    have hq1g : 1195 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1197 ≤ q2 ^ f2 := le_trans (by omega : 1197 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1193 ^ e6 * (1195 * 1197)
        = B1 * (1195 * 1197) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1195 * 1197) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1193 ^ 1 * (1195 * 1197) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1195 * 1197) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1193 ^ 3 * (1195 * 1197) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1193 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1193 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1193 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1193 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1588735995 ≤ B1 := by
    dsimp [B1]
    calc 1588735995 = 1155 * (1153 * 1193) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1193 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1193))
      _ = 1155 * 1153 ^ e5 * 1193 ^ e6 := by ring
  have hq1_ub : q1 ≤ 793366 := by
    by_contra hnot
    have h1 : 793367 ≤ q1 := by omega
    have h2 : 793369 ≤ q2 := by omega
    have hq1g : 793367 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 793369 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1588735995 * (793367 * 793369) := by norm_num
        _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul hB1_big (Nat.mul_le_mul hq1g hq2g)
        _ = n := by dsimp [n, B2]; ring
    exact not_lt_of_ge hbig hn
  have hstep_q1 : 1158 * q1 + 1158 ≤ hi1 + 1 := by omega
  obtain ⟨P2, hP2, hc2⟩ := cov_mul_qpow_full hq1 hq1_B1 hB1_pos (by decide) (by omega) hratio1 hP1 hc1 hstep_q1 f1 hf1
  set hi2 := hi1 * sigmaPE q1 f1 + B1 * sigmaPE q1 (f1 - 1)
  have hsig_ge_q1 : q1 ^ f1 ≤ sigmaPE q1 f1 := by
    have hf1_eq : f1 = (f1 - 1) + 1 := by omega
    have h1 : sigmaPE q1 ((f1 - 1) + 1) = sigmaPE q1 (f1 - 1) + q1 ^ ((f1 - 1) + 1) := rfl
    rw [← hf1_eq] at h1; omega
  have hhi2_big : 9 * B2 ≤ 10 * hi2 := by
    dsimp [B2, hi2]
    calc 9 * (B1 * q1 ^ f1) = (9 * B1) * q1 ^ f1 := by ring
      _ ≤ (10 * hi1) * sigmaPE q1 f1 := Nat.mul_le_mul hratio1 hsig_ge_q1
      _ = 10 * (hi1 * sigmaPE q1 f1) := by ring
      _ ≤ 10 * (hi1 * sigmaPE q1 f1 + B1 * sigmaPE q1 (f1 - 1)) := Nat.mul_le_mul_left 10 (Nat.le_add_right _ _)
  have hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2 := by
    have hsB2_eq : ∑ d ∈ B2.divisors, d = (∑ d ∈ B1.divisors, d) * sigmaPE q1 f1 := by
      dsimp [B2]; rw [sum_divisors_mul_coprime (hq1_B1.symm.pow_right f1), sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hB2_hi2 : B2 + hi2 = (B1 + hi1) * sigmaPE q1 f1 := by
      have hf1_eq : f1 = (f1 - 1) + 1 := by omega
      have hs : sigmaPE q1 f1 = sigmaPE q1 (f1 - 1) + q1 ^ f1 := by
        have h1 : sigmaPE q1 ((f1 - 1) + 1) = sigmaPE q1 (f1 - 1) + q1 ^ ((f1 - 1) + 1) := rfl
        rwa [← hf1_eq] at h1
      dsimp [B2, hi2]; rw [hs]; ring
    have hdiff_le : (∑ d ∈ B2.divisors, d) - (B2 + hi2) ≤ 25000 * sigmaPE q1 f1 := by
      rw [hsB2_eq, hB2_hi2]
      have : (∑ d ∈ B1.divisors, d) * sigmaPE q1 f1 ≤ (B1 + hi1 + 25000) * sigmaPE q1 f1 := Nat.mul_le_mul_right _ hslack1
      have : (B1 + hi1 + 25000) * sigmaPE q1 f1 = (B1 + hi1) * sigmaPE q1 f1 + 25000 * sigmaPE q1 f1 := by ring
      omega
    have hsig_lt : sigmaPE q1 f1 < 2 * q1 ^ f1 := sigmaPE_lt_two_mul_pow hq1.two_le
    calc 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2))
        ≤ 20000 * (25000 * sigmaPE q1 f1) := Nat.mul_le_mul_left _ hdiff_le
      _ ≤ 20000 * (25000 * (2 * q1 ^ f1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsig_lt.le)
      _ = 1000000000 * q1 ^ f1 := by ring
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1588735995) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1588735995) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1588735995 ∧ x < 1588735995 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1193, 3459, 3579, 5765, 5965] : List ℕ).toFinset, y ∣ 1588735995 ∧ y < 1588735995) x hx
    have hd1 : 1588735995 ∣ B1 := by
      dsimp [B1]
      calc 1588735995 = 1155 * 1153 ^ 1 * 1193 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1193 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1193 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1193 e he0 he_mod12
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 _) hn_pos)) hsum)
    · have he_hi : e ≤ hi2 * q2 ^ f2 := by
        have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ B2.divisors, d) * sigmaPE q2 f2 := by
          dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2), sum_divisors_prime_pow_eq_sigmaPE hq2 f2]
        have hlt2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
        have hsB2_lt := def_sig hB2_pos hB2_def
        have hq2_mul : (q2 - 1) * ∑ d ∈ n.divisors, d ≤ 2 * B2 * q2 * q2 ^ f2 := by
          rw [hsig_n_eq]
          calc (q2 - 1) * ((∑ d ∈ B2.divisors, d) * sigmaPE q2 f2)
              = (∑ d ∈ B2.divisors, d) * ((q2 - 1) * sigmaPE q2 f2) := by ring
            _ ≤ (2 * B2) * (q2 * q2 ^ f2) := Nat.mul_le_mul hsB2_lt.le hlt2.le
            _ = 2 * B2 * q2 * q2 ^ f2 := by ring
        have h2n_eq : (q2 - 1) * (2 * n) = 2 * B2 * (q2 - 1) * q2 ^ f2 := by dsimp [n]; ring
        have hsub_n : (q2 - 1) * e ≤ 2 * B2 * q2 ^ f2 := by
          dsimp [e]; rw [Nat.mul_sub_left_distrib, h2n_eq]
          have : 2 * B2 * q2 * q2 ^ f2 = 2 * B2 * (q2 - 1) * q2 ^ f2 + 2 * B2 * q2 ^ f2 := by
            zify [show 1 ≤ q2 by omega]; ring
          omega
        have h2b_hi : 2 * B2 ≤ (q2 - 1) * hi2 := by
          have hq2_ge : 999 ≤ q2 - 1 := by omega
          have h10 : (2 * B2) * 10 ≤ ((q2 - 1) * hi2) * 10 := by
            calc (2 * B2) * 10 = 20 * B2 := by ring
              _ ≤ 999 * (9 * B2) := by omega
              _ ≤ (q2 - 1) * (10 * hi2) := Nat.mul_le_mul hq2_ge hhi2_big
              _ = ((q2 - 1) * hi2) * 10 := by ring
          exact Nat.le_of_mul_le_mul_right h10 (by decide)
        exact Nat.le_of_mul_le_mul_left (by
          calc (q2 - 1) * e ≤ 2 * B2 * q2 ^ f2 := hsub_n
            _ ≤ ((q2 - 1) * hi2) * q2 ^ f2 := Nat.mul_le_mul_right _ h2b_hi
            _ = (q2 - 1) * (hi2 * q2 ^ f2) := by ring) (by omega)
      obtain ⟨t, ht, hsum⟩ := hc3 e (by omega) he_hi
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3 (dvd_refl _) hn_pos)) hsum)
  · have hf2_eq1 : f2 = 1 := by
      by_contra hne; have hf2_ge2 : 2 ≤ f2 := by omega
      have hB2_huge : 1588735995 * 1195 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1588735995 * 1195) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1588735995 * 1195) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1193
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1193 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1193, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1195) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hbound hweird hdef
  have hxsl : xs.length = 6 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5', e5'⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p11, e11⟩, _ | ⟨⟨pp5, ep5⟩, _ | ⟨⟨pp6, ep6⟩, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at hxsl)
  rcases hxs with _ | ⟨⟨_, h3a, _, h3c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h5a, _, h5c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h7a, _, h7c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h11a, _, h11c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, hp5a, hp5b, _⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, hp6a, hp6b, _⟩, hxs⟩
  dsimp at h3a h3c h5a h5c h7a h7c h11a h11c hp5a hp5b hp6a hp6b
  subst h3a; subst h5a; subst h7a; subst h11a; subst hp5a; subst hp6a
  have he3 : e3 = 1 := (h3c rfl).symm
  have he5 : e5' = 1 := (h5c rfl).symm
  have he7 : e7 = 1 := (h7c rfl).symm
  have he11 : e11 = 1 := (h11c rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | _⟩⟩
  all_goals try (exfalso; simp at hlen)
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, _, hf1_pos, hq2_lo, _, hq2_p, _, hf2_pos⟩ := hys
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1193 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1193 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1.H2
  dsimp only
  exact ⟨close_conj_1153_1187, close_conj_1153_1193⟩

end E470_1155_1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1.H2 := E470_1155_1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2.main_proof

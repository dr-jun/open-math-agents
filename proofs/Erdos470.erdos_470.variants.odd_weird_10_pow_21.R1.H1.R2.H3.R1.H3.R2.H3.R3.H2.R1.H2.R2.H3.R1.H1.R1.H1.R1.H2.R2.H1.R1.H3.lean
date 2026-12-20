import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1
import Mathlib

namespace E470_1155_1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1_H3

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


private lemma base_cov_1153_1201 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset 1158 22337 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] 1158 22337 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1201 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1201_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1599389715 ∧ x < 1599389715) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1599389715 ≤ 10 * hi ∧ hi < 1599389715 ∧ 3195896832 ≤ 1599389715 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, x ∣ 1599389715 ∧ x < 1599389715 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, ∀ v ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 4154259, 6923765, 9693271, 15232283, 20771295, 29079813, 45696849, 48466355, 76161415, 106625981, 145399065, 228484245, 319877943, 533129905] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, y ≤ 6005) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 4154259, 6923765, 9693271, 15232283, 20771295, 29079813, 45696849, 48466355, 76161415, 106625981, 145399065, 228484245, 319877943, 533129905] : List ℕ), 6005 < w) v hv)
  have hpw : ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 4154259, 6923765, 9693271, 15232283, 20771295, 29079813, 45696849, 48466355, 76161415, 106625981, 145399065, 228484245, 319877943, 533129905] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 4154259, 6923765, 9693271, 15232283, 20771295, 29079813, 45696849, 48466355, 76161415, 106625981, 145399065, 228484245, 319877943, 533129905] : List ℕ), v ∣ 1599389715 ∧ v < 1599389715 := by decide +kernel
  have hch : chainEnd 1158 22337 [8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 4154259, 6923765, 9693271, 15232283, 20771295, 29079813, 45696849, 48466355, 76161415, 106625981, 145399065, 228484245, 319877943, 533129905] = some 1596505964 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 4154259, 6923765, 9693271, 15232283, 20771295, 29079813, 45696849, 48466355, 76161415, 106625981, 145399065, 228484245, 319877943, 533129905] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset 22337 1596505964 hP0 base_cov_1153_1201 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1596505964, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1201_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1920867047715 ∧ x < 1920867047715) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1920867047715 ≤ 10 * hi ∧ hi < 1920867047715 ∧ 3838274754048 ≤ 1920867047715 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, x ∣ 1920867047715 ∧ x < 1920867047715 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, ∀ v ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 1442401, 4154259, 4327203, 6923765, 7212005, 9693271, 10096807, 15232283, 15866411, 20771295, 21636015, 29079813, 30290421, 45696849, 47599233, 48466355, 50484035, 76161415, 79332055, 106625981, 111064877, 145399065, 151452105, 228484245, 237996165, 319877943, 333194631, 533129905, 555324385, 1599389715, 1663088353, 1665973155, 4989265059, 8315441765, 11641618471, 18293971883, 24946325295, 34924855413, 54881915649, 58208092355, 91469859415, 128057803181, 174624277065, 274409578245, 384173409543, 640289015905] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, y ≤ 6005) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 1442401, 4154259, 4327203, 6923765, 7212005, 9693271, 10096807, 15232283, 15866411, 20771295, 21636015, 29079813, 30290421, 45696849, 47599233, 48466355, 50484035, 76161415, 79332055, 106625981, 111064877, 145399065, 151452105, 228484245, 237996165, 319877943, 333194631, 533129905, 555324385, 1599389715, 1663088353, 1665973155, 4989265059, 8315441765, 11641618471, 18293971883, 24946325295, 34924855413, 54881915649, 58208092355, 91469859415, 128057803181, 174624277065, 274409578245, 384173409543, 640289015905] : List ℕ), 6005 < w) v hv)
  have hpw : ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 1442401, 4154259, 4327203, 6923765, 7212005, 9693271, 10096807, 15232283, 15866411, 20771295, 21636015, 29079813, 30290421, 45696849, 47599233, 48466355, 50484035, 76161415, 79332055, 106625981, 111064877, 145399065, 151452105, 228484245, 237996165, 319877943, 333194631, 533129905, 555324385, 1599389715, 1663088353, 1665973155, 4989265059, 8315441765, 11641618471, 18293971883, 24946325295, 34924855413, 54881915649, 58208092355, 91469859415, 128057803181, 174624277065, 274409578245, 384173409543, 640289015905] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 1442401, 4154259, 4327203, 6923765, 7212005, 9693271, 10096807, 15232283, 15866411, 20771295, 21636015, 29079813, 30290421, 45696849, 47599233, 48466355, 50484035, 76161415, 79332055, 106625981, 111064877, 145399065, 151452105, 228484245, 237996165, 319877943, 333194631, 533129905, 555324385, 1599389715, 1663088353, 1665973155, 4989265059, 8315441765, 11641618471, 18293971883, 24946325295, 34924855413, 54881915649, 58208092355, 91469859415, 128057803181, 174624277065, 274409578245, 384173409543, 640289015905] : List ℕ), v ∣ 1920867047715 ∧ v < 1920867047715 := by decide +kernel
  have hch : chainEnd 1158 22337 [8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 1442401, 4154259, 4327203, 6923765, 7212005, 9693271, 10096807, 15232283, 15866411, 20771295, 21636015, 29079813, 30290421, 45696849, 47599233, 48466355, 50484035, 76161415, 79332055, 106625981, 111064877, 145399065, 151452105, 228484245, 237996165, 319877943, 333194631, 533129905, 555324385, 1599389715, 1663088353, 1665973155, 4989265059, 8315441765, 11641618471, 18293971883, 24946325295, 34924855413, 54881915649, 58208092355, 91469859415, 128057803181, 174624277065, 274409578245, 384173409543, 640289015905] = some 1917407705180 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1331715, 1384753, 1387155, 1442401, 4154259, 4327203, 6923765, 7212005, 9693271, 10096807, 15232283, 15866411, 20771295, 21636015, 29079813, 30290421, 45696849, 47599233, 48466355, 50484035, 76161415, 79332055, 106625981, 111064877, 145399065, 151452105, 228484245, 237996165, 319877943, 333194631, 533129905, 555324385, 1599389715, 1663088353, 1665973155, 4989265059, 8315441765, 11641618471, 18293971883, 24946325295, 34924855413, 54881915649, 58208092355, 91469859415, 128057803181, 174624277065, 274409578245, 384173409543, 640289015905] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset 22337 1917407705180 hP0 base_cov_1153_1201 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1917407705180, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1201_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1844096341395 ∧ x < 1844096341395) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1844096341395 ≤ 10 * hi ∧ hi < 1844096341395 ∧ 3684871816704 ≤ 1844096341395 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, x ∣ 1844096341395 ∧ x < 1844096341395 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, ∀ v ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1329409, 1331715, 1384753, 1387155, 3988227, 4154259, 6647045, 6923765, 9305863, 9693271, 14623499, 15232283, 19941135, 20771295, 27917589, 29079813, 43870497, 45696849, 46529315, 48466355, 73117495, 76161415, 102364493, 106625981, 139587945, 145399065, 219352485, 228484245, 307093479, 319877943, 511822465, 533129905, 1535467395, 1596620209, 1599389715, 4789860627, 7983101045, 11176341463, 17562822299, 23949303135, 33529024389, 52688466897, 55881707315, 87814111495, 122939756093, 167645121945, 263442334485, 368819268279, 614698780465] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, y ≤ 6005) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1329409, 1331715, 1384753, 1387155, 3988227, 4154259, 6647045, 6923765, 9305863, 9693271, 14623499, 15232283, 19941135, 20771295, 27917589, 29079813, 43870497, 45696849, 46529315, 48466355, 73117495, 76161415, 102364493, 106625981, 139587945, 145399065, 219352485, 228484245, 307093479, 319877943, 511822465, 533129905, 1535467395, 1596620209, 1599389715, 4789860627, 7983101045, 11176341463, 17562822299, 23949303135, 33529024389, 52688466897, 55881707315, 87814111495, 122939756093, 167645121945, 263442334485, 368819268279, 614698780465] : List ℕ), 6005 < w) v hv)
  have hpw : ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1329409, 1331715, 1384753, 1387155, 3988227, 4154259, 6647045, 6923765, 9305863, 9693271, 14623499, 15232283, 19941135, 20771295, 27917589, 29079813, 43870497, 45696849, 46529315, 48466355, 73117495, 76161415, 102364493, 106625981, 139587945, 145399065, 219352485, 228484245, 307093479, 319877943, 511822465, 533129905, 1535467395, 1596620209, 1599389715, 4789860627, 7983101045, 11176341463, 17562822299, 23949303135, 33529024389, 52688466897, 55881707315, 87814111495, 122939756093, 167645121945, 263442334485, 368819268279, 614698780465] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1329409, 1331715, 1384753, 1387155, 3988227, 4154259, 6647045, 6923765, 9305863, 9693271, 14623499, 15232283, 19941135, 20771295, 27917589, 29079813, 43870497, 45696849, 46529315, 48466355, 73117495, 76161415, 102364493, 106625981, 139587945, 145399065, 219352485, 228484245, 307093479, 319877943, 511822465, 533129905, 1535467395, 1596620209, 1599389715, 4789860627, 7983101045, 11176341463, 17562822299, 23949303135, 33529024389, 52688466897, 55881707315, 87814111495, 122939756093, 167645121945, 263442334485, 368819268279, 614698780465] : List ℕ), v ∣ 1844096341395 ∧ v < 1844096341395 := by decide +kernel
  have hch : chainEnd 1158 22337 [8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1329409, 1331715, 1384753, 1387155, 3988227, 4154259, 6647045, 6923765, 9305863, 9693271, 14623499, 15232283, 19941135, 20771295, 27917589, 29079813, 43870497, 45696849, 46529315, 48466355, 73117495, 76161415, 102364493, 106625981, 139587945, 145399065, 219352485, 228484245, 307093479, 319877943, 511822465, 533129905, 1535467395, 1596620209, 1599389715, 4789860627, 7983101045, 11176341463, 17562822299, 23949303135, 33529024389, 52688466897, 55881707315, 87814111495, 122939756093, 167645121945, 263442334485, 368819268279, 614698780465] = some 1840775474156 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8407, 12683, 13211, 17295, 18015, 24213, 25221, 38049, 39633, 40355, 42035, 63415, 66055, 88781, 92477, 121065, 126105, 190245, 198165, 266343, 277431, 443905, 462385, 1329409, 1331715, 1384753, 1387155, 3988227, 4154259, 6647045, 6923765, 9305863, 9693271, 14623499, 15232283, 19941135, 20771295, 27917589, 29079813, 43870497, 45696849, 46529315, 48466355, 73117495, 76161415, 102364493, 106625981, 139587945, 145399065, 219352485, 228484245, 307093479, 319877943, 511822465, 533129905, 1535467395, 1596620209, 1599389715, 4789860627, 7983101045, 11176341463, 17562822299, 23949303135, 33529024389, 52688466897, 55881707315, 87814111495, 122939756093, 167645121945, 263442334485, 368819268279, 614698780465] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset 22337 1840775474156 hP0 base_cov_1153_1201 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1840775474156, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1201 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1201 ^ f * (1203 * 1205) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1201 ^ f ∧ x < 1155 * 1153 ^ e * 1201 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1201 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1201 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1201 f ≤ 1155 * 1153 ^ e * 1201 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1201_1_1
  · simpa [sigmaPE] using cov_1153_1201_1_2
  · simpa [sigmaPE] using cov_1153_1201_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1201 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1203 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1201 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1201 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1201 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1201 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1201 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1201 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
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
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1201 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1201 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1201 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1201).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1201 ^ e6 * (1203 * 1205) < 10 ^ 21 := by
    have hq1g : 1203 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1205 ≤ q2 ^ f2 := le_trans (by omega : 1205 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1201 ^ e6 * (1203 * 1205)
        = B1 * (1203 * 1205) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1203 * 1205) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1201 ^ 1 * (1203 * 1205) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1203 * 1205) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1201 ^ 3 * (1203 * 1205) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1201 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1201 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1201 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1201 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1599389715 ≤ B1 := by
    dsimp [B1]
    calc 1599389715 = 1155 * (1153 * 1201) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1201 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1201))
      _ = 1155 * 1153 ^ e5 * 1201 ^ e6 := by ring
  have hq1_ub : q1 ≤ 790719 := by
    by_contra hnot
    have h1 : 790720 ≤ q1 := by omega
    have h2 : 790722 ≤ q2 := by omega
    have hq1g : 790720 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 790722 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1599389715 * (790720 * 790722) := by norm_num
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
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1599389715) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1599389715) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1599389715 ∧ x < 1599389715 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1201, 3459, 3603, 5765, 6005] : List ℕ).toFinset, y ∣ 1599389715 ∧ y < 1599389715) x hx
    have hd1 : 1599389715 ∣ B1 := by
      dsimp [B1]
      calc 1599389715 = 1155 * 1153 ^ 1 * 1201 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1201 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1201 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1201 e he0 he_mod12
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
      have hB2_huge : 1599389715 * 1203 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1599389715 * 1203) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1599389715 * 1203) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1201
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1201 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1201, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1203) ∧ ys.length = 2 →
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
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1201 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1201 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef


private lemma base_cov_1153_1213 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset 1158 22445 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] 1158 22445 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1213 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1213_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1615370295 ∧ x < 1615370295) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1615370295 ≤ 10 * hi ∧ hi < 1615370295 ∧ 3227802624 ≤ 1615370295 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, x ∣ 1615370295 ∧ x < 1615370295 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, ∀ v ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 4195767, 6992945, 9790123, 15384479, 20978835, 29370369, 46153437, 48950615, 76922395, 107691353, 146851845, 230767185, 323074059, 538456765] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, y ≤ 6065) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 4195767, 6992945, 9790123, 15384479, 20978835, 29370369, 46153437, 48950615, 76922395, 107691353, 146851845, 230767185, 323074059, 538456765] : List ℕ), 6065 < w) v hv)
  have hpw : ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 4195767, 6992945, 9790123, 15384479, 20978835, 29370369, 46153437, 48950615, 76922395, 107691353, 146851845, 230767185, 323074059, 538456765] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 4195767, 6992945, 9790123, 15384479, 20978835, 29370369, 46153437, 48950615, 76922395, 107691353, 146851845, 230767185, 323074059, 538456765] : List ℕ), v ∣ 1615370295 ∧ v < 1615370295 := by decide +kernel
  have hch : chainEnd 1158 22445 [8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 4195767, 6992945, 9790123, 15384479, 20978835, 29370369, 46153437, 48950615, 76922395, 107691353, 146851845, 230767185, 323074059, 538456765] = some 1612431176 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 4195767, 6992945, 9790123, 15384479, 20978835, 29370369, 46153437, 48950615, 76922395, 107691353, 146851845, 230767185, 323074059, 538456765] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset 22445 1612431176 hP0 base_cov_1153_1213 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1612431176, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1213_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1959444167835 ∧ x < 1959444167835) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1959444167835 ≤ 10 * hi ∧ hi < 1959444167835 ∧ 3915327241728 ≤ 1959444167835 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, x ∣ 1959444167835 ∧ x < 1959444167835 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, ∀ v ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 1471369, 4195767, 4414107, 6992945, 7356845, 9790123, 10299583, 15384479, 16185059, 20978835, 22070535, 29370369, 30898749, 46153437, 48555177, 48950615, 51497915, 76922395, 80925295, 107691353, 113295413, 146851845, 154493745, 230767185, 242775885, 323074059, 339886239, 538456765, 566477065, 1615370295, 1696488457, 1699431195, 5089465371, 8482442285, 11875419199, 18661373027, 25447326855, 35626257597, 55984119081, 59377095995, 93306865135, 130629611189, 178131287985, 279920595405, 391888833567, 653148055945] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, y ≤ 6065) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 1471369, 4195767, 4414107, 6992945, 7356845, 9790123, 10299583, 15384479, 16185059, 20978835, 22070535, 29370369, 30898749, 46153437, 48555177, 48950615, 51497915, 76922395, 80925295, 107691353, 113295413, 146851845, 154493745, 230767185, 242775885, 323074059, 339886239, 538456765, 566477065, 1615370295, 1696488457, 1699431195, 5089465371, 8482442285, 11875419199, 18661373027, 25447326855, 35626257597, 55984119081, 59377095995, 93306865135, 130629611189, 178131287985, 279920595405, 391888833567, 653148055945] : List ℕ), 6065 < w) v hv)
  have hpw : ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 1471369, 4195767, 4414107, 6992945, 7356845, 9790123, 10299583, 15384479, 16185059, 20978835, 22070535, 29370369, 30898749, 46153437, 48555177, 48950615, 51497915, 76922395, 80925295, 107691353, 113295413, 146851845, 154493745, 230767185, 242775885, 323074059, 339886239, 538456765, 566477065, 1615370295, 1696488457, 1699431195, 5089465371, 8482442285, 11875419199, 18661373027, 25447326855, 35626257597, 55984119081, 59377095995, 93306865135, 130629611189, 178131287985, 279920595405, 391888833567, 653148055945] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 1471369, 4195767, 4414107, 6992945, 7356845, 9790123, 10299583, 15384479, 16185059, 20978835, 22070535, 29370369, 30898749, 46153437, 48555177, 48950615, 51497915, 76922395, 80925295, 107691353, 113295413, 146851845, 154493745, 230767185, 242775885, 323074059, 339886239, 538456765, 566477065, 1615370295, 1696488457, 1699431195, 5089465371, 8482442285, 11875419199, 18661373027, 25447326855, 35626257597, 55984119081, 59377095995, 93306865135, 130629611189, 178131287985, 279920595405, 391888833567, 653148055945] : List ℕ), v ∣ 1959444167835 ∧ v < 1959444167835 := by decide +kernel
  have hch : chainEnd 1158 22445 [8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 1471369, 4195767, 4414107, 6992945, 7356845, 9790123, 10299583, 15384479, 16185059, 20978835, 22070535, 29370369, 30898749, 46153437, 48555177, 48950615, 51497915, 76922395, 80925295, 107691353, 113295413, 146851845, 154493745, 230767185, 242775885, 323074059, 339886239, 538456765, 566477065, 1615370295, 1696488457, 1699431195, 5089465371, 8482442285, 11875419199, 18661373027, 25447326855, 35626257597, 55984119081, 59377095995, 93306865135, 130629611189, 178131287985, 279920595405, 391888833567, 653148055945] = some 1955883072740 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1331715, 1398589, 1401015, 1471369, 4195767, 4414107, 6992945, 7356845, 9790123, 10299583, 15384479, 16185059, 20978835, 22070535, 29370369, 30898749, 46153437, 48555177, 48950615, 51497915, 76922395, 80925295, 107691353, 113295413, 146851845, 154493745, 230767185, 242775885, 323074059, 339886239, 538456765, 566477065, 1615370295, 1696488457, 1699431195, 5089465371, 8482442285, 11875419199, 18661373027, 25447326855, 35626257597, 55984119081, 59377095995, 93306865135, 130629611189, 178131287985, 279920595405, 391888833567, 653148055945] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset 22445 1955883072740 hP0 base_cov_1153_1213 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1955883072740, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1213_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1862521950135 ∧ x < 1862521950135) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1862521950135 ≤ 10 * hi ∧ hi < 1862521950135 ∧ 3721659222528 ≤ 1862521950135 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, x ∣ 1862521950135 ∧ x < 1862521950135 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, ∀ v ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1329409, 1331715, 1398589, 1401015, 3988227, 4195767, 6647045, 6992945, 9305863, 9790123, 14623499, 15384479, 19941135, 20978835, 27917589, 29370369, 43870497, 46153437, 46529315, 48950615, 73117495, 76922395, 102364493, 107691353, 139587945, 146851845, 219352485, 230767185, 307093479, 323074059, 511822465, 538456765, 1535467395, 1612573117, 1615370295, 4837719351, 8062865585, 11288011819, 17738304287, 24188596755, 33864035457, 53214912861, 56440059095, 88691521435, 124168130009, 169320177285, 266074564305, 372504390027, 620840650045] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, y ≤ 6065) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1329409, 1331715, 1398589, 1401015, 3988227, 4195767, 6647045, 6992945, 9305863, 9790123, 14623499, 15384479, 19941135, 20978835, 27917589, 29370369, 43870497, 46153437, 46529315, 48950615, 73117495, 76922395, 102364493, 107691353, 139587945, 146851845, 219352485, 230767185, 307093479, 323074059, 511822465, 538456765, 1535467395, 1612573117, 1615370295, 4837719351, 8062865585, 11288011819, 17738304287, 24188596755, 33864035457, 53214912861, 56440059095, 88691521435, 124168130009, 169320177285, 266074564305, 372504390027, 620840650045] : List ℕ), 6065 < w) v hv)
  have hpw : ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1329409, 1331715, 1398589, 1401015, 3988227, 4195767, 6647045, 6992945, 9305863, 9790123, 14623499, 15384479, 19941135, 20978835, 27917589, 29370369, 43870497, 46153437, 46529315, 48950615, 73117495, 76922395, 102364493, 107691353, 139587945, 146851845, 219352485, 230767185, 307093479, 323074059, 511822465, 538456765, 1535467395, 1612573117, 1615370295, 4837719351, 8062865585, 11288011819, 17738304287, 24188596755, 33864035457, 53214912861, 56440059095, 88691521435, 124168130009, 169320177285, 266074564305, 372504390027, 620840650045] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1329409, 1331715, 1398589, 1401015, 3988227, 4195767, 6647045, 6992945, 9305863, 9790123, 14623499, 15384479, 19941135, 20978835, 27917589, 29370369, 43870497, 46153437, 46529315, 48950615, 73117495, 76922395, 102364493, 107691353, 139587945, 146851845, 219352485, 230767185, 307093479, 323074059, 511822465, 538456765, 1535467395, 1612573117, 1615370295, 4837719351, 8062865585, 11288011819, 17738304287, 24188596755, 33864035457, 53214912861, 56440059095, 88691521435, 124168130009, 169320177285, 266074564305, 372504390027, 620840650045] : List ℕ), v ∣ 1862521950135 ∧ v < 1862521950135 := by decide +kernel
  have hch : chainEnd 1158 22445 [8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1329409, 1331715, 1398589, 1401015, 3988227, 4195767, 6647045, 6992945, 9305863, 9790123, 14623499, 15384479, 19941135, 20978835, 27917589, 29370369, 43870497, 46153437, 46529315, 48950615, 73117495, 76922395, 102364493, 107691353, 139587945, 146851845, 219352485, 230767185, 307093479, 323074059, 511822465, 538456765, 1535467395, 1612573117, 1615370295, 4837719351, 8062865585, 11288011819, 17738304287, 24188596755, 33864035457, 53214912861, 56440059095, 88691521435, 124168130009, 169320177285, 266074564305, 372504390027, 620840650045] = some 1859137271240 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8491, 12683, 13343, 17295, 18195, 24213, 25473, 38049, 40029, 40355, 42455, 63415, 66715, 88781, 93401, 121065, 127365, 190245, 200145, 266343, 280203, 443905, 467005, 1329409, 1331715, 1398589, 1401015, 3988227, 4195767, 6647045, 6992945, 9305863, 9790123, 14623499, 15384479, 19941135, 20978835, 27917589, 29370369, 43870497, 46153437, 46529315, 48950615, 73117495, 76922395, 102364493, 107691353, 139587945, 146851845, 219352485, 230767185, 307093479, 323074059, 511822465, 538456765, 1535467395, 1612573117, 1615370295, 4837719351, 8062865585, 11288011819, 17738304287, 24188596755, 33864035457, 53214912861, 56440059095, 88691521435, 124168130009, 169320177285, 266074564305, 372504390027, 620840650045] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset 22445 1859137271240 hP0 base_cov_1153_1213 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1859137271240, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1213 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1213 ^ f * (1215 * 1217) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1213 ^ f ∧ x < 1155 * 1153 ^ e * 1213 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1213 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1213 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1213 f ≤ 1155 * 1153 ^ e * 1213 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1213_1_1
  · simpa [sigmaPE] using cov_1153_1213_1_2
  · simpa [sigmaPE] using cov_1153_1213_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1213 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1215 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1213 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1213 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1213 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1213 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1213 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1213 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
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
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1213 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1213 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1213 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1213).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1213 ^ e6 * (1215 * 1217) < 10 ^ 21 := by
    have hq1g : 1215 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1217 ≤ q2 ^ f2 := le_trans (by omega : 1217 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1213 ^ e6 * (1215 * 1217)
        = B1 * (1215 * 1217) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1215 * 1217) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1213 ^ 1 * (1215 * 1217) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1215 * 1217) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1213 ^ 3 * (1215 * 1217) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1213 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1213 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1213 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1213 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1615370295 ≤ B1 := by
    dsimp [B1]
    calc 1615370295 = 1155 * (1153 * 1213) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1213 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1213))
      _ = 1155 * 1153 ^ e5 * 1213 ^ e6 := by ring
  have hq1_ub : q1 ≤ 786798 := by
    by_contra hnot
    have h1 : 786799 ≤ q1 := by omega
    have h2 : 786801 ≤ q2 := by omega
    have hq1g : 786799 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 786801 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1615370295 * (786799 * 786801) := by norm_num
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
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1615370295) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1615370295) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1615370295 ∧ x < 1615370295 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1213, 3459, 3639, 5765, 6065] : List ℕ).toFinset, y ∣ 1615370295 ∧ y < 1615370295) x hx
    have hd1 : 1615370295 ∣ B1 := by
      dsimp [B1]
      calc 1615370295 = 1155 * 1153 ^ 1 * 1213 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1213 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1213 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1213 e he0 he_mod12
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
      have hB2_huge : 1615370295 * 1215 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1615370295 * 1215) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1615370295 * 1215) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1213
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1213 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1213, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1215) ∧ ys.length = 2 →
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
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1213 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1213 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef


private lemma base_cov_1153_1217 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset 1158 22481 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] 1158 22481 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1217 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1217_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1620697155 ∧ x < 1620697155) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1620697155 ≤ 10 * hi ∧ hi < 1620697155 ∧ 3238437888 ≤ 1620697155 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, x ∣ 1620697155 ∧ x < 1620697155 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, ∀ v ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 4209603, 7016005, 9822407, 15435211, 21048015, 29467221, 46305633, 49112035, 77176055, 108046477, 147336105, 231528165, 324139431, 540232385] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, y ≤ 6085) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 4209603, 7016005, 9822407, 15435211, 21048015, 29467221, 46305633, 49112035, 77176055, 108046477, 147336105, 231528165, 324139431, 540232385] : List ℕ), 6085 < w) v hv)
  have hpw : ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 4209603, 7016005, 9822407, 15435211, 21048015, 29467221, 46305633, 49112035, 77176055, 108046477, 147336105, 231528165, 324139431, 540232385] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 4209603, 7016005, 9822407, 15435211, 21048015, 29467221, 46305633, 49112035, 77176055, 108046477, 147336105, 231528165, 324139431, 540232385] : List ℕ), v ∣ 1620697155 ∧ v < 1620697155 := by decide +kernel
  have hch : chainEnd 1158 22481 [8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 4209603, 7016005, 9822407, 15435211, 21048015, 29467221, 46305633, 49112035, 77176055, 108046477, 147336105, 231528165, 324139431, 540232385] = some 1617739580 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 4209603, 7016005, 9822407, 15435211, 21048015, 29467221, 46305633, 49112035, 77176055, 108046477, 147336105, 231528165, 324139431, 540232385] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset 22481 1617739580 hP0 base_cov_1153_1217 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1617739580, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1217_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1972388437635 ∧ x < 1972388437635) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1972388437635 ≤ 10 * hi ∧ hi < 1972388437635 ∧ 3941181568512 ≤ 1972388437635 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, x ∣ 1972388437635 ∧ x < 1972388437635 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, ∀ v ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 1481089, 4209603, 4443267, 7016005, 7405445, 9822407, 10367623, 15435211, 16291979, 21048015, 22216335, 29467221, 31102869, 46305633, 48875937, 49112035, 51838115, 77176055, 81459895, 108046477, 114043853, 147336105, 155514345, 231528165, 244379685, 324139431, 342131559, 540232385, 570219265, 1620697155, 1707695617, 1710657795, 5123086851, 8538478085, 11953869319, 18784651787, 25615434255, 35861607957, 56353955361, 59769346595, 93923258935, 131492562509, 179308039785, 281769776805, 394477687527, 657462812545] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, y ≤ 6085) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 1481089, 4209603, 4443267, 7016005, 7405445, 9822407, 10367623, 15435211, 16291979, 21048015, 22216335, 29467221, 31102869, 46305633, 48875937, 49112035, 51838115, 77176055, 81459895, 108046477, 114043853, 147336105, 155514345, 231528165, 244379685, 324139431, 342131559, 540232385, 570219265, 1620697155, 1707695617, 1710657795, 5123086851, 8538478085, 11953869319, 18784651787, 25615434255, 35861607957, 56353955361, 59769346595, 93923258935, 131492562509, 179308039785, 281769776805, 394477687527, 657462812545] : List ℕ), 6085 < w) v hv)
  have hpw : ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 1481089, 4209603, 4443267, 7016005, 7405445, 9822407, 10367623, 15435211, 16291979, 21048015, 22216335, 29467221, 31102869, 46305633, 48875937, 49112035, 51838115, 77176055, 81459895, 108046477, 114043853, 147336105, 155514345, 231528165, 244379685, 324139431, 342131559, 540232385, 570219265, 1620697155, 1707695617, 1710657795, 5123086851, 8538478085, 11953869319, 18784651787, 25615434255, 35861607957, 56353955361, 59769346595, 93923258935, 131492562509, 179308039785, 281769776805, 394477687527, 657462812545] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 1481089, 4209603, 4443267, 7016005, 7405445, 9822407, 10367623, 15435211, 16291979, 21048015, 22216335, 29467221, 31102869, 46305633, 48875937, 49112035, 51838115, 77176055, 81459895, 108046477, 114043853, 147336105, 155514345, 231528165, 244379685, 324139431, 342131559, 540232385, 570219265, 1620697155, 1707695617, 1710657795, 5123086851, 8538478085, 11953869319, 18784651787, 25615434255, 35861607957, 56353955361, 59769346595, 93923258935, 131492562509, 179308039785, 281769776805, 394477687527, 657462812545] : List ℕ), v ∣ 1972388437635 ∧ v < 1972388437635 := by decide +kernel
  have hch : chainEnd 1158 22481 [8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 1481089, 4209603, 4443267, 7016005, 7405445, 9822407, 10367623, 15435211, 16291979, 21048015, 22216335, 29467221, 31102869, 46305633, 48875937, 49112035, 51838115, 77176055, 81459895, 108046477, 114043853, 147336105, 155514345, 231528165, 244379685, 324139431, 342131559, 540232385, 570219265, 1620697155, 1707695617, 1710657795, 5123086851, 8538478085, 11953869319, 18784651787, 25615434255, 35861607957, 56353955361, 59769346595, 93923258935, 131492562509, 179308039785, 281769776805, 394477687527, 657462812545] = some 1968793129724 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1331715, 1403201, 1405635, 1481089, 4209603, 4443267, 7016005, 7405445, 9822407, 10367623, 15435211, 16291979, 21048015, 22216335, 29467221, 31102869, 46305633, 48875937, 49112035, 51838115, 77176055, 81459895, 108046477, 114043853, 147336105, 155514345, 231528165, 244379685, 324139431, 342131559, 540232385, 570219265, 1620697155, 1707695617, 1710657795, 5123086851, 8538478085, 11953869319, 18784651787, 25615434255, 35861607957, 56353955361, 59769346595, 93923258935, 131492562509, 179308039785, 281769776805, 394477687527, 657462812545] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset 22481 1968793129724 hP0 base_cov_1153_1217 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1968793129724, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1217_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1868663819715 ∧ x < 1868663819715) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1868663819715 ≤ 10 * hi ∧ hi < 1868663819715 ∧ 3733921691136 ≤ 1868663819715 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, x ∣ 1868663819715 ∧ x < 1868663819715 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, ∀ v ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1329409, 1331715, 1403201, 1405635, 3988227, 4209603, 6647045, 7016005, 9305863, 9822407, 14623499, 15435211, 19941135, 21048015, 27917589, 29467221, 43870497, 46305633, 46529315, 49112035, 73117495, 77176055, 102364493, 108046477, 139587945, 147336105, 219352485, 231528165, 307093479, 324139431, 511822465, 540232385, 1535467395, 1617890753, 1620697155, 4853672259, 8089453765, 11325235271, 17796798283, 24268361295, 33975705813, 53390394849, 56626176355, 88983991415, 124577587981, 169878529065, 266951974245, 373732763943, 622887939905] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, y ≤ 6085) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1329409, 1331715, 1403201, 1405635, 3988227, 4209603, 6647045, 7016005, 9305863, 9822407, 14623499, 15435211, 19941135, 21048015, 27917589, 29467221, 43870497, 46305633, 46529315, 49112035, 73117495, 77176055, 102364493, 108046477, 139587945, 147336105, 219352485, 231528165, 307093479, 324139431, 511822465, 540232385, 1535467395, 1617890753, 1620697155, 4853672259, 8089453765, 11325235271, 17796798283, 24268361295, 33975705813, 53390394849, 56626176355, 88983991415, 124577587981, 169878529065, 266951974245, 373732763943, 622887939905] : List ℕ), 6085 < w) v hv)
  have hpw : ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1329409, 1331715, 1403201, 1405635, 3988227, 4209603, 6647045, 7016005, 9305863, 9822407, 14623499, 15435211, 19941135, 21048015, 27917589, 29467221, 43870497, 46305633, 46529315, 49112035, 73117495, 77176055, 102364493, 108046477, 139587945, 147336105, 219352485, 231528165, 307093479, 324139431, 511822465, 540232385, 1535467395, 1617890753, 1620697155, 4853672259, 8089453765, 11325235271, 17796798283, 24268361295, 33975705813, 53390394849, 56626176355, 88983991415, 124577587981, 169878529065, 266951974245, 373732763943, 622887939905] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1329409, 1331715, 1403201, 1405635, 3988227, 4209603, 6647045, 7016005, 9305863, 9822407, 14623499, 15435211, 19941135, 21048015, 27917589, 29467221, 43870497, 46305633, 46529315, 49112035, 73117495, 77176055, 102364493, 108046477, 139587945, 147336105, 219352485, 231528165, 307093479, 324139431, 511822465, 540232385, 1535467395, 1617890753, 1620697155, 4853672259, 8089453765, 11325235271, 17796798283, 24268361295, 33975705813, 53390394849, 56626176355, 88983991415, 124577587981, 169878529065, 266951974245, 373732763943, 622887939905] : List ℕ), v ∣ 1868663819715 ∧ v < 1868663819715 := by decide +kernel
  have hch : chainEnd 1158 22481 [8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1329409, 1331715, 1403201, 1405635, 3988227, 4209603, 6647045, 7016005, 9305863, 9822407, 14623499, 15435211, 19941135, 21048015, 27917589, 29467221, 43870497, 46305633, 46529315, 49112035, 73117495, 77176055, 102364493, 108046477, 139587945, 147336105, 219352485, 231528165, 307093479, 324139431, 511822465, 540232385, 1535467395, 1617890753, 1620697155, 4853672259, 8089453765, 11325235271, 17796798283, 24268361295, 33975705813, 53390394849, 56626176355, 88983991415, 124577587981, 169878529065, 266951974245, 373732763943, 622887939905] = some 1865257870268 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8519, 12683, 13387, 17295, 18255, 24213, 25557, 38049, 40161, 40355, 42595, 63415, 66935, 88781, 93709, 121065, 127785, 190245, 200805, 266343, 281127, 443905, 468545, 1329409, 1331715, 1403201, 1405635, 3988227, 4209603, 6647045, 7016005, 9305863, 9822407, 14623499, 15435211, 19941135, 21048015, 27917589, 29467221, 43870497, 46305633, 46529315, 49112035, 73117495, 77176055, 102364493, 108046477, 139587945, 147336105, 219352485, 231528165, 307093479, 324139431, 511822465, 540232385, 1535467395, 1617890753, 1620697155, 4853672259, 8089453765, 11325235271, 17796798283, 24268361295, 33975705813, 53390394849, 56626176355, 88983991415, 124577587981, 169878529065, 266951974245, 373732763943, 622887939905] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset 22481 1865257870268 hP0 base_cov_1153_1217 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1865257870268, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1217 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1217 ^ f * (1219 * 1221) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1217 ^ f ∧ x < 1155 * 1153 ^ e * 1217 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1217 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1217 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1217 f ≤ 1155 * 1153 ^ e * 1217 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1217_1_1
  · simpa [sigmaPE] using cov_1153_1217_1_2
  · simpa [sigmaPE] using cov_1153_1217_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1217 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1219 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1217 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1217 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1217 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1217 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1217 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1217 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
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
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1217 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1217 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1217 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1217).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1217 ^ e6 * (1219 * 1221) < 10 ^ 21 := by
    have hq1g : 1219 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1221 ≤ q2 ^ f2 := le_trans (by omega : 1221 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1217 ^ e6 * (1219 * 1221)
        = B1 * (1219 * 1221) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1219 * 1221) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1217 ^ 1 * (1219 * 1221) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1219 * 1221) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1217 ^ 3 * (1219 * 1221) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1217 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1217 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1217 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1217 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1620697155 ≤ B1 := by
    dsimp [B1]
    calc 1620697155 = 1155 * (1153 * 1217) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1217 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1217))
      _ = 1155 * 1153 ^ e5 * 1217 ^ e6 := by ring
  have hq1_ub : q1 ≤ 785504 := by
    by_contra hnot
    have h1 : 785505 ≤ q1 := by omega
    have h2 : 785507 ≤ q2 := by omega
    have hq1g : 785505 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 785507 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1620697155 * (785505 * 785507) := by norm_num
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
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1620697155) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1620697155) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1620697155 ∧ x < 1620697155 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1217, 3459, 3651, 5765, 6085] : List ℕ).toFinset, y ∣ 1620697155 ∧ y < 1620697155) x hx
    have hd1 : 1620697155 ∣ B1 := by
      dsimp [B1]
      calc 1620697155 = 1155 * 1153 ^ 1 * 1217 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1217 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1217 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1217 e he0 he_mod12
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
      have hB2_huge : 1620697155 * 1219 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1620697155 * 1219) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1620697155 * 1219) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1217
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1217 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1217, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1219) ∧ ys.length = 2 →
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
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1217 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1217 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef


private lemma base_cov_1153_1223 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset 1158 22535 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] 1158 22535 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1223 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1223_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1628687445 ∧ x < 1628687445) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1628687445 ≤ 10 * hi ∧ hi < 1628687445 ∧ 3254390784 ≤ 1628687445 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, x ∣ 1628687445 ∧ x < 1628687445 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, ∀ v ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 4230357, 7050595, 9870833, 15511309, 21151785, 29612499, 46533927, 49354165, 77556545, 108579163, 148062495, 232669635, 325737489, 542895815] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, y ≤ 6115) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 4230357, 7050595, 9870833, 15511309, 21151785, 29612499, 46533927, 49354165, 77556545, 108579163, 148062495, 232669635, 325737489, 542895815] : List ℕ), 6115 < w) v hv)
  have hpw : ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 4230357, 7050595, 9870833, 15511309, 21151785, 29612499, 46533927, 49354165, 77556545, 108579163, 148062495, 232669635, 325737489, 542895815] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 4230357, 7050595, 9870833, 15511309, 21151785, 29612499, 46533927, 49354165, 77556545, 108579163, 148062495, 232669635, 325737489, 542895815] : List ℕ), v ∣ 1628687445 ∧ v < 1628687445 := by decide +kernel
  have hch : chainEnd 1158 22535 [8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 4230357, 7050595, 9870833, 15511309, 21151785, 29612499, 46533927, 49354165, 77556545, 108579163, 148062495, 232669635, 325737489, 542895815] = some 1625702186 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 4230357, 7050595, 9870833, 15511309, 21151785, 29612499, 46533927, 49354165, 77556545, 108579163, 148062495, 232669635, 325737489, 542895815] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset 22535 1625702186 hP0 base_cov_1153_1223 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1625702186, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1223_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1991884745235 ∧ x < 1991884745235) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1991884745235 ≤ 10 * hi ∧ hi < 1991884745235 ∧ 3980122587648 ≤ 1991884745235 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, x ∣ 1991884745235 ∧ x < 1991884745235 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, ∀ v ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 1495729, 4230357, 4487187, 7050595, 7478645, 9870833, 10470103, 15511309, 16453019, 21151785, 22435935, 29612499, 31410309, 46533927, 49354165, 49359057, 52350515, 77556545, 82265095, 108579163, 115171133, 148062495, 157051545, 232669635, 246795285, 325737489, 345513399, 542895815, 575855665, 1628687445, 1724575537, 1727566995, 5173726611, 8622877685, 12072028759, 18970330907, 25868633055, 36216086277, 56910992721, 60360143795, 94851654535, 132792316349, 181080431385, 284554963605, 398376949047, 663961581745] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, y ≤ 6115) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 1495729, 4230357, 4487187, 7050595, 7478645, 9870833, 10470103, 15511309, 16453019, 21151785, 22435935, 29612499, 31410309, 46533927, 49354165, 49359057, 52350515, 77556545, 82265095, 108579163, 115171133, 148062495, 157051545, 232669635, 246795285, 325737489, 345513399, 542895815, 575855665, 1628687445, 1724575537, 1727566995, 5173726611, 8622877685, 12072028759, 18970330907, 25868633055, 36216086277, 56910992721, 60360143795, 94851654535, 132792316349, 181080431385, 284554963605, 398376949047, 663961581745] : List ℕ), 6115 < w) v hv)
  have hpw : ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 1495729, 4230357, 4487187, 7050595, 7478645, 9870833, 10470103, 15511309, 16453019, 21151785, 22435935, 29612499, 31410309, 46533927, 49354165, 49359057, 52350515, 77556545, 82265095, 108579163, 115171133, 148062495, 157051545, 232669635, 246795285, 325737489, 345513399, 542895815, 575855665, 1628687445, 1724575537, 1727566995, 5173726611, 8622877685, 12072028759, 18970330907, 25868633055, 36216086277, 56910992721, 60360143795, 94851654535, 132792316349, 181080431385, 284554963605, 398376949047, 663961581745] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 1495729, 4230357, 4487187, 7050595, 7478645, 9870833, 10470103, 15511309, 16453019, 21151785, 22435935, 29612499, 31410309, 46533927, 49354165, 49359057, 52350515, 77556545, 82265095, 108579163, 115171133, 148062495, 157051545, 232669635, 246795285, 325737489, 345513399, 542895815, 575855665, 1628687445, 1724575537, 1727566995, 5173726611, 8622877685, 12072028759, 18970330907, 25868633055, 36216086277, 56910992721, 60360143795, 94851654535, 132792316349, 181080431385, 284554963605, 398376949047, 663961581745] : List ℕ), v ∣ 1991884745235 ∧ v < 1991884745235 := by decide +kernel
  have hch : chainEnd 1158 22535 [8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 1495729, 4230357, 4487187, 7050595, 7478645, 9870833, 10470103, 15511309, 16453019, 21151785, 22435935, 29612499, 31410309, 46533927, 49354165, 49359057, 52350515, 77556545, 82265095, 108579163, 115171133, 148062495, 157051545, 232669635, 246795285, 325737489, 345513399, 542895815, 575855665, 1628687445, 1724575537, 1727566995, 5173726611, 8622877685, 12072028759, 18970330907, 25868633055, 36216086277, 56910992721, 60360143795, 94851654535, 132792316349, 181080431385, 284554963605, 398376949047, 663961581745] = some 1988237841260 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1331715, 1410119, 1412565, 1495729, 4230357, 4487187, 7050595, 7478645, 9870833, 10470103, 15511309, 16453019, 21151785, 22435935, 29612499, 31410309, 46533927, 49354165, 49359057, 52350515, 77556545, 82265095, 108579163, 115171133, 148062495, 157051545, 232669635, 246795285, 325737489, 345513399, 542895815, 575855665, 1628687445, 1724575537, 1727566995, 5173726611, 8622877685, 12072028759, 18970330907, 25868633055, 36216086277, 56910992721, 60360143795, 94851654535, 132792316349, 181080431385, 284554963605, 398376949047, 663961581745] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset 22535 1988237841260 hP0 base_cov_1153_1223 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1988237841260, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1223_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1877876624085 ∧ x < 1877876624085) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1877876624085 ≤ 10 * hi ∧ hi < 1877876624085 ∧ 3752315394048 ≤ 1877876624085 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, x ∣ 1877876624085 ∧ x < 1877876624085 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, ∀ v ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1329409, 1331715, 1410119, 1412565, 3988227, 4230357, 6647045, 7050595, 9305863, 9870833, 14623499, 15511309, 19941135, 21151785, 27917589, 29612499, 43870497, 46529315, 46533927, 49354165, 73117495, 77556545, 102364493, 108579163, 139587945, 148062495, 219352485, 232669635, 307093479, 325737489, 511822465, 542895815, 1535467395, 1625867207, 1628687445, 4877601621, 8129336035, 11381070449, 17884539277, 24388008105, 34143211347, 53653617831, 56905352245, 89422696385, 125191774939, 170716056735, 268268089155, 375575324817, 625958874695] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, y ≤ 6115) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1329409, 1331715, 1410119, 1412565, 3988227, 4230357, 6647045, 7050595, 9305863, 9870833, 14623499, 15511309, 19941135, 21151785, 27917589, 29612499, 43870497, 46529315, 46533927, 49354165, 73117495, 77556545, 102364493, 108579163, 139587945, 148062495, 219352485, 232669635, 307093479, 325737489, 511822465, 542895815, 1535467395, 1625867207, 1628687445, 4877601621, 8129336035, 11381070449, 17884539277, 24388008105, 34143211347, 53653617831, 56905352245, 89422696385, 125191774939, 170716056735, 268268089155, 375575324817, 625958874695] : List ℕ), 6115 < w) v hv)
  have hpw : ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1329409, 1331715, 1410119, 1412565, 3988227, 4230357, 6647045, 7050595, 9305863, 9870833, 14623499, 15511309, 19941135, 21151785, 27917589, 29612499, 43870497, 46529315, 46533927, 49354165, 73117495, 77556545, 102364493, 108579163, 139587945, 148062495, 219352485, 232669635, 307093479, 325737489, 511822465, 542895815, 1535467395, 1625867207, 1628687445, 4877601621, 8129336035, 11381070449, 17884539277, 24388008105, 34143211347, 53653617831, 56905352245, 89422696385, 125191774939, 170716056735, 268268089155, 375575324817, 625958874695] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1329409, 1331715, 1410119, 1412565, 3988227, 4230357, 6647045, 7050595, 9305863, 9870833, 14623499, 15511309, 19941135, 21151785, 27917589, 29612499, 43870497, 46529315, 46533927, 49354165, 73117495, 77556545, 102364493, 108579163, 139587945, 148062495, 219352485, 232669635, 307093479, 325737489, 511822465, 542895815, 1535467395, 1625867207, 1628687445, 4877601621, 8129336035, 11381070449, 17884539277, 24388008105, 34143211347, 53653617831, 56905352245, 89422696385, 125191774939, 170716056735, 268268089155, 375575324817, 625958874695] : List ℕ), v ∣ 1877876624085 ∧ v < 1877876624085 := by decide +kernel
  have hch : chainEnd 1158 22535 [8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1329409, 1331715, 1410119, 1412565, 3988227, 4230357, 6647045, 7050595, 9305863, 9870833, 14623499, 15511309, 19941135, 21151785, 27917589, 29612499, 43870497, 46529315, 46533927, 49354165, 73117495, 77556545, 102364493, 108579163, 139587945, 148062495, 219352485, 232669635, 307093479, 325737489, 511822465, 542895815, 1535467395, 1625867207, 1628687445, 4877601621, 8129336035, 11381070449, 17884539277, 24388008105, 34143211347, 53653617831, 56905352245, 89422696385, 125191774939, 170716056735, 268268089155, 375575324817, 625958874695] = some 1874438768810 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8561, 12683, 13453, 17295, 18345, 24213, 25683, 38049, 40355, 40359, 42805, 63415, 67265, 88781, 94171, 121065, 128415, 190245, 201795, 266343, 282513, 443905, 470855, 1329409, 1331715, 1410119, 1412565, 3988227, 4230357, 6647045, 7050595, 9305863, 9870833, 14623499, 15511309, 19941135, 21151785, 27917589, 29612499, 43870497, 46529315, 46533927, 49354165, 73117495, 77556545, 102364493, 108579163, 139587945, 148062495, 219352485, 232669635, 307093479, 325737489, 511822465, 542895815, 1535467395, 1625867207, 1628687445, 4877601621, 8129336035, 11381070449, 17884539277, 24388008105, 34143211347, 53653617831, 56905352245, 89422696385, 125191774939, 170716056735, 268268089155, 375575324817, 625958874695] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset 22535 1874438768810 hP0 base_cov_1153_1223 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1874438768810, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1223 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1223 ^ f * (1225 * 1227) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1223 ^ f ∧ x < 1155 * 1153 ^ e * 1223 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1223 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1223 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1223 f ≤ 1155 * 1153 ^ e * 1223 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1223_1_1
  · simpa [sigmaPE] using cov_1153_1223_1_2
  · simpa [sigmaPE] using cov_1153_1223_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1223 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1225 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1223 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1223 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1223 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1223 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1223 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1223 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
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
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1223 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1223 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1223 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1223).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1223 ^ e6 * (1225 * 1227) < 10 ^ 21 := by
    have hq1g : 1225 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1227 ≤ q2 ^ f2 := le_trans (by omega : 1227 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1223 ^ e6 * (1225 * 1227)
        = B1 * (1225 * 1227) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1225 * 1227) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1223 ^ 1 * (1225 * 1227) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1225 * 1227) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1223 ^ 3 * (1225 * 1227) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1223 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1223 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1223 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1223 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1628687445 ≤ B1 := by
    dsimp [B1]
    calc 1628687445 = 1155 * (1153 * 1223) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1223 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1223))
      _ = 1155 * 1153 ^ e5 * 1223 ^ e6 := by ring
  have hq1_ub : q1 ≤ 783575 := by
    by_contra hnot
    have h1 : 783576 ≤ q1 := by omega
    have h2 : 783578 ≤ q2 := by omega
    have hq1g : 783576 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 783578 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1628687445 * (783576 * 783578) := by norm_num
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
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1628687445) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1628687445) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1628687445 ∧ x < 1628687445 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1223, 3459, 3669, 5765, 6115] : List ℕ).toFinset, y ∣ 1628687445 ∧ y < 1628687445) x hx
    have hd1 : 1628687445 ∣ B1 := by
      dsimp [B1]
      calc 1628687445 = 1155 * 1153 ^ 1 * 1223 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1223 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1223 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1223 e he0 he_mod12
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
      have hB2_huge : 1628687445 * 1225 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1628687445 * 1225) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1628687445 * 1225) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1223
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1223 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1223, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1225) ∧ ys.length = 2 →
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
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1223 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1223 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef


private lemma base_cov_1153_1229 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset 1158 22589 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] 1158 22589 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1229 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1229_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1636677735 ∧ x < 1636677735) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1636677735 ≤ 10 * hi ∧ hi < 1636677735 ∧ 3270343680 ≤ 1636677735 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, x ∣ 1636677735 ∧ x < 1636677735 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, ∀ v ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 4251111, 7085185, 9919259, 15587407, 21255555, 29757777, 46762221, 49596295, 77937035, 109111849, 148788885, 233811105, 327335547, 545559245] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, y ≤ 6145) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 4251111, 7085185, 9919259, 15587407, 21255555, 29757777, 46762221, 49596295, 77937035, 109111849, 148788885, 233811105, 327335547, 545559245] : List ℕ), 6145 < w) v hv)
  have hpw : ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 4251111, 7085185, 9919259, 15587407, 21255555, 29757777, 46762221, 49596295, 77937035, 109111849, 148788885, 233811105, 327335547, 545559245] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 4251111, 7085185, 9919259, 15587407, 21255555, 29757777, 46762221, 49596295, 77937035, 109111849, 148788885, 233811105, 327335547, 545559245] : List ℕ), v ∣ 1636677735 ∧ v < 1636677735 := by decide +kernel
  have hch : chainEnd 1158 22589 [8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 4251111, 7085185, 9919259, 15587407, 21255555, 29757777, 46762221, 49596295, 77937035, 109111849, 148788885, 233811105, 327335547, 545559245] = some 1633664792 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 4251111, 7085185, 9919259, 15587407, 21255555, 29757777, 46762221, 49596295, 77937035, 109111849, 148788885, 233811105, 327335547, 545559245] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset 22589 1633664792 hP0 base_cov_1153_1229 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1633664792, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1229_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 2011476936315 ∧ x < 2011476936315) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 2011476936315 ≤ 10 * hi ∧ hi < 2011476936315 ∧ 4019255041536 ≤ 2011476936315 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, x ∣ 2011476936315 ∧ x < 2011476936315 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, ∀ v ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 1510441, 4251111, 4531323, 7085185, 7552205, 9919259, 10573087, 15587407, 16614851, 21255555, 22656615, 29757777, 31719261, 46762221, 49596295, 49844553, 52865435, 77937035, 83074255, 109111849, 116303957, 148788885, 158596305, 233811105, 249222765, 327335547, 348911871, 545559245, 581519785, 1636677735, 1741538473, 1744559355, 5224615419, 8707692365, 12190769311, 19156923203, 26123077095, 36572307933, 57470769609, 60953846555, 95784616015, 134098462421, 182861539665, 287353848045, 402295387263, 670492312105] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, y ≤ 6145) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 1510441, 4251111, 4531323, 7085185, 7552205, 9919259, 10573087, 15587407, 16614851, 21255555, 22656615, 29757777, 31719261, 46762221, 49596295, 49844553, 52865435, 77937035, 83074255, 109111849, 116303957, 148788885, 158596305, 233811105, 249222765, 327335547, 348911871, 545559245, 581519785, 1636677735, 1741538473, 1744559355, 5224615419, 8707692365, 12190769311, 19156923203, 26123077095, 36572307933, 57470769609, 60953846555, 95784616015, 134098462421, 182861539665, 287353848045, 402295387263, 670492312105] : List ℕ), 6145 < w) v hv)
  have hpw : ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 1510441, 4251111, 4531323, 7085185, 7552205, 9919259, 10573087, 15587407, 16614851, 21255555, 22656615, 29757777, 31719261, 46762221, 49596295, 49844553, 52865435, 77937035, 83074255, 109111849, 116303957, 148788885, 158596305, 233811105, 249222765, 327335547, 348911871, 545559245, 581519785, 1636677735, 1741538473, 1744559355, 5224615419, 8707692365, 12190769311, 19156923203, 26123077095, 36572307933, 57470769609, 60953846555, 95784616015, 134098462421, 182861539665, 287353848045, 402295387263, 670492312105] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 1510441, 4251111, 4531323, 7085185, 7552205, 9919259, 10573087, 15587407, 16614851, 21255555, 22656615, 29757777, 31719261, 46762221, 49596295, 49844553, 52865435, 77937035, 83074255, 109111849, 116303957, 148788885, 158596305, 233811105, 249222765, 327335547, 348911871, 545559245, 581519785, 1636677735, 1741538473, 1744559355, 5224615419, 8707692365, 12190769311, 19156923203, 26123077095, 36572307933, 57470769609, 60953846555, 95784616015, 134098462421, 182861539665, 287353848045, 402295387263, 670492312105] : List ℕ), v ∣ 2011476936315 ∧ v < 2011476936315 := by decide +kernel
  have hch : chainEnd 1158 22589 [8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 1510441, 4251111, 4531323, 7085185, 7552205, 9919259, 10573087, 15587407, 16614851, 21255555, 22656615, 29757777, 31719261, 46762221, 49596295, 49844553, 52865435, 77937035, 83074255, 109111849, 116303957, 148788885, 158596305, 233811105, 249222765, 327335547, 348911871, 545559245, 581519785, 1636677735, 1741538473, 1744559355, 5224615419, 8707692365, 12190769311, 19156923203, 26123077095, 36572307933, 57470769609, 60953846555, 95784616015, 134098462421, 182861539665, 287353848045, 402295387263, 670492312105] = some 2007778104068 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1331715, 1417037, 1419495, 1510441, 4251111, 4531323, 7085185, 7552205, 9919259, 10573087, 15587407, 16614851, 21255555, 22656615, 29757777, 31719261, 46762221, 49596295, 49844553, 52865435, 77937035, 83074255, 109111849, 116303957, 148788885, 158596305, 233811105, 249222765, 327335547, 348911871, 545559245, 581519785, 1636677735, 1741538473, 1744559355, 5224615419, 8707692365, 12190769311, 19156923203, 26123077095, 36572307933, 57470769609, 60953846555, 95784616015, 134098462421, 182861539665, 287353848045, 402295387263, 670492312105] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset 22589 2007778104068 hP0 base_cov_1153_1229 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 2007778104068, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1229_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1887089428455 ∧ x < 1887089428455) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1887089428455 ≤ 10 * hi ∧ hi < 1887089428455 ∧ 3770709096960 ≤ 1887089428455 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, x ∣ 1887089428455 ∧ x < 1887089428455 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, ∀ v ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1329409, 1331715, 1417037, 1419495, 3988227, 4251111, 6647045, 7085185, 9305863, 9919259, 14623499, 15587407, 19941135, 21255555, 27917589, 29757777, 43870497, 46529315, 46762221, 49596295, 73117495, 77937035, 102364493, 109111849, 139587945, 148788885, 219352485, 233811105, 307093479, 327335547, 511822465, 545559245, 1535467395, 1633843661, 1636677735, 4901530983, 8169218305, 11436905627, 17972280271, 24507654915, 34310716881, 53916840813, 57184528135, 89861401355, 125805961897, 171553584405, 269584204065, 377417885691, 629029809485] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, y ≤ 6145) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1329409, 1331715, 1417037, 1419495, 3988227, 4251111, 6647045, 7085185, 9305863, 9919259, 14623499, 15587407, 19941135, 21255555, 27917589, 29757777, 43870497, 46529315, 46762221, 49596295, 73117495, 77937035, 102364493, 109111849, 139587945, 148788885, 219352485, 233811105, 307093479, 327335547, 511822465, 545559245, 1535467395, 1633843661, 1636677735, 4901530983, 8169218305, 11436905627, 17972280271, 24507654915, 34310716881, 53916840813, 57184528135, 89861401355, 125805961897, 171553584405, 269584204065, 377417885691, 629029809485] : List ℕ), 6145 < w) v hv)
  have hpw : ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1329409, 1331715, 1417037, 1419495, 3988227, 4251111, 6647045, 7085185, 9305863, 9919259, 14623499, 15587407, 19941135, 21255555, 27917589, 29757777, 43870497, 46529315, 46762221, 49596295, 73117495, 77937035, 102364493, 109111849, 139587945, 148788885, 219352485, 233811105, 307093479, 327335547, 511822465, 545559245, 1535467395, 1633843661, 1636677735, 4901530983, 8169218305, 11436905627, 17972280271, 24507654915, 34310716881, 53916840813, 57184528135, 89861401355, 125805961897, 171553584405, 269584204065, 377417885691, 629029809485] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1329409, 1331715, 1417037, 1419495, 3988227, 4251111, 6647045, 7085185, 9305863, 9919259, 14623499, 15587407, 19941135, 21255555, 27917589, 29757777, 43870497, 46529315, 46762221, 49596295, 73117495, 77937035, 102364493, 109111849, 139587945, 148788885, 219352485, 233811105, 307093479, 327335547, 511822465, 545559245, 1535467395, 1633843661, 1636677735, 4901530983, 8169218305, 11436905627, 17972280271, 24507654915, 34310716881, 53916840813, 57184528135, 89861401355, 125805961897, 171553584405, 269584204065, 377417885691, 629029809485] : List ℕ), v ∣ 1887089428455 ∧ v < 1887089428455 := by decide +kernel
  have hch : chainEnd 1158 22589 [8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1329409, 1331715, 1417037, 1419495, 3988227, 4251111, 6647045, 7085185, 9305863, 9919259, 14623499, 15587407, 19941135, 21255555, 27917589, 29757777, 43870497, 46529315, 46762221, 49596295, 73117495, 77937035, 102364493, 109111849, 139587945, 148788885, 219352485, 233811105, 307093479, 327335547, 511822465, 545559245, 1535467395, 1633843661, 1636677735, 4901530983, 8169218305, 11436905627, 17972280271, 24507654915, 34310716881, 53916840813, 57184528135, 89861401355, 125805961897, 171553584405, 269584204065, 377417885691, 629029809485] = some 1883619667352 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8603, 12683, 13519, 17295, 18435, 24213, 25809, 38049, 40355, 40557, 43015, 63415, 67595, 88781, 94633, 121065, 129045, 190245, 202785, 266343, 283899, 443905, 473165, 1329409, 1331715, 1417037, 1419495, 3988227, 4251111, 6647045, 7085185, 9305863, 9919259, 14623499, 15587407, 19941135, 21255555, 27917589, 29757777, 43870497, 46529315, 46762221, 49596295, 73117495, 77937035, 102364493, 109111849, 139587945, 148788885, 219352485, 233811105, 307093479, 327335547, 511822465, 545559245, 1535467395, 1633843661, 1636677735, 4901530983, 8169218305, 11436905627, 17972280271, 24507654915, 34310716881, 53916840813, 57184528135, 89861401355, 125805961897, 171553584405, 269584204065, 377417885691, 629029809485] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset 22589 1883619667352 hP0 base_cov_1153_1229 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1883619667352, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1229 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1229 ^ f * (1231 * 1233) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1229 ^ f ∧ x < 1155 * 1153 ^ e * 1229 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1229 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1229 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1229 f ≤ 1155 * 1153 ^ e * 1229 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1229_1_1
  · simpa [sigmaPE] using cov_1153_1229_1_2
  · simpa [sigmaPE] using cov_1153_1229_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1229 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1231 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1229 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1229 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1229 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1229 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1229 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1229 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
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
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1229 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1229 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1229 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1229).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1229 ^ e6 * (1231 * 1233) < 10 ^ 21 := by
    have hq1g : 1231 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1233 ≤ q2 ^ f2 := le_trans (by omega : 1233 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1229 ^ e6 * (1231 * 1233)
        = B1 * (1231 * 1233) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1231 * 1233) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1229 ^ 1 * (1231 * 1233) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1231 * 1233) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1229 ^ 3 * (1231 * 1233) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1229 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1229 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1229 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1229 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1636677735 ≤ B1 := by
    dsimp [B1]
    calc 1636677735 = 1155 * (1153 * 1229) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1229 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1229))
      _ = 1155 * 1153 ^ e5 * 1229 ^ e6 := by ring
  have hq1_ub : q1 ≤ 781659 := by
    by_contra hnot
    have h1 : 781660 ≤ q1 := by omega
    have h2 : 781662 ≤ q2 := by omega
    have hq1g : 781660 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 781662 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1636677735 * (781660 * 781662) := by norm_num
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
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1636677735) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1636677735) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1636677735 ∧ x < 1636677735 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1229, 3459, 3687, 5765, 6145] : List ℕ).toFinset, y ∣ 1636677735 ∧ y < 1636677735) x hx
    have hd1 : 1636677735 ∣ B1 := by
      dsimp [B1]
      calc 1636677735 = 1155 * 1153 ^ 1 * 1229 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1229 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1229 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1229 e he0 he_mod12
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
      have hB2_huge : 1636677735 * 1231 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1636677735 * 1231) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1636677735 * 1231) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1229
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1229 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1229, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1231) ∧ ys.length = 2 →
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
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1229 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1229 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef


private lemma base_cov_1153_1231 : Covered ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset 1158 22607 :=
  cov_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] 1158 22607 (by decide) (by decide +kernel)

private lemma base_mod12_1153_1231 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] 1158 (by decide) (by decide +kernel)

private lemma cov_1153_1231_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1639341165 ∧ x < 1639341165) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1639341165 ≤ 10 * hi ∧ hi < 1639341165 ∧ 3275661312 ≤ 1639341165 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, x ∣ 1639341165 ∧ x < 1639341165 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, ∀ v ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 4258029, 7096715, 9935401, 15612773, 21290145, 29806203, 46838319, 49677005, 78063865, 109289411, 149031015, 234191595, 327868233, 546447055] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, y ≤ 6155) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 4258029, 7096715, 9935401, 15612773, 21290145, 29806203, 46838319, 49677005, 78063865, 109289411, 149031015, 234191595, 327868233, 546447055] : List ℕ), 6155 < w) v hv)
  have hpw : ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 4258029, 7096715, 9935401, 15612773, 21290145, 29806203, 46838319, 49677005, 78063865, 109289411, 149031015, 234191595, 327868233, 546447055] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 4258029, 7096715, 9935401, 15612773, 21290145, 29806203, 46838319, 49677005, 78063865, 109289411, 149031015, 234191595, 327868233, 546447055] : List ℕ), v ∣ 1639341165 ∧ v < 1639341165 := by decide +kernel
  have hch : chainEnd 1158 22607 [8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 4258029, 7096715, 9935401, 15612773, 21290145, 29806203, 46838319, 49677005, 78063865, 109289411, 149031015, 234191595, 327868233, 546447055] = some 1636318994 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 4258029, 7096715, 9935401, 15612773, 21290145, 29806203, 46838319, 49677005, 78063865, 109289411, 149031015, 234191595, 327868233, 546447055] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset 22607 1636318994 hP0 base_cov_1153_1231 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1636318994, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1231_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 2018028974115 ∧ x < 2018028974115) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 2018028974115 ≤ 10 * hi ∧ hi < 2018028974115 ∧ 4032341733888 ≤ 2018028974115 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, x ∣ 2018028974115 ∧ x < 2018028974115 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, ∀ v ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 1515361, 4258029, 4546083, 7096715, 7576805, 9935401, 10607527, 15612773, 16668971, 21290145, 22730415, 29806203, 31822581, 46838319, 49677005, 50006913, 53037635, 78063865, 83344855, 109289411, 116682797, 149031015, 159112905, 234191595, 250034565, 327868233, 350048391, 546447055, 583413985, 1639341165, 1747211233, 1750241955, 5241633699, 8736056165, 12230478631, 19219323563, 26208168495, 36691435893, 57657970689, 61152393155, 96096617815, 134535264941, 183457179465, 288289853445, 403605794823, 672676324705] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, y ≤ 6155) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 1515361, 4258029, 4546083, 7096715, 7576805, 9935401, 10607527, 15612773, 16668971, 21290145, 22730415, 29806203, 31822581, 46838319, 49677005, 50006913, 53037635, 78063865, 83344855, 109289411, 116682797, 149031015, 159112905, 234191595, 250034565, 327868233, 350048391, 546447055, 583413985, 1639341165, 1747211233, 1750241955, 5241633699, 8736056165, 12230478631, 19219323563, 26208168495, 36691435893, 57657970689, 61152393155, 96096617815, 134535264941, 183457179465, 288289853445, 403605794823, 672676324705] : List ℕ), 6155 < w) v hv)
  have hpw : ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 1515361, 4258029, 4546083, 7096715, 7576805, 9935401, 10607527, 15612773, 16668971, 21290145, 22730415, 29806203, 31822581, 46838319, 49677005, 50006913, 53037635, 78063865, 83344855, 109289411, 116682797, 149031015, 159112905, 234191595, 250034565, 327868233, 350048391, 546447055, 583413985, 1639341165, 1747211233, 1750241955, 5241633699, 8736056165, 12230478631, 19219323563, 26208168495, 36691435893, 57657970689, 61152393155, 96096617815, 134535264941, 183457179465, 288289853445, 403605794823, 672676324705] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 1515361, 4258029, 4546083, 7096715, 7576805, 9935401, 10607527, 15612773, 16668971, 21290145, 22730415, 29806203, 31822581, 46838319, 49677005, 50006913, 53037635, 78063865, 83344855, 109289411, 116682797, 149031015, 159112905, 234191595, 250034565, 327868233, 350048391, 546447055, 583413985, 1639341165, 1747211233, 1750241955, 5241633699, 8736056165, 12230478631, 19219323563, 26208168495, 36691435893, 57657970689, 61152393155, 96096617815, 134535264941, 183457179465, 288289853445, 403605794823, 672676324705] : List ℕ), v ∣ 2018028974115 ∧ v < 2018028974115 := by decide +kernel
  have hch : chainEnd 1158 22607 [8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 1515361, 4258029, 4546083, 7096715, 7576805, 9935401, 10607527, 15612773, 16668971, 21290145, 22730415, 29806203, 31822581, 46838319, 49677005, 50006913, 53037635, 78063865, 83344855, 109289411, 116682797, 149031015, 159112905, 234191595, 250034565, 327868233, 350048391, 546447055, 583413985, 1639341165, 1747211233, 1750241955, 5241633699, 8736056165, 12230478631, 19219323563, 26208168495, 36691435893, 57657970689, 61152393155, 96096617815, 134535264941, 183457179465, 288289853445, 403605794823, 672676324705] = some 2014312758620 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1331715, 1419343, 1421805, 1515361, 4258029, 4546083, 7096715, 7576805, 9935401, 10607527, 15612773, 16668971, 21290145, 22730415, 29806203, 31822581, 46838319, 49677005, 50006913, 53037635, 78063865, 83344855, 109289411, 116682797, 149031015, 159112905, 234191595, 250034565, 327868233, 350048391, 546447055, 583413985, 1639341165, 1747211233, 1750241955, 5241633699, 8736056165, 12230478631, 19219323563, 26208168495, 36691435893, 57657970689, 61152393155, 96096617815, 134535264941, 183457179465, 288289853445, 403605794823, 672676324705] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset 22607 2014312758620 hP0 base_cov_1153_1231 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 2014312758620, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_1153_1231_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1890160363245 ∧ x < 1890160363245) ∧ ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * 1890160363245 ≤ 10 * hi ∧ hi < 1890160363245 ∧ 3776840331264 ≤ 1890160363245 + hi + 25000 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, x ∣ 1890160363245 ∧ x < 1890160363245 := by decide +kernel
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, ∀ v ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1329409, 1331715, 1419343, 1421805, 3988227, 4258029, 6647045, 7096715, 9305863, 9935401, 14623499, 15612773, 19941135, 21290145, 27917589, 29806203, 43870497, 46529315, 46838319, 49677005, 73117495, 78063865, 102364493, 109289411, 139587945, 149031015, 219352485, 234191595, 307093479, 327868233, 511822465, 546447055, 1535467395, 1636502479, 1639341165, 4909507437, 8182512395, 11455517353, 18001527269, 24547537185, 34366552059, 54004581807, 57277586765, 90007636345, 126010690883, 171832760295, 270022909035, 378032072649, 630053454415] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, y ≤ 6155) x hx) ((by decide +kernel : ∀ w ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1329409, 1331715, 1419343, 1421805, 3988227, 4258029, 6647045, 7096715, 9305863, 9935401, 14623499, 15612773, 19941135, 21290145, 27917589, 29806203, 43870497, 46529315, 46838319, 49677005, 73117495, 78063865, 102364493, 109289411, 139587945, 149031015, 219352485, 234191595, 307093479, 327868233, 511822465, 546447055, 1535467395, 1636502479, 1639341165, 4909507437, 8182512395, 11455517353, 18001527269, 24547537185, 34366552059, 54004581807, 57277586765, 90007636345, 126010690883, 171832760295, 270022909035, 378032072649, 630053454415] : List ℕ), 6155 < w) v hv)
  have hpw : ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1329409, 1331715, 1419343, 1421805, 3988227, 4258029, 6647045, 7096715, 9305863, 9935401, 14623499, 15612773, 19941135, 21290145, 27917589, 29806203, 43870497, 46529315, 46838319, 49677005, 73117495, 78063865, 102364493, 109289411, 139587945, 149031015, 219352485, 234191595, 307093479, 327868233, 511822465, 546447055, 1535467395, 1636502479, 1639341165, 4909507437, 8182512395, 11455517353, 18001527269, 24547537185, 34366552059, 54004581807, 57277586765, 90007636345, 126010690883, 171832760295, 270022909035, 378032072649, 630053454415] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1329409, 1331715, 1419343, 1421805, 3988227, 4258029, 6647045, 7096715, 9305863, 9935401, 14623499, 15612773, 19941135, 21290145, 27917589, 29806203, 43870497, 46529315, 46838319, 49677005, 73117495, 78063865, 102364493, 109289411, 139587945, 149031015, 219352485, 234191595, 307093479, 327868233, 511822465, 546447055, 1535467395, 1636502479, 1639341165, 4909507437, 8182512395, 11455517353, 18001527269, 24547537185, 34366552059, 54004581807, 57277586765, 90007636345, 126010690883, 171832760295, 270022909035, 378032072649, 630053454415] : List ℕ), v ∣ 1890160363245 ∧ v < 1890160363245 := by decide +kernel
  have hch : chainEnd 1158 22607 [8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1329409, 1331715, 1419343, 1421805, 3988227, 4258029, 6647045, 7096715, 9305863, 9935401, 14623499, 15612773, 19941135, 21290145, 27917589, 29806203, 43870497, 46529315, 46838319, 49677005, 73117495, 78063865, 102364493, 109289411, 139587945, 149031015, 219352485, 234191595, 307093479, 327868233, 511822465, 546447055, 1535467395, 1636502479, 1639341165, 4909507437, 8182512395, 11455517353, 18001527269, 24547537185, 34366552059, 54004581807, 57277586765, 90007636345, 126010690883, 171832760295, 270022909035, 378032072649, 630053454415] = some 1886679966866 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [8071, 8617, 12683, 13541, 17295, 18465, 24213, 25851, 38049, 40355, 40623, 43085, 63415, 67705, 88781, 94787, 121065, 129255, 190245, 203115, 266343, 284361, 443905, 473935, 1329409, 1331715, 1419343, 1421805, 3988227, 4258029, 6647045, 7096715, 9305863, 9935401, 14623499, 15612773, 19941135, 21290145, 27917589, 29806203, 43870497, 46529315, 46838319, 49677005, 73117495, 78063865, 102364493, 109289411, 139587945, 149031015, 219352485, 234191595, 307093479, 327868233, 511822465, 546447055, 1535467395, 1636502479, 1639341165, 4909507437, 8182512395, 11455517353, 18001527269, 24547537185, 34366552059, 54004581807, 57277586765, 90007636345, 126010690883, 171832760295, 270022909035, 378032072649, 630053454415] ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset 22607 1886679966866 hP0 base_cov_1153_1231 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1886679966866, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_1153_1231 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2)
    (hub : 1155 * 1153 ^ e * 1231 ^ f * (1233 * 1235) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1153 ^ e * 1231 ^ f ∧ x < 1155 * 1153 ^ e * 1231 ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * 1153 ^ e * 1231 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1153 ^ e * 1231 ^ f ∧
      2304 * sigmaPE 1153 e * sigmaPE 1231 f ≤ 1155 * 1153 ^ e * 1231 ^ f + hi + 25000 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_1153_1231_1_1
  · simpa [sigmaPE] using cov_1153_1231_1_2
  · simpa [sigmaPE] using cov_1153_1231_2_1
  · exfalso; norm_num at hub

private lemma close_case_1153_1231 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1233 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1231 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1231 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1231 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1153 : ℕ).Prime := by norm_num
  have hp6 : (1231 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1153 ^ e5 * 1231 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ e5 * 1231 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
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
    have hc : (1155 : ℕ).Coprime (1153 ^ e5 * 1231 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1153 hp5 (by omega)).pow_left e5).mul_left ((hcop_1155 1231 hp6 (by omega)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1153 ^ e5 * 1231 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1153).pow)).mul ((by decide : Odd 1231).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 1155 * 1153 ^ e5 * 1231 ^ e6 * (1233 * 1235) < 10 ^ 21 := by
    have hq1g : 1233 ≤ q1 ^ f1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
    have hq2g : 1235 ≤ q2 ^ f2 := le_trans (by omega : 1235 ≤ q2) (Nat.le_self_pow (by omega) q2)
    calc 1155 * 1153 ^ e5 * 1231 ^ e6 * (1233 * 1235)
        = B1 * (1233 * 1235) := rfl
      _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq1g hq2g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have he5_le2 : e5 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e5 := by omega
    have hle1 := Nat.mul_le_mul_right (1233 * 1235) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.pow_le_pow_right hp6.pos he6))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 3 * 1231 ^ 1 * (1233 * 1235) := by norm_num
    omega
  have he6_le2 : e6 ≤ 2 := by
    by_contra h; have h3 : 3 ≤ e6 := by omega
    have hle1 := Nat.mul_le_mul_right (1233 * 1235) (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he5)) (Nat.pow_le_pow_right hp6.pos h3))
    have hge1 : 10 ^ 21 ≤ 1155 * 1153 ^ 1 * 1231 ^ 3 * (1233 * 1235) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1153 e5 * sigmaPE 1231 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1153 ^ e5) := (hcop_1155 1153 hp5 (by omega)).symm.pow_right e5
    have cp6 : (1155 * 1153 ^ e5).Coprime (1231 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1231 hp6 (by omega)).symm (((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_1153_1231 e5 e6 he5 he5_le2 he6 he6_le2 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  have hB1_big : 1639341165 ≤ B1 := by
    dsimp [B1]
    calc 1639341165 = 1155 * (1153 * 1231) := by norm_num
      _ ≤ 1155 * (1153 ^ e5 * 1231 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 1153) (Nat.le_self_pow (by omega) 1231))
      _ = 1155 * 1153 ^ e5 * 1231 ^ e6 := by ring
  have hq1_ub : q1 ≤ 781024 := by
    by_contra hnot
    have h1 : 781025 ≤ q1 := by omega
    have h2 : 781027 ≤ q2 := by omega
    have hq1g : 781025 ≤ q1 ^ f1 := le_trans h1 (Nat.le_self_pow (by omega) q1)
    have hq2g : 781027 ≤ q2 ^ f2 := le_trans h2 (Nat.le_self_pow (by omega) q2)
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1639341165 * (781025 * 781027) := by norm_num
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
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1639341165) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 9 ≤ 1639341165) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1639341165 ∧ x < 1639341165 := (by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1153, 1155, 1231, 3459, 3693, 5765, 6155] : List ℕ).toFinset, y ∣ 1639341165 ∧ y < 1639341165) x hx
    have hd1 : 1639341165 ∣ B1 := by
      dsimp [B1]
      calc 1639341165 = 1155 * 1153 ^ 1 * 1231 ^ 1 := by norm_num
        _ ∣ 1155 * 1153 ^ e5 * 1231 ^ e6 := mul_dvd_mul (mul_dvd_mul_left 1155 (Nat.pow_dvd_pow 1153 he5)) (Nat.pow_dvd_pow 1231 he6)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))⟩
  by_cases hq2_sm : 1158 * q2 + 1158 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq2 hq2_B2 (by decide) (by omega) hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := base_mod12_1153_1231 e he0 he_mod12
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
      have hB2_huge : 1639341165 * 1233 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1639341165 * 1233) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1639341165 * 1233) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_1153_1231
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma close_conj_1153_1231 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1153, 1, false), (1231, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1233) ∧ ys.length = 2 →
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
  have hndef : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1153 ^ ep5 * 1231 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by
    dsimp [n]; simp; ring
  rw [hndef] at hbound hweird hdef
  exact close_case_1153_1231 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1.H3
  dsimp only
  exact ⟨close_conj_1153_1201, close_conj_1153_1213, close_conj_1153_1217, close_conj_1153_1223, close_conj_1153_1229, close_conj_1153_1231⟩

end E470_1155_1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1.H3 := E470_1155_1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1_H3.main_proof

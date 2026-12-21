import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H2_R1
import Mathlib

namespace E470_R2_1217_1289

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


private def D0_list : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private lemma D0_dvd : ∀ x ∈ D0_list.toFinset, x ∣ 1155 := by decide +kernel

private lemma D0_le : ∀ x ∈ D0_list.toFinset, x ≤ 1155 := by decide +kernel

private lemma D0_cov_lo : Covered D0_list.toFinset 3 1146 :=
  cov_of_dpMask D0_list 3 1146 (by decide) (by decide +kernel)

private lemma D0_cov_hi : Covered D0_list.toFinset 1158 2301 :=
  cov_of_dpMask D0_list 1158 2301 (by decide) (by decide +kernel)

private lemma D0_cov_mod12 : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ D0_list.toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask D0_list 1158 (by decide) (by decide +kernel)

private lemma cov_union_max {D : Finset ℕ} {a b c d : ℕ}
    (h1 : Covered D a b) (h2 : Covered D c d) (h : c ≤ b + 1) :
    Covered D a (max b d) := by
  intro s hs1 hs2
  by_cases hle : s ≤ b
  · exact h1 s hs1 hle
  · exact h2 s (by omega) (by omega)

private lemma cov_mono {D : Finset ℕ} {a b a' b' : ℕ}
    (h : Covered D a b) (ha : a ≤ a') (hb : b' ≤ b) : Covered D a' b' :=
  fun s h1 h2 => h s (le_trans ha h1) (le_trans h2 hb)

private def evalTriple (p q : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := t.1 * p ^ t.2.1 * q ^ t.2.2

private lemma evalTriple_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp13 : 13 ≤ p) (hq13 : 13 ≤ q) {t1 t2 : ℕ × ℕ × ℕ}
    (hm1 : t1.1 ∣ 1155) (hm2 : t2.1 ∣ 1155)
    (heq : evalTriple p q t1 = evalTriple p q t2) : t1 = t2 := by
  rcases t1 with ⟨m1, a1, b1⟩; rcases t2 with ⟨m2, a2, b2⟩
  dsimp [evalTriple] at heq
  have hm1_pos : 0 < m1 := Nat.pos_of_dvd_of_pos hm1 (by decide)
  have hm2_pos : 0 < m2 := Nat.pos_of_dvd_of_pos hm2 (by decide)
  have hndvd : ∀ r : ℕ, r.Prime → 13 ≤ r → ∀ m : ℕ, m ∣ 1155 → ¬ r ∣ m := fun r hr hr13 m hm hrm => by
    have := Nat.le_of_dvd (by decide) (hrm.trans hm)
    have hcases : r ∣ 3 * 5 * 7 * 11 := by simpa using hrm.trans hm
    rcases hr.dvd_mul.mp hcases with h1 | h11
    · rcases hr.dvd_mul.mp h1 with h2 | h7
      · rcases hr.dvd_mul.mp h2 with h3 | h5
        · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
    · have := Nat.le_of_dvd (by decide) h11; omega
  have hval_p : a1 = a2 := by
    have hp_nd_q : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    have h := congr_arg (fun n : ℕ => n.factorization p) heq
    simp only [Nat.factorization_mul (mul_ne_zero hm1_pos.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero),
               Nat.factorization_mul hm1_pos.ne' (pow_ne_zero _ hp.ne_zero),
               Nat.factorization_mul (mul_ne_zero hm2_pos.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero),
               Nat.factorization_mul hm2_pos.ne' (pow_ne_zero _ hp.ne_zero),
               Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
               hp.factorization_self, mul_one,
               Nat.factorization_eq_zero_of_not_dvd (hndvd p hp hp13 m1 hm1),
               Nat.factorization_eq_zero_of_not_dvd (hndvd p hp hp13 m2 hm2),
               Nat.factorization_eq_zero_of_not_dvd hp_nd_q,
               mul_zero, add_zero, zero_add] at h
    exact h
  have hval_q : b1 = b2 := by
    have hq_nd_p : ¬ q ∣ p := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    have h := congr_arg (fun n : ℕ => n.factorization q) heq
    simp only [Nat.factorization_mul (mul_ne_zero hm1_pos.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero),
               Nat.factorization_mul hm1_pos.ne' (pow_ne_zero _ hp.ne_zero),
               Nat.factorization_mul (mul_ne_zero hm2_pos.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero),
               Nat.factorization_mul hm2_pos.ne' (pow_ne_zero _ hp.ne_zero),
               Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
               hq.factorization_self, mul_one,
               Nat.factorization_eq_zero_of_not_dvd (hndvd q hq hq13 m1 hm1),
               Nat.factorization_eq_zero_of_not_dvd (hndvd q hq hq13 m2 hm2),
               Nat.factorization_eq_zero_of_not_dvd hq_nd_p,
               mul_zero, add_zero, zero_add] at h
    exact h
  subst hval_p; subst hval_q
  have hm : m1 = m2 := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < p ^ a1 * q ^ b1) (by simpa [mul_assoc] using heq)
  subst hm; rfl

private def triplesStepOK (p q lo : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | hi, t :: ts => evalTriple p q t + lo ≤ hi + 1 ∧ triplesStepOK p q lo (hi + evalTriple p q t) ts

private def triplesEnd (p q : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ
  | hi, [] => hi
  | hi, t :: ts => triplesEnd p q (hi + evalTriple p q t) ts

private lemma cov_triples_chain {p q lo : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp13 : 13 ≤ p) (hq13 : 13 ≤ q) :
    ∀ (vs : List (ℕ × ℕ × ℕ)) (T : Finset (ℕ × ℕ × ℕ)) (hi : ℕ),
      (∀ t ∈ T, t.1 ∣ 1155) →
      (∀ t ∈ vs, t.1 ∣ 1155) →
      vs.Nodup →
      (∀ t ∈ vs, t ∉ T) →
      Covered (T.image (evalTriple p q)) lo hi →
      lo ≤ hi →
      triplesStepOK p q lo hi vs →
      Covered ((T ∪ vs.toFinset).image (evalTriple p q)) lo (triplesEnd p q hi vs)
  | [], T, hi, _, _, _, _, hcov, _, _ => by simpa [triplesEnd] using hcov
  | v :: vs, T, hi, hTd, hvd, hnod, hdisj, hcov, hle, ⟨hst, hrest⟩ => by
    have hvn : v ∉ T := hdisj v List.mem_cons_self
    have hv_not_im : evalTriple p q v ∉ T.image (evalTriple p q) := by
      intro hm
      obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hm
      have := evalTriple_inj hp hq hpq hp13 hq13 (hTd t ht) (hvd v List.mem_cons_self) hteq
      exact hvn (this ▸ ht)
    have hcov' := cov_insert hv_not_im hcov (by omega) hle
    have hnod' := List.nodup_cons.mp hnod
    have heq_im : (insert v T).image (evalTriple p q) = insert (evalTriple p q v) (T.image (evalTriple p q)) :=
      Finset.image_insert _ _ _
    rw [← heq_im] at hcov'
    have hT'd : ∀ t ∈ insert v T, t.1 ∣ 1155 := fun t ht =>
      (Finset.mem_insert.mp ht).elim (fun h => h ▸ hvd v List.mem_cons_self) (hTd t)
    have hdisj' : ∀ t ∈ vs, t ∉ insert v T := fun t ht hm =>
      (Finset.mem_insert.mp hm).elim (fun h => hnod'.1 (h ▸ ht)) (hdisj t (List.mem_cons_of_mem _ ht))
    have hres := cov_triples_chain hp hq hpq hp13 hq13 vs (insert v T) (hi + evalTriple p q v)
      hT'd (fun t ht => hvd t (List.mem_cons_of_mem _ ht)) hnod'.2 hdisj' hcov' (by omega) hrest
    have hunion : insert v T ∪ vs.toFinset = T ∪ (v :: vs).toFinset := by
      ext x; simp
    rw [hunion] at hres
    simpa [triplesEnd] using hres

private def T_init_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (3, 0, 0), (5, 0, 0), (7, 0, 0), (11, 0, 0), (15, 0, 0), (21, 0, 0), (33, 0, 0), (35, 0, 0), (55, 0, 0), (77, 0, 0), (105, 0, 0), (165, 0, 0), (231, 0, 0), (385, 0, 0), (1155, 0, 0), (1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1)]
private def C11_list : List (ℕ × ℕ × ℕ) := [(5, 1, 0), (5, 0, 1), (7, 1, 0), (7, 0, 1), (11, 1, 0), (11, 0, 1), (15, 1, 0), (15, 0, 1), (21, 1, 0), (21, 0, 1), (33, 1, 0), (33, 0, 1), (35, 1, 0), (35, 0, 1), (55, 1, 0), (55, 0, 1), (77, 1, 0), (77, 0, 1), (105, 1, 0), (105, 0, 1), (165, 1, 0), (165, 0, 1), (231, 1, 0), (231, 0, 1), (385, 1, 0), (385, 0, 1), (1155, 1, 0), (1155, 0, 1), (1, 1, 1), (3, 1, 1), (5, 1, 1), (7, 1, 1), (11, 1, 1), (15, 1, 1), (21, 1, 1), (33, 1, 1), (35, 1, 1), (55, 1, 1), (77, 1, 1), (105, 1, 1), (165, 1, 1), (231, 1, 1), (385, 1, 1)]
private def C21_list : List (ℕ × ℕ × ℕ) := [(1, 2, 0), (3, 2, 0), (5, 2, 0), (7, 2, 0), (11, 2, 0), (15, 2, 0), (21, 2, 0), (33, 2, 0), (35, 2, 0), (55, 2, 0), (77, 2, 0), (105, 2, 0), (165, 2, 0), (231, 2, 0), (385, 2, 0), (1155, 2, 0), (1155, 1, 1), (1, 2, 1), (3, 2, 1), (5, 2, 1), (7, 2, 1), (11, 2, 1), (15, 2, 1), (21, 2, 1), (33, 2, 1), (35, 2, 1), (55, 2, 1), (77, 2, 1), (105, 2, 1), (165, 2, 1), (231, 2, 1), (385, 2, 1)]
private def C12_list : List (ℕ × ℕ × ℕ) := [(1, 0, 2), (3, 0, 2), (5, 0, 2), (7, 0, 2), (11, 0, 2), (15, 0, 2), (21, 0, 2), (33, 0, 2), (35, 0, 2), (55, 0, 2), (77, 0, 2), (105, 0, 2), (165, 0, 2), (231, 0, 2), (385, 0, 2), (1155, 0, 2), (1155, 1, 1), (1, 1, 2), (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 2), (21, 1, 2), (33, 1, 2), (35, 1, 2), (55, 1, 2), (77, 1, 2), (105, 1, 2), (165, 1, 2), (231, 1, 2), (385, 1, 2)]
private def T11_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (3, 0, 0), (5, 0, 0), (7, 0, 0), (11, 0, 0), (15, 0, 0), (21, 0, 0), (33, 0, 0), (35, 0, 0), (55, 0, 0), (77, 0, 0), (105, 0, 0), (165, 0, 0), (231, 0, 0), (385, 0, 0), (1155, 0, 0), (1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1), (5, 1, 0), (5, 0, 1), (7, 1, 0), (7, 0, 1), (11, 1, 0), (11, 0, 1), (15, 1, 0), (15, 0, 1), (21, 1, 0), (21, 0, 1), (33, 1, 0), (33, 0, 1), (35, 1, 0), (35, 0, 1), (55, 1, 0), (55, 0, 1), (77, 1, 0), (77, 0, 1), (105, 1, 0), (105, 0, 1), (165, 1, 0), (165, 0, 1), (231, 1, 0), (231, 0, 1), (385, 1, 0), (385, 0, 1), (1155, 1, 0), (1155, 0, 1), (1, 1, 1), (3, 1, 1), (5, 1, 1), (7, 1, 1), (11, 1, 1), (15, 1, 1), (21, 1, 1), (33, 1, 1), (35, 1, 1), (55, 1, 1), (77, 1, 1), (105, 1, 1), (165, 1, 1), (231, 1, 1), (385, 1, 1)]
private def T21_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (3, 0, 0), (5, 0, 0), (7, 0, 0), (11, 0, 0), (15, 0, 0), (21, 0, 0), (33, 0, 0), (35, 0, 0), (55, 0, 0), (77, 0, 0), (105, 0, 0), (165, 0, 0), (231, 0, 0), (385, 0, 0), (1155, 0, 0), (1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1), (5, 1, 0), (5, 0, 1), (7, 1, 0), (7, 0, 1), (11, 1, 0), (11, 0, 1), (15, 1, 0), (15, 0, 1), (21, 1, 0), (21, 0, 1), (33, 1, 0), (33, 0, 1), (35, 1, 0), (35, 0, 1), (55, 1, 0), (55, 0, 1), (77, 1, 0), (77, 0, 1), (105, 1, 0), (105, 0, 1), (165, 1, 0), (165, 0, 1), (231, 1, 0), (231, 0, 1), (385, 1, 0), (385, 0, 1), (1155, 1, 0), (1155, 0, 1), (1, 1, 1), (3, 1, 1), (5, 1, 1), (7, 1, 1), (11, 1, 1), (15, 1, 1), (21, 1, 1), (33, 1, 1), (35, 1, 1), (55, 1, 1), (77, 1, 1), (105, 1, 1), (165, 1, 1), (231, 1, 1), (385, 1, 1), (1, 2, 0), (3, 2, 0), (5, 2, 0), (7, 2, 0), (11, 2, 0), (15, 2, 0), (21, 2, 0), (33, 2, 0), (35, 2, 0), (55, 2, 0), (77, 2, 0), (105, 2, 0), (165, 2, 0), (231, 2, 0), (385, 2, 0), (1155, 2, 0), (1155, 1, 1), (1, 2, 1), (3, 2, 1), (5, 2, 1), (7, 2, 1), (11, 2, 1), (15, 2, 1), (21, 2, 1), (33, 2, 1), (35, 2, 1), (55, 2, 1), (77, 2, 1), (105, 2, 1), (165, 2, 1), (231, 2, 1), (385, 2, 1)]
private def T12_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (3, 0, 0), (5, 0, 0), (7, 0, 0), (11, 0, 0), (15, 0, 0), (21, 0, 0), (33, 0, 0), (35, 0, 0), (55, 0, 0), (77, 0, 0), (105, 0, 0), (165, 0, 0), (231, 0, 0), (385, 0, 0), (1155, 0, 0), (1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1), (5, 1, 0), (5, 0, 1), (7, 1, 0), (7, 0, 1), (11, 1, 0), (11, 0, 1), (15, 1, 0), (15, 0, 1), (21, 1, 0), (21, 0, 1), (33, 1, 0), (33, 0, 1), (35, 1, 0), (35, 0, 1), (55, 1, 0), (55, 0, 1), (77, 1, 0), (77, 0, 1), (105, 1, 0), (105, 0, 1), (165, 1, 0), (165, 0, 1), (231, 1, 0), (231, 0, 1), (385, 1, 0), (385, 0, 1), (1155, 1, 0), (1155, 0, 1), (1, 1, 1), (3, 1, 1), (5, 1, 1), (7, 1, 1), (11, 1, 1), (15, 1, 1), (21, 1, 1), (33, 1, 1), (35, 1, 1), (55, 1, 1), (77, 1, 1), (105, 1, 1), (165, 1, 1), (231, 1, 1), (385, 1, 1), (1, 0, 2), (3, 0, 2), (5, 0, 2), (7, 0, 2), (11, 0, 2), (15, 0, 2), (21, 0, 2), (33, 0, 2), (35, 0, 2), (55, 0, 2), (77, 0, 2), (105, 0, 2), (165, 0, 2), (231, 0, 2), (385, 0, 2), (1155, 0, 2), (1155, 1, 1), (1, 1, 2), (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 2), (21, 1, 2), (33, 1, 2), (35, 1, 2), (55, 1, 2), (77, 1, 2), (105, 1, 2), (165, 1, 2), (231, 1, 2), (385, 1, 2)]

private lemma S4_eq_T_init_image (p q : ℕ) :
    D0_list.toFinset ∪ {p, q, 3 * p, 3 * q} = T_init_list.toFinset.image (evalTriple p q) := by
  have h1 : T_init_list = D0_list.map (fun m => (m, 0, 0)) ++ [(1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1)] := by decide +kernel
  rw [h1]
  ext x
  simp [evalTriple]

private lemma cov_S4_sym {p q : ℕ} (hp : p.Prime) (hp_lo : 1151 ≤ p) (hp_hi : p ≤ 1217)
    (hq_lo : p + 11 ≤ q) (hq_lo2 : 2 * p ≤ q + 1144) (hq_lo3 : 1165 ≤ q) (hq_hi : q ≤ 1732) :
    Covered (D0_list.toFinset ∪ {p, q, 3 * p, 3 * q}) 1158 (4 * p + 4 * q + 1143) := by
  set S4 := D0_list.toFinset ∪ {p, q, 3 * p, 3 * q}
  have hp_nd : ¬ p ∣ 1155 := fun h => by
    rcases hp.dvd_mul.mp (by simpa using h : p ∣ 3 * 5 * 7 * 11) with h1 | h11
    · rcases hp.dvd_mul.mp h1 with h2 | h7
      · rcases hp.dvd_mul.mp h2 with h3 | h5
        · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
    · have := Nat.le_of_dvd (by decide) h11; omega
  have hsh : ∀ a b : ℕ, a ∈ ([0, 1, 3, 4] : List ℕ) → b ∈ ([0, 1, 3, 4] : List ℕ) →
      ∀ lo hi : ℕ, (lo = 3 ∧ hi = 1146 ∨ lo = 1158 ∧ hi = 2301) →
      Covered S4 (a * p + b * q + lo) (a * p + b * q + hi) := by
    intro a b ha hb lo hi hlr s hs1 hs2
    have hD0_r : ∃ t ⊆ D0_list.toFinset, ∑ d ∈ t, d = s - (a * p + b * q) := by
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact D0_cov_lo _ (by omega) (by omega)
      · exact D0_cov_hi _ (by omega) (by omega)
    obtain ⟨t0, ht0, hsum0⟩ := hD0_r
    have ha_sub : ∃ ta : Finset ℕ, ta ⊆ ({p, 3 * p} : Finset ℕ) ∧ ∑ d ∈ ta, d = a * p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ⟨{p}, by intro x hx; simp at hx; simp [hx], by simp⟩
      · exact ⟨{3 * p}, by intro x hx; simp at hx; simp [hx], by simp⟩
      · exact ⟨{p, 3 * p}, Finset.Subset.refl _, by rw [Finset.sum_pair (by omega)]; ring⟩
    have hb_sub : ∃ tb : Finset ℕ, tb ⊆ ({q, 3 * q} : Finset ℕ) ∧ ∑ d ∈ tb, d = b * q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ⟨{q}, by intro x hx; simp at hx; simp [hx], by simp⟩
      · exact ⟨{3 * q}, by intro x hx; simp at hx; simp [hx], by simp⟩
      · exact ⟨{q, 3 * q}, Finset.Subset.refl _, by rw [Finset.sum_pair (by omega)]; ring⟩
    obtain ⟨ta, hta, hsuma⟩ := ha_sub
    obtain ⟨tb, htb, hsumb⟩ := hb_sub
    have hd_0a : Disjoint t0 ta := Finset.disjoint_left.mpr fun x h0 ha' => by
      have hd1 := D0_dvd x (ht0 h0)
      have h2 := hta ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact hp_nd hd1
      · exact hp_nd (dvd_trans (dvd_mul_left p 3) hd1)
    have hd_0b : Disjoint t0 tb := Finset.disjoint_left.mpr fun x h0 hb' => by
      have h1 := D0_le x (ht0 h0)
      have h2 := htb hb'; simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
    have hd_ab : Disjoint ta tb := Finset.disjoint_left.mpr fun x ha' hb' => by
      have h1 := hta ha'; have h2 := htb hb'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    refine ⟨t0 ∪ (ta ∪ tb), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union] at hx
      rcases hx with h0 | ha' | hb'
      · exact Finset.mem_union_left _ (ht0 h0)
      · have := hta ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> apply Finset.mem_union_right <;> simp
      · have := htb hb'; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> apply Finset.mem_union_right <;> simp
    · rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd_0a, hd_0b⟩), Finset.sum_union hd_ab, hsum0, hsuma, hsumb]
      omega
  have hcov_cur : Covered S4 1158 2301 := by simpa using hsh 0 0 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  have hseg1 := hsh 1 0 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_1 := max 2301 (1 * p + 0 * q + 1146)
  have hlo_1 : 1 * p + 0 * q + 3 ≤ 2301 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg1 hlo_1
  have hseg2 := hsh 0 1 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_2 := max hi_1 (0 * p + 1 * q + 1146)
  have hlo_2 : 0 * p + 1 * q + 3 ≤ hi_1 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg2 hlo_2
  have hseg3 := hsh 1 0 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_3 := max hi_2 (1 * p + 0 * q + 2301)
  have hlo_3 : 1 * p + 0 * q + 1158 ≤ hi_2 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg3 hlo_3
  have hseg4 := hsh 0 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_4 := max hi_3 (0 * p + 1 * q + 2301)
  have hlo_4 : 0 * p + 1 * q + 1158 ≤ hi_3 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg4 hlo_4
  have hseg5 := hsh 1 1 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_5 := max hi_4 (1 * p + 1 * q + 1146)
  have hlo_5 : 1 * p + 1 * q + 3 ≤ hi_4 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg5 hlo_5
  have hseg6 := hsh 3 0 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_6 := max hi_5 (3 * p + 0 * q + 1146)
  have hlo_6 : 3 * p + 0 * q + 3 ≤ hi_5 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg6 hlo_6
  have hseg7 := hsh 1 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_7 := max hi_6 (1 * p + 1 * q + 2301)
  have hlo_7 : 1 * p + 1 * q + 1158 ≤ hi_6 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg7 hlo_7
  have hseg8 := hsh 3 0 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_8 := max hi_7 (3 * p + 0 * q + 2301)
  have hlo_8 : 3 * p + 0 * q + 1158 ≤ hi_7 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg8 hlo_8
  have hseg9 := hsh 0 3 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_9 := max hi_8 (0 * p + 3 * q + 1146)
  have hlo_9 : 0 * p + 3 * q + 3 ≤ hi_8 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg9 hlo_9
  have hseg10 := hsh 4 0 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_10 := max hi_9 (4 * p + 0 * q + 1146)
  have hlo_10 : 4 * p + 0 * q + 3 ≤ hi_9 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg10 hlo_10
  have hseg11 := hsh 3 1 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_11 := max hi_10 (3 * p + 1 * q + 1146)
  have hlo_11 : 3 * p + 1 * q + 3 ≤ hi_10 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg11 hlo_11
  have hseg12 := hsh 4 0 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_12 := max hi_11 (4 * p + 0 * q + 2301)
  have hlo_12 : 4 * p + 0 * q + 1158 ≤ hi_11 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg12 hlo_12
  have hseg13 := hsh 0 3 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_13 := max hi_12 (0 * p + 3 * q + 2301)
  have hlo_13 : 0 * p + 3 * q + 1158 ≤ hi_12 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg13 hlo_13
  have hseg14 := hsh 3 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_14 := max hi_13 (3 * p + 1 * q + 2301)
  have hlo_14 : 3 * p + 1 * q + 1158 ≤ hi_13 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg14 hlo_14
  have hseg15 := hsh 1 3 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_15 := max hi_14 (1 * p + 3 * q + 1146)
  have hlo_15 : 1 * p + 3 * q + 3 ≤ hi_14 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg15 hlo_15
  have hseg16 := hsh 4 1 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_16 := max hi_15 (4 * p + 1 * q + 1146)
  have hlo_16 : 4 * p + 1 * q + 3 ≤ hi_15 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg16 hlo_16
  have hseg17 := hsh 0 4 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_17 := max hi_16 (0 * p + 4 * q + 1146)
  have hlo_17 : 0 * p + 4 * q + 3 ≤ hi_16 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg17 hlo_17
  have hseg18 := hsh 1 3 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_18 := max hi_17 (1 * p + 3 * q + 2301)
  have hlo_18 : 1 * p + 3 * q + 1158 ≤ hi_17 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg18 hlo_18
  have hseg19 := hsh 4 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_19 := max hi_18 (4 * p + 1 * q + 2301)
  have hlo_19 : 4 * p + 1 * q + 1158 ≤ hi_18 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg19 hlo_19
  have hseg20 := hsh 0 4 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_20 := max hi_19 (0 * p + 4 * q + 2301)
  have hlo_20 : 0 * p + 4 * q + 1158 ≤ hi_19 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg20 hlo_20
  have hseg21 := hsh 3 3 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_21 := max hi_20 (3 * p + 3 * q + 1146)
  have hlo_21 : 3 * p + 3 * q + 3 ≤ hi_20 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg21 hlo_21
  have hseg22 := hsh 1 4 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_22 := max hi_21 (1 * p + 4 * q + 1146)
  have hlo_22 : 1 * p + 4 * q + 3 ≤ hi_21 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg22 hlo_22
  have hseg23 := hsh 1 4 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_23 := max hi_22 (1 * p + 4 * q + 2301)
  have hlo_23 : 1 * p + 4 * q + 1158 ≤ hi_22 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg23 hlo_23
  have hseg24 := hsh 3 3 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_24 := max hi_23 (3 * p + 3 * q + 2301)
  have hlo_24 : 3 * p + 3 * q + 1158 ≤ hi_23 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg24 hlo_24
  have hseg25 := hsh 4 3 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_25 := max hi_24 (4 * p + 3 * q + 1146)
  have hlo_25 : 4 * p + 3 * q + 3 ≤ hi_24 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg25 hlo_25
  have hseg26 := hsh 3 4 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_26 := max hi_25 (3 * p + 4 * q + 1146)
  have hlo_26 : 3 * p + 4 * q + 3 ≤ hi_25 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg26 hlo_26
  have hseg27 := hsh 4 3 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_27 := max hi_26 (4 * p + 3 * q + 2301)
  have hlo_27 : 4 * p + 3 * q + 1158 ≤ hi_26 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg27 hlo_27
  have hseg28 := hsh 3 4 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
  set hi_28 := max hi_27 (3 * p + 4 * q + 2301)
  have hlo_28 : 3 * p + 4 * q + 1158 ≤ hi_27 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg28 hlo_28
  have hseg29 := hsh 4 4 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
  set hi_29 := max hi_28 (4 * p + 4 * q + 1146)
  have hlo_29 : 4 * p + 4 * q + 3 ≤ hi_28 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg29 hlo_29
  exact cov_mono hcov_cur (le_refl 1158) (by omega)

private lemma T11_eq : T_init_list.toFinset ∪ C11_list.toFinset = T11_list.toFinset := by decide +kernel
private lemma T12_eq : T11_list.toFinset ∪ C12_list.toFinset = T12_list.toFinset := by decide +kernel
private lemma T21_eq : T11_list.toFinset ∪ C21_list.toFinset = T21_list.toFinset := by decide +kernel
private lemma T_init_dvd : ∀ t ∈ T_init_list.toFinset, t.1 ∣ 1155 := by decide +kernel
private lemma T11_dvd : ∀ t ∈ T11_list.toFinset, t.1 ∣ 1155 := by decide +kernel
private lemma C11_dvd : ∀ t ∈ C11_list, t.1 ∣ 1155 := by decide +kernel
private lemma C12_dvd : ∀ t ∈ C12_list, t.1 ∣ 1155 := by decide +kernel
private lemma C21_dvd : ∀ t ∈ C21_list, t.1 ∣ 1155 := by decide +kernel
private lemma C11_nod : C11_list.Nodup := by decide +kernel
private lemma C12_nod : C12_list.Nodup := by decide +kernel
private lemma C21_nod : C21_list.Nodup := by decide +kernel
private lemma C11_disj : ∀ t ∈ C11_list, t ∉ T_init_list.toFinset := by decide +kernel
private lemma C12_disj : ∀ t ∈ C12_list, t ∉ T11_list.toFinset := by decide +kernel
private lemma C21_disj : ∀ t ∈ C21_list, t ∉ T11_list.toFinset := by decide +kernel
private lemma T11_ok : ∀ t ∈ T11_list.toFinset, t.1 ∣ 1155 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 1 ∧ t ≠ (1155, 1, 1) := by decide +kernel
private lemma T12_ok : ∀ t ∈ T12_list.toFinset, t.1 ∣ 1155 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 2 ∧ t ≠ (1155, 1, 2) := by decide +kernel
private lemma T21_ok : ∀ t ∈ T21_list.toFinset, t.1 ∣ 1155 ∧ t.2.1 ≤ 2 ∧ t.2.2 ≤ 1 ∧ t ≠ (1155, 2, 1) := by decide +kernel

private lemma hstep11_lem {p q : ℕ} (hp_lo : 1151 ≤ p) (hp_hi : p ≤ 1217) (hq_lo : p + 11 ≤ q) (hq_hi : q ≤ 1732) :
    triplesStepOK p q 1158 (4 * p + 4 * q + 1143) C11_list := by
  simp only [C11_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith

private lemma hstep12_lem {p q : ℕ} (hp_lo : 1151 ≤ p) (hp_hi : p ≤ 1217) (hq_lo : p + 11 ≤ q) (hq_hi : q ≤ 1732) :
    triplesStepOK p q 1158 (2304 * p + 2304 * q + 1149 * (p * q) + 1143) C12_list := by
  simp only [C12_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]

private lemma hstep21_lem {p q : ℕ} (hp_lo : 1151 ≤ p) (hp_hi : p ≤ 1217) (hq_lo : p + 11 ≤ q) (hq_hi : q ≤ 1732) :
    triplesStepOK p q 1158 (2304 * p + 2304 * q + 1149 * (p * q) + 1143) C21_list := by
  simp only [C21_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]

private lemma cov_1155_pq_all {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_lo : 1151 ≤ p) (hp_hi : p ≤ 1217)
    (hq_lo : p + 11 ≤ q) (hq_lo2 : 2 * p ≤ q + 1144) (hq_lo3 : 1165 ≤ q) (hq_hi : q ≤ 1732)
    (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2) (hef : e + f ≤ 3) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * p ^ e * q ^ f ∧ x < 1155 * p ^ e * q ^ f) ∧
      ∃ hi : ℕ, Covered P 1158 hi ∧ 9 * (1155 * p ^ e * q ^ f) ≤ 10 * hi ∧ hi < 1155 * p ^ e * q ^ f ∧
      2304 * sigmaPE p e * sigmaPE q f ≤ 1155 * p ^ e * q ^ f + hi + 25000 := by
  have hS4 : Covered (T_init_list.toFinset.image (evalTriple p q)) 1158 (4 * p + 4 * q + 1143) := by
    rw [← S4_eq_T_init_image]; exact cov_S4_sym hp hp_lo hp_hi hq_lo hq_lo2 hq_lo3 hq_hi
  have hc11_raw := cov_triples_chain hp hq hpq (by omega) (by omega) C11_list T_init_list.toFinset (4 * p + 4 * q + 1143)
    T_init_dvd C11_dvd C11_nod C11_disj hS4 (by omega) (hstep11_lem hp_lo hp_hi hq_lo hq_hi)
  have hend11 : triplesEnd p q (4 * p + 4 * q + 1143) C11_list = 2304 * p + 2304 * q + 1149 * (p * q) + 1143 := by
    simp only [C11_list, triplesEnd, evalTriple]; ring
  rw [T11_eq, hend11] at hc11_raw
  interval_cases e <;> interval_cases f
  · refine ⟨T11_list.toFinset.image (evalTriple p q), ?_, 2304 * p + 2304 * q + 1149 * (p * q) + 1143, hc11_raw, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T11_ok (m, a, b) hmem
      dsimp only at hok
      dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow p hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : p ^ a ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 1155
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 1155 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a = 0
        · subst h2; simp only [pow_zero, pow_one, mul_one]; nlinarith
        · have hae : a = 1 := by omega
          subst hae
          have hbe : b = 0 := by
            by_contra hb0; have : b = 1 := by omega
            subst this; exact hok.2.2.2 rfl
          subst hbe; simp only [pow_zero, pow_one, mul_one]; nlinarith
    · nlinarith
    · nlinarith
    · dsimp [sigmaPE]; nlinarith
  · have hc12_raw := cov_triples_chain hp hq hpq (by omega) (by omega) C12_list T11_list.toFinset (2304 * p + 2304 * q + 1149 * (p * q) + 1143)
      T11_dvd C12_dvd C12_nod C12_disj hc11_raw (by omega) (hstep12_lem hp_lo hp_hi hq_lo hq_hi)
    have hend12 : triplesEnd p q (2304 * p + 2304 * q + 1149 * (p * q) + 1143) C12_list =
        2304 * p + 2304 * q + 2304 * (p * q) + 2304 * q ^ 2 + 1149 * (p * q ^ 2) + 1143 := by
      simp only [C12_list, triplesEnd, evalTriple]; ring
    rw [T12_eq, hend12] at hc12_raw
    refine ⟨T12_list.toFinset.image (evalTriple p q), ?_, 2304 * p + 2304 * q + 2304 * (p * q) + 2304 * q ^ 2 + 1149 * (p * q ^ 2) + 1143, hc12_raw, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T12_ok (m, a, b) hmem
      dsimp only at hok
      dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow p hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : p ^ a ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 2 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 1155
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 1155 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 1
        · have hae : a = 0 := by omega
          subst hae; simp only [pow_zero, pow_one, mul_one]; nlinarith [Nat.pow_pos hq.pos (n := 2)]
        · have hae : a = 1 := by omega
          subst hae
          have hblt : b < 2 := by
            by_contra hb2; have : b = 2 := by omega
            subst this; exact hok.2.2.2 rfl
          have hbq : q ^ b < q ^ 2 := Nat.pow_lt_pow_right hq.one_lt hblt
          exact Nat.mul_lt_mul_of_pos_left hbq (by positivity)
    · nlinarith [Nat.pow_pos hq.pos (n := 2)]
    · nlinarith [Nat.pow_pos hq.pos (n := 2)]
    · dsimp [sigmaPE]; nlinarith [Nat.pow_pos hq.pos (n := 2)]
  · have hc21_raw := cov_triples_chain hp hq hpq (by omega) (by omega) C21_list T11_list.toFinset (2304 * p + 2304 * q + 1149 * (p * q) + 1143)
      T11_dvd C21_dvd C21_nod C21_disj hc11_raw (by omega) (hstep21_lem hp_lo hp_hi hq_lo hq_hi)
    have hend21 : triplesEnd p q (2304 * p + 2304 * q + 1149 * (p * q) + 1143) C21_list =
        2304 * p + 2304 * q + 2304 * (p * q) + 2304 * p ^ 2 + 1149 * (p ^ 2 * q) + 1143 := by
      simp only [C21_list, triplesEnd, evalTriple]; ring
    rw [T21_eq, hend21] at hc21_raw
    refine ⟨T21_list.toFinset.image (evalTriple p q), ?_, 2304 * p + 2304 * q + 2304 * (p * q) + 2304 * p ^ 2 + 1149 * (p ^ 2 * q) + 1143, hc21_raw, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T21_ok (m, a, b) hmem
      dsimp only at hok
      dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow p hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : p ^ a ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 1155
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 1155 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : b < 1
        · have hbe : b = 0 := by omega
          subst hbe; simp only [pow_zero, pow_one, mul_one]; nlinarith [Nat.pow_pos hp.pos (n := 2)]
        · have hbe : b = 1 := by omega
          subst hbe
          have halt : a < 2 := by
            by_contra ha2; have : a = 2 := by omega
            subst this; exact hok.2.2.2 rfl
          have hap : p ^ a < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt halt
          have := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 1155)
          simp only [pow_one]
          exact Nat.mul_lt_mul_of_pos_right this hq.pos
    · nlinarith [Nat.pow_pos hp.pos (n := 2)]
    · nlinarith [Nat.pow_pos hp.pos (n := 2)]
    · dsimp [sigmaPE]; nlinarith [Nat.pow_pos hp.pos (n := 2)]
  · exfalso; omega


private lemma D0_cov_mid_pts_ext (m : ℕ) (hm : m = 1148 ∨ m = 1149 ∨ m = 1155 ∨ m = 1156) :
    ∃ t ⊆ D0_list.toFinset, ∑ d ∈ t, d = m := by
  rcases hm with rfl | rfl | rfl | rfl
  · refine ⟨([3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385] : List ℕ).toFinset, by decide +kernel, by decide +kernel⟩
  · refine ⟨([1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385] : List ℕ).toFinset, by decide +kernel, by decide +kernel⟩
  · refine ⟨([1155] : List ℕ).toFinset, by decide +kernel, by decide +kernel⟩
  · refine ⟨([1, 1155] : List ℕ).toFinset, by decide +kernel, by decide +kernel⟩

private def T_init6_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (3, 0, 0), (5, 0, 0), (7, 0, 0), (11, 0, 0), (15, 0, 0), (21, 0, 0), (33, 0, 0), (35, 0, 0), (55, 0, 0), (77, 0, 0), (105, 0, 0), (165, 0, 0), (231, 0, 0), (385, 0, 0), (1155, 0, 0), (1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1), (5, 1, 0), (5, 0, 1)]
private def C11_6_list : List (ℕ × ℕ × ℕ) := [(7, 1, 0), (7, 0, 1), (11, 1, 0), (11, 0, 1), (15, 1, 0), (15, 0, 1), (21, 1, 0), (21, 0, 1), (33, 1, 0), (33, 0, 1), (35, 1, 0), (35, 0, 1), (55, 1, 0), (55, 0, 1), (77, 1, 0), (77, 0, 1), (105, 1, 0), (105, 0, 1), (165, 1, 0), (165, 0, 1), (231, 1, 0), (231, 0, 1), (385, 1, 0), (385, 0, 1), (1155, 1, 0), (1155, 0, 1), (1, 1, 1), (3, 1, 1), (5, 1, 1), (7, 1, 1), (11, 1, 1), (15, 1, 1), (21, 1, 1), (33, 1, 1), (35, 1, 1), (55, 1, 1), (77, 1, 1), (105, 1, 1), (165, 1, 1), (231, 1, 1), (385, 1, 1)]

private lemma T11_6_eq : T_init6_list.toFinset ∪ C11_6_list.toFinset = T11_list.toFinset := by decide +kernel
private lemma T_init6_dvd : ∀ t ∈ T_init6_list.toFinset, t.1 ∣ 1155 := by decide +kernel
private lemma C11_6_dvd : ∀ t ∈ C11_6_list, t.1 ∣ 1155 := by decide +kernel
private lemma C11_6_nod : C11_6_list.Nodup := by decide +kernel
private lemma C11_6_disj : ∀ t ∈ C11_6_list, t ∉ T_init6_list.toFinset := by decide +kernel

private lemma S6_eq_T_init6_image (p q : ℕ) :
    D0_list.toFinset ∪ {p, q, 3 * p, 3 * q, 5 * p, 5 * q} = T_init6_list.toFinset.image (evalTriple p q) := by
  have h1 : T_init6_list = D0_list.map (fun m => (m, 0, 0)) ++ [(1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1), (5, 1, 0), (5, 0, 1)] := by decide +kernel
  rw [h1]; ext x; simp [evalTriple]

private lemma cov_S6_gap_ext {p q : ℕ} (hp : p.Prime)
    (hcases : p = 1217 ∧ q = 1289) :
    Covered (D0_list.toFinset ∪ {p, q, 3 * p, 3 * q, 5 * p, 5 * q}) 1158 (p + q + 1146) ∧
    Covered (D0_list.toFinset ∪ {p, q, 3 * p, 3 * q, 5 * p, 5 * q}) (p + q + 1158) (6 * p + 6 * q + 1143) := by
  set S6 := D0_list.toFinset ∪ {p, q, 3 * p, 3 * q, 5 * p, 5 * q}
  have hp_nd : ¬ p ∣ 1155 := fun h => by
    rcases hp.dvd_mul.mp (by simpa using h : p ∣ 3 * 5 * 7 * 11) with h1 | h11
    · rcases hp.dvd_mul.mp h1 with h2 | h7
      · rcases hp.dvd_mul.mp h2 with h3 | h5
        · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
    · have := Nat.le_of_dvd (by decide) h11; omega
  have hsh6 : ∀ a b : ℕ, a ∈ ([0, 1, 3, 4, 5, 6, 8, 9] : List ℕ) → b ∈ ([0, 1, 3, 4, 5, 6, 8, 9] : List ℕ) →
      ∀ lo hi : ℕ, (lo = 3 ∧ hi = 1146 ∨ lo = 1158 ∧ hi = 2301) →
      Covered S6 (a * p + b * q + lo) (a * p + b * q + hi) := by
    intro a b ha hb lo hi hlr s hs1 hs2
    have hD0_r : ∃ t ⊆ D0_list.toFinset, ∑ d ∈ t, d = s - (a * p + b * q) := by
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact D0_cov_lo _ (by omega) (by omega)
      · exact D0_cov_hi _ (by omega) (by omega)
    obtain ⟨t0, ht0, hsum0⟩ := hD0_r
    have hsub_gen : ∀ x : ℕ, ∀ c : ℕ, c ∈ ([0, 1, 3, 4, 5, 6, 8, 9] : List ℕ) → 0 < x →
        ∃ tx : Finset ℕ, tx ⊆ ({x, 3 * x, 5 * x} : Finset ℕ) ∧ ∑ d ∈ tx, d = c * x := by
      intro x c hc hx0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ⟨{x}, by intro y hy; simp at hy; simp [hy], by simp⟩
      · exact ⟨{3 * x}, by intro y hy; simp at hy; simp [hy], by simp⟩
      · exact ⟨{x, 3 * x}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto,
               by rw [Finset.sum_pair (by omega)]; ring⟩
      · exact ⟨{5 * x}, by intro y hy; simp at hy; simp [hy], by simp⟩
      · exact ⟨{x, 5 * x}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto,
               by rw [Finset.sum_pair (by omega)]; ring⟩
      · exact ⟨{3 * x, 5 * x}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto,
               by rw [Finset.sum_pair (by omega)]; ring⟩
      · refine ⟨{x, 3 * x, 5 * x}, Finset.Subset.refl _, ?_⟩
        rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]; ring
    obtain ⟨ta, hta, hsuma⟩ := hsub_gen p a ha (by omega)
    obtain ⟨tb, htb, hsumb⟩ := hsub_gen q b hb (by omega)
    have hd_0a : Disjoint t0 ta := Finset.disjoint_left.mpr fun x h0 ha' => by
      have hd1 := D0_dvd x (ht0 h0)
      have h2 := hta ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact hp_nd hd1
      · exact hp_nd (dvd_trans (dvd_mul_left p 3) hd1)
      · exact hp_nd (dvd_trans (dvd_mul_left p 5) hd1)
    have hd_0b : Disjoint t0 tb := Finset.disjoint_left.mpr fun x h0 hb' => by
      have h1 := D0_le x (ht0 h0)
      have h2 := htb hb'; simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
    have hd_ab : Disjoint ta tb := Finset.disjoint_left.mpr fun x ha' hb' => by
      have h1 := hta ha'; have h2 := htb hb'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with he | he | he <;> omega
    refine ⟨t0 ∪ (ta ∪ tb), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union] at hx
      rcases hx with h0 | ha' | hb'
      · exact Finset.mem_union_left _ (ht0 h0)
      · have := hta ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> apply Finset.mem_union_right <;> simp
      · have := htb hb'; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> apply Finset.mem_union_right <;> simp
    · rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd_0a, hd_0b⟩), Finset.sum_union hd_ab, hsum0, hsuma, hsumb]
      omega
  have hmid_shift : ∀ x m : ℕ, (x = p ∨ x = q) → (m = 1148 ∨ m = 1149 ∨ m = 1155 ∨ m = 1156) →
      ∃ t ⊆ S6, ∑ d ∈ t, d = x + m := by
    intro x m hx hm
    obtain ⟨t0, ht0, hsum0⟩ := D0_cov_mid_pts_ext m hm
    have hx_not : x ∉ t0 := fun hmem => by
      rcases hx with rfl | rfl
      · exact hp_nd (D0_dvd x (ht0 hmem))
      · have := D0_le x (ht0 hmem); omega
    refine ⟨insert x t0, ?_, ?_⟩
    · refine Finset.insert_subset ?_ (ht0.trans Finset.subset_union_left)
      rcases hx with rfl | rfl <;> apply Finset.mem_union_right <;> simp
    · rw [Finset.sum_insert hx_not, hsum0]
  constructor
  · have h0 := hsh6 0 0 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    simp only [zero_mul, add_zero, zero_add] at h0
    have h1 := cov_union_max h0 (hsh6 1 0 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)) (by omega)
    have h2 := cov_union_max h1 (hsh6 0 1 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)) (by omega)
    have h3 : Covered S6 1158 (p + 2301) := by
      intro s hs1 hs2
      by_cases hle : s ≤ max (max 2301 (1 * p + 0 * q + 1146)) (0 * p + 1 * q + 1146)
      · exact h2 s hs1 hle
      · by_cases hge : p + 1158 ≤ s
        · exact hsh6 1 0 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩) s (by omega) (by omega)
        · have hsm : (s = p + 1155 ∨ s = p + 1156 ∨ s = q + 1149 ∨ s = q + 1148) := by omega
          rcases hsm with rfl | rfl | rfl | rfl
          · exact hmid_shift p 1155 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
          · exact hmid_shift p 1156 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
          · exact hmid_shift q 1149 (Or.inr rfl) (Or.inr (Or.inl rfl))
          · exact hmid_shift q 1148 (Or.inr rfl) (Or.inl rfl)
    have h4 := cov_union_max h3 (hsh6 0 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)) (by omega)
    have h5 := cov_union_max h4 (hsh6 1 1 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)) (by omega)
    exact cov_mono h5 (le_refl 1158) (by omega)
  ·
    have hcov_hi : Covered S6 (p + q + 1158) (p + q + 2301) := by simpa using hsh6 1 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨phi_0, hcov_hi, hge_0⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 1 * p + 1 * q + 2301 ≤ phi := ⟨p + q + 2301, hcov_hi, by omega⟩
    have hpseg1 := hsh6 0 3 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_1 : 0 * p + 3 * q + 3 ≤ phi_0 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_0 1)
    have hcov_1 := cov_union_max hcov_hi hpseg1 hplo_1
    obtain ⟨phi_1, hcov_hi, hge_1⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 0 * p + 3 * q + 1146 ≤ phi :=
      ⟨max phi_0 (0 * p + 3 * q + 1146), hcov_1, le_max_right _ _⟩
    have hpseg2 := hsh6 3 0 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_2 : 3 * p + 0 * q + 1158 ≤ phi_1 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_1 1)
    have hcov_2 := cov_union_max hcov_hi hpseg2 hplo_2
    obtain ⟨phi_2, hcov_hi, hge_2⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 0 * q + 2301 ≤ phi :=
      ⟨max phi_1 (3 * p + 0 * q + 2301), hcov_2, le_max_right _ _⟩
    have hpseg3 := hsh6 0 4 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_3 : 0 * p + 4 * q + 3 ≤ phi_2 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_2 1)
    have hcov_3 := cov_union_max hcov_hi hpseg3 hplo_3
    obtain ⟨phi_3, hcov_hi, hge_3⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 0 * p + 4 * q + 1146 ≤ phi :=
      ⟨max phi_2 (0 * p + 4 * q + 1146), hcov_3, le_max_right _ _⟩
    have hpseg4 := hsh6 3 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_4 : 3 * p + 1 * q + 1158 ≤ phi_3 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_3 1)
    have hcov_4 := cov_union_max hcov_hi hpseg4 hplo_4
    obtain ⟨phi_4, hcov_hi, hge_4⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 1 * q + 2301 ≤ phi :=
      ⟨max phi_3 (3 * p + 1 * q + 2301), hcov_4, le_max_right _ _⟩
    have hpseg5 := hsh6 0 5 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_5 : 0 * p + 5 * q + 3 ≤ phi_4 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_4 1)
    have hcov_5 := cov_union_max hcov_hi hpseg5 hplo_5
    obtain ⟨phi_5, hcov_hi, hge_5⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 0 * p + 5 * q + 1146 ≤ phi :=
      ⟨max phi_4 (0 * p + 5 * q + 1146), hcov_5, le_max_right _ _⟩
    have hpseg6 := hsh6 4 1 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_6 : 4 * p + 1 * q + 1158 ≤ phi_5 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_5 1)
    have hcov_6 := cov_union_max hcov_hi hpseg6 hplo_6
    obtain ⟨phi_6, hcov_hi, hge_6⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 4 * p + 1 * q + 2301 ≤ phi :=
      ⟨max phi_5 (4 * p + 1 * q + 2301), hcov_6, le_max_right _ _⟩
    have hpseg7 := hsh6 0 6 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_7 : 0 * p + 6 * q + 3 ≤ phi_6 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_6 1)
    have hcov_7 := cov_union_max hcov_hi hpseg7 hplo_7
    obtain ⟨phi_7, hcov_hi, hge_7⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 0 * p + 6 * q + 1146 ≤ phi :=
      ⟨max phi_6 (0 * p + 6 * q + 1146), hcov_7, le_max_right _ _⟩
    have hpseg8 := hsh6 3 3 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_8 : 3 * p + 3 * q + 1158 ≤ phi_7 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_7 1)
    have hcov_8 := cov_union_max hcov_hi hpseg8 hplo_8
    obtain ⟨phi_8, hcov_hi, hge_8⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 3 * q + 2301 ≤ phi :=
      ⟨max phi_7 (3 * p + 3 * q + 2301), hcov_8, le_max_right _ _⟩
    have hpseg9 := hsh6 1 6 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_9 : 1 * p + 6 * q + 3 ≤ phi_8 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_8 1)
    have hcov_9 := cov_union_max hcov_hi hpseg9 hplo_9
    obtain ⟨phi_9, hcov_hi, hge_9⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 1 * p + 6 * q + 1146 ≤ phi :=
      ⟨max phi_8 (1 * p + 6 * q + 1146), hcov_9, le_max_right _ _⟩
    have hpseg10 := hsh6 3 4 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_10 : 3 * p + 4 * q + 1158 ≤ phi_9 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_9 1)
    have hcov_10 := cov_union_max hcov_hi hpseg10 hplo_10
    obtain ⟨phi_10, hcov_hi, hge_10⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 4 * q + 2301 ≤ phi :=
      ⟨max phi_9 (3 * p + 4 * q + 2301), hcov_10, le_max_right _ _⟩
    have hpseg11 := hsh6 0 8 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_11 : 0 * p + 8 * q + 3 ≤ phi_10 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_10 1)
    have hcov_11 := cov_union_max hcov_hi hpseg11 hplo_11
    obtain ⟨phi_11, hcov_hi, hge_11⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 0 * p + 8 * q + 1146 ≤ phi :=
      ⟨max phi_10 (0 * p + 8 * q + 1146), hcov_11, le_max_right _ _⟩
    have hpseg12 := hsh6 3 5 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_12 : 3 * p + 5 * q + 1158 ≤ phi_11 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_11 1)
    have hcov_12 := cov_union_max hcov_hi hpseg12 hplo_12
    obtain ⟨phi_12, hcov_hi, hge_12⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 5 * q + 2301 ≤ phi :=
      ⟨max phi_11 (3 * p + 5 * q + 2301), hcov_12, le_max_right _ _⟩
    have hpseg13 := hsh6 0 9 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_13 : 0 * p + 9 * q + 3 ≤ phi_12 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_12 1)
    have hcov_13 := cov_union_max hcov_hi hpseg13 hplo_13
    obtain ⟨phi_13, hcov_hi, hge_13⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 0 * p + 9 * q + 1146 ≤ phi :=
      ⟨max phi_12 (0 * p + 9 * q + 1146), hcov_13, le_max_right _ _⟩
    have hpseg14 := hsh6 3 6 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_14 : 3 * p + 6 * q + 1158 ≤ phi_13 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_13 1)
    have hcov_14 := cov_union_max hcov_hi hpseg14 hplo_14
    obtain ⟨phi_14, hcov_hi, hge_14⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 6 * q + 2301 ≤ phi :=
      ⟨max phi_13 (3 * p + 6 * q + 2301), hcov_14, le_max_right _ _⟩
    have hpseg15 := hsh6 1 9 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_15 : 1 * p + 9 * q + 3 ≤ phi_14 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_14 1)
    have hcov_15 := cov_union_max hcov_hi hpseg15 hplo_15
    obtain ⟨phi_15, hcov_hi, hge_15⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 1 * p + 9 * q + 1146 ≤ phi :=
      ⟨max phi_14 (1 * p + 9 * q + 1146), hcov_15, le_max_right _ _⟩
    have hpseg16 := hsh6 4 6 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_16 : 4 * p + 6 * q + 1158 ≤ phi_15 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_15 1)
    have hcov_16 := cov_union_max hcov_hi hpseg16 hplo_16
    obtain ⟨phi_16, hcov_hi, hge_16⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 4 * p + 6 * q + 2301 ≤ phi :=
      ⟨max phi_15 (4 * p + 6 * q + 2301), hcov_16, le_max_right _ _⟩
    have hpseg17 := hsh6 3 8 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_17 : 3 * p + 8 * q + 3 ≤ phi_16 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_16 1)
    have hcov_17 := cov_union_max hcov_hi hpseg17 hplo_17
    obtain ⟨phi_17, hcov_hi, hge_17⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 8 * q + 1146 ≤ phi :=
      ⟨max phi_16 (3 * p + 8 * q + 1146), hcov_17, le_max_right _ _⟩
    have hpseg18 := hsh6 5 6 (by decide) (by decide) 1158 2301 (Or.inr ⟨rfl, rfl⟩)
    have hplo_18 : 5 * p + 6 * q + 1158 ≤ phi_17 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_17 1)
    have hcov_18 := cov_union_max hcov_hi hpseg18 hplo_18
    obtain ⟨phi_18, hcov_hi, hge_18⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 5 * p + 6 * q + 2301 ≤ phi :=
      ⟨max phi_17 (5 * p + 6 * q + 2301), hcov_18, le_max_right _ _⟩
    have hpseg19 := hsh6 3 9 (by decide) (by decide) 3 1146 (Or.inl ⟨rfl, rfl⟩)
    have hplo_19 : 3 * p + 9 * q + 3 ≤ phi_18 + 1 := le_trans (by omega) (Nat.add_le_add_right hge_18 1)
    have hcov_19 := cov_union_max hcov_hi hpseg19 hplo_19
    obtain ⟨phi_19, hcov_hi, hge_19⟩ : ∃ phi, Covered S6 (p + q + 1158) phi ∧ 3 * p + 9 * q + 1146 ≤ phi :=
      ⟨max phi_18 (3 * p + 9 * q + 1146), hcov_19, le_max_right _ _⟩
    exact cov_mono hcov_hi (le_refl _) (le_trans (by omega) hge_19)

private lemma hstep11_6_ext {p q : ℕ} (hp_lo : 1187 ≤ p) (hp_hi : p ≤ 1217) (hq_lo : p + 2 ≤ q) (hq_hi : q ≤ 1289) :
    triplesStepOK p q (p + q + 1158) (6 * p + 6 * q + 1143) C11_6_list := by
  simp only [C11_6_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; omega
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith
  · ring_nf; nlinarith

private lemma hstep12_6_ext {p q : ℕ} (hp_lo : 1187 ≤ p) (hp_hi : p ≤ 1217) (hq_lo : p + 2 ≤ q) (hq_hi : q ≤ 1289) :
    triplesStepOK p q (p + q + 1158) (2301 * p + 2301 * q + 1149 * (p * q) + 1143) C12_list := by
  simp only [C12_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]

private lemma hstep21_6_ext {p q : ℕ} (hp_lo : 1187 ≤ p) (hp_hi : p ≤ 1217) (hq_lo : p + 2 ≤ q) (hq_hi : q ≤ 1289) :
    triplesStepOK p q (p + q + 1158) (2301 * p + 2301 * q + 1149 * (p * q) + 1143) C21_list := by
  simp only [C21_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]
  · ring_nf; nlinarith [Nat.mul_le_mul_right q hp_hi, Nat.mul_le_mul_left p hq_hi]


private def CoveredG (D : Finset ℕ) (hi : ℕ) : Prop :=
  ∀ s, 1158 ≤ s → s ≤ hi → (s < 3653 ∨ 3663 < s) → ∃ t ⊆ D, ∑ d ∈ t, d = s

private lemma cov_G_insert {D : Finset ℕ} {hi v : ℕ}
    (hv : v ∉ D) (hcov : CoveredG D hi) (hstep : v ≤ hi - 1158 + 1)
    (hbig : v + 3663 < hi) (hle : 1158 ≤ hi := by omega) :
    CoveredG (insert v D) (hi + v) := by
  intro s hlo hhi hok
  by_cases h1 : s ≤ hi
  · obtain ⟨t, ht, hsum⟩ := hcov s hlo h1 hok
    exact ⟨t, ht.trans (Finset.subset_insert v D), hsum⟩
  · obtain ⟨t, ht, hsum⟩ := hcov (s - v) (by omega) (by omega) (Or.inr (by omega))
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hsum]; omega

private lemma cov_G_mul_qpow_full {B q hiB : ℕ}
    (hq : q.Prime) (hq_lo : 1291 ≤ q) (hcop : q.Coprime B)
    (hB_pos : 0 < B) (hhi_q : 1200 * q + 1200 ≤ hiB) (hratio : 9 * B ≤ 10 * hiB)
    {P0 : Finset ℕ} (hP0 : ∀ x ∈ P0, x ∣ B ∧ x < B) (hcov0 : CoveredG P0 hiB) :
    ∀ f : ℕ, 1 ≤ f →
      ∃ P : Finset ℕ, P0 ⊆ P ∧ (∀ x ∈ P, x ∣ B * q ^ f ∧ x < B * q ^ f) ∧
        CoveredG P (hiB * sigmaPE q f + B * sigmaPE q (f - 1)) := by
  have hdisj : Disjoint P0 (P0.image (q * ·)) := Finset.disjoint_left.mpr fun x hxP hxIm => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
    have hd : q ∣ B := dvd_trans (dvd_mul_right q y) (hP0 (q * y) hxP).1
    exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hd))
  let Pm := P0 ∪ P0.image (q * ·)
  have hPm_ok : ∀ x ∈ Pm, x ∣ B * q ∧ x < B * q := fun x hx => by
    simp only [Pm, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hy, rfl⟩
    · exact ⟨dvd_mul_of_dvd_left (hP0 x hxP).1 q, lt_of_lt_of_le (hP0 x hxP).2 (Nat.le_mul_of_pos_right B hq.pos)⟩
    · exact ⟨by rw [mul_comm B q]; exact mul_dvd_mul_left q (hP0 y hy).1,
             by rw [mul_comm B q]; exact Nat.mul_lt_mul_of_pos_left (hP0 y hy).2 hq.pos⟩
  have hcov_pair : ∀ r k : ℕ, 1158 ≤ r → r ≤ hiB → (r < 3653 ∨ 3663 < r) →
      1158 ≤ k → k ≤ hiB → (k < 3653 ∨ 3663 < k) →
      ∃ t ⊆ Pm, ∑ d ∈ t, d = r + q * k := by
    intro r k hr1 hr2 hrok hk1 hk2 hkok
    obtain ⟨t1, ht1, hs1⟩ := hcov0 r hr1 hr2 hrok
    obtain ⟨t2, ht2, hs2⟩ := hcov0 k hk1 hk2 hkok
    have hdt : Disjoint t1 (t2.image (q * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht2)
    refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdt, hs1, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hq.pos hxy),
        show ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x from (Finset.mul_sum t2 id q).symm, hs2]
  have hPm_cov : CoveredG Pm (hiB + q * hiB) := by
    intro s hs1 hs2 hok
    by_cases hle_hi : s ≤ hiB
    · obtain ⟨t, ht, hs⟩ := hcov0 s hs1 hle_hi hok
      exact ⟨t, ht.trans Finset.subset_union_left, hs⟩
    · by_cases hcmp : (s - 1158) / q ≤ hiB
      · let k0 := (s - 1158) / q
        let r0 := s - q * k0
        have hdm := Nat.div_add_mod (s - 1158) q
        have hml := Nat.mod_lt (s - 1158) hq.pos
        have hr0_lo : 1158 ≤ r0 := by dsimp [k0, r0]; omega
        have hr0_hi : r0 < 1158 + q := by dsimp [k0, r0]; omega
        have hk0_lo : 1200 ≤ k0 := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
        have h25q : 1158 + 25 * q ≤ hiB := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right q (by decide : 25 ≤ 1200)) 1158) (by omega)
        by_cases hok_both : (r0 < 3653 ∨ 3663 < r0) ∧ (k0 < 3653 ∨ 3663 < k0)
        · obtain ⟨t, ht, hsum⟩ := hcov_pair r0 k0 hr0_lo (by omega) hok_both.1 (by omega) hcmp hok_both.2
          exact ⟨t, ht, hsum.trans (by dsimp [r0]; omega)⟩
        · by_cases hk12 : k0 - 12 < 3653 ∨ 3663 < k0 - 12
          · obtain ⟨t, ht, hsum⟩ := hcov_pair (r0 + 12 * q) (k0 - 12) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) hk12
            refine ⟨t, ht, hsum.trans ?_⟩
            have : q * (k0 - 12) + 12 * q = q * k0 := by zify [show 12 ≤ k0 by omega]; ring
            omega
          · obtain ⟨t, ht, hsum⟩ := hcov_pair (r0 + 24 * q) (k0 - 24) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (Or.inl (by omega))
            refine ⟨t, ht, hsum.trans ?_⟩
            have : q * (k0 - 24) + 24 * q = q * k0 := by zify [show 24 ≤ k0 by omega]; ring
            omega
      · let r0 := s - q * hiB
        have hr0_lo : 1158 ≤ r0 := by
          have h1 : hiB + 1 ≤ (s - 1158) / q := by omega
          have h2 : (hiB + 1) * q ≤ s - 1158 := (Nat.le_div_iff_mul_le hq.pos).mp h1
          have h3 : (hiB + 1) * q = q * hiB + q := by ring
          omega
        have hr0_hi : r0 ≤ hiB := by dsimp [r0]; omega
        by_cases hrok : r0 < 3653 ∨ 3663 < r0
        · obtain ⟨t, ht, hsum⟩ := hcov_pair r0 hiB hr0_lo hr0_hi hrok (by omega) (le_refl _) (Or.inr (by omega))
          exact ⟨t, ht, hsum.trans (by dsimp [r0]; omega)⟩
        · obtain ⟨t, ht, hsum⟩ := hcov_pair (r0 + q) (hiB - 1) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (Or.inr (by omega))
          refine ⟨t, ht, hsum.trans ?_⟩
          have : q * (hiB - 1) + q = q * hiB := by zify [show 1 ≤ hiB by omega]; ring
          omega
  have hB_not : B ∉ Pm := fun hm => by
    simp only [Pm, Finset.mem_union, Finset.mem_image] at hm
    rcases hm with h1 | ⟨y, _, hy⟩
    · exact lt_irrefl B (hP0 B h1).2
    · exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) ⟨y, hy.symm⟩))
  let P1_base := insert B Pm
  have hP1_ok : ∀ x ∈ P1_base, x ∣ B * q ∧ x < B * q := fun x hx =>
    (Finset.mem_insert.mp hx).elim
      (fun h => by rw [h]; exact ⟨dvd_mul_right B q, lt_mul_of_one_lt_right hB_pos hq.one_lt⟩) (hPm_ok x)
  have hB_step : B ≤ hiB + q * hiB - 1158 + 1 := by
    have h2 : 2 * hiB ≤ q * hiB := Nat.mul_le_mul_right hiB hq.two_le
    omega
  have hB_big_hi : B + 3663 < hiB + q * hiB := by
    have h2 : 3 * hiB ≤ q * hiB := Nat.mul_le_mul_right hiB (by omega)
    omega
  have hP1_cov : CoveredG P1_base (hiB + q * hiB + B) := cov_G_insert hB_not hPm_cov hB_step hB_big_hi (by omega)
  have hind : ∀ f : ℕ, 1 ≤ f →
      ∃ P : Finset ℕ, P0 ⊆ P ∧ (∀ x ∈ P, x ∣ B * q ^ f ∧ x < B * q ^ f) ∧
        (∀ k : ℕ, f ≤ k → B * q ^ k ∉ P) ∧
        CoveredG P (hiB * sigmaPE q f + B * sigmaPE q (f - 1)) := by
    intro f hf
    induction f with
    | zero => omega
    | succ f' ih =>
      cases f' with
      | zero =>
        refine ⟨P1_base, Finset.subset_union_left.trans (Finset.subset_insert B Pm), by simpa [pow_one] using hP1_ok, ?_, ?_⟩
        · intro k hk hm
          have hlt := (hP1_ok (B * q ^ k) hm).2
          have hge : B * q ^ 1 ≤ B * q ^ k := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos hk)
          simp only [pow_one] at hge; omega
        · convert hP1_cov using 1; simp [sigmaPE]; ring
      | succ f'' =>
        set fp := f'' + 1
        obtain ⟨Pp, hP0_p, hPp, hP_not, hcovp⟩ := ih (by omega)
        set hip := hiB * sigmaPE q fp + B * sigmaPE q (fp - 1)
        have hndvd : ¬ q ^ (fp + 1) ∣ B * q ^ fp := fun hd => by
          have : q ^ fp * q ∣ q ^ fp * B := by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hd
          have hqB : q ∣ B := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hq.pos)).mp this
          exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB))
        have hdisj_f : Disjoint Pp (P0.image (q ^ (fp + 1) * ·)) := Finset.disjoint_left.mpr fun x hxP hxIm => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
          exact hndvd (dvd_trans (dvd_mul_right _ y) (hPp _ hxP).1)
        let Qm := Pp ∪ P0.image (q ^ (fp + 1) * ·)
        have hQm_ok : ∀ x ∈ Qm, x ∣ B * q ^ (fp + 1) ∧ x < B * q ^ (fp + 1) := fun x hx => by
          simp only [Qm, Finset.mem_union, Finset.mem_image] at hx
          rcases hx with hxP | ⟨y, hy, rfl⟩
          · exact ⟨dvd_trans (hPp x hxP).1 (mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ fp))),
                   lt_of_lt_of_le (hPp x hxP).2 (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos (Nat.le_succ fp)))⟩
          · exact ⟨by rw [mul_comm B (q ^ (fp + 1))]; exact mul_dvd_mul_left _ (hP0 y hy).1,
                   by rw [mul_comm B (q ^ (fp + 1))]; exact Nat.mul_lt_mul_of_pos_left (hP0 y hy).2 (Nat.pow_pos hq.pos)⟩
        have hsig_ge : q ^ fp ≤ sigmaPE q fp := by
          cases fp with | zero => simp [sigmaPE] | succ k => simp [sigmaPE]
        have hqfp_pos : 0 < q ^ fp := Nat.pow_pos hq.pos
        have hhip_ge : hiB * q ^ fp ≤ hip := le_trans (Nat.mul_le_mul_left hiB hsig_ge) (Nat.le_add_right _ _)
        have hqm_cov : CoveredG Qm (hip + q ^ (fp + 1) * hiB) := by
          intro s hs1 hs2 hok
          by_cases h1 : s ≤ hip
          · obtain ⟨t, ht, hs⟩ := hcovp s hs1 h1 hok
            exact ⟨t, ht.trans Finset.subset_union_left, hs⟩
          · let qm := q ^ (fp + 1)
            have hqm_pos : 0 < qm := Nat.pow_pos hq.pos
            have hqm_eq : qm = q * q ^ fp := by dsimp [qm]; ring
            have hlo_qm : 1200 * qm + 1200 ≤ hip + 1 := by
              have h1' : (1200 * q + 1200) * q ^ fp ≤ hiB * q ^ fp := Nat.mul_le_mul_right (q ^ fp) hhi_q
              have h2' : 1200 * qm + 1200 ≤ (1200 * q + 1200) * q ^ fp := by
                rw [hqm_eq]
                calc 1200 * (q * q ^ fp) + 1200
                    ≤ 1200 * (q * q ^ fp) + 1200 * q ^ fp := Nat.add_le_add_left (Nat.le_mul_of_pos_right 1200 hqfp_pos) _
                  _ = (1200 * q + 1200) * q ^ fp := by ring
              omega
            have h25qm : 1158 + 25 * qm ≤ hip + 1 := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right qm (by decide : 25 ≤ 1200)) 1158) (by omega)
            have hqm_lo : 1291 ≤ qm := le_trans hq_lo (Nat.le_self_pow (by omega : fp + 1 ≠ 0) q)
            by_cases hcmp : (s - 1158) / qm ≤ hiB
            · let k0 := (s - 1158) / qm
              let r0 := s - qm * k0
              have hdm := Nat.div_add_mod (s - 1158) qm
              have hml := Nat.mod_lt (s - 1158) hqm_pos
              have hr0_lo : 1158 ≤ r0 := by dsimp [k0, r0]; omega
              have hr0_hi : r0 < 1158 + qm := by dsimp [k0, r0]; omega
              have hk0_lo : 1200 ≤ k0 := (Nat.le_div_iff_mul_le hqm_pos).mpr (by omega)
              have hmk : ∀ r' k' : ℕ, 1158 ≤ r' → r' ≤ hip → (r' < 3653 ∨ 3663 < r') →
                  1158 ≤ k' → k' ≤ hiB → (k' < 3653 ∨ 3663 < k') → r' + qm * k' = s →
                  ∃ t ⊆ Qm, ∑ d ∈ t, d = s := by
                intro r' k' hr1 hr2 hrok hk1 hk2 hkok heq
                obtain ⟨t1, ht1, hs1'⟩ := hcovp r' hr1 hr2 hrok
                obtain ⟨t2, ht2, hs2'⟩ := hcov0 k' hk1 hk2 hkok
                have hdt := hdisj_f.mono ht1 (Finset.image_subset_image ht2)
                refine ⟨t1 ∪ t2.image (qm * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
                rw [Finset.sum_union hdt, hs1', Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hqm_pos hxy),
                    show ∑ x ∈ t2, qm * x = qm * ∑ x ∈ t2, x from (Finset.mul_sum t2 id qm).symm, hs2', heq]
              by_cases hok_both : (r0 < 3653 ∨ 3663 < r0) ∧ (k0 < 3653 ∨ 3663 < k0)
              · exact hmk r0 k0 hr0_lo (by omega) hok_both.1 (by omega) hcmp hok_both.2 (by dsimp [r0]; omega)
              · by_cases hk12 : k0 - 12 < 3653 ∨ 3663 < k0 - 12
                · apply hmk (r0 + 12 * qm) (k0 - 12) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) hk12
                  have : qm * (k0 - 12) + 12 * qm = qm * k0 := by zify [show 12 ≤ k0 by omega]; ring
                  omega
                · apply hmk (r0 + 24 * qm) (k0 - 24) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (Or.inl (by omega))
                  have : qm * (k0 - 24) + 24 * qm = qm * k0 := by zify [show 24 ≤ k0 by omega]; ring
                  omega
            · let r0 := s - qm * hiB
              have hr0_lo : 1158 ≤ r0 := by
                have h1' : hiB + 1 ≤ (s - 1158) / qm := by omega
                have h2' : (hiB + 1) * qm ≤ s - 1158 := (Nat.le_div_iff_mul_le hqm_pos).mp h1'
                have h3' : (hiB + 1) * qm = qm * hiB + qm := by ring
                omega
              have hr0_hi : r0 ≤ hip := Nat.sub_le_of_le_add (by simpa [qm, add_comm] using hs2)
              by_cases hrok : r0 < 3653 ∨ 3663 < r0
              · obtain ⟨t1, ht1, hs1'⟩ := hcovp r0 hr0_lo hr0_hi hrok
                obtain ⟨t2, ht2, hs2'⟩ := hcov0 hiB (by omega) (le_refl hiB) (Or.inr (by omega))
                have hdt := hdisj_f.mono ht1 (Finset.image_subset_image ht2)
                refine ⟨t1 ∪ t2.image (qm * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
                rw [Finset.sum_union hdt, hs1', Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hqm_pos hxy),
                    show ∑ x ∈ t2, qm * x = qm * ∑ x ∈ t2, x from (Finset.mul_sum t2 id qm).symm, hs2']
                dsimp [r0]; omega
              · obtain ⟨t1, ht1, hs1'⟩ := hcovp (r0 + qm) (by omega) (by omega) (Or.inr (by omega))
                obtain ⟨t2, ht2, hs2'⟩ := hcov0 (hiB - 1) (by omega) (by omega) (Or.inr (by omega))
                have hdt := hdisj_f.mono ht1 (Finset.image_subset_image ht2)
                refine ⟨t1 ∪ t2.image (qm * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
                rw [Finset.sum_union hdt, hs1', Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hqm_pos hxy),
                    show ∑ x ∈ t2, qm * x = qm * ∑ x ∈ t2, x from (Finset.mul_sum t2 id qm).symm, hs2']
                have : qm * (hiB - 1) + qm = qm * hiB := by zify [show 1 ≤ hiB by omega]; ring
                omega
        have hBq_not : B * q ^ fp ∉ Qm := fun hm => by
          simp only [Qm, Finset.mem_union, Finset.mem_image] at hm
          rcases hm with h1 | ⟨y, _, hy⟩
          · exact hP_not fp (le_refl fp) h1
          · have : q ^ fp * q ∣ q ^ fp * B := ⟨y, by linarith [show q ^ (fp + 1) * y = q ^ fp * (q * y) by ring]⟩
            have hqB : q ∣ B := (Nat.mul_dvd_mul_iff_left hqfp_pos).mp this
            exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB))
        have hBq_step : B * q ^ fp ≤ hip + q ^ (fp + 1) * hiB - 1158 + 1 := by
          have h1 : q ^ (fp + 1) * hiB = q * (hiB * q ^ fp) := by ring
          have h2 : 2 * (hiB * q ^ fp) ≤ q ^ (fp + 1) * hiB := by rw [h1]; exact Nat.mul_le_mul_right _ hq.two_le
          have h3 : 9 * (B * q ^ fp) ≤ 10 * (hiB * q ^ fp) := by
            have := Nat.mul_le_mul_right (q ^ fp) hratio
            calc 9 * (B * q ^ fp) = (9 * B) * q ^ fp := by ring
              _ ≤ (10 * hiB) * q ^ fp := this
              _ = 10 * (hiB * q ^ fp) := by ring
          have h4 : 1158 ≤ hip := le_trans (by omega : 1158 ≤ hiB) (le_trans (Nat.le_mul_of_pos_right hiB hqfp_pos) hhip_ge)
          omega
        have hBq_big : B * q ^ fp + 3663 < hip + q ^ (fp + 1) * hiB := by
          have h1 : q ^ (fp + 1) * hiB = q * (hiB * q ^ fp) := by ring
          have h2 : 3 * (hiB * q ^ fp) ≤ q ^ (fp + 1) * hiB := by rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
          have h3 : 9 * (B * q ^ fp) ≤ 10 * (hiB * q ^ fp) := by
            have := Nat.mul_le_mul_right (q ^ fp) hratio
            calc 9 * (B * q ^ fp) = (9 * B) * q ^ fp := by ring
              _ ≤ (10 * hiB) * q ^ fp := this
              _ = 10 * (hiB * q ^ fp) := by ring
          have h4 : 3663 ≤ hiB := by omega
          have h5 : 3663 ≤ hiB * q ^ fp := le_trans h4 (Nat.le_mul_of_pos_right hiB hqfp_pos)
          omega
        refine ⟨insert (B * q ^ fp) Qm, hP0_p.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)), ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxm
          · exact ⟨mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ fp)),
                   Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self fp)) hB_pos⟩
          · exact hQm_ok x hxm
        · intro k hk hm
          rcases Finset.mem_insert.mp hm with heq | hxm
          · have : B * q ^ fp < B * q ^ k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (by omega)) hB_pos
            omega
          · have hlt := (hQm_ok (B * q ^ k) hxm).2
            have hge := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos hk)
            omega
        · have hc := cov_G_insert hBq_not hqm_cov hBq_step hBq_big (le_trans (by omega : 1158 ≤ hiB) (le_trans (Nat.le_mul_of_pos_right hiB hqfp_pos) (le_trans hhip_ge (Nat.le_add_right _ _))))
          have hgoal_eq : (hip + q ^ (fp + 1) * hiB) + B * q ^ fp = hiB * sigmaPE q (fp + 1) + B * sigmaPE q (fp + 1 - 1) := by
            have h1 : sigmaPE q (fp + 1) = sigmaPE q fp + q ^ (fp + 1) := rfl
            have h2 : fp + 1 - 1 = fp := Nat.add_sub_cancel fp 1
            have h3 : sigmaPE q fp = sigmaPE q (fp - 1) + q ^ fp := by
              have heq : fp = (fp - 1) + 1 := (Nat.sub_add_cancel (by dsimp [fp]; omega)).symm
              have hs : sigmaPE q ((fp - 1) + 1) = sigmaPE q (fp - 1) + q ^ ((fp - 1) + 1) := rfl
              rwa [← heq] at hs
            rw [h1, h2]; dsimp [hip]; rw [h3]; ring
          exact hgoal_eq ▸ hc
  intro f hf
  obtain ⟨P, hsub, hP, _, hc⟩ := hind f hf
  exact ⟨P, hsub, hP, hc⟩

private lemma cov_G_mul_qpow {B q hiB : ℕ}
    (hq : q.Prime) (hq_lo : 1291 ≤ q) (hcop : q.Coprime B)
    {P0 : Finset ℕ} (hP0 : ∀ x ∈ P0, x ∣ B ∧ x < B)
    (hcov0 : CoveredG P0 hiB) (hstep : 1200 * q + 1200 ≤ hiB + 1) :
    ∀ f : ℕ, 1 ≤ f →
      ∃ P : Finset ℕ, P0 ⊆ P ∧ (∀ x ∈ P, x ∣ B * q ^ f ∧ x < B * q ^ f) ∧ CoveredG P (hiB * q ^ f) := by
  intro f hf
  induction f with
  | zero => omega
  | succ f' ih =>
    cases f' with
    | zero =>
      simp only [Nat.zero_add, pow_one]
      have hdisj : Disjoint P0 (P0.image (q * ·)) := Finset.disjoint_left.mpr fun x hxP hxIm => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
        have hd : q ∣ B := dvd_trans (dvd_mul_right q y) (hP0 (q * y) hxP).1
        exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hd))
      refine ⟨P0 ∪ P0.image (q * ·), Finset.subset_union_left, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_image] at hx
        rcases hx with hxP | ⟨y, hy, rfl⟩
        · exact ⟨dvd_mul_of_dvd_left (hP0 x hxP).1 q, lt_of_lt_of_le (hP0 x hxP).2 (Nat.le_mul_of_pos_right B hq.pos)⟩
        · exact ⟨by rw [mul_comm B q]; exact mul_dvd_mul_left q (hP0 y hy).1,
                 by rw [mul_comm B q]; exact Nat.mul_lt_mul_of_pos_left (hP0 y hy).2 hq.pos⟩
      · intro s hs1 hs2 hok
        by_cases h1 : s ≤ hiB
        · obtain ⟨t, ht, hs⟩ := hcov0 s hs1 h1 hok
          exact ⟨t, ht.trans Finset.subset_union_left, hs⟩
        · have h25q : 1158 + 25 * q ≤ hiB := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right q (by decide : 25 ≤ 1200)) 1158) (by omega)
          have hmk : ∀ r' k' : ℕ, 1158 ≤ r' → r' ≤ hiB → (r' < 3653 ∨ 3663 < r') →
              1158 ≤ k' → k' ≤ hiB → (k' < 3653 ∨ 3663 < k') → r' + q * k' = s →
              ∃ t ⊆ P0 ∪ P0.image (q * ·), ∑ d ∈ t, d = s := by
            intro r' k' hr1 hr2 hrok hk1 hk2 hkok heq
            obtain ⟨t1, ht1, hs1'⟩ := hcov0 r' hr1 hr2 hrok
            obtain ⟨t2, ht2, hs2'⟩ := hcov0 k' hk1 hk2 hkok
            have hdt := hdisj.mono ht1 (Finset.image_subset_image ht2)
            refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
            rw [Finset.sum_union hdt, hs1', Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hq.pos hxy),
                show ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x from (Finset.mul_sum t2 id q).symm, hs2', heq]
          by_cases hcmp : (s - 1158) / q ≤ hiB
          · let k0 := (s - 1158) / q
            let r0 := s - q * k0
            have hdm := Nat.div_add_mod (s - 1158) q
            have hml := Nat.mod_lt (s - 1158) hq.pos
            have hr0_lo : 1158 ≤ r0 := by dsimp [k0, r0]; omega
            have hr0_hi : r0 < 1158 + q := by dsimp [k0, r0]; omega
            have hk0_lo : 1200 ≤ k0 := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
            by_cases hok_both : (r0 < 3653 ∨ 3663 < r0) ∧ (k0 < 3653 ∨ 3663 < k0)
            · exact hmk r0 k0 hr0_lo (by omega) hok_both.1 (by omega) hcmp hok_both.2 (by dsimp [r0]; omega)
            · by_cases hk12 : k0 - 12 < 3653 ∨ 3663 < k0 - 12
              · apply hmk (r0 + 12 * q) (k0 - 12) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) hk12
                have : q * (k0 - 12) + 12 * q = q * k0 := by zify [show 12 ≤ k0 by omega]; ring
                omega
              · apply hmk (r0 + 24 * q) (k0 - 24) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (Or.inl (by omega))
                have : q * (k0 - 24) + 24 * q = q * k0 := by zify [show 24 ≤ k0 by omega]; ring
                omega
          · exfalso
            have h1' : hiB + 1 ≤ (s - 1158) / q := by omega
            have h2' : (hiB + 1) * q ≤ s - 1158 := (Nat.le_div_iff_mul_le hq.pos).mp h1'
            have h3' : (hiB + 1) * q = hiB * q + q := by ring
            omega
    | succ f'' =>
      set fp := f'' + 1
      obtain ⟨Pp, hP0_p, hPp, hcovp⟩ := ih (by omega)
      have hndvd : ¬ q ^ (fp + 1) ∣ B * q ^ fp := fun hd => by
        have : q ^ fp * q ∣ q ^ fp * B := by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hd
        have hqB : q ∣ B := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hq.pos)).mp this
        exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB))
      let qm := q ^ (fp + 1)
      have hqm_pos : 0 < qm := Nat.pow_pos hq.pos
      have hdisj : Disjoint Pp (P0.image (qm * ·)) := Finset.disjoint_left.mpr fun x hxP hxIm => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
        exact hndvd (dvd_trans (dvd_mul_right _ y) (hPp _ hxP).1)
      refine ⟨Pp ∪ P0.image (qm * ·), hP0_p.trans Finset.subset_union_left, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_image] at hx
        rcases hx with hxP | ⟨y, hy, rfl⟩
        · exact ⟨dvd_trans (hPp x hxP).1 (mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ fp))),
                 lt_of_lt_of_le (hPp x hxP).2 (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos (Nat.le_succ fp)))⟩
        · exact ⟨by rw [mul_comm B qm]; exact mul_dvd_mul_left qm (hP0 y hy).1,
                 by rw [mul_comm B qm]; exact Nat.mul_lt_mul_of_pos_left (hP0 y hy).2 hqm_pos⟩
      · intro s hs1 hs2 hok
        by_cases h1 : s ≤ hiB * q ^ fp
        · obtain ⟨t, ht, hs⟩ := hcovp s hs1 h1 hok
          exact ⟨t, ht.trans Finset.subset_union_left, hs⟩
        · have hlo_qm : 1200 * qm + 1200 ≤ hiB * q ^ fp + 1 := by
            have h1' : (1200 * q + 1200) * q ^ fp ≤ (hiB + 1) * q ^ fp := Nat.mul_le_mul_right _ hstep
            have hqm_eq : qm = q * q ^ fp := by dsimp [qm]; ring
            have hqfp_pos : 0 < q ^ fp := Nat.pow_pos hq.pos
            have hqfp_ge : 1291 ≤ q ^ fp := le_trans hq_lo (Nat.le_self_pow (by dsimp [fp]; omega) q)
            have h2' : 1200 * qm + 1200 + q ^ fp ≤ (1200 * q + 1200) * q ^ fp := by
              rw [hqm_eq]
              calc 1200 * (q * q ^ fp) + 1200 + q ^ fp
                  ≤ 1200 * (q * q ^ fp) + 1199 * q ^ fp + q ^ fp := Nat.add_le_add_right (Nat.add_le_add_left (by nlinarith) _) _
                _ = (1200 * q + 1200) * q ^ fp := by ring
            have h3' : (hiB + 1) * q ^ fp = hiB * q ^ fp + q ^ fp := by ring
            omega
          have h25qm : 1158 + 25 * qm ≤ hiB * q ^ fp := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right qm (by decide : 25 ≤ 1200)) 1158) (by omega)
          have hqm_lo : 1291 ≤ qm := le_trans hq_lo (Nat.le_self_pow (by omega : fp + 1 ≠ 0) q)
          have hmk : ∀ r' k' : ℕ, 1158 ≤ r' → r' ≤ hiB * q ^ fp → (r' < 3653 ∨ 3663 < r') →
              1158 ≤ k' → k' ≤ hiB → (k' < 3653 ∨ 3663 < k') → r' + qm * k' = s →
              ∃ t ⊆ Pp ∪ P0.image (qm * ·), ∑ d ∈ t, d = s := by
            intro r' k' hr1 hr2 hrok hk1 hk2 hkok heq
            obtain ⟨t1, ht1, hs1'⟩ := hcovp r' hr1 hr2 hrok
            obtain ⟨t2, ht2, hs2'⟩ := hcov0 k' hk1 hk2 hkok
            have hdt := hdisj.mono ht1 (Finset.image_subset_image ht2)
            refine ⟨t1 ∪ t2.image (qm * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
            rw [Finset.sum_union hdt, hs1', Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hqm_pos hxy),
                show ∑ x ∈ t2, qm * x = qm * ∑ x ∈ t2, x from (Finset.mul_sum t2 id qm).symm, hs2', heq]
          by_cases hcmp : (s - 1158) / qm ≤ hiB
          · let k0 := (s - 1158) / qm
            let r0 := s - qm * k0
            have hdm := Nat.div_add_mod (s - 1158) qm
            have hml := Nat.mod_lt (s - 1158) hqm_pos
            have hr0_lo : 1158 ≤ r0 := by dsimp [k0, r0]; omega
            have hr0_hi : r0 < 1158 + qm := by dsimp [k0, r0]; omega
            have hk0_lo : 1200 ≤ k0 := (Nat.le_div_iff_mul_le hqm_pos).mpr (by omega)
            by_cases hok_both : (r0 < 3653 ∨ 3663 < r0) ∧ (k0 < 3653 ∨ 3663 < k0)
            · exact hmk r0 k0 hr0_lo (by omega) hok_both.1 (by omega) hcmp hok_both.2 (by dsimp [r0]; omega)
            · by_cases hk12 : k0 - 12 < 3653 ∨ 3663 < k0 - 12
              · apply hmk (r0 + 12 * qm) (k0 - 12) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) hk12
                have : qm * (k0 - 12) + 12 * qm = qm * k0 := by zify [show 12 ≤ k0 by omega]; ring
                omega
              · apply hmk (r0 + 24 * qm) (k0 - 24) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (Or.inl (by omega))
                have : qm * (k0 - 24) + 24 * qm = qm * k0 := by zify [show 24 ≤ k0 by omega]; ring
                omega
          · exfalso
            have h1' : hiB + 1 ≤ (s - 1158) / qm := by omega
            have h2' : (hiB + 1) * qm ≤ s - 1158 := (Nat.le_div_iff_mul_le hqm_pos).mp h1'
            have h3' : (hiB + 1) * qm = qm * hiB + qm := by ring
            have h4' : qm * hiB = hiB * q ^ (fp + 1) := by dsimp [qm]; ring
            omega

private lemma not_weird_1155_G_mul_q2 {B2 q2 hi2 : ℕ} {P2 Psm : Finset ℕ}
    (hB2_pos : 0 < B2) (hB2_def : B2.Deficient) (h2_sB2 : 2 ∣ ∑ d ∈ B2.divisors, d)
    (hq2 : q2.Prime) (hq2_lo : 1000 ≤ q2) (hcop : q2.Coprime B2)
    (hP2 : ∀ x ∈ P2, x ∣ B2 ∧ x < B2) (hcov2 : CoveredG P2 hi2)
    (h3654 : ∃ t ⊆ P2, ∑ d ∈ t, d = 3654)
    (hhi2_big : 9 * B2 ≤ 10 * hi2) (hB2_big : 10 ^ 9 ≤ B2)
    (hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2)
    (hPsm : ∀ x ∈ Psm, x ∣ B2 ∧ x < B2)
    (hmod : ∀ s, s ≤ 1158 → s % 12 = 6 → ∃ t ⊆ Psm, ∑ d ∈ t, d = s)
    (h1155_dvd : 1155 ∣ B2)
    (h12_sig : 12 ∣ ∑ d ∈ (B2 * q2).divisors, d)
    (h3_B2 : 3 ∣ B2) (hodd_B2 : Odd B2)
    (hq2_big_cond : hi2 + 1 < 1200 * q2 + 1200)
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
      · have ⟨t, ht, hsum⟩ : ∃ t ⊆ P2, ∑ d ∈ t, d = e := by
          by_cases hgap : e < 3653 ∨ 3663 < e
          · exact hcov2 e (by omega) h1 hgap
          · have he3654 : e = 3654 := by omega
            rw [he3654]; exact h3654
        exact pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP2 (dvd_mul_right B2 q2) hn_pos)) hsum
      · have hadd_mq : ∀ m : ℕ, m ∣ 1155 → m * q2 ≤ e - 3664 → e ≤ hi2 + m * q2 →
            (B2 * q2).Pseudoperfect := by
          intro m hm hlo_m hhi_m
          obtain ⟨t, ht, hsum⟩ := hcov2 (e - m * q2) (by omega) (by omega) (Or.inr (by omega))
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
        by_cases h3 : B2 + 3664 ≤ e
        · have he_sub_hi : e - B2 ≤ hi2 := by
            have h2q2_le : 2 * q2 ≤ dv * q2 := Nat.mul_le_mul_right q2 hdv_ge2
            have hB2_le_q2 : B2 ≤ 1400 * q2 := by omega
            have hgap_lt : sB2 - (B2 + hi2) ≤ 2 * q2 := by
              have : 20000 * (sB2 - (B2 + hi2)) ≤ 1400 * q2 := le_trans hgap_small hB2_le_q2
              omega
            omega
          obtain ⟨t, ht, hsum⟩ := hcov2 (e - B2) (by omega) he_sub_hi (Or.inr (by omega))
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


private lemma cov_1155_pq_G_1217_1289 (e f : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 2) (hef : e + f ≤ 3) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1155 * 1217 ^ e * 1289 ^ f ∧ x < 1155 * 1217 ^ e * 1289 ^ f) ∧
      (∃ t ⊆ P, ∑ d ∈ t, d = 3654) ∧
      ∃ hi : ℕ, CoveredG P hi ∧ 9 * (1155 * 1217 ^ e * 1289 ^ f) ≤ 10 * hi ∧ hi < 1155 * 1217 ^ e * 1289 ^ f ∧
      2304 * sigmaPE 1217 e * sigmaPE 1289 f ≤ 1155 * 1217 ^ e * 1289 ^ f + hi + 25000 := by
  have hp : (1217 : ℕ).Prime := by norm_num
  have hq : (1289 : ℕ).Prime := by norm_num
  obtain ⟨hlo_S6, hhi_S6⟩ := cov_S6_gap_ext (p := 1217) (q := 1289) hp ⟨rfl, rfl⟩
  have h3654_S6 : ∃ t ⊆ D0_list.toFinset ∪ {1217, 1289, 3 * 1217, 3 * 1289, 5 * 1217, 5 * 1289}, ∑ d ∈ t, d = 3654 := by
    obtain ⟨t0, ht0, hs0⟩ := D0_cov_mid_pts_ext 1148 (Or.inl rfl)
    have hp_not : (1217 : ℕ) ∉ t0 := fun hm => by
      have hd := D0_dvd 1217 (ht0 hm); omega
    have hq_not : (1289 : ℕ) ∉ insert 1217 t0 := fun hm => by
      rcases Finset.mem_insert.mp hm with h | h
      · omega
      · have := D0_le 1289 (ht0 h); omega
    refine ⟨insert 1289 (insert 1217 t0), ?_, ?_⟩
    · refine Finset.insert_subset (Finset.mem_union_right _ (by simp))
        (Finset.insert_subset (Finset.mem_union_right _ (by simp)) (ht0.trans Finset.subset_union_left))
    · rw [Finset.sum_insert hq_not, Finset.sum_insert hp_not, hs0]
      norm_num
  have hS6_hi : Covered (T_init6_list.toFinset.image (evalTriple 1217 1289)) 3664 (6 * 1217 + 6 * 1289 + 1143) := by
    rw [← S6_eq_T_init6_image]; exact hhi_S6
  have hc11_raw := cov_triples_chain hp hq (by decide) (by decide) (by decide) C11_6_list T_init6_list.toFinset (6 * 1217 + 6 * 1289 + 1143)
    T_init6_dvd C11_6_dvd C11_6_nod C11_6_disj hS6_hi (by omega) (hstep11_6_ext (p := 1217) (q := 1289) (by decide) (by decide) (by decide) (by decide))
  have hend11 : triplesEnd 1217 1289 (6 * 1217 + 6 * 1289 + 1143) C11_6_list = 2301 * 1217 + 2301 * 1289 + 1149 * (1217 * 1289) + 1143 := by
    simp only [C11_6_list, triplesEnd, evalTriple]; ring
  rw [T11_6_eq, hend11] at hc11_raw
  have hS6_sub_T11 : D0_list.toFinset ∪ {1217, 1289, 3 * 1217, 3 * 1289, 5 * 1217, 5 * 1289} ⊆ T11_list.toFinset.image (evalTriple 1217 1289) := by
    rw [S6_eq_T_init6_image]; apply Finset.image_subset_image; rw [← T11_6_eq]; exact Finset.subset_union_left
  have h3654_T11 : ∃ t ⊆ T11_list.toFinset.image (evalTriple 1217 1289), ∑ d ∈ t, d = 3654 :=
    let ⟨t, ht, hs⟩ := h3654_S6; ⟨t, ht.trans hS6_sub_T11, hs⟩
  have hG_T11 : CoveredG (T11_list.toFinset.image (evalTriple 1217 1289)) (2301 * 1217 + 2301 * 1289 + 1149 * (1217 * 1289) + 1143) := by
    intro s hs1 hs2 hok
    rcases hok with hlt | hgt
    · obtain ⟨t, ht, hs⟩ := hlo_S6 s hs1 (by omega)
      exact ⟨t, ht.trans hS6_sub_T11, hs⟩
    · exact hc11_raw s (by omega) hs2
  interval_cases e <;> interval_cases f
  · refine ⟨T11_list.toFinset.image (evalTriple 1217 1289), ?_, h3654_T11, _, hG_T11, by norm_num, by norm_num, by norm_num [sigmaPE]⟩
    intro x hx
    obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    have hok := T11_ok (m, a, b) hmem; dsimp only at hok; dsimp [evalTriple]
    refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 1217 hok.2.1)) (Nat.pow_dvd_pow 1289 hok.2.2.1), ?_⟩
    have ha_le := Nat.pow_le_pow_right hp.pos hok.2.1
    have hb_le := Nat.pow_le_pow_right hq.pos hok.2.2.1
    by_cases h1 : m < 1155
    · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le) (by nlinarith)
    · have hme : m = 1155 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega); subst hme
      by_cases h2 : a = 0
      · subst h2; simp only [pow_zero, mul_one]; nlinarith
      · have hae : a = 1 := by omega
        subst hae
        have hbe : b = 0 := by
          by_contra hb0
          have : b = 1 := by omega
          subst this
          exact hok.2.2.2 rfl
        subst hbe
        simp only [pow_zero, mul_one]
        nlinarith
  · have hc12_raw := cov_triples_chain hp hq (by decide) (by decide) (by decide) C12_list T11_list.toFinset (2301 * 1217 + 2301 * 1289 + 1149 * (1217 * 1289) + 1143)
      T11_dvd C12_dvd C12_nod C12_disj hc11_raw (by norm_num) (hstep12_6_ext (p := 1217) (q := 1289) (by decide) (by decide) (by decide) (by decide))
    have hend12 : triplesEnd 1217 1289 (2301 * 1217 + 2301 * 1289 + 1149 * (1217 * 1289) + 1143) C12_list =
        2301 * 1217 + 2301 * 1289 + 2304 * (1217 * 1289) + 2304 * 1289 ^ 2 + 1149 * (1217 * 1289 ^ 2) + 1143 := by
      simp only [C12_list, triplesEnd, evalTriple]; ring
    rw [T12_eq, hend12] at hc12_raw
    have hsub : T11_list.toFinset.image (evalTriple 1217 1289) ⊆ T12_list.toFinset.image (evalTriple 1217 1289) :=
      Finset.image_subset_image (by rw [← T12_eq]; exact Finset.subset_union_left)
    have hG_T12 : CoveredG (T12_list.toFinset.image (evalTriple 1217 1289))
        (2301 * 1217 + 2301 * 1289 + 2304 * (1217 * 1289) + 2304 * 1289 ^ 2 + 1149 * (1217 * 1289 ^ 2) + 1143) := by
      intro s hs1 hs2 hok
      rcases hok with hlt | hgt
      · obtain ⟨t, ht, hs⟩ := hlo_S6 s hs1 (by omega)
        exact ⟨t, ht.trans (hS6_sub_T11.trans hsub), hs⟩
      · exact hc12_raw s (by omega) hs2
    refine ⟨T12_list.toFinset.image (evalTriple 1217 1289), ?_, let ⟨t, ht, hs⟩ := h3654_T11; ⟨t, ht.trans hsub, hs⟩, _, hG_T12, by norm_num, by norm_num, by norm_num [sigmaPE]⟩
    intro x hx
    obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    have hok := T12_ok (m, a, b) hmem; dsimp only at hok; dsimp [evalTriple]
    refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 1217 hok.2.1)) (Nat.pow_dvd_pow 1289 hok.2.2.1), ?_⟩
    have ha_le := Nat.pow_le_pow_right hp.pos hok.2.1
    have hb_le := Nat.pow_le_pow_right hq.pos hok.2.2.1
    by_cases h1 : m < 1155
    · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le) (by nlinarith)
    · have hme : m = 1155 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
      subst hme
      by_cases h2 : a < 1
      · have hae : a = 0 := by omega
        subst hae
        simp only [pow_zero, mul_one]
        norm_num at hb_le ⊢
        nlinarith
      · have hae : a = 1 := by omega
        subst hae
        have hblt : b < 2 := by
          by_contra hb2
          have : b = 2 := by omega
          subst this
          exact hok.2.2.2 rfl
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by norm_num : 0 < 1155 * 1217 ^ 1)
  · have hc21_raw := cov_triples_chain hp hq (by decide) (by decide) (by decide) C21_list T11_list.toFinset (2301 * 1217 + 2301 * 1289 + 1149 * (1217 * 1289) + 1143)
      T11_dvd C21_dvd C21_nod C21_disj hc11_raw (by norm_num) (hstep21_6_ext (p := 1217) (q := 1289) (by decide) (by decide) (by decide) (by decide))
    have hend21 : triplesEnd 1217 1289 (2301 * 1217 + 2301 * 1289 + 1149 * (1217 * 1289) + 1143) C21_list =
        2301 * 1217 + 2301 * 1289 + 2304 * (1217 * 1289) + 2304 * 1217 ^ 2 + 1149 * (1217 ^ 2 * 1289) + 1143 := by
      simp only [C21_list, triplesEnd, evalTriple]; ring
    rw [T21_eq, hend21] at hc21_raw
    have hsub : T11_list.toFinset.image (evalTriple 1217 1289) ⊆ T21_list.toFinset.image (evalTriple 1217 1289) :=
      Finset.image_subset_image (by rw [← T21_eq]; exact Finset.subset_union_left)
    have hG_T21 : CoveredG (T21_list.toFinset.image (evalTriple 1217 1289))
        (2301 * 1217 + 2301 * 1289 + 2304 * (1217 * 1289) + 2304 * 1217 ^ 2 + 1149 * (1217 ^ 2 * 1289) + 1143) := by
      intro s hs1 hs2 hok
      rcases hok with hlt | hgt
      · obtain ⟨t, ht, hs⟩ := hlo_S6 s hs1 (by omega)
        exact ⟨t, ht.trans (hS6_sub_T11.trans hsub), hs⟩
      · exact hc21_raw s (by omega) hs2
    refine ⟨T21_list.toFinset.image (evalTriple 1217 1289), ?_, let ⟨t, ht, hs⟩ := h3654_T11; ⟨t, ht.trans hsub, hs⟩, _, hG_T21, by norm_num, by norm_num, by norm_num [sigmaPE]⟩
    intro x hx
    obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    have hok := T21_ok (m, a, b) hmem; dsimp only at hok; dsimp [evalTriple]
    refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 1217 hok.2.1)) (Nat.pow_dvd_pow 1289 hok.2.2.1), ?_⟩
    have ha_le := Nat.pow_le_pow_right hp.pos hok.2.1
    have hb_le := Nat.pow_le_pow_right hq.pos hok.2.2.1
    by_cases h1 : m < 1155
    · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le) (by nlinarith)
    · have hme : m = 1155 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
      subst hme
      by_cases h2 : b < 1
      · have hbe : b = 0 := by omega
        subst hbe
        simp only [pow_zero, mul_one]
        norm_num at ha_le ⊢
        nlinarith
      · have hbe : b = 1 := by omega
        subst hbe
        have halt : a < 2 := by
          by_contra ha2
          have : a = 2 := by omega
          subst this
          exact hok.2.2.2 rfl
        have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt halt) (by decide : 0 < 1155)
        simpa only [pow_one] using Nat.mul_lt_mul_of_pos_right this hq.pos
  · exfalso; omega

private lemma close_1217_1289 (e5 e6 q1 f1 q2 f2 : ℕ)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_lo : 1291 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hn : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1217 ^ e5 * 1289 ^ e6 * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1217 ^ e5 * 1289 ^ e6 * q1 ^ f1 * q2 ^ f2).Weird)
    (hdef : ∀ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1217 ^ e5 * 1289 ^ e6 * q1 ^ f1 * q2 ^ f2).properDivisors, d.Deficient) :
    False := by
  have hp5 : (1217 : ℕ).Prime := by norm_num
  have hp6 : (1289 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos
  set B1 := 1155 * 1217 ^ e5 * 1289 ^ e6
  set B2 := B1 * q1 ^ f1
  set n := B2 * q2 ^ f2
  have hn_eq : 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1217 ^ e5 * 1289 ^ e6 * q1 ^ f1 * q2 ^ f2 = n := by dsimp [n, B2, B1]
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
  have he5_le2 : e5 ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ e5 := by omega
    have hge : 10 ^ 21 ≤ 1155 * 1217 ^ 3 * 1289 * (1291 * 1293) := by norm_num
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos h3)) (Nat.le_self_pow (by omega : e6 ≠ 0) 1289))
      (Nat.mul_le_mul (le_trans hq1_lo (Nat.le_self_pow (by omega : f1 ≠ 0) q1)) (le_trans (by omega : 1293 ≤ q2) (Nat.le_self_pow (by omega : f2 ≠ 0) q2)))
    have hneq : n = 1155 * 1217 ^ e5 * 1289 ^ e6 * (q1 ^ f1 * q2 ^ f2) := by dsimp [n, B2, B1]; ring
    exact not_lt_of_ge (hneq.symm ▸ le_trans hge hle) hn
  have he6_le2 : e6 ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ e6 := by omega
    have hge : 10 ^ 21 ≤ 1155 * 1217 * 1289 ^ 3 * (1291 * 1293) := by norm_num
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.le_self_pow (by omega : e5 ≠ 0) 1217)) (Nat.pow_le_pow_right hp6.pos h3))
      (Nat.mul_le_mul (le_trans hq1_lo (Nat.le_self_pow (by omega : f1 ≠ 0) q1)) (le_trans (by omega : 1293 ≤ q2) (Nat.le_self_pow (by omega : f2 ≠ 0) q2)))
    have hneq : n = 1155 * 1217 ^ e5 * 1289 ^ e6 * (q1 ^ f1 * q2 ^ f2) := by dsimp [n, B2, B1]; ring
    exact not_lt_of_ge (hneq.symm ▸ le_trans hge hle) hn
  have hef_le3 : e5 + e6 ≤ 3 := by
    by_contra h
    have he2 : 2 ≤ e5 := by omega
    have hf2' : 2 ≤ e6 := by omega
    have hge : 10 ^ 21 ≤ 1155 * 1217 ^ 2 * 1289 ^ 2 * (1291 * 1293) := by norm_num
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right hp5.pos he2)) (Nat.pow_le_pow_right hp6.pos hf2'))
      (Nat.mul_le_mul (le_trans hq1_lo (Nat.le_self_pow (by omega : f1 ≠ 0) q1)) (le_trans (by omega : 1293 ≤ q2) (Nat.le_self_pow (by omega : f2 ≠ 0) q2)))
    have hneq : n = 1155 * 1217 ^ e5 * 1289 ^ e6 * (q1 ^ f1 * q2 ^ f2) := by dsimp [n, B2, B1]; ring
    exact not_lt_of_ge (hneq.symm ▸ le_trans hge hle) hn
  have hB1_big : 1811863515 ≤ B1 := by
    dsimp [B1]; calc 1811863515 = 1155 * (1217 * 1289) := by norm_num
      _ ≤ 1155 * (1217 ^ e5 * 1289 ^ e6) := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul (Nat.le_self_pow (by omega : e5 ≠ 0) 1217) (Nat.le_self_pow (by omega : e6 ≠ 0) 1289))
      _ = _ := by ring
  have hq1_ub : q1 ≤ 742910 := by
    by_contra hnot
    have hbig : 10 ^ 21 ≤ n := by
      calc 10 ^ 21 ≤ 1811863515 * (742911 * 742913) := by norm_num
        _ ≤ B1 * (q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul hB1_big (Nat.mul_le_mul (le_trans (by omega : 742911 ≤ q1) (Nat.le_self_pow (by omega : f1 ≠ 0) q1)) (le_trans (by omega : 742913 ≤ q2) (Nat.le_self_pow (by omega : f2 ≠ 0) q2)))
        _ = n := by dsimp [n, B2]; ring
    exact not_lt_of_ge hbig hn
  have hsB1 : ∑ d ∈ B1.divisors, d = 2304 * sigmaPE 1217 e5 * sigmaPE 1289 e6 := by
    dsimp [B1]
    have cp5 : (1155 : ℕ).Coprime (1217 ^ e5) := (hcop_1155 1217 hp5 (by decide)).symm.pow_right e5
    have cp6 : (1155 * 1217 ^ e5).Coprime (1289 ^ e6) :=
      (Nat.Coprime.mul_left (hcop_1155 1289 hp6 (by decide)).symm (((Nat.coprime_primes hp5 hp6).mpr (by decide)).pow_left e5)).pow_right e6
    rw [sum_divisors_mul_coprime cp6, sum_divisors_mul_coprime cp5, sum_div_1155,
        sum_divisors_prime_pow_eq_sigmaPE hp5 e5, sum_divisors_prime_pow_eq_sigmaPE hp6 e6]
  have h12_sig_1155 : 12 ∣ ∑ d ∈ (1155 : ℕ).divisors, d := by rw [sum_div_1155]; decide
  have h12_sig_B2 : 12 ∣ ∑ d ∈ B2.divisors, d := by
    have hc : (1155 : ℕ).Coprime (1217 ^ e5 * 1289 ^ e6 * q1 ^ f1) :=
      (((hcop_1155 1217 hp5 (by decide)).pow_left e5).mul_left ((hcop_1155 1289 hp6 (by decide)).pow_left e6) |>.mul_left ((hcop_1155 q1 hq1 (by omega)).pow_left f1)).symm
    have heq : B2 = 1155 * (1217 ^ e5 * 1289 ^ e6 * q1 ^ f1) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_1155 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h1155_dvd_B1 : 1155 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _
  have h1155_dvd_B2 : 1155 ∣ B2 := h1155_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 1155).mul ((by decide : Odd 1217).pow)).mul ((by decide : Odd 1289).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq2.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  obtain ⟨P1, hP1, h3654_P1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_1155_pq_G_1217_1289 e5 e6 he5 he5_le2 he6 he6_le2 hef_le3
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 25000 := by rw [hsB1]; exact hslack1'
  obtain ⟨P2, hP1_sub_P2, hP2, hc2⟩ := cov_G_mul_qpow_full hq1 hq1_lo hq1_B1 hB1_pos (by omega) hratio1 hP1 hc1 f1 hf1
  have h3654_P2 : ∃ t ⊆ P2, ∑ d ∈ t, d = 3654 := let ⟨t, ht, hs⟩ := h3654_P1; ⟨t, ht.trans hP1_sub_P2, hs⟩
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
      _ ≤ B1 * q1 ^ f1 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 1000000000 ≤ 1811863515) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 9 ≤ B2 := by
    dsimp [B2]; exact le_trans (by norm_num : 10 ^ 9 ≤ 1811863515) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq10)))
  have hPsm : ∀ x ∈ D0_list.toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 1155 ∧ x ≤ 1155 := (by decide +kernel : ∀ y ∈ D0_list.toFinset, y ∣ 1155 ∧ y ≤ 1155) x hx
    exact ⟨h0.1.trans h1155_dvd_B2, by omega⟩
  by_cases hq2_sm : 1200 * q2 + 1200 ≤ hi2 + 1
  · obtain ⟨P3, hP2_sub_P3, hP3, hc3⟩ := cov_G_mul_qpow hq2 (by omega) hq2_B2 hP2 hc2 hq2_sm f2 hf2
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 1158
    · obtain ⟨t, ht, hsum⟩ := D0_cov_mod12 e he0 he_mod12
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 _) hn_pos)) hsum)
    · have he_hi : e ≤ hi2 * q2 ^ f2 := by
        have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ B2.divisors, d) * sigmaPE q2 f2 := by
          dsimp [n]; rw [sum_divisors_mul_coprime (hq2_B2.symm.pow_right f2), sum_divisors_prime_pow_eq_sigmaPE hq2 f2]
        have hlt2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
        have hsB2_lt := def_sig hB2_pos hB2_def
        have hq2_mul : (q2 - 1) * ∑ d ∈ n.divisors, d ≤ 2 * B2 * q2 * q2 ^ f2 := by
          rw [hsig_n_eq]
          calc (q2 - 1) * ((∑ d ∈ B2.divisors, d) * sigmaPE q2 f2) = (∑ d ∈ B2.divisors, d) * ((q2 - 1) * sigmaPE q2 f2) := by ring
            _ ≤ (2 * B2) * (q2 * q2 ^ f2) := Nat.mul_le_mul hsB2_lt.le hlt2.le
            _ = _ := by ring
        have h2n_eq : (q2 - 1) * (2 * n) = 2 * B2 * (q2 - 1) * q2 ^ f2 := by dsimp [n]; ring
        have hsub_n : (q2 - 1) * e ≤ 2 * B2 * q2 ^ f2 := by
          dsimp [e]; rw [Nat.mul_sub_left_distrib, h2n_eq]
          have : 2 * B2 * q2 * q2 ^ f2 = 2 * B2 * (q2 - 1) * q2 ^ f2 + 2 * B2 * q2 ^ f2 := by zify [show 1 ≤ q2 by omega]; ring
          omega
        have h2b_hi : 2 * B2 ≤ (q2 - 1) * hi2 := by
          have h10 : (2 * B2) * 10 ≤ ((q2 - 1) * hi2) * 10 := by
            calc (2 * B2) * 10 = 20 * B2 := by ring
              _ ≤ 999 * (9 * B2) := by omega
              _ ≤ (q2 - 1) * (10 * hi2) := Nat.mul_le_mul (by omega) hhi2_big
              _ = _ := by ring
          exact Nat.le_of_mul_le_mul_right h10 (by decide)
        exact Nat.le_of_mul_le_mul_left (by
          calc (q2 - 1) * e ≤ 2 * B2 * q2 ^ f2 := hsub_n
            _ ≤ ((q2 - 1) * hi2) * q2 ^ f2 := Nat.mul_le_mul_right _ h2b_hi
            _ = _ := by ring) (by omega)
      have ⟨t, ht, hsum⟩ : ∃ t ⊆ P3, ∑ d ∈ t, d = e := by
        by_cases hgap : e < 3653 ∨ 3663 < e
        · exact hc3 e (by omega) he_hi hgap
        · have he3654 : e = 3654 := by omega
          rw [he3654]
          exact let ⟨t, ht, hs⟩ := h3654_P2; ⟨t, ht.trans hP2_sub_P3, hs⟩
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3 (dvd_refl _) hn_pos)) hsum)
  · have hf2_eq1 : f2 = 1 := by
      by_contra hne
      have hf2_ge2 : 2 ≤ f2 := by omega
      have hB2_huge : 1811863515 * 1291 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq1_lo (Nat.le_self_pow (by omega : f1 ≠ 0) q1))
      have hq2_big : 10 ^ 9 ≤ q2 := by
        have : 9 * (1811863515 * 1291) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (1811863515 * 1291) * (10 ^ 9) ^ 2 := by norm_num
          _ ≤ B2 * q2 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq2_big 2)
          _ ≤ B2 * q2 ^ f2 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq20 hf2_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf2_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_1155_G_mul_q2 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq2 (by omega) hq2_B2 hP2 hc2 h3654_P2 hhi2_big hB2_big hgap_small hPsm D0_cov_mod12
      h1155_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H2_R1.H1
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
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
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  have hnorm : 3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1 * (1217 ^ ep5 * (1289 ^ ep6 * (q1 ^ f1 * q2 ^ f2)))))) =
      3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 1217 ^ ep5 * 1289 ^ ep6 * q1 ^ f1 * q2 ^ f2 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_1217_1289 ep5 ep6 q1 f1 q2 f2 hp5b hp6b hf1_pos hf2_pos hq1_p hq2_p hq1_lo hq2_lo hbound hweird hdef

end E470_R2_1217_1289

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H2_R1.H1 := E470_R2_1217_1289.main_proof

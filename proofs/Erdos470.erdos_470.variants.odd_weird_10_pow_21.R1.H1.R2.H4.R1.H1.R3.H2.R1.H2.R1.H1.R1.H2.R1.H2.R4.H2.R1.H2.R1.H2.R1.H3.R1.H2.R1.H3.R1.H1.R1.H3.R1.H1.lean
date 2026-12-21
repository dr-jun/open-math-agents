import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib


namespace E470_B4_2475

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


private def powMod (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | k + 1, n, m =>
    if n = 0 then 1 % m
    else
      let h := powMod a k (n / 2) m
      let sq := (h * h) % m
      if n % 2 = 0 then sq else (sq * (a % m)) % m

private lemma powMod_eq : ∀ (k a n m : ℕ), n < 2 ^ k → powMod a k n m = a ^ n % m
  | 0, a, n, m, hn => by
    have : n = 0 := by omega
    subst this; simp [powMod]
  | k + 1, a, n, m, hn => by
    unfold powMod
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
      have ih := powMod_eq k a (n / 2) m hdiv
      rw [ih]
      have hsq : ((a ^ (n / 2) % m) * (a ^ (n / 2) % m)) % m = a ^ (2 * (n / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      rw [hsq]
      by_cases he : n % 2 = 0
      · simp only [he, ↓reduceIte]
        have : 2 * (n / 2) = n := by omega
        rw [this]
      · simp only [he, ↓reduceIte]
        have hodd : 2 * (n / 2) + 1 = n := by omega
        rw [← Nat.mul_mod, ← pow_succ, hodd]

private lemma lucas_cert {p a : ℕ} (qs : List (ℕ × ℕ)) (hp_gt : 1 < p) (hfuel : p < 2 ^ 70)
    (hprod : (qs.map fun x => x.1 ^ x.2).prod = p - 1)
    (hprimes : ∀ x ∈ qs, x.1.Prime)
    (hf1 : powMod a 70 (p - 1) p = 1)
    (hqs : ∀ x ∈ qs, 1 < powMod a 70 ((p - 1) / x.1) p ∧ powMod a 70 ((p - 1) / x.1) p < p) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ (fun q hq hd => ?_)
  · have hmod : a ^ (p - 1) % p = 1 := by
      have := powMod_eq 70 a (p - 1) p (by omega); rw [← this]; exact hf1
    have hc : ((a ^ (p - 1) : ℕ) : ZMod p) = ((a ^ (p - 1) % p : ℕ) : ZMod p) := (ZMod.natCast_mod _ _).symm
    have h1 : (a : ZMod p) ^ (p - 1) = ((a ^ (p - 1) % p : ℕ) : ZMod p) := by
      rw [← Nat.cast_pow]; exact (ZMod.natCast_mod _ _).symm
    rw [h1, hmod]; simp
  · rw [← hprod] at hd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hq_eq : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprimes x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst hq_eq
    have ⟨hr1, hr2⟩ := hqs x hx
    have hmod : a ^ ((p - 1) / x.1) % p = powMod a 70 ((p - 1) / x.1) p :=
      (powMod_eq 70 a ((p - 1) / x.1) p (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).symm
    have h1 : (a : ZMod p) ^ ((p - 1) / x.1) = ((powMod a 70 ((p - 1) / x.1) p : ℕ) : ZMod p) := by
      rw [← hmod, ← Nat.cast_pow]; exact (ZMod.natCast_mod _ _).symm
    rw [h1]; exact zmod_ne_one_nat hr1 hr2

private lemma e_ne30_of_gcd {M sM g Pmax q1 q2 : ℕ}
    (hg1 : g ∣ sM) (hg2 : g ∣ 2 * M) (hng : ¬ g ∣ 30)
    (he30 : sM * ((q1 + 1) * (q2 + 1)) = 2 * M * (q1 * q2) + 30) : False :=
  hng ((Nat.dvd_add_right (dvd_mul_of_dvd_left hg2 _)).mp (he30 ▸ dvd_mul_of_dvd_left hg1 _))

private lemma e_ne30_of_fac {M sM d0 s0 M_g Pmax q_d q1_ub d_lo d_hi C q1 q2 : ℕ}
    (ps : List ℕ)
    (hM : 2 * M = 30 * M_g) (hsM : sM = 30 * s0) (hds : d0 + s0 = M_g)
    (hs0_gt : 1 < s0) (hqd_l : d0 * (q_d - 1) ≤ s0) (hqd_u : s0 ≤ d0 * q_d)
    (hqd_pos : 0 < q_d) (hdlo_eq : d0 * q_d - s0 = d_lo) (hdlo_pos : 0 < d_lo)
    (hdhi_eq : d0 * q1_ub - s0 = d_hi) (hPub : Pmax < (q1_ub + 1) * (q1_ub + 1))
    (hC_add : C + d0 = s0 * (s0 + d0)) (hprod : ps.prod = C)
    (hpr : ∀ x ∈ ps, x.Prime)
    (hchk : (subprods ps).all (fun x => decide (x < d_lo) || decide (d_hi < x) || decide ((x + s0) % d0 ≠ 0)) = true)
    (hq2_lo : q1 + 2 ≤ q2) (hP : q1 * q2 ≤ Pmax)
    (he30 : sM * ((q1 + 1) * (q2 + 1)) = 2 * M * (q1 * q2) + 30) : False := by
  have hred : s0 * (q1 + 1) = (d0 * q1 - s0) * q2 + 1 := by
    have h1 : 30 * (s0 * ((q1 + 1) * (q2 + 1))) = 30 * (M_g * (q1 * q2) + 1) := by
      calc 30 * (s0 * ((q1 + 1) * (q2 + 1))) = sM * ((q1 + 1) * (q2 + 1)) := by rw [hsM]; ring
        _ = 2 * M * (q1 * q2) + 30 := he30
        _ = 30 * (M_g * (q1 * q2) + 1) := by rw [hM]; ring
    have h2 : s0 * ((q1 + 1) * (q2 + 1)) = M_g * (q1 * q2) + 1 :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 30) h1
    have hstep : s0 * (q1 + 1) + s0 * q1 * q2 + s0 * q2 = d0 * q1 * q2 + s0 * q1 * q2 + 1 := by
      have := congrArg (· * (q1 * q2)) hds; linarith
    by_cases hle : d0 * q1 ≤ s0
    · exfalso
      have hlt : (d0 * q1) * q2 ≤ s0 * q2 := Nat.mul_le_mul_right q2 hle
      have hle1 : s0 * (q1 + 1) ≤ 1 := by linarith
      have := le_trans (Nat.le_mul_of_pos_right s0 (Nat.succ_pos q1)) hle1; omega
    · have hsub : (d0 * q1 - s0) * q2 = d0 * q1 * q2 - s0 * q2 := Nat.sub_mul _ _ _
      have hge : s0 * q2 ≤ d0 * q1 * q2 := Nat.mul_le_mul_right q2 (Nat.le_of_lt (Nat.lt_of_not_ge hle))
      have hadd_eq : s0 * (q1 + 1) + s0 * q2 = d0 * q1 * q2 + 1 := by linarith
      rw [hsub]; zify [hge] at hadd_eq ⊢; linarith
  have hqd : q_d ≤ q1 := by
    by_contra hlt
    have hq_le : q1 ≤ q_d - 1 := by omega
    have hle : d0 * q1 ≤ s0 := le_trans (Nat.mul_le_mul_left d0 hq_le) hqd_l
    have h1 : s0 * (q1 + 1) = 1 := by rw [Nat.sub_eq_zero_of_le hle, zero_mul, zero_add] at hred; exact hred
    have := le_trans (Nat.le_mul_of_pos_right s0 (Nat.succ_pos q1)) (le_of_eq h1); omega
  have hq1_le : q1 ≤ q1_ub := by
    by_contra hgt
    have h1 : q1_ub + 1 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have h2 : (q1_ub + 1) * (q1_ub + 1) ≤ q1 * q2 := Nat.mul_le_mul h1 (le_trans h1 (le_trans (Nat.le_add_right q1 2) hq2_lo))
    exact not_lt_of_ge (le_trans (Nat.succ_le_of_lt hPub) h2) (Nat.lt_succ_of_le hP)
  set dv := d0 * q1 - s0
  have hdv_lo : d_lo ≤ dv := hdlo_eq ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_left d0 hqd) s0
  have hdv_hi : dv ≤ d_hi := hdhi_eq ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_left d0 hq1_le) s0
  have hdv_eq : dv + s0 = d0 * q1 := Nat.sub_add_cancel (le_trans hqd_u (Nat.mul_le_mul_left d0 hqd))
  have hC_dvd : dv ∣ ps.prod := by
    rw [hprod]
    have hmul : d0 * (s0 * (q1 + 1)) = d0 * (dv * q2 + 1) := congrArg (d0 * ·) hred
    have hlhs : d0 * (s0 * (q1 + 1)) = dv * s0 + s0 * (s0 + d0) := by
      calc d0 * (s0 * (q1 + 1)) = s0 * (d0 * q1) + s0 * d0 := by ring
        _ = s0 * (dv + s0) + s0 * d0 := by rw [hdv_eq.symm]
        _ = dv * s0 + s0 * (s0 + d0) := by ring
    have hrhs : d0 * (dv * q2 + 1) = dv * (d0 * q2) + d0 := by ring
    have heq_C : dv * s0 + C = dv * (d0 * q2) := by linarith
    exact ⟨d0 * q2 - s0, by rw [Nat.mul_sub_left_distrib]; exact Nat.eq_sub_of_add_eq' heq_C⟩
  have hmem := dvd_subprods_mem ps dv hpr hC_dvd
  have hok := List.all_eq_true.mp hchk dv hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with (h1 | h2) | h3
  · omega
  · omega
  · exact h3 (by rw [hdv_eq]; exact Nat.mul_mod_right d0 q1)

private lemma pr_2 : Nat.Prime 2 := by norm_num
private lemma pr_3 : Nat.Prime 3 := by norm_num
private lemma pr_5 : Nat.Prime 5 := by norm_num
private lemma pr_7 : Nat.Prime 7 := by norm_num
private lemma pr_11 : Nat.Prime 11 := by norm_num
private lemma pr_13 : Nat.Prime 13 := by norm_num
private lemma pr_17 : Nat.Prime 17 := by norm_num
private lemma pr_19 : Nat.Prime 19 := by norm_num
private lemma pr_23 : Nat.Prime 23 := by norm_num
private lemma pr_29 : Nat.Prime 29 := by norm_num
private lemma pr_31 : Nat.Prime 31 := by norm_num
private lemma pr_37 : Nat.Prime 37 := by norm_num
private lemma pr_41 : Nat.Prime 41 := by norm_num
private lemma pr_43 : Nat.Prime 43 := by norm_num
private lemma pr_47 : Nat.Prime 47 := by norm_num
private lemma pr_53 : Nat.Prime 53 := by norm_num
private lemma pr_59 : Nat.Prime 59 := by norm_num
private lemma pr_61 : Nat.Prime 61 := by norm_num
private lemma pr_67 : Nat.Prime 67 := by norm_num
private lemma pr_71 : Nat.Prime 71 := by norm_num
private lemma pr_73 : Nat.Prime 73 := by norm_num
private lemma pr_79 : Nat.Prime 79 := by norm_num
private lemma pr_83 : Nat.Prime 83 := by norm_num
private lemma pr_89 : Nat.Prime 89 := by norm_num
private lemma pr_101 : Nat.Prime 101 := by norm_num
private lemma pr_107 : Nat.Prime 107 := by norm_num
private lemma pr_127 : Nat.Prime 127 := by norm_num
private lemma pr_131 : Nat.Prime 131 := by norm_num
private lemma pr_137 : Nat.Prime 137 := by norm_num
private lemma pr_139 : Nat.Prime 139 := by norm_num
private lemma pr_149 : Nat.Prime 149 := by norm_num
private lemma pr_151 : Nat.Prime 151 := by norm_num
private lemma pr_157 : Nat.Prime 157 := by norm_num
private lemma pr_163 : Nat.Prime 163 := by norm_num
private lemma pr_167 : Nat.Prime 167 := by norm_num
private lemma pr_179 : Nat.Prime 179 := by norm_num
private lemma pr_181 : Nat.Prime 181 := by norm_num
private lemma pr_191 : Nat.Prime 191 := by norm_num
private lemma pr_193 : Nat.Prime 193 := by norm_num
private lemma pr_199 : Nat.Prime 199 := by norm_num
private lemma pr_211 : Nat.Prime 211 := by norm_num
private lemma pr_223 : Nat.Prime 223 := by norm_num
private lemma pr_229 : Nat.Prime 229 := by norm_num
private lemma pr_239 : Nat.Prime 239 := by norm_num
private lemma pr_251 : Nat.Prime 251 := by norm_num
private lemma pr_271 : Nat.Prime 271 := by norm_num
private lemma pr_293 : Nat.Prime 293 := by norm_num
private lemma pr_307 : Nat.Prime 307 := by norm_num
private lemma pr_311 : Nat.Prime 311 := by norm_num
private lemma pr_313 : Nat.Prime 313 := by norm_num
private lemma pr_331 : Nat.Prime 331 := by norm_num
private lemma pr_347 : Nat.Prime 347 := by norm_num
private lemma pr_349 : Nat.Prime 349 := by norm_num
private lemma pr_353 : Nat.Prime 353 := by norm_num
private lemma pr_367 : Nat.Prime 367 := by norm_num
private lemma pr_379 : Nat.Prime 379 := by norm_num
private lemma pr_389 : Nat.Prime 389 := by norm_num
private lemma pr_397 : Nat.Prime 397 := by norm_num
private lemma pr_409 : Nat.Prime 409 := by norm_num
private lemma pr_419 : Nat.Prime 419 := by norm_num
private lemma pr_433 : Nat.Prime 433 := by norm_num
private lemma pr_439 : Nat.Prime 439 := by norm_num
private lemma pr_457 : Nat.Prime 457 := by norm_num
private lemma pr_461 : Nat.Prime 461 := by norm_num
private lemma pr_463 : Nat.Prime 463 := by norm_num
private lemma pr_467 : Nat.Prime 467 := by norm_num
private lemma pr_487 : Nat.Prime 487 := by norm_num
private lemma pr_499 : Nat.Prime 499 := by norm_num
private lemma pr_503 : Nat.Prime 503 := by norm_num
private lemma pr_577 : Nat.Prime 577 := by norm_num
private lemma pr_587 : Nat.Prime 587 := by norm_num
private lemma pr_613 : Nat.Prime 613 := by norm_num
private lemma pr_619 : Nat.Prime 619 := by norm_num
private lemma pr_647 : Nat.Prime 647 := by norm_num
private lemma pr_701 : Nat.Prime 701 := by norm_num
private lemma pr_719 : Nat.Prime 719 := by norm_num
private lemma pr_751 : Nat.Prime 751 := by norm_num
private lemma pr_769 : Nat.Prime 769 := by norm_num
private lemma pr_773 : Nat.Prime 773 := by norm_num
private lemma pr_853 : Nat.Prime 853 := by norm_num
private lemma pr_863 : Nat.Prime 863 := by norm_num
private lemma pr_937 : Nat.Prime 937 := by norm_num
private lemma pr_947 : Nat.Prime 947 := by norm_num
private lemma pr_953 : Nat.Prime 953 := by norm_num
private lemma pr_991 : Nat.Prime 991 := by norm_num
private lemma pr_1019 : Nat.Prime 1019 := by norm_num
private lemma pr_1049 : Nat.Prime 1049 := by norm_num
private lemma pr_1063 : Nat.Prime 1063 := by norm_num
private lemma pr_1087 : Nat.Prime 1087 := by norm_num
private lemma pr_1109 : Nat.Prime 1109 := by norm_num
private lemma pr_1117 : Nat.Prime 1117 := by norm_num
private lemma pr_1171 : Nat.Prime 1171 := by norm_num
private lemma pr_1289 : Nat.Prime 1289 := by norm_num
private lemma pr_1399 : Nat.Prime 1399 := by norm_num
private lemma pr_1459 : Nat.Prime 1459 := by norm_num
private lemma pr_1487 : Nat.Prime 1487 := by norm_num
private lemma pr_1523 : Nat.Prime 1523 := by norm_num
private lemma pr_1549 : Nat.Prime 1549 := by norm_num
private lemma pr_1553 : Nat.Prime 1553 := by norm_num
private lemma pr_1559 : Nat.Prime 1559 := by norm_num
private lemma pr_1933 : Nat.Prime 1933 := by norm_num
private lemma pr_2027 : Nat.Prime 2027 := by norm_num
private lemma pr_2089 : Nat.Prime 2089 := by norm_num
private lemma pr_2111 : Nat.Prime 2111 := by norm_num
private lemma pr_2243 : Nat.Prime 2243 := by norm_num
private lemma pr_2341 : Nat.Prime 2341 := by norm_num
private lemma pr_2411 : Nat.Prime 2411 := by norm_num
private lemma pr_2441 : Nat.Prime 2441 := by norm_num
private lemma pr_2447 : Nat.Prime 2447 := by norm_num
private lemma pr_2543 : Nat.Prime 2543 := by norm_num
private lemma pr_2609 : Nat.Prime 2609 := by norm_num
private lemma pr_2659 : Nat.Prime 2659 := by norm_num
private lemma pr_2707 : Nat.Prime 2707 := by norm_num
private lemma pr_2927 : Nat.Prime 2927 := by norm_num
private lemma pr_3037 : Nat.Prime 3037 := by norm_num
private lemma pr_3049 : Nat.Prime 3049 := by norm_num
private lemma pr_3067 : Nat.Prime 3067 := by norm_num
private lemma pr_3191 : Nat.Prime 3191 := by norm_num
private lemma pr_3253 : Nat.Prime 3253 := by norm_num
private lemma pr_3299 : Nat.Prime 3299 := by norm_num
private lemma pr_3331 : Nat.Prime 3331 := by norm_num
private lemma pr_3607 : Nat.Prime 3607 := by norm_num
private lemma pr_3943 : Nat.Prime 3943 := by norm_num
private lemma pr_4049 : Nat.Prime 4049 := by norm_num
private lemma pr_4261 : Nat.Prime 4261 := by norm_num
private lemma pr_4493 : Nat.Prime 4493 := by norm_num
private lemma pr_4603 : Nat.Prime 4603 := by norm_num
private lemma pr_4751 : Nat.Prime 4751 := by norm_num
private lemma pr_4813 : Nat.Prime 4813 := by norm_num
private lemma pr_5003 : Nat.Prime 5003 := by norm_num
private lemma pr_5059 : Nat.Prime 5059 := by norm_num
private lemma pr_5431 : Nat.Prime 5431 := by norm_num
private lemma pr_5639 : Nat.Prime 5639 := by norm_num
private lemma pr_5651 : Nat.Prime 5651 := by norm_num
private lemma pr_5813 : Nat.Prime 5813 := by norm_num
private lemma pr_6203 : Nat.Prime 6203 := by norm_num
private lemma pr_6257 : Nat.Prime 6257 := by norm_num
private lemma pr_6581 : Nat.Prime 6581 := by norm_num
private lemma pr_6619 : Nat.Prime 6619 := by norm_num
private lemma pr_6763 : Nat.Prime 6763 := by norm_num
private lemma pr_6781 : Nat.Prime 6781 := by norm_num
private lemma pr_6869 : Nat.Prime 6869 := by norm_num
private lemma pr_6883 : Nat.Prime 6883 := by norm_num
private lemma pr_7193 : Nat.Prime 7193 := by norm_num
private lemma pr_8017 : Nat.Prime 8017 := by norm_num
private lemma pr_8209 : Nat.Prime 8209 := by norm_num
private lemma pr_8221 : Nat.Prime 8221 := by norm_num
private lemma pr_8447 : Nat.Prime 8447 := by norm_num
private lemma pr_8537 : Nat.Prime 8537 := by norm_num
private lemma pr_8539 : Nat.Prime 8539 := by norm_num
private lemma pr_8599 : Nat.Prime 8599 := by norm_num
private lemma pr_8647 : Nat.Prime 8647 := by norm_num
private lemma pr_9221 : Nat.Prime 9221 := by norm_num
private lemma pr_9859 : Nat.Prime 9859 := by norm_num
private lemma pr_9931 : Nat.Prime 9931 := by norm_num
private lemma pr_9941 : Nat.Prime 9941 := by norm_num
private lemma pr_10613 : Nat.Prime 10613 := by norm_num
private lemma pr_10957 : Nat.Prime 10957 := by norm_num
private lemma pr_11897 : Nat.Prime 11897 := by norm_num
private lemma pr_12269 : Nat.Prime 12269 := by norm_num
private lemma pr_12391 : Nat.Prime 12391 := by norm_num
private lemma pr_12491 : Nat.Prime 12491 := by norm_num
private lemma pr_12653 : Nat.Prime 12653 := by norm_num
private lemma pr_13007 : Nat.Prime 13007 := by norm_num
private lemma pr_13127 : Nat.Prime 13127 := by norm_num
private lemma pr_13523 : Nat.Prime 13523 := by norm_num
private lemma pr_13841 : Nat.Prime 13841 := by norm_num
private lemma pr_14341 : Nat.Prime 14341 := by norm_num
private lemma pr_14669 : Nat.Prime 14669 := by norm_num
private lemma pr_16747 : Nat.Prime 16747 := by norm_num
private lemma pr_17573 : Nat.Prime 17573 := by norm_num
private lemma pr_17579 : Nat.Prime 17579 := by norm_num
private lemma pr_18169 : Nat.Prime 18169 := by norm_num
private lemma pr_18223 : Nat.Prime 18223 := by norm_num
private lemma pr_18341 : Nat.Prime 18341 := by norm_num
private lemma pr_19081 : Nat.Prime 19081 := by norm_num
private lemma pr_20759 : Nat.Prime 20759 := by norm_num
private lemma pr_20939 : Nat.Prime 20939 := by norm_num
private lemma pr_21269 : Nat.Prime 21269 := by norm_num
private lemma pr_21277 : Nat.Prime 21277 := by norm_num
private lemma pr_23753 : Nat.Prime 23753 := by norm_num
private lemma pr_23911 : Nat.Prime 23911 := by norm_num
private lemma pr_27611 : Nat.Prime 27611 := by norm_num
private lemma pr_29531 : Nat.Prime 29531 := by norm_num
private lemma pr_29863 : Nat.Prime 29863 := by norm_num
private lemma pr_30971 : Nat.Prime 30971 := by norm_num
private lemma pr_31223 : Nat.Prime 31223 := by norm_num
private lemma pr_31873 : Nat.Prime 31873 := by norm_num
private lemma pr_34513 : Nat.Prime 34513 := by norm_num
private lemma pr_35897 : Nat.Prime 35897 := by norm_num
private lemma pr_36013 : Nat.Prime 36013 := by norm_num
private lemma pr_36389 : Nat.Prime 36389 := by norm_num
private lemma pr_37699 : Nat.Prime 37699 := by norm_num
private lemma pr_39857 : Nat.Prime 39857 := by norm_num
private lemma pr_42169 : Nat.Prime 42169 := by norm_num
private lemma pr_42337 : Nat.Prime 42337 := by norm_num
private lemma pr_42457 : Nat.Prime 42457 := by norm_num
private lemma pr_42899 : Nat.Prime 42899 := by norm_num
private lemma pr_45377 : Nat.Prime 45377 := by norm_num
private lemma pr_46049 : Nat.Prime 46049 := by norm_num
private lemma pr_46831 : Nat.Prime 46831 := by norm_num
private lemma pr_49031 : Nat.Prime 49031 := by norm_num
private lemma pr_51241 : Nat.Prime 51241 := by norm_num
private lemma pr_53327 : Nat.Prime 53327 := by norm_num
private lemma pr_54767 : Nat.Prime 54767 := by norm_num
private lemma pr_55547 : Nat.Prime 55547 := by norm_num
private lemma pr_57331 : Nat.Prime 57331 := by norm_num
private lemma pr_57559 : Nat.Prime 57559 := by norm_num
private lemma pr_57773 : Nat.Prime 57773 := by norm_num
private lemma pr_58099 : Nat.Prime 58099 := by norm_num
private lemma pr_58321 : Nat.Prime 58321 := by norm_num
private lemma pr_61637 : Nat.Prime 61637 := by norm_num
private lemma pr_61837 : Nat.Prime 61837 := by norm_num
private lemma pr_62743 : Nat.Prime 62743 := by norm_num
private lemma pr_64189 : Nat.Prime 64189 := by norm_num
private lemma pr_65957 : Nat.Prime 65957 := by norm_num
private lemma pr_69427 : Nat.Prime 69427 := by norm_num
private lemma pr_71387 : Nat.Prime 71387 := by norm_num
private lemma pr_72211 : Nat.Prime 72211 := by norm_num
private lemma pr_72937 : Nat.Prime 72937 := by norm_num
private lemma pr_78781 : Nat.Prime 78781 := by norm_num
private lemma pr_89977 : Nat.Prime 89977 := by norm_num
private lemma pr_90533 : Nat.Prime 90533 := by norm_num
private lemma pr_92567 : Nat.Prime 92567 := by norm_num
private lemma pr_92927 : Nat.Prime 92927 := by norm_num
private lemma pr_93487 : Nat.Prime 93487 := by norm_num
private lemma pr_93923 : Nat.Prime 93923 := by norm_num
private lemma pr_97771 : Nat.Prime 97771 := by norm_num
private lemma pr_119633 : Nat.Prime 119633 := by norm_num
private lemma pr_133103 : Nat.Prime 133103 := by norm_num
private lemma pr_141023 : Nat.Prime 141023 := by norm_num
private lemma pr_157037 : Nat.Prime 157037 := by norm_num
private lemma pr_166393 : Nat.Prime 166393 := by norm_num
private lemma pr_170363 : Nat.Prime 170363 := by norm_num
private lemma pr_175543 : Nat.Prime 175543 := by norm_num
private lemma pr_180287 : Nat.Prime 180287 := by norm_num
private lemma pr_185923 : Nat.Prime 185923 := by norm_num
private lemma pr_203617 : Nat.Prime 203617 := by norm_num
private lemma pr_219017 : Nat.Prime 219017 := by norm_num
private lemma pr_224327 : Nat.Prime 224327 := by norm_num
private lemma pr_255917 : Nat.Prime 255917 := by norm_num
private lemma pr_257293 : Nat.Prime 257293 := by norm_num
private lemma pr_259993 : Nat.Prime 259993 := by norm_num
private lemma pr_263723 : Nat.Prime 263723 := by norm_num
private lemma pr_270329 : Nat.Prime 270329 := by norm_num
private lemma pr_271939 : Nat.Prime 271939 := by norm_num
private lemma pr_273323 : Nat.Prime 273323 := by norm_num
private lemma pr_289417 : Nat.Prime 289417 := by norm_num
private lemma pr_293269 : Nat.Prime 293269 := by norm_num
private lemma pr_293431 : Nat.Prime 293431 := by norm_num
private lemma pr_301493 : Nat.Prime 301493 := by norm_num
private lemma pr_336803 : Nat.Prime 336803 := by norm_num
private lemma pr_338279 : Nat.Prime 338279 := by norm_num
private lemma pr_359267 : Nat.Prime 359267 := by norm_num
private lemma pr_364571 : Nat.Prime 364571 := by norm_num
private lemma pr_380929 : Nat.Prime 380929 := by norm_num
private lemma pr_386689 : Nat.Prime 386689 := by norm_num
private lemma pr_394727 : Nat.Prime 394727 := by norm_num
private lemma pr_410617 : Nat.Prime 410617 := by norm_num
private lemma pr_431729 : Nat.Prime 431729 := by norm_num
private lemma pr_445141 : Nat.Prime 445141 := by norm_num
private lemma pr_476233 : Nat.Prime 476233 := by norm_num
private lemma pr_479431 : Nat.Prime 479431 := by norm_num
private lemma pr_492719 : Nat.Prime 492719 := by norm_num
private lemma pr_512717 : Nat.Prime 512717 := by norm_num
private lemma pr_538579 : Nat.Prime 538579 := by norm_num
private lemma pr_602621 : Nat.Prime 602621 := by norm_num
private lemma pr_623923 : Nat.Prime 623923 := by norm_num
private lemma pr_641579 : Nat.Prime 641579 := by norm_num
private lemma pr_714809 : Nat.Prime 714809 := by norm_num
private lemma pr_758819 : Nat.Prime 758819 := by norm_num
private lemma pr_954713 : Nat.Prime 954713 := by norm_num
private lemma pr_376105003 : Nat.Prime 376105003 := lucas_cert (a := 2) [(2, 1), (3, 1), (7, 1), (13, 1), (29, 1), (23753, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_13 | exact pr_29 | exact pr_23753) (by decide +kernel) (by decide +kernel)
private lemma pr_1504420013 : Nat.Prime 1504420013 := lucas_cert (a := 2) [(2, 2), (376105003, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_376105003) (by decide +kernel) (by decide +kernel)
private lemma pr_3008840027 : Nat.Prime 3008840027 := lucas_cert (a := 2) [(2, 1), (1504420013, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_1504420013) (by decide +kernel) (by decide +kernel)
private lemma pr_649639703 : Nat.Prime 649639703 := lucas_cert (a := 5) [(2, 1), (73, 1), (149, 1), (29863, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_73 | exact pr_149 | exact pr_29863) (by decide +kernel) (by decide +kernel)
private lemma pr_116935146541 : Nat.Prime 116935146541 := lucas_cert (a := 2) [(2, 2), (3, 2), (5, 1), (649639703, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_649639703) (by decide +kernel) (by decide +kernel)
private lemma pr_5575621 : Nat.Prime 5575621 := lucas_cert (a := 2) [(2, 2), (3, 1), (5, 1), (92927, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_92927) (by decide +kernel) (by decide +kernel)
private lemma pr_61023227 : Nat.Prime 61023227 := lucas_cert (a := 2) [(2, 1), (11, 1), (769, 1), (3607, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_11 | exact pr_769 | exact pr_3607) (by decide +kernel) (by decide +kernel)
private lemma pr_1370947817783 : Nat.Prime 1370947817783 := lucas_cert (a := 5) [(2, 1), (47, 1), (239, 1), (61023227, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_47 | exact pr_239 | exact pr_61023227) (by decide +kernel) (by decide +kernel)
private lemma pr_2995997 : Nat.Prime 2995997 := lucas_cert (a := 2) [(2, 2), (19, 1), (79, 1), (499, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_19 | exact pr_79 | exact pr_499) (by decide +kernel) (by decide +kernel)
private lemma pr_5590530403 : Nat.Prime 5590530403 := lucas_cert (a := 2) [(2, 1), (3, 1), (311, 1), (2995997, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_311 | exact pr_2995997) (by decide +kernel) (by decide +kernel)
private lemma pr_40251818901601 : Nat.Prime 40251818901601 := lucas_cert (a := 7) [(2, 5), (3, 2), (5, 2), (5590530403, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_5590530403) (by decide +kernel) (by decide +kernel)
private lemma pr_341206788497 : Nat.Prime 341206788497 := lucas_cert (a := 5) [(2, 4), (7, 1), (3191, 1), (954713, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_3191 | exact pr_954713) (by decide +kernel) (by decide +kernel)
private lemma pr_6676052023732303 : Nat.Prime 6676052023732303 := lucas_cert (a := 3) [(2, 1), (3, 2), (1087, 1), (341206788497, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_1087 | exact pr_341206788497) (by decide +kernel) (by decide +kernel)
private lemma pr_1063151 : Nat.Prime 1063151 := lucas_cert (a := 11) [(2, 1), (5, 2), (11, 1), (1933, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_1933) (by decide +kernel) (by decide +kernel)
private lemma pr_2077909 : Nat.Prime 2077909 := lucas_cert (a := 2) [(2, 2), (3, 1), (7, 1), (29, 1), (853, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_29 | exact pr_853) (by decide +kernel) (by decide +kernel)
private lemma pr_33064459 : Nat.Prime 33064459 := lucas_cert (a := 2) [(2, 1), (3, 1), (7, 1), (37, 1), (21277, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_37 | exact pr_21277) (by decide +kernel) (by decide +kernel)
private lemma pr_1508813 : Nat.Prime 1508813 := lucas_cert (a := 2) [(2, 2), (29, 1), (13007, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_29 | exact pr_13007) (by decide +kernel) (by decide +kernel)
private lemma pr_18105757 : Nat.Prime 18105757 := lucas_cert (a := 6) [(2, 2), (3, 1), (1508813, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_1508813) (by decide +kernel) (by decide +kernel)
private lemma pr_103201433 : Nat.Prime 103201433 := lucas_cert (a := 3) [(2, 3), (1399, 1), (9221, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_1399 | exact pr_9221) (by decide +kernel) (by decide +kernel)
private lemma pr_3632974871879 : Nat.Prime 3632974871879 := lucas_cert (a := 11) [(2, 1), (11, 2), (29, 1), (1087, 1), (476233, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_11 | exact pr_29 | exact pr_1087 | exact pr_476233) (by decide +kernel) (by decide +kernel)
private lemma pr_104367313 : Nat.Prime 104367313 := lucas_cert (a := 11) [(2, 4), (3, 3), (7, 1), (34513, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_34513) (by decide +kernel) (by decide +kernel)
private lemma pr_384963242536334161541 : Nat.Prime 384963242536334161541 := lucas_cert (a := 2) [(2, 2), (5, 1), (47, 1), (9941, 1), (394727, 1), (104367313, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_47 | exact pr_9941 | exact pr_394727 | exact pr_104367313) (by decide +kernel) (by decide +kernel)
private lemma pr_213670316803 : Nat.Prime 213670316803 := lucas_cert (a := 11) [(2, 1), (3, 1), (23, 1), (67, 1), (613, 1), (37699, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_23 | exact pr_67 | exact pr_613 | exact pr_37699) (by decide +kernel) (by decide +kernel)
private lemma pr_854681267213 : Nat.Prime 854681267213 := lucas_cert (a := 2) [(2, 2), (213670316803, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_213670316803) (by decide +kernel) (by decide +kernel)
private lemma pr_451112807 : Nat.Prime 451112807 := lucas_cert (a := 5) [(2, 1), (29, 1), (31, 1), (37, 1), (6781, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_29 | exact pr_31 | exact pr_37 | exact pr_6781) (by decide +kernel) (by decide +kernel)
private lemma pr_43138351 : Nat.Prime 43138351 := lucas_cert (a := 3) [(2, 1), (3, 2), (5, 2), (17, 1), (5639, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_17 | exact pr_5639) (by decide +kernel) (by decide +kernel)
private lemma pr_19756154879 : Nat.Prime 19756154879 := lucas_cert (a := 13) [(2, 1), (18341, 1), (538579, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_18341 | exact pr_538579) (by decide +kernel) (by decide +kernel)
private lemma pr_390329558159944354283 : Nat.Prime 390329558159944354283 := lucas_cert (a := 2) [(2, 1), (229, 1), (43138351, 1), (19756154879, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_229 | exact pr_43138351 | exact pr_19756154879) (by decide +kernel) (by decide +kernel)
private lemma pr_8075773 : Nat.Prime 8075773 := lucas_cert (a := 2) [(2, 2), (3, 2), (224327, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_224327) (by decide +kernel) (by decide +kernel)
private lemma pr_19816710143 : Nat.Prime 19816710143 := lucas_cert (a := 5) [(2, 1), (199, 1), (2341, 1), (21269, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_199 | exact pr_2341 | exact pr_21269) (by decide +kernel) (by decide +kernel)
private lemma pr_392726510178967232707 : Nat.Prime 392726510178967232707 := lucas_cert (a := 2) [(2, 1), (3, 1), (409, 1), (8075773, 1), (19816710143, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_409 | exact pr_8075773 | exact pr_19816710143) (by decide +kernel) (by decide +kernel)
private lemma pr_258801619 : Nat.Prime 258801619 := lucas_cert (a := 2) [(2, 1), (3, 1), (151, 1), (331, 1), (863, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_151 | exact pr_331 | exact pr_863) (by decide +kernel) (by decide +kernel)
private lemma pr_8760879424331443 : Nat.Prime 8760879424331443 := lucas_cert (a := 3) [(2, 1), (3, 2), (1289, 1), (1459, 1), (258801619, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_1289 | exact pr_1459 | exact pr_258801619) (by decide +kernel) (by decide +kernel)
private lemma pr_170826571 : Nat.Prime 170826571 := lucas_cert (a := 2) [(2, 1), (3, 7), (5, 1), (73, 1), (107, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_73 | exact pr_107) (by decide +kernel) (by decide +kernel)
private lemma pr_202941966349 : Nat.Prime 202941966349 := lucas_cert (a := 2) [(2, 2), (3, 3), (11, 1), (170826571, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_170826571) (by decide +kernel) (by decide +kernel)
private lemma pr_12988285846337 : Nat.Prime 12988285846337 := lucas_cert (a := 3) [(2, 6), (202941966349, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_202941966349) (by decide +kernel) (by decide +kernel)
private lemma pr_1517639 : Nat.Prime 1517639 := lucas_cert (a := 7) [(2, 1), (758819, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_758819) (by decide +kernel) (by decide +kernel)
private lemma pr_404821327378456122107 : Nat.Prime 404821327378456122107 := lucas_cert (a := 2) [(2, 1), (7, 1), (23, 1), (347, 1), (367, 1), (947, 1), (6869, 1), (1517639, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_23 | exact pr_347 | exact pr_367 | exact pr_947 | exact pr_6869 | exact pr_1517639) (by decide +kernel) (by decide +kernel)
private lemma pr_3666599 : Nat.Prime 3666599 := lucas_cert (a := 19) [(2, 1), (13, 1), (141023, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_13 | exact pr_141023) (by decide +kernel) (by decide +kernel)
private lemma pr_2876591 : Nat.Prime 2876591 := lucas_cert (a := 7) [(2, 1), (5, 1), (307, 1), (937, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_307 | exact pr_937) (by decide +kernel) (by decide +kernel)
private lemma pr_20164902911 : Nat.Prime 20164902911 := lucas_cert (a := 23) [(2, 1), (5, 1), (701, 1), (2876591, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_701 | exact pr_2876591) (by decide +kernel) (by decide +kernel)
private lemma pr_406651370667133289501 : Nat.Prime 406651370667133289501 := lucas_cert (a := 2) [(2, 2), (5, 3), (11, 1), (3666599, 1), (20164902911, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_3666599 | exact pr_20164902911) (by decide +kernel) (by decide +kernel)
private lemma pr_20102711 : Nat.Prime 20102711 := lucas_cert (a := 13) [(2, 1), (5, 1), (41, 1), (49031, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_41 | exact pr_49031) (by decide +kernel) (by decide +kernel)
private lemma pr_40205423 : Nat.Prime 40205423 := lucas_cert (a := 5) [(2, 1), (20102711, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_20102711) (by decide +kernel) (by decide +kernel)
private lemma pr_28526452017510961 : Nat.Prime 28526452017510961 := lucas_cert (a := 13) [(2, 4), (3, 2), (5, 1), (137, 1), (7193, 1), (40205423, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_137 | exact pr_7193 | exact pr_40205423) (by decide +kernel) (by decide +kernel)
private lemma pr_2398063189 : Nat.Prime 2398063189 := lucas_cert (a := 6) [(2, 2), (3, 1), (19, 1), (293, 1), (35897, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_19 | exact pr_293 | exact pr_35897) (by decide +kernel) (by decide +kernel)
private lemma pr_12799573 : Nat.Prime 12799573 := lucas_cert (a := 2) [(2, 2), (3, 1), (17, 1), (62743, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_17 | exact pr_62743) (by decide +kernel) (by decide +kernel)
private lemma pr_11825257 : Nat.Prime 11825257 := lucas_cert (a := 7) [(2, 3), (3, 1), (492719, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_492719) (by decide +kernel) (by decide +kernel)
private lemma pr_32393990773231 : Nat.Prime 32393990773231 := lucas_cert (a := 3) [(2, 1), (3, 1), (5, 1), (127, 1), (719, 1), (11825257, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_127 | exact pr_719 | exact pr_11825257) (by decide +kernel) (by decide +kernel)
private lemma pr_986211673 : Nat.Prime 986211673 := lucas_cert (a := 7) [(2, 3), (3, 1), (101, 1), (139, 1), (2927, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_101 | exact pr_139 | exact pr_2927) (by decide +kernel) (by decide +kernel)
private lemma pr_1023332680371721 : Nat.Prime 1023332680371721 := lucas_cert (a := 7) [(2, 3), (3, 1), (5, 1), (8647, 1), (986211673, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_8647 | exact pr_986211673) (by decide +kernel) (by decide +kernel)
private lemma pr_1094468176893857 : Nat.Prime 1094468176893857 := lucas_cert (a := 3) [(2, 5), (5003, 1), (10957, 1), (623923, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5003 | exact pr_10957 | exact pr_623923) (by decide +kernel) (by decide +kernel)
private lemma pr_8755745415150857 : Nat.Prime 8755745415150857 := lucas_cert (a := 3) [(2, 3), (1094468176893857, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_1094468176893857) (by decide +kernel) (by decide +kernel)
private lemma pr_159111593 : Nat.Prime 159111593 := lucas_cert (a := 3) [(2, 3), (31, 1), (641579, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_31 | exact pr_641579) (by decide +kernel) (by decide +kernel)
private lemma pr_13181517820503013 : Nat.Prime 13181517820503013 := lucas_cert (a := 2) [(2, 2), (3, 1), (19, 1), (587, 1), (619, 1), (159111593, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_19 | exact pr_587 | exact pr_619 | exact pr_159111593) (by decide +kernel) (by decide +kernel)
private lemma pr_24676153 : Nat.Prime 24676153 := lucas_cert (a := 5) [(2, 3), (3, 1), (43, 1), (23911, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_43 | exact pr_23911) (by decide +kernel) (by decide +kernel)
private lemma pr_26964718133833 : Nat.Prime 26964718133833 := lucas_cert (a := 5) [(2, 3), (3, 3), (5059, 1), (24676153, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5059 | exact pr_24676153) (by decide +kernel) (by decide +kernel)
private lemma pr_6229583 : Nat.Prime 6229583 := lucas_cert (a := 5) [(2, 1), (17, 1), (43, 1), (4261, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_17 | exact pr_43 | exact pr_4261) (by decide +kernel) (by decide +kernel)
private lemma pr_87214163 : Nat.Prime 87214163 := lucas_cert (a := 2) [(2, 1), (7, 1), (6229583, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_6229583) (by decide +kernel) (by decide +kernel)
private lemma pr_430817503288614437591 : Nat.Prime 430817503288614437591 := lucas_cert (a := 7) [(2, 1), (5, 1), (7, 1), (17, 1), (42457, 1), (97771, 1), (87214163, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_17 | exact pr_42457 | exact pr_97771 | exact pr_87214163) (by decide +kernel) (by decide +kernel)
private lemma pr_22873889 : Nat.Prime 22873889 := lucas_cert (a := 3) [(2, 5), (714809, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_714809) (by decide +kernel) (by decide +kernel)
private lemma pr_13014611 : Nat.Prime 13014611 := lucas_cert (a := 6) [(2, 1), (5, 1), (7, 1), (185923, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_185923) (by decide +kernel) (by decide +kernel)
private lemma pr_27015260421157 : Nat.Prime 27015260421157 := lucas_cert (a := 5) [(2, 2), (3, 1), (7, 1), (2707, 1), (3299, 1), (36013, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_2707 | exact pr_3299 | exact pr_36013) (by decide +kernel) (by decide +kernel)
private lemma pr_155105581769 : Nat.Prime 155105581769 := lucas_cert (a := 3) [(2, 3), (19, 1), (5813, 1), (175543, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_19 | exact pr_5813 | exact pr_175543) (by decide +kernel) (by decide +kernel)
private lemma pr_898371529606049 : Nat.Prime 898371529606049 := lucas_cert (a := 3) [(2, 5), (181, 1), (155105581769, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_181 | exact pr_155105581769) (by decide +kernel) (by decide +kernel)
private lemma pr_10263107 : Nat.Prime 10263107 := lucas_cert (a := 2) [(2, 1), (7, 1), (23, 1), (31873, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_23 | exact pr_31873) (by decide +kernel) (by decide +kernel)
private lemma pr_143683499 : Nat.Prime 143683499 := lucas_cert (a := 2) [(2, 1), (7, 1), (10263107, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_10263107) (by decide +kernel) (by decide +kernel)
private lemma pr_3885379 : Nat.Prime 3885379 := lucas_cert (a := 2) [(2, 1), (3, 1), (7, 1), (79, 1), (1171, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_79 | exact pr_1171) (by decide +kernel) (by decide +kernel)
private lemma pr_114963166002079 : Nat.Prime 114963166002079 := lucas_cert (a := 3) [(2, 1), (3, 3), (223, 1), (577, 1), (1559, 1), (10613, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_223 | exact pr_577 | exact pr_1559 | exact pr_10613) (by decide +kernel) (by decide +kernel)
private lemma pr_21179203583 : Nat.Prime 21179203583 := lucas_cert (a := 5) [(2, 1), (71, 1), (8209, 1), (18169, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_71 | exact pr_8209 | exact pr_18169) (by decide +kernel) (by decide +kernel)
private lemma pr_448597687071582511807 : Nat.Prime 448597687071582511807 := lucas_cert (a := 3) [(2, 1), (3, 1), (7, 1), (12653, 1), (39857, 1), (21179203583, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_12653 | exact pr_39857 | exact pr_21179203583) (by decide +kernel) (by decide +kernel)
private lemma pr_158293561 : Nat.Prime 158293561 := lucas_cert (a := 11) [(2, 3), (3, 1), (5, 1), (19, 1), (69427, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_19 | exact pr_69427) (by decide +kernel) (by decide +kernel)
private lemma pr_449881457336984186411 : Nat.Prime 449881457336984186411 := lucas_cert (a := 2) [(2, 1), (5, 1), (13, 1), (19, 1), (67, 1), (2089, 1), (8221, 1), (158293561, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_13 | exact pr_19 | exact pr_67 | exact pr_2089 | exact pr_8221 | exact pr_158293561) (by decide +kernel) (by decide +kernel)
private lemma pr_5003825159 : Nat.Prime 5003825159 := lucas_cert (a := 7) [(2, 1), (42899, 1), (58321, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_42899 | exact pr_58321) (by decide +kernel) (by decide +kernel)
private lemma pr_1487165237 : Nat.Prime 1487165237 := lucas_cert (a := 2) [(2, 2), (17, 1), (467, 1), (46831, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_17 | exact pr_467 | exact pr_46831) (by decide +kernel) (by decide +kernel)
private lemma pr_443930720566397 : Nat.Prime 443930720566397 := lucas_cert (a := 2) [(2, 2), (7, 2), (1523, 1), (1487165237, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_1523 | exact pr_1487165237) (by decide +kernel) (by decide +kernel)
private lemma pr_11689147 : Nat.Prime 11689147 := lucas_cert (a := 5) [(2, 1), (3, 2), (7, 2), (29, 1), (457, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_29 | exact pr_457) (by decide +kernel) (by decide +kernel)
private lemma pr_128403617 : Nat.Prime 128403617 := lucas_cert (a := 3) [(2, 5), (11, 1), (37, 1), (9859, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_11 | exact pr_37 | exact pr_9859) (by decide +kernel) (by decide +kernel)
private lemma pr_135083587900022911 : Nat.Prime 135083587900022911 := lucas_cert (a := 6) [(2, 1), (3, 2), (5, 1), (11689147, 1), (128403617, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_11689147 | exact pr_128403617) (by decide +kernel) (by decide +kernel)
private lemma pr_1435597 : Nat.Prime 1435597 := lucas_cert (a := 2) [(2, 2), (3, 1), (119633, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_119633) (by decide +kernel) (by decide +kernel)
private lemma pr_1808959 : Nat.Prime 1808959 := lucas_cert (a := 15) [(2, 1), (3, 1), (301493, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_301493) (by decide +kernel) (by decide +kernel)
private lemma pr_72358361 : Nat.Prime 72358361 := lucas_cert (a := 6) [(2, 3), (5, 1), (1808959, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_1808959) (by decide +kernel) (by decide +kernel)
private lemma pr_258753498937 : Nat.Prime 258753498937 := lucas_cert (a := 5) [(2, 3), (3, 1), (149, 1), (72358361, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_149 | exact pr_72358361) (by decide +kernel) (by decide +kernel)
private lemma pr_1552520993623 : Nat.Prime 1552520993623 := lucas_cert (a := 3) [(2, 1), (3, 1), (258753498937, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_258753498937) (by decide +kernel) (by decide +kernel)
private lemma pr_326029408660831 : Nat.Prime 326029408660831 := lucas_cert (a := 3) [(2, 1), (3, 1), (5, 1), (7, 1), (1552520993623, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7 | exact pr_1552520993623) (by decide +kernel) (by decide +kernel)
private lemma pr_991826881 : Nat.Prime 991826881 := lucas_cert (a := 21) [(2, 6), (3, 1), (5, 1), (11, 1), (93923, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_11 | exact pr_93923) (by decide +kernel) (by decide +kernel)
private lemma pr_3943059340413313 : Nat.Prime 3943059340413313 := lucas_cert (a := 10) [(2, 7), (3, 2), (7, 1), (17, 1), (29, 1), (991826881, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_17 | exact pr_29 | exact pr_991826881) (by decide +kernel) (by decide +kernel)
private lemma pr_1206576158166473779 : Nat.Prime 1206576158166473779 := lucas_cert (a := 2) [(2, 1), (3, 2), (17, 1), (3943059340413313, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_17 | exact pr_3943059340413313) (by decide +kernel) (by decide +kernel)
private lemma pr_1155377 : Nat.Prime 1155377 := lucas_cert (a := 3) [(2, 4), (72211, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_72211) (by decide +kernel) (by decide +kernel)
private lemma pr_1002511 : Nat.Prime 1002511 := lucas_cert (a := 3) [(2, 1), (3, 3), (5, 1), (47, 1), (79, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_47 | exact pr_79) (by decide +kernel) (by decide +kernel)
private lemma pr_1501761479 : Nat.Prime 1501761479 := lucas_cert (a := 11) [(2, 1), (7, 1), (107, 1), (1002511, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_107 | exact pr_1002511) (by decide +kernel) (by decide +kernel)
private lemma pr_6834318510709700473 : Nat.Prime 6834318510709700473 := lucas_cert (a := 5) [(2, 3), (3, 1), (7, 1), (11, 1), (397, 1), (6203, 1), (1501761479, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_11 | exact pr_397 | exact pr_6203 | exact pr_1501761479) (by decide +kernel) (by decide +kernel)
private lemma pr_7544323 : Nat.Prime 7544323 := lucas_cert (a := 2) [(2, 1), (3, 2), (23, 1), (18223, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_23 | exact pr_18223) (by decide +kernel) (by decide +kernel)
private lemma pr_30177293 : Nat.Prime 30177293 := lucas_cert (a := 2) [(2, 2), (7544323, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_7544323) (by decide +kernel) (by decide +kernel)
private lemma pr_60354587 : Nat.Prime 60354587 := lucas_cert (a := 2) [(2, 1), (30177293, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_30177293) (by decide +kernel) (by decide +kernel)
private lemma pr_596960339 : Nat.Prime 596960339 := lucas_cert (a := 2) [(2, 1), (13, 1), (17, 1), (239, 1), (5651, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_13 | exact pr_17 | exact pr_239 | exact pr_5651) (by decide +kernel) (by decide +kernel)
private lemma pr_487908709040347855207 : Nat.Prime 487908709040347855207 := lucas_cert (a := 3) [(2, 1), (3, 1), (37, 1), (61, 1), (60354587, 1), (596960339, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_37 | exact pr_61 | exact pr_60354587 | exact pr_596960339) (by decide +kernel) (by decide +kernel)
private lemma pr_18770079101 : Nat.Prime 18770079101 := lucas_cert (a := 2) [(2, 2), (5, 2), (17, 1), (19, 1), (107, 1), (5431, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_17 | exact pr_19 | exact pr_107 | exact pr_5431) (by decide +kernel) (by decide +kernel)
private lemma pr_11766789061 : Nat.Prime 11766789061 := lucas_cert (a := 6) [(2, 2), (3, 1), (5, 1), (13, 1), (2411, 1), (6257, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_13 | exact pr_2411 | exact pr_6257) (by decide +kernel) (by decide +kernel)
private lemma pr_8966293264483 : Nat.Prime 8966293264483 := lucas_cert (a := 2) [(2, 1), (3, 1), (127, 1), (11766789061, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_127 | exact pr_11766789061) (by decide +kernel) (by decide +kernel)
private lemma pr_55918229 : Nat.Prime 55918229 := lucas_cert (a := 2) [(2, 2), (953, 1), (14669, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_953 | exact pr_14669) (by decide +kernel) (by decide +kernel)
private lemma pr_220698791 : Nat.Prime 220698791 := lucas_cert (a := 11) [(2, 1), (5, 1), (13, 2), (43, 1), (3037, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_13 | exact pr_43 | exact pr_3037) (by decide +kernel) (by decide +kernel)
private lemma pr_19456805414561 : Nat.Prime 19456805414561 := lucas_cert (a := 3) [(2, 5), (5, 1), (19, 1), (29, 1), (220698791, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_19 | exact pr_29 | exact pr_220698791) (by decide +kernel) (by decide +kernel)
private lemma pr_17429523031196231167 : Nat.Prime 17429523031196231167 := lucas_cert (a := 3) [(2, 1), (3, 3), (53, 1), (313, 1), (19456805414561, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_53 | exact pr_313 | exact pr_19456805414561) (by decide +kernel) (by decide +kernel)
private lemma pr_6553441 : Nat.Prime 6553441 := lucas_cert (a := 14) [(2, 5), (3, 3), (5, 1), (37, 1), (41, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_37 | exact pr_41) (by decide +kernel) (by decide +kernel)
private lemma pr_47334323 : Nat.Prime 47334323 := lucas_cert (a := 2) [(2, 1), (7, 1), (23, 1), (29, 1), (37, 1), (137, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_23 | exact pr_29 | exact pr_37 | exact pr_137) (by decide +kernel) (by decide +kernel)
private lemma pr_1861216158332659 : Nat.Prime 1861216158332659 := lucas_cert (a := 2) [(2, 1), (3, 1), (6553441, 1), (47334323, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_6553441 | exact pr_47334323) (by decide +kernel) (by decide +kernel)
private lemma pr_16301347 : Nat.Prime 16301347 := lucas_cert (a := 3) [(2, 1), (3, 1), (59, 1), (46049, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_59 | exact pr_46049) (by decide +kernel) (by decide +kernel)
private lemma pr_193257829 : Nat.Prime 193257829 := lucas_cert (a := 2) [(2, 2), (3, 2), (2111, 1), (2543, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_2111 | exact pr_2543) (by decide +kernel) (by decide +kernel)
private lemma pr_31636693122959 : Nat.Prime 31636693122959 := lucas_cert (a := 11) [(2, 1), (7, 1), (11, 1), (1063, 1), (193257829, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_11 | exact pr_1063 | exact pr_193257829) (by decide +kernel) (by decide +kernel)
private lemma pr_1972283 : Nat.Prime 1972283 := lucas_cert (a := 2) [(2, 1), (13, 1), (31, 1), (2447, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_13 | exact pr_31 | exact pr_2447) (by decide +kernel) (by decide +kernel)
private lemma pr_1548194922766717 : Nat.Prime 1548194922766717 := lucas_cert (a := 2) [(2, 2), (3, 1), (7, 1), (163, 1), (57331, 1), (1972283, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_163 | exact pr_57331 | exact pr_1972283) (by decide +kernel) (by decide +kernel)
private lemma pr_3814752289697190689 : Nat.Prime 3814752289697190689 := lucas_cert (a := 3) [(2, 5), (7, 1), (11, 1), (1548194922766717, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_11 | exact pr_1548194922766717) (by decide +kernel) (by decide +kernel)
private lemma pr_9228907 : Nat.Prime 9228907 := lucas_cert (a := 2) [(2, 1), (3, 2), (512717, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_512717) (by decide +kernel) (by decide +kernel)
private lemma pr_2836117 : Nat.Prime 2836117 := lucas_cert (a := 2) [(2, 2), (3, 2), (78781, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_78781) (by decide +kernel) (by decide +kernel)
private lemma pr_82199497 : Nat.Prime 82199497 := lucas_cert (a := 5) [(2, 3), (3, 1), (37, 1), (92567, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_37 | exact pr_92567) (by decide +kernel) (by decide +kernel)
private lemma pr_537261066069481313431 : Nat.Prime 537261066069481313431 := lucas_cert (a := 6) [(2, 1), (3, 1), (5, 1), (13, 1), (47, 1), (89, 1), (193, 1), (20759, 1), (82199497, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_13 | exact pr_47 | exact pr_89 | exact pr_193 | exact pr_20759 | exact pr_82199497) (by decide +kernel) (by decide +kernel)
private lemma pr_1187227 : Nat.Prime 1187227 := lucas_cert (a := 5) [(2, 1), (3, 2), (65957, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_65957) (by decide +kernel) (by decide +kernel)
private lemma pr_1127303 : Nat.Prime 1127303 := lucas_cert (a := 5) [(2, 1), (11, 1), (51241, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_11 | exact pr_51241) (by decide +kernel) (by decide +kernel)
private lemma pr_1010143 : Nat.Prime 1010143 := lucas_cert (a := 3) [(2, 1), (3, 2), (7, 1), (8017, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_8017) (by decide +kernel) (by decide +kernel)
private lemma pr_4040573 : Nat.Prime 4040573 := lucas_cert (a := 2) [(2, 2), (1010143, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_1010143) (by decide +kernel) (by decide +kernel)
private lemma pr_761258870995517 : Nat.Prime 761258870995517 := lucas_cert (a := 2) [(2, 2), (41, 1), (83, 1), (13841, 1), (4040573, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_41 | exact pr_83 | exact pr_13841 | exact pr_4040573) (by decide +kernel) (by decide +kernel)
private lemma pr_2888651 : Nat.Prime 2888651 := lucas_cert (a := 2) [(2, 1), (5, 2), (57773, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_57773) (by decide +kernel) (by decide +kernel)
private lemma pr_547133417617507738763 : Nat.Prime 547133417617507738763 := lucas_cert (a := 2) [(2, 1), (461, 1), (2659, 1), (4049, 1), (19081, 1), (2888651, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_461 | exact pr_2659 | exact pr_4049 | exact pr_19081 | exact pr_2888651) (by decide +kernel) (by decide +kernel)
private lemma pr_9234139 : Nat.Prime 9234139 := lucas_cert (a := 2) [(2, 1), (3, 1), (991, 1), (1553, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_991 | exact pr_1553) (by decide +kernel) (by decide +kernel)
private lemma pr_157008534234237031 : Nat.Prime 157008534234237031 := lucas_cert (a := 6) [(2, 1), (3, 1), (5, 1), (229, 1), (293, 1), (8447, 1), (9234139, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_229 | exact pr_293 | exact pr_8447 | exact pr_9234139) (by decide +kernel) (by decide +kernel)
private lemma pr_1570085342342370311 : Nat.Prime 1570085342342370311 := lucas_cert (a := 37) [(2, 1), (5, 1), (157008534234237031, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_157008534234237031) (by decide +kernel) (by decide +kernel)
private lemma pr_41320913 : Nat.Prime 41320913 := lucas_cert (a := 3) [(2, 4), (61, 1), (42337, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_61 | exact pr_42337) (by decide +kernel) (by decide +kernel)
private lemma pr_86525991823 : Nat.Prime 86525991823 := lucas_cert (a := 3) [(2, 1), (3, 1), (349, 1), (41320913, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_349 | exact pr_41320913) (by decide +kernel) (by decide +kernel)
private lemma pr_17651302331893 : Nat.Prime 17651302331893 := lucas_cert (a := 6) [(2, 2), (3, 1), (17, 1), (86525991823, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_17 | exact pr_86525991823) (by decide +kernel) (by decide +kernel)
private lemma pr_31642207 : Nat.Prime 31642207 := lucas_cert (a := 3) [(2, 1), (3, 1), (191, 1), (27611, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_191 | exact pr_27611) (by decide +kernel) (by decide +kernel)
private lemma pr_119536873 : Nat.Prime 119536873 := lucas_cert (a := 15) [(2, 3), (3, 1), (7, 3), (13, 1), (1117, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_13 | exact pr_1117) (by decide +kernel) (by decide +kernel)
private lemma pr_359088766493 : Nat.Prime 359088766493 := lucas_cert (a := 2) [(2, 2), (751, 1), (119536873, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_751 | exact pr_119536873) (by decide +kernel) (by decide +kernel)
private lemma pr_1014451 : Nat.Prime 1014451 := lucas_cert (a := 2) [(2, 1), (3, 1), (5, 2), (6763, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_6763) (by decide +kernel) (by decide +kernel)
private lemma pr_6855683 : Nat.Prime 6855683 := lucas_cert (a := 2) [(2, 1), (59, 1), (58099, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_59 | exact pr_58099) (by decide +kernel) (by decide +kernel)
private lemma pr_9371701 : Nat.Prime 9371701 := lucas_cert (a := 2) [(2, 2), (3, 4), (5, 2), (13, 1), (89, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_13 | exact pr_89) (by decide +kernel) (by decide +kernel)
private lemma pr_431098247 : Nat.Prime 431098247 := lucas_cert (a := 5) [(2, 1), (23, 1), (9371701, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_23 | exact pr_9371701) (by decide +kernel) (by decide +kernel)
private lemma pr_129329474101 : Nat.Prime 129329474101 := lucas_cert (a := 6) [(2, 2), (3, 1), (5, 2), (431098247, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_431098247) (by decide +kernel) (by decide +kernel)
private lemma pr_1919773 : Nat.Prime 1919773 := lucas_cert (a := 2) [(2, 2), (3, 2), (53327, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_53327) (by decide +kernel) (by decide +kernel)
private lemma pr_22124513 : Nat.Prime 22124513 := lucas_cert (a := 3) [(2, 5), (19, 1), (36389, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_19 | exact pr_36389) (by decide +kernel) (by decide +kernel)
private lemma pr_575108901764151173957 : Nat.Prime 575108901764151173957 := lucas_cert (a := 2) [(2, 2), (271, 1), (12491, 1), (1919773, 1), (22124513, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_271 | exact pr_12491 | exact pr_1919773 | exact pr_22124513) (by decide +kernel) (by decide +kernel)
private lemma pr_13466137 : Nat.Prime 13466137 := lucas_cert (a := 5) [(2, 3), (3, 1), (19, 1), (29531, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_19 | exact pr_29531) (by decide +kernel) (by decide +kernel)
private lemma pr_48401730965440019 : Nat.Prime 48401730965440019 := lucas_cert (a := 2) [(2, 1), (31223, 1), (57559, 1), (13466137, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_31223 | exact pr_57559 | exact pr_13466137) (by decide +kernel) (by decide +kernel)
private lemma pr_130328111 : Nat.Prime 130328111 := lucas_cert (a := 7) [(2, 1), (5, 1), (11, 1), (179, 1), (6619, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_179 | exact pr_6619) (by decide +kernel) (by decide +kernel)
private lemma pr_354293581 : Nat.Prime 354293581 := lucas_cert (a := 13) [(2, 2), (3, 1), (5, 1), (29, 1), (203617, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_29 | exact pr_203617) (by decide +kernel) (by decide +kernel)
private lemma pr_2176074008850649 : Nat.Prime 2176074008850649 := lucas_cert (a := 13) [(2, 3), (3, 1), (255917, 1), (354293581, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_255917 | exact pr_354293581) (by decide +kernel) (by decide +kernel)
private lemma pr_11497789 : Nat.Prime 11497789 := lucas_cert (a := 2) [(2, 2), (3, 6), (3943, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_3943) (by decide +kernel) (by decide +kernel)
private lemma pr_45991157 : Nat.Prime 45991157 := lucas_cert (a := 2) [(2, 2), (11497789, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_11497789) (by decide +kernel) (by decide +kernel)
private lemma pr_428640617 : Nat.Prime 428640617 := lucas_cert (a := 3) [(2, 3), (3049, 1), (17573, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3049 | exact pr_17573) (by decide +kernel) (by decide +kernel)
private lemma pr_5324747 : Nat.Prime 5324747 := lucas_cert (a := 2) [(2, 1), (7, 1), (31, 1), (12269, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_31 | exact pr_12269) (by decide +kernel) (by decide +kernel)
private lemma pr_4217032271 : Nat.Prime 4217032271 := lucas_cert (a := 7) [(2, 1), (5, 1), (11, 1), (149, 1), (257293, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_149 | exact pr_257293) (by decide +kernel) (by decide +kernel)
private lemma pr_3557206529334547 : Nat.Prime 3557206529334547 := lucas_cert (a := 2) [(2, 1), (3, 1), (11, 1), (1063, 1), (133103, 1), (380929, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_1063 | exact pr_133103 | exact pr_380929) (by decide +kernel) (by decide +kernel)
private lemma pr_73095387163 : Nat.Prime 73095387163 := lucas_cert (a := 3) [(2, 1), (3, 1), (7, 1), (419, 1), (863, 1), (4813, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_419 | exact pr_863 | exact pr_4813) (by decide +kernel) (by decide +kernel)
private lemma pr_267421309 : Nat.Prime 267421309 := lucas_cert (a := 14) [(2, 2), (3, 1), (7, 1), (11, 1), (289417, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_11 | exact pr_289417) (by decide +kernel) (by decide +kernel)
private lemma pr_49390041559211 : Nat.Prime 49390041559211 := lucas_cert (a := 2) [(2, 1), (5, 1), (11, 1), (23, 1), (73, 1), (267421309, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_23 | exact pr_73 | exact pr_267421309) (by decide +kernel) (by decide +kernel)
private lemma pr_1662851 : Nat.Prime 1662851 := lucas_cert (a := 2) [(2, 1), (5, 2), (7, 1), (4751, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_4751) (by decide +kernel) (by decide +kernel)
private lemma pr_139495619 : Nat.Prime 139495619 := lucas_cert (a := 2) [(2, 1), (3331, 1), (20939, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3331 | exact pr_20939) (by decide +kernel) (by decide +kernel)
private lemma pr_685393481 : Nat.Prime 685393481 := lucas_cert (a := 3) [(2, 3), (5, 1), (47, 1), (364571, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_47 | exact pr_364571) (by decide +kernel) (by decide +kernel)
private lemma pr_5687395105339 : Nat.Prime 5687395105339 := lucas_cert (a := 2) [(2, 1), (3, 2), (461, 1), (685393481, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_461 | exact pr_685393481) (by decide +kernel) (by decide +kernel)
private lemma pr_2767173449 : Nat.Prime 2767173449 := lucas_cert (a := 6) [(2, 3), (13, 1), (79, 1), (336803, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_13 | exact pr_79 | exact pr_336803) (by decide +kernel) (by decide +kernel)
private lemma pr_2502460102521763 : Nat.Prime 2502460102521763 := lucas_cert (a := 3) [(2, 1), (3, 3), (16747, 1), (2767173449, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_16747 | exact pr_2767173449) (by decide +kernel) (by decide +kernel)
private lemma pr_4103005180831 : Nat.Prime 4103005180831 := lucas_cert (a := 3) [(2, 1), (3, 1), (5, 1), (29, 1), (13127, 1), (359267, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_29 | exact pr_13127 | exact pr_359267) (by decide +kernel) (by decide +kernel)
private lemma pr_24618031084987 : Nat.Prime 24618031084987 := lucas_cert (a := 3) [(2, 1), (3, 1), (4103005180831, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_4103005180831) (by decide +kernel) (by decide +kernel)
private lemma pr_154918189 : Nat.Prime 154918189 := lucas_cert (a := 2) [(2, 2), (3, 2), (59, 1), (72937, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_59 | exact pr_72937) (by decide +kernel) (by decide +kernel)
private lemma pr_3293861 : Nat.Prime 3293861 := lucas_cert (a := 3) [(2, 2), (5, 1), (157, 1), (1049, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_157 | exact pr_1049) (by decide +kernel) (by decide +kernel)
private lemma pr_9716677 : Nat.Prime 9716677 := lucas_cert (a := 2) [(2, 2), (3, 1), (19, 2), (2243, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_19 | exact pr_2243) (by decide +kernel) (by decide +kernel)
private lemma pr_14978519440511797 : Nat.Prime 14978519440511797 := lucas_cert (a := 5) [(2, 2), (3, 2), (13, 1), (3293861, 1), (9716677, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_13 | exact pr_3293861 | exact pr_9716677) (by decide +kernel) (by decide +kernel)
private lemma pr_160809101 : Nat.Prime 160809101 := lucas_cert (a := 7) [(2, 2), (5, 2), (23, 1), (139, 1), (503, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_23 | exact pr_139 | exact pr_503) (by decide +kernel) (by decide +kernel)
private lemma pr_321618203 : Nat.Prime 321618203 := lucas_cert (a := 2) [(2, 1), (160809101, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_160809101) (by decide +kernel) (by decide +kernel)
private lemma pr_45026548421 : Nat.Prime 45026548421 := lucas_cert (a := 2) [(2, 2), (5, 1), (7, 1), (321618203, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_321618203) (by decide +kernel) (by decide +kernel)
private lemma pr_9863875909491629 : Nat.Prime 9863875909491629 := lucas_cert (a := 2) [(2, 2), (54767, 1), (45026548421, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_54767 | exact pr_45026548421) (by decide +kernel) (by decide +kernel)
private lemma pr_7698547 : Nat.Prime 7698547 := lucas_cert (a := 3) [(2, 1), (3, 2), (211, 1), (2027, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_211 | exact pr_2027) (by decide +kernel) (by decide +kernel)
private lemma pr_3125610083 : Nat.Prime 3125610083 := lucas_cert (a := 2) [(2, 1), (7, 1), (29, 1), (7698547, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_29 | exact pr_7698547) (by decide +kernel) (by decide +kernel)
private lemma pr_66106653255451 : Nat.Prime 66106653255451 := lucas_cert (a := 2) [(2, 1), (3, 2), (5, 2), (47, 1), (3125610083, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_47 | exact pr_3125610083) (by decide +kernel) (by decide +kernel)
private lemma pr_38067569 : Nat.Prime 38067569 := lucas_cert (a := 6) [(2, 4), (7, 1), (11, 2), (53, 2)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_11 | exact pr_53) (by decide +kernel) (by decide +kernel)
private lemma pr_3535715808721 : Nat.Prime 3535715808721 := lucas_cert (a := 7) [(2, 4), (3, 3), (5, 1), (43, 1), (38067569, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_43 | exact pr_38067569) (by decide +kernel) (by decide +kernel)
private lemma pr_1449212124246946039 : Nat.Prime 1449212124246946039 := lucas_cert (a := 7) [(2, 1), (3, 2), (7, 1), (3253, 1), (3535715808721, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_3253 | exact pr_3535715808721) (by decide +kernel) (by decide +kernel)
private lemma pr_3039173 : Nat.Prime 3039173 := lucas_cert (a := 2) [(2, 2), (89, 1), (8537, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_89 | exact pr_8537) (by decide +kernel) (by decide +kernel)
private lemma pr_452903638807 : Nat.Prime 452903638807 := lucas_cert (a := 3) [(2, 1), (3, 2), (17, 1), (487, 1), (3039173, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_17 | exact pr_487 | exact pr_3039173) (by decide +kernel) (by decide +kernel)
private lemma pr_26105365740835481 : Nat.Prime 26105365740835481 := lucas_cert (a := 3) [(2, 3), (5, 1), (11, 1), (131, 1), (452903638807, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_131 | exact pr_452903638807) (by decide +kernel) (by decide +kernel)
private lemma pr_52210731481670963 : Nat.Prime 52210731481670963 := lucas_cert (a := 2) [(2, 1), (26105365740835481, 1)] (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_2 | exact pr_26105365740835481) (by decide +kernel) (by decide +kernel)
private lemma pr_rng_0 {p : ℕ} (hp : p.Prime) (hlo : 2475 ≤ p) (hhi : p ≤ 2585) : p = 2477 ∨ p = 2503 ∨ p = 2521 ∨ p = 2531 ∨ p = 2539 ∨ p = 2543 ∨ p = 2549 ∨ p = 2551 ∨ p = 2557 ∨ p = 2579 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma pr_rng_1 {p : ℕ} (hp : p.Prime) (hlo : 2586 ≤ p) (hhi : p ≤ 2695) : p = 2591 ∨ p = 2593 ∨ p = 2609 ∨ p = 2617 ∨ p = 2621 ∨ p = 2633 ∨ p = 2647 ∨ p = 2657 ∨ p = 2659 ∨ p = 2663 ∨ p = 2671 ∨ p = 2677 ∨ p = 2683 ∨ p = 2687 ∨ p = 2689 ∨ p = 2693 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma pr_rng_2 {p : ℕ} (hp : p.Prime) (hlo : 2696 ≤ p) (hhi : p ≤ 2805) : p = 2699 ∨ p = 2707 ∨ p = 2711 ∨ p = 2713 ∨ p = 2719 ∨ p = 2729 ∨ p = 2731 ∨ p = 2741 ∨ p = 2749 ∨ p = 2753 ∨ p = 2767 ∨ p = 2777 ∨ p = 2789 ∨ p = 2791 ∨ p = 2797 ∨ p = 2801 ∨ p = 2803 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma pr_rng_3 {p : ℕ} (hp : p.Prime) (hlo : 2806 ≤ p) (hhi : p ≤ 2915) : p = 2819 ∨ p = 2833 ∨ p = 2837 ∨ p = 2843 ∨ p = 2851 ∨ p = 2857 ∨ p = 2861 ∨ p = 2879 ∨ p = 2887 ∨ p = 2897 ∨ p = 2903 ∨ p = 2909 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma pr_rng_4 {p : ℕ} (hp : p.Prime) (hlo : 2916 ≤ p) (hhi : p ≤ 3025) : p = 2917 ∨ p = 2927 ∨ p = 2939 ∨ p = 2953 ∨ p = 2957 ∨ p = 2963 ∨ p = 2969 ∨ p = 2971 ∨ p = 2999 ∨ p = 3001 ∨ p = 3011 ∨ p = 3019 ∨ p = 3023 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma pr_rng_5 {p : ℕ} (hp : p.Prime) (hlo : 3026 ≤ p) (hhi : p ≤ 3135) : p = 3037 ∨ p = 3041 ∨ p = 3049 ∨ p = 3061 ∨ p = 3067 ∨ p = 3079 ∨ p = 3083 ∨ p = 3089 ∨ p = 3109 ∨ p = 3119 ∨ p = 3121 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma pr_rng_6 {p : ℕ} (hp : p.Prime) (hlo : 3136 ≤ p) (hhi : p ≤ 3245) : p = 3137 ∨ p = 3163 ∨ p = 3167 ∨ p = 3169 ∨ p = 3181 ∨ p = 3187 ∨ p = 3191 ∨ p = 3203 ∨ p = 3209 ∨ p = 3217 ∨ p = 3221 ∨ p = 3229 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma pr_rng_7 {p : ℕ} (hp : p.Prime) (hlo : 3246 ≤ p) (hhi : p ≤ 3360) : p = 3251 ∨ p = 3253 ∨ p = 3257 ∨ p = 3259 ∨ p = 3271 ∨ p = 3299 ∨ p = 3301 ∨ p = 3307 ∨ p = 3313 ∨ p = 3319 ∨ p = 3323 ∨ p = 3329 ∨ p = 3331 ∨ p = 3343 ∨ p = 3347 ∨ p = 3359 := by
  interval_cases p
  all_goals first | (simp; done) | exact absurd hp (by norm_num)
private lemma e_ne30_2475_3360 {p q1 q2 : ℕ} (hp : p.Prime) (_hq1 : q1.Prime)
    (hp_lo : 2475 ≤ p) (hp_hi : p ≤ 3360) (_hq1m : p + 2 ≤ q1) (hq2m : q1 + 2 ≤ q2)
    (hnot : p ≠ 2531 ∧ p ≠ 2687 ∧ p ≠ 2693 ∧ p ≠ 2699 ∧ p ≠ 2903 ∧ p ≠ 2927 ∧ p ≠ 2953 ∧ p ≠ 3011 ∧ p ≠ 3023)
    (hbound : 113591595 * p * q1 * q2 < 10 ^ 21)
    (he30 : (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) = 2 * (113591595 * p) * (q1 * q2) + 30) : False := by
  have hPm : ∀ M Pmax : ℕ, M = 113591595 * p → Pmax = (10 ^ 21 - 1) / M → q1 * q2 ≤ Pmax := fun M Pmax hM hP => by
    subst hM; subst hP
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [show q1 * q2 * (113591595 * p) = 113591595 * p * q1 * q2 by ring]; exact Nat.le_sub_one_of_lt hbound)
  by_cases h_r0 : p ≤ 2585
  · rcases pr_rng_0 hp (by omega) h_r0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_of_fac (M_g := 18757758721) (d0 := 765697) (s0 := 18756993024) (Pmax := 3554084880) (q_d := 24497) (q1_ub := 59616) (d_lo := 286385) (d_hi := 26890799328) (C := 351839149475671396607) [3008840027, 116935146541] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_3008840027 | exact pr_116935146541) (by decide +kernel) hq2m (hPm 281366380815 3554084880 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 18954650819) (d0 := 853187) (s0 := 18953797632) (Pmax := 3517166699) (q_d := 22216) (q1_ub := 59305) (d_lo := 604760) (d_hi := 31644457403) (C := 359262615808548207421) [47, 5575621, 1370947817783] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_47 | exact pr_5575621 | exact pr_1370947817783) (by decide +kernel) hq2m (hPm 284319762285 3517166699 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 3492054045) (by norm_num) (by norm_num) (by norm_num) he30
    · simp at hnot
    · exact e_ne30_of_fac (M_g := 19227270647) (d0 := 974327) (s0 := 19226296320) (Pmax := 3467297459) (q_d := 19733) (q1_ub := 58883) (d_lo := 98371) (d_hi := 38145000421) (C := 369669202884059144713) [149, 61637, 40251818901601] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_149 | exact pr_61637 | exact pr_40251818901601) (by decide +kernel) hq2m (hPm 288409059705 3467297459 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 19257561739) (d0 := 987787) (s0 := 19256573952) (Pmax := 3461843590) (q_d := 19495) (q1_ub := 58837) (d_lo := 333613) (d_hi := 38861849767) (C := 370834661762258234741) [55547, 6676052023732303] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_55547 | exact pr_6676052023732303) (by decide +kernel) hq2m (hPm 288863426085 3461843590 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 19302998377) (d0 := 1007977) (s0 := 19301990400) (Pmax := 3453694880) (q_d := 19150) (q1_ub := 58768) (d_lo := 769150) (d_hi := 39934801936) (C := 372586289364068572823) [127, 433, 3067, 1063151, 2077909] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_127 | exact pr_433 | exact pr_3067 | exact pr_1063151 | exact pr_2077909) (by decide +kernel) hq2m (hPm 289544975655 3453694880 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 19318143923) (d0 := 1014707) (s0 := 19317129216) (Pmax := 3450987161) (q_d := 19038) (q1_ub := 58745) (d_lo := 862650) (d_hi := 40291833499) (C := 373171082373875139661) [73, 8539, 18105757, 33064459] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_73 | exact pr_8539 | exact pr_18105757 | exact pr_33064459) (by decide +kernel) hq2m (hPm 289772158845 3450987161 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 19363580561) (d0 := 1034897) (s0 := 19362545664) (Pmax := 3442889421) (q_d := 18710) (q1_ub := 58676) (d_lo := 377206) (d_hi := 41361070708) (C := 374928212830904202607) [103201433, 3632974871879] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_103201433 | exact pr_3632974871879) (by decide +kernel) hq2m (hPm 290453708415 3442889421 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 1290) (Pmax := 3413520065) (by norm_num) (by norm_num) (by norm_num) he30
  by_cases h_r1 : p ≤ 2695
  · rcases pr_rng_1 hp (by omega) h_r1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_of_fac (M_g := 19621054843) (d0 := 1149307) (s0 := 19619905536) (Pmax := 3397710632) (q_d := 17072) (q1_ub := 58289) (d_lo := 1063568) (d_hi := 47372050187) (C := 384963242536334161541) [384963242536334161541] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_384963242536334161541) (by decide +kernel) hq2m (hPm 294315822645 3397710632 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 19636200389) (d0 := 1156037) (s0 := 19635044352) (Pmax := 3395089953) (q_d := 16985) (q1_ub := 58267) (d_lo := 244093) (d_hi := 47723763527) (C := 385557665542773496891) [451112807, 854681267213] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_451112807 | exact pr_854681267213) (by decide +kernel) hq2m (hPm 294543005835 3395089953 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 19757364757) (d0 := 1209877) (s0 := 19756154880) (Pmax := 3374269164) (q_d := 16330) (q1_ub := 58088) (d_lo := 1136530) (d_hi := 50523180296) (C := 390329558159944354283) [390329558159944354283] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_390329558159944354283) (by decide +kernel) hq2m (hPm 296360471355 3374269164 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 19817946941) (d0 := 1236797) (s0 := 19816710144) (Pmax := 3363954241) (q_d := 16023) (q1_ub := 57999) (d_lo := 488187) (d_hi := 51916279059) (C := 392726510178967232707) [392726510178967232707] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_392726510178967232707) (by decide +kernel) hq2m (hPm 297269204115 3363954241 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 13110) (Pmax := 3358820392) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 19939111309) (d0 := 1290637) (s0 := 19937820672) (Pmax := 3343512438) (q_d := 15449) (q1_ub := 57823) (d_lo := 1230341) (d_hi := 54690682579) (C := 397542425637887889011) [45377, 8760879424331443] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_45377 | exact pr_8760879424331443) (by decide +kernel) hq2m (hPm 299086669635 3343512438 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20045130131) (d0 := 1337747) (s0 := 20043792384) (Pmax := 3325828579) (q_d := 14984) (q1_ub := 57669) (d_lo := 1008664) (d_hi := 57102739359) (C := 401780426656025384557) [71, 293, 1487, 12988285846337] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_71 | exact pr_293 | exact pr_1487 | exact pr_12988285846337) (by decide +kernel) hq2m (hPm 300676951965 3325828579 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20120857861) (d0 := 1371397) (s0 := 20119486464) (Pmax := 3313311347) (q_d := 14671) (q1_ub := 57561) (d_lo := 278923) (d_hi := 58819496253) (C := 404821327378456122107) [404821327378456122107] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_404821327378456122107) (by decide +kernel) hq2m (hPm 301812867915 3313311347 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 570) (Pmax := 3310819198) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 20166294499) (d0 := 1391587) (s0 := 20164902912) (Pmax := 3305846132) (q_d := 14491) (q1_ub := 57496) (d_lo := 584305) (d_hi := 59845783240) (C := 406651370667133289501) [406651370667133289501] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_406651370667133289501) (by decide +kernel) hq2m (hPm 302494417485 3305846132 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20226876683) (d0 := 1418507) (s0 := 20225458176) (Pmax := 3295944683) (q_d := 14259) (q1_ub := 57410) (d_lo := 1033137) (d_hi := 61211028694) (C := 409097848383124691701) [14341, 28526452017510961] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_14341 | exact pr_28526452017510961) (by decide +kernel) hq2m (hPm 303403150245 3295944683 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 3288557433) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 20317749959) (d0 := 1458887) (s0 := 20316291072) (Pmax := 3281203223) (q_d := 13926) (q1_ub := 57281) (d_lo := 169290) (d_hi := 63250215175) (C := 412781322095158607161) [386689, 445141, 2398063189] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_386689 | exact pr_445141 | exact pr_2398063189) (by decide +kernel) hq2m (hPm 304766249385 3281203223 (by norm_num) (by norm_num)) he30
    · simp at hnot
    · exact e_ne30_of_fac (M_g := 20363186597) (d0 := 1479077) (s0 := 20361707520) (Pmax := 3273881833) (q_d := 13767) (q1_ub := 57217) (d_lo := 745539) (d_hi := 64266641189) (C := 414629249663296630363) [12799573, 32393990773231] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_12799573 | exact pr_32393990773231) (by decide +kernel) hq2m (hPm 305447798955 3273881833 (by norm_num) (by norm_num)) he30
    · simp at hnot
  by_cases h_r2 : p ≤ 2805
  · rcases pr_rng_2 hp (by omega) h_r2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hnot
    · exact e_ne30_of_fac (M_g := 20499496511) (d0 := 1539647) (s0 := 20497956864) (Pmax := 3252112393) (q_d := 13314) (q1_ub := 57027) (d_lo := 903294) (d_hi := 67303492605) (C := 420197795216194961857) [410617, 1023332680371721] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_410617 | exact pr_1023332680371721) (by decide +kernel) hq2m (hPm 307492447665 3252112393 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20529787603) (d0 := 1553107) (s0 := 20528234496) (Pmax := 3247313998) (q_d := 13218) (q1_ub := 56985) (d_lo := 733830) (d_hi := 67975567899) (C := 421440294067456199981) [127, 379, 8755745415150857] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_127 | exact pr_379 | exact pr_8755745415150857) (by decide +kernel) hq2m (hPm 307946814045 3247313998 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 690) (Pmax := 3244920106) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 20590369787) (d0 := 1580027) (s0 := 20588789760) (Pmax := 3237759562) (q_d := 13031) (q1_ub := 56901) (d_lo := 542077) (d_hi := 69316326567) (C := 423930794625197401093) [29, 1109, 13181517820503013] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_29 | exact pr_1109 | exact pr_13181517820503013) (by decide +kernel) hq2m (hPm 308855546805 3237759562 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 3225895291) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 20681243063) (d0 := 1620407) (s0 := 20679622656) (Pmax := 3223532863) (q_d := 12762) (q1_ub := 56776) (d_lo := 11478) (d_hi := 71320605176) (C := 427680302599856014921) [101, 157037, 26964718133833] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_101 | exact pr_157037 | exact pr_26964718133833) (by decide +kernel) hq2m (hPm 310218645945 3223532863 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20756970793) (d0 := 1654057) (s0 := 20755316736) (Pmax := 3211772436) (q_d := 12549) (q1_ub := 56672) (d_lo := 1444557) (d_hi := 72983401568) (C := 430817503288614437591) [430817503288614437591] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_430817503288614437591) (by decide +kernel) hq2m (hPm 311354561895 3211772436 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20817552977) (d0 := 1680977) (s0 := 20815872000) (Pmax := 3202425700) (q_d := 12384) (q1_ub := 56589) (d_lo := 1347168) (d_hi := 74308935453) (C := 433335518122449263023) [47, 30971, 13014611, 22873889] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_47 | exact pr_30971 | exact pr_13014611 | exact pr_22873889) (by decide +kernel) hq2m (hPm 312263294655 3202425700 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20847844069) (d0 := 1694437) (s0 := 20846149632) (Pmax := 3197772702) (q_d := 12303) (q1_ub := 56548) (d_lo := 508779) (d_hi := 74970873844) (C := 434597276966976038171) [61, 263723, 27015260421157] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_61 | exact pr_263723 | exact pr_27015260421157) (by decide +kernel) hq2m (hPm 312717661035 3197772702 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 20953862891) (d0 := 1741547) (s0 := 20952121344) (Pmax := 3181593151) (q_d := 12031) (q1_ub := 56405) (d_lo := 430613) (d_hi := 77279837191) (C := 439027877917768903957) [71, 6883, 898371529606049] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_71 | exact pr_6883 | exact pr_898371529606049) (by decide +kernel) hq2m (hPm 314307943365 3181593151 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 21029590621) (d0 := 1775197) (s0 := 21027815424) (Pmax := 3170136207) (q_d := 11846) (q1_ub := 56303) (d_lo := 1168238) (d_hi := 78921101267) (C := 442206350020667763107) [29, 59, 6581, 273323, 143683499] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_29 | exact pr_59 | exact pr_6581 | exact pr_273323 | exact pr_143683499) (by decide +kernel) hq2m (hPm 315443859315 3170136207 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 930) (Pmax := 3156496324) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 21135609443) (d0 := 1822307) (s0 := 21133787136) (Pmax := 3154234414) (q_d := 11598) (q1_ub := 56162) (d_lo := 1329450) (d_hi := 81210618598) (C := 446675470957991702941) [3885379, 114963166002079] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_3885379 | exact pr_114963166002079) (by decide +kernel) hq2m (hPm 317034141645 3154234414 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 21181046081) (d0 := 1842497) (s0 := 21179203584) (Pmax := 3147468090) (q_d := 11495) (q1_ub := 56102) (d_lo := 299431) (d_hi := 82188563110) (C := 448597687071582511807) [448597687071582511807] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_448597687071582511807) (by decide +kernel) hq2m (hPm 317715691215 3147468090 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 21211337173) (d0 := 1855957) (s0 := 21209481216) (Pmax := 3142973312) (q_d := 11428) (q1_ub := 56062) (d_lo := 395380) (d_hi := 82839180118) (C := 449881457336984186411) [449881457336984186411] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_449881457336984186411) (by decide +kernel) hq2m (hPm 318170057595 3142973312 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 21226482719) (d0 := 1862687) (s0 := 21224620032) (Pmax := 3140730734) (q_d := 11395) (q1_ub := 56042) (d_lo := 698333) (d_hi := 83164084822) (C := 450524030326587364321) [127, 9931, 71387, 5003825159] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_127 | exact pr_9931 | exact pr_71387 | exact pr_5003825159) (by decide +kernel) hq2m (hPm 318397240785 3140730734 (by norm_num) (by norm_num)) he30
  by_cases h_r3 : p ≤ 2915
  · rcases pr_rng_3 hp (by omega) h_r3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_of_fac (M_g := 21347647087) (d0 := 1916527) (s0 := 21345730560) (Pmax := 3122904664) (q_d := 11138) (q1_ub := 55882) (d_lo := 547166) (d_hi := 85753631254) (C := 455681122809068962193) [223, 4603, 443930720566397] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_223 | exact pr_4603 | exact pr_443930720566397) (by decide +kernel) hq2m (hPm 320214706305 3122904664 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 3107472025) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_gcd (g := 1290) (Pmax := 3103090676) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 21529393639) (d0 := 1997287) (s0 := 21527396352) (Pmax := 3096541769) (q_d := 10779) (q1_ub := 55646) (d_lo := 1360221) (d_hi := 89613636050) (C := 463471790084978607641) [47, 73, 135083587900022911] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_47 | exact pr_73 | exact pr_135083587900022911) (by decide +kernel) hq2m (hPm 322940904585 3096541769 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 21390) (Pmax := 3087852770) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 21635412461) (d0 := 2044397) (s0 := 21633368064) (Pmax := 3081367955) (q_d := 10582) (q1_ub := 55510) (d_lo := 440990) (d_hi := 91851109406) (C := 468046840985263001107) [1435597, 326029408660831] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_1435597 | exact pr_326029408660831) (by decide +kernel) hq2m (hPm 324531186915 3081367955 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 21665703553) (d0 := 2057857) (s0 := 21663645696) (Pmax := 3077059856) (q_d := 10528) (q1_ub := 55471) (d_lo := 1472800) (d_hi := 92487739951) (C := 469358125526758300031) [389, 1206576158166473779] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_389 | exact pr_1206576158166473779) (by decide +kernel) hq2m (hPm 324985553295 3077059856 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 21802013467) (d0 := 2118427) (s0 := 21799895040) (Pmax := 3057821552) (q_d := 10291) (q1_ub := 55297) (d_lo := 837217) (d_hi := 95342762779) (C := 475281605241264385253) [47, 47, 211, 2609, 338279, 1155377] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_47 | exact pr_211 | exact pr_2609 | exact pr_338279 | exact pr_1155377) (by decide +kernel) hq2m (hPm 327030202005 3057821552 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 570) (Pmax := 3049348198) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_gcd (g := 690) (Pmax := 3038822316) (by norm_num) (by norm_num) (by norm_num) he30
    · simp at hnot
    · exact e_ne30_of_fac (M_g := 22029196657) (d0 := 2219377) (s0 := 22026977280) (Pmax := 3026286782) (q_d := 9925) (q1_ub := 55011) (d_lo := 339445) (d_hi := 100063170867) (C := 485236614260388733583) [71, 6834318510709700473] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_71 | exact pr_6834318510709700473) (by decide +kernel) hq2m (hPm 330437949855 3026286782 (by norm_num) (by norm_num)) he30
  by_cases h_r4 : p ≤ 3025
  · rcases pr_rng_4 hp (by omega) h_r4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_of_fac (M_g := 22089778841) (d0 := 2246297) (s0 := 22087532544) (Pmax := 3017987058) (q_d := 9833) (q1_ub := 54936) (d_lo := 305857) (d_hi := 101315039448) (C := 487908709040347855207) [487908709040347855207] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_487908709040347855207) (by decide +kernel) hq2m (hPm 331346682615 3017987058 (by norm_num) (by norm_num)) he30
    · simp at hnot
    · exact e_ne30_of_fac (M_g := 22256379847) (d0 := 2320327) (s0 := 22254059520) (Pmax := 2995395797) (q_d := 9591) (q1_ub := 54730) (d_lo := 196737) (d_hi := 104737437190) (C := 495294801814864173113) [89977, 293269, 18770079101] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_89977 | exact pr_293269 | exact pr_18770079101) (by decide +kernel) hq2m (hPm 333845697705 2995395797 (by norm_num) (by norm_num)) he30
    · simp at hnot
    · exact e_ne30_of_fac (M_g := 22392689761) (d0 := 2380897) (s0 := 22390308864) (Pmax := 2977162072) (q_d := 9405) (q1_ub := 54563) (d_lo := 2027421) (d_hi := 107518574147) (C := 501379240044517960607) [55918229, 8966293264483] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_55918229 | exact pr_8966293264483) (by decide +kernel) hq2m (hPm 335890346415 2977162072 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 7410) (Pmax := 2971133395) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 22483563037) (d0 := 2421277) (s0 := 22481141760) (Pmax := 2965129083) (q_d := 9285) (q1_ub := 54452) (d_lo := 415185) (d_hi := 109362233444) (C := 505456167904690703843) [29, 17429523031196231167] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_29 | exact pr_17429523031196231167) (by decide +kernel) hq2m (hPm 337253445555 2965129083 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 22498708583) (d0 := 2428007) (s0 := 22496280576) (Pmax := 2963133035) (q_d := 9266) (q1_ub := 54434) (d_lo := 1632286) (d_hi := 109669852462) (C := 506137260880824955801) [271939, 1861216158332659] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_271939 | exact pr_1861216158332659) (by decide +kernel) hq2m (hPm 337480628745 2963133035 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 22710746227) (d0 := 2522227) (s0 := 22708224000) (Pmax := 2935467905) (q_d := 9004) (q1_ub := 54179) (d_lo := 1907908) (d_hi := 113943512633) (C := 515720712529868325773) [16301347, 31636693122959] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_16301347 | exact pr_31636693122959) (by decide +kernel) hq2m (hPm 340661193405 2935467905 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 570) (Pmax := 2933511579) (by norm_num) (by norm_num) (by norm_num) he30
    · simp at hnot
    · exact e_ne30_of_fac (M_g := 22862201687) (d0 := 2589527) (s0 := 22859612160) (Pmax := 2916021281) (q_d := 8828) (q1_ub := 54000) (d_lo := 732196) (d_hi := 116974845840) (C := 522621063688515124393) [137, 3814752289697190689] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_137 | exact pr_3814752289697190689) (by decide +kernel) hq2m (hPm 342933025305 2916021281 (by norm_num) (by norm_num)) he30
    · simp at hnot
  by_cases h_r5 : p ≤ 3135
  · rcases pr_rng_5 hp (by omega) h_r5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_of_gcd (g := 930) (Pmax := 2898738310) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 2894925435) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 23089384877) (d0 := 2690477) (s0 := 23086694400) (Pmax := 2887329698) (q_d := 8581) (q1_ub := 53733) (d_lo := 288737) (d_hi := 121480706241) (C := 533057572539277898323) [2411, 8447, 2836117, 9228907] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2411 | exact pr_8447 | exact pr_2836117 | exact pr_9228907) (by decide +kernel) hq2m (hPm 346340773155 2887329698 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 23180258153) (d0 := 2730857) (s0 := 23177527296) (Pmax := 2876010535) (q_d := 8488) (q1_ub := 53628) (d_lo := 1986920) (d_hi := 123272871900) (C := 537261066069481313431) [537261066069481313431] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_537261066069481313431) (by decide +kernel) hq2m (hPm 347703872295 2876010535 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 2870384170) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 23316568067) (d0 := 2791427) (s0 := 23313776640) (Pmax := 2859197222) (q_d := 8352) (q1_ub := 53471) (d_lo := 221664) (d_hi := 125946616477) (C := 543597259925391763453) [2441, 166393, 1127303, 1187227] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_2441 | exact pr_166393 | exact pr_1127303 | exact pr_1187227) (by decide +kernel) hq2m (hPm 349748521005 2859197222 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 23346859159) (d0 := 2804887) (s0 := 23344054272) (Pmax := 2855487593) (q_d := 8323) (q1_ub := 53436) (d_lo := 1020229) (d_hi := 126537887460) (C := 545010347288433472361) [461, 1553, 761258870995517] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_461 | exact pr_1553 | exact pr_761258870995517) (by decide +kernel) hq2m (hPm 350202887385 2855487593 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 23392295797) (d0 := 2825077) (s0 := 23389470720) (Pmax := 2849941162) (q_d := 8280) (q1_ub := 53384) (d_lo := 2166840) (d_hi := 127424439848) (C := 547133417617507738763) [547133417617507738763] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_547133417617507738763) (by decide +kernel) hq2m (hPm 350884436955 2849941162 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 23543751257) (d0 := 2892377) (s0 := 23540858880) (Pmax := 2831607671) (q_d := 8139) (q1_ub := 53212) (d_lo := 197523) (d_hi := 130368306044) (C := 554240125846856719783) [353, 1570085342342370311] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_353 | exact pr_1570085342342370311) (by decide +kernel) hq2m (hPm 353156268855 2831607671 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 2822529095) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 23634624533) (d0 := 2932757) (s0 := 23631691776) (Pmax := 2820720361) (q_d := 8058) (q1_ub := 53110) (d_lo := 464130) (d_hi := 132127032494) (C := 558526162205341007851) [31642207, 17651302331893] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_31642207 | exact pr_17651302331893) (by decide +kernel) hq2m (hPm 354519367995 2820720361 (by norm_num) (by norm_num)) he30
  by_cases h_r6 : p ≤ 3245
  · rcases pr_rng_6 hp (by omega) h_r6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_of_fac (M_g := 23755788901) (d0 := 2986597) (s0 := 23752802304) (Pmax := 2806333519) (q_d := 7954) (q1_ub := 52974) (d_lo := 2590234) (d_hi := 134459187174) (C := 564266557341007441307) [1549, 1014451, 359088766493] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_1549 | exact pr_1014451 | exact pr_359088766493) (by decide +kernel) hq2m (hPm 356336833515 2806333519 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 23952680999) (d0 := 3074087) (s0 := 23949606912) (Pmax := 2783265333) (q_d := 7791) (q1_ub := 52756) (d_lo := 604905) (d_hi := 138226926860) (C := 573657294414578391001) [647, 6855683, 129329474101] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_647 | exact pr_6855683 | exact pr_129329474101) (by decide +kernel) hq2m (hPm 359290214985 2783265333 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 23982972091) (d0 := 3087547) (s0 := 23979884544) (Pmax := 2779749999) (q_d := 7767) (q1_ub := 52723) (d_lo := 1093005) (d_hi := 138804855937) (C := 575108901764151173957) [575108901764151173957] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl <;> first | exact pr_575108901764151173957) (by decide +kernel) hq2m (hPm 359744581365 2779749999 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 23998117637) (d0 := 3094277) (s0 := 23995023360) (Pmax := 2777995660) (q_d := 7755) (q1_ub := 52706) (d_lo := 1094775) (d_hi := 139091940202) (C := 575835393295839906043) [11897, 48401730965440019] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_11897 | exact pr_48401730965440019) (by decide +kernel) hq2m (hPm 359971764555 2777995660 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 1290) (Pmax := 2767515953) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 24134427551) (d0 := 3154847) (s0 := 24131272704) (Pmax := 2762305694) (q_d := 7649) (q1_ub := 52557) (d_lo := 151999) (d_hi := 141678021075) (C := 582394452788108713057) [773, 61837, 93487, 130328111] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_773 | exact pr_61837 | exact pr_93487 | exact pr_130328111) (by decide +kernel) hq2m (hPm 362016413265 2762305694 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 570) (Pmax := 2758843074) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 24255591919) (d0 := 3208687) (s0 := 24252383232) (Pmax := 2748507102) (q_d := 7559) (q1_ub := 52426) (d_lo := 2081801) (d_hi := 143966241430) (C := 588255910738587093521) [270329, 2176074008850649] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_270329 | exact pr_2176074008850649) (by decide +kernel) hq2m (hPm 363833878785 2748507102 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24301028557) (d0 := 3228877) (s0 := 24297799680) (Pmax := 2743368105) (q_d := 7526) (q1_ub := 52377) (d_lo := 2728622) (d_hi := 144821090949) (C := 590461523895942232883) [53, 1019, 13523, 17579, 45991157] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_53 | exact pr_1019 | exact pr_13523 | exact pr_17579 | exact pr_45991157) (by decide +kernel) hq2m (hPm 364515428355 2743368105 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24361610741) (d0 := 3255797) (s0 := 24358354944) (Pmax := 2736545927) (q_d := 7482) (q1_ub := 52312) (d_lo := 1518210) (d_hi := 145958897720) (C := 593408761436837597707) [259993, 5324747, 428640617] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_259993 | exact pr_5324747 | exact pr_428640617) (by decide +kernel) hq2m (hPm 365424161115 2736545927 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24391901833) (d0 := 3269257) (s0 := 24388632576) (Pmax := 2733147547) (q_d := 7460) (q1_ub := 52279) (d_lo := 24644) (d_hi := 146524854127) (C := 594885131634894642551) [107, 4493, 293431, 4217032271] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_107 | exact pr_4493 | exact pr_293431 | exact pr_4217032271) (by decide +kernel) hq2m (hPm 365878527495 2733147547 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 570) (Pmax := 2726376045) (by norm_num) (by norm_num) (by norm_num) he30
  · rcases pr_rng_7 hp (by omega) hp_hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_ne30_of_fac (M_g := 24619085023) (d0 := 3370207) (s0 := 24615714816) (Pmax := 2707926253) (q_d := 7304) (q1_ub := 52037) (d_lo := 277112) (d_hi := 150759746843) (C := 606016375957021430561) [170363, 3557206529334547] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_170363 | exact pr_3557206529334547) (by decide +kernel) hq2m (hPm 369286275345 2707926253 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24634230569) (d0 := 3376937) (s0 := 24630853632) (Pmax := 2706261373) (q_d := 7294) (q1_ub := 52021) (d_lo := 524846) (d_hi := 151040786045) (C := 606762127481975699671) [151, 251, 219017, 73095387163] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_151 | exact pr_251 | exact pr_219017 | exact pr_73095387163) (by decide +kernel) hq2m (hPm 369513458535 2706261373 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24664521661) (d0 := 3390397) (s0 := 24661131264) (Pmax := 2702937749) (q_d := 7274) (q1_ub := 51989) (d_lo := 616514) (d_hi := 151602218369) (C := 608255006245688919107) [67, 397, 463, 49390041559211] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_67 | exact pr_397 | exact pr_463 | exact pr_49390041559211) (by decide +kernel) hq2m (hPm 369967824915 2702937749 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24679667207) (d0 := 3397127) (s0 := 24676270080) (Pmax := 2701278996) (q_d := 7264) (q1_ub := 51973) (d_lo := 460448) (d_hi := 151882611491) (C := 609002133484447869433) [29, 90533, 1662851, 139495619] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_29 | exact pr_90533 | exact pr_1662851 | exact pr_139495619) (by decide +kernel) hq2m (hPm 370195008105 2701278996 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24770540483) (d0 := 3437507) (s0 := 24767102976) (Pmax := 2691369076) (q_d := 7205) (q1_ub := 51878) (d_lo := 134959) (d_hi := 153563885170) (C := 613494526913634339901) [179, 602621, 5687395105339] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_179 | exact pr_602621 | exact pr_5687395105339) (by decide +kernel) hq2m (hPm 371558107245 2691369076 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 24982578127) (d0 := 3531727) (s0 := 24979046400) (Pmax := 2668526295) (q_d := 7073) (q1_ub := 51657) (d_lo := 858671) (d_hi := 157459375239) (C := 624040978225954561073) [29, 8599, 2502460102521763] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_29 | exact pr_8599 | exact pr_2502460102521763) (by decide +kernel) hq2m (hPm 374738671905 2668526295 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 390) (Pmax := 2666909496) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 25043160311) (d0 := 3558647) (s0 := 25039601664) (Pmax := 2662070834) (q_d := 7037) (q1_ub := 51595) (d_lo := 2597275) (d_hi := 158568790301) (C := 627070758595130798857) [59, 431729, 24618031084987] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_59 | exact pr_431729 | exact pr_24618031084987) (by decide +kernel) hq2m (hPm 375647404665 2662070834 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 25088596949) (d0 := 3578837) (s0 := 25085018112) (Pmax := 2657249698) (q_d := 7010) (q1_ub := 51548) (d_lo := 2629258) (d_hi := 159396871564) (C := 629347908870329361451) [47, 180287, 479431, 154918189] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact pr_47 | exact pr_180287 | exact pr_479431 | exact pr_154918189) (by decide +kernel) hq2m (hPm 376328954235 2657249698 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 25134033587) (d0 := 3599027) (s0 := 25130434560) (Pmax := 2652445992) (q_d := 6983) (q1_ub := 51501) (d_lo := 1570981) (d_hi := 160223054967) (C := 631629186286941967693) [42169, 14978519440511797] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_42169 | exact pr_14978519440511797) (by decide +kernel) hq2m (hPm 377010503805 2652445992 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 25164324679) (d0 := 3612487) (s0 := 25160712192) (Pmax := 2649253159) (q_d := 6965) (q1_ub := 51470) (d_lo := 259763) (d_hi := 160773993698) (C := 633152330754358173881) [64189, 9863875909491629] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_64189 | exact pr_9863875909491629) (by decide +kernel) hq2m (hPm 377464870185 2649253159 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 25209761317) (d0 := 3632677) (s0 := 25206128640) (Pmax := 2644478296) (q_d := 6939) (q1_ub := 51424) (d_lo := 1017063) (d_hi := 161600653408) (C := 635440486739994186203) [167, 57559, 66106653255451] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr_167 | exact pr_57559 | exact pr_66106653255451) (by decide +kernel) hq2m (hPm 378146419755 2644478296 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_fac (M_g := 25224906863) (d0 := 3639407) (s0 := 25221267456) (Pmax := 2642890498) (q_d := 6931) (q1_ub := 51409) (d_lo := 3462461) (d_hi := 161877007007) (C := 636204122544409311121) [439, 1449212124246946039] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_439 | exact pr_1449212124246946039) (by decide +kernel) hq2m (hPm 378373602945 2642890498 (by norm_num) (by norm_num)) he30
    · exact e_ne30_of_gcd (g := 570) (Pmax := 2633403604) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_gcd (g := 930) (Pmax := 2630256423) (by norm_num) (by norm_num) (by norm_num) he30
    · exact e_ne30_of_fac (M_g := 25436944507) (d0 := 3733627) (s0 := 25433210880) (Pmax := 2620859853) (q_d := 6812) (q1_ub := 51194) (d_lo := 256244) (d_hi := 165706089758) (C := 646943173789384902533) [12391, 52210731481670963] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr_12391 | exact pr_52210731481670963) (by decide +kernel) hq2m (hPm 381554167605 2620859853 (by norm_num) (by norm_num)) he30

private lemma close_2475_mid {p ep q1 f1 q2 f2 : ℕ}
    (hp : p.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hp_lo : 2475 ≤ p) (hp_hi : p ≤ 3360)
    (hnot : p ≠ 2531 ∧ p ≠ 2687 ∧ p ≠ 2693 ∧ p ≠ 2699 ∧ p ≠ 2903 ∧ p ≠ 2927 ∧ p ≠ 2953 ∧ p ≠ 3011 ∧ p ≠ 3023)
    (hq1m : p + 2 ≤ q1) (hq2m : q1 + 2 ≤ q2)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hbound : 113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2 < 10 ^ 21)
    (hweird : (113591595 * p ^ ep * q1 ^ f1 * q2 ^ f2).Weird) : False := by
  have hq1_lo : 2477 ≤ q1 := by omega
  have hq2_lo : 2479 ≤ q2 := by omega
  have hep1 : ep = 1 := by
    by_contra h; have h2 : 2 ≤ ep := by omega
    have h1 := le_trans (by simpa [sq] using Nat.mul_le_mul hp_lo hp_lo) (Nat.pow_le_pow_right (by omega) h2)
    have h2' := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
    have h3' := le_trans hq2_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 113591595 * (2475 * 2475) * 2477 * 2479) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 h1) h2') h3')) hbound
  have hf1_1 : f1 = 1 := by
    by_contra h; have h2 : 2 ≤ f1 := by omega
    have h1 := le_trans hp_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hep)
    have h2' := le_trans (by simpa [sq] using Nat.mul_le_mul hq1_lo hq1_lo) (Nat.pow_le_pow_right (by omega) h2)
    have h3' := le_trans hq2_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q2) hf2)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 113591595 * 2475 * (2477 * 2477) * 2479) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 h1) h2') h3')) hbound
  have hf2_1 : f2 = 1 := by
    by_contra h; have h2 : 2 ≤ f2 := by omega
    have h1 := le_trans hp_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hep)
    have h2' := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1) hf1)
    have h3' := le_trans (by simpa [sq] using Nat.mul_le_mul hq2_lo hq2_lo) (Nat.pow_le_pow_right (by omega) h2)
    exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 113591595 * 2475 * 2477 * (2479 * 2479)) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 h1) h2') h3')) hbound
  subst hep1; subst hf1_1; subst hf2_1
  simp only [pow_one] at hbound hweird
  set B1 := 113591595 * p
  set B2 := B1 * q1
  set n := B2 * q2
  have hcb4 : ∀ r : ℕ, r.Prime → 44 ≤ r → r.Coprime 113591595 := fun r hr h44 => by
    rw [show (113591595 : ℕ) = 3 * 5 * 13 * 19 * 23 * 31 * 43 by norm_num]
    exact (((((((Nat.coprime_primes hr (by norm_num)).mpr (by omega)).mul_right ((Nat.coprime_primes hr (by norm_num)).mpr (by omega))).mul_right ((Nat.coprime_primes hr (by norm_num)).mpr (by omega))).mul_right ((Nat.coprime_primes hr (by norm_num)).mpr (by omega))).mul_right ((Nat.coprime_primes hr (by norm_num)).mpr (by omega))).mul_right ((Nat.coprime_primes hr (by norm_num)).mpr (by omega))).mul_right ((Nat.coprime_primes hr (by norm_num)).mpr (by omega))
  have hp_c : p.Coprime 113591595 := hcb4 p hp (by omega)
  have hq1_c : q1.Coprime B1 := (hcb4 q1 hq1 (by omega)).mul_right ((Nat.coprime_primes hq1 hp).mpr (by omega))
  have hq2_c : q2.Coprime B2 := ((hcb4 q2 hq2 (by omega)).mul_right ((Nat.coprime_primes hq2 hp).mpr (by omega))).mul_right ((Nat.coprime_primes hq2 hq1).mpr (by omega))
  have hsB4 : ∑ d ∈ (113591595 : ℕ).divisors, d = 227082240 := by
    rw [show (113591595 : ℕ) = 3 * 5 * 13 * 19 * 23 * 31 * 43 by norm_num]
    rw [sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
        sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
        sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide)]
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
      rw [show 2 * (113591595 * p) * (q1 * q2) = 2 * (113591595 * p * (q1 * q2)) by ring]; omega
    omega
  have he32 : 32 ≤ (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) - 2 * (113591595 * p) * (q1 * q2) := by
    by_contra hlt
    exact e_ne30_2475_3360 hp hq1 hp_lo hp_hi hq1m hq2m hnot hbound (by omega)
  have hB1_pos : 0 < B1 := Nat.mul_pos (by norm_num) hp.pos
  have hB2_pos : 0 < B2 := Nat.mul_pos hB1_pos hq1.pos
  have hn_pos : 0 < n := Nat.mul_pos hB2_pos hq2.pos
  obtain ⟨P1, hP1, hc1⟩ := cov_mul_qpow (lo := 32) hp hp_c (by decide) (by omega) B4_all_ok B4_all_cov (by omega : 32 * p + 32 ≤ 113490614 + 1) 1 (le_refl 1)
  have hP1' : ∀ x ∈ P1, x ∣ B1 ∧ x < B1 := by simpa [B1, pow_one] using hP1
  have hc1' : Covered P1 32 (113490614 * p) := by simpa [pow_one] using hc1
  have hstep2 : 32 * q1 + 32 ≤ 113490614 * p + 1 := by
    have h1 : 113591595 * p * q1 * (q1 + 2) < 10 ^ 21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hq2m) hbound
    have hq1_ub : q1 ≤ 420000 := by
      by_contra hgt
      have hq1_g : 420001 ≤ q1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 113591595 * 2475 * 420001 * 420003) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 hp_lo) hq1_g) (Nat.add_le_add_right hq1_g 2))) h1
    nlinarith
  obtain ⟨P2, hP2, hc2⟩ := cov_mul_qpow (lo := 32) hq1 hq1_c (by decide) (by nlinarith) hP1' hc1' hstep2 1 (le_refl 1)
  have hP2' : ∀ x ∈ P2, x ∣ B2 ∧ x < B2 := by simpa [B2, pow_one] using hP2
  have hc2' : Covered P2 32 (113490614 * p * q1) := by simpa [pow_one] using hc2
  have hstep3 : 32 * q2 + 32 ≤ 113490614 * p * q1 + 1 := by
    have hq2_ub : q2 ≤ 1500000 := by
      by_contra hgt
      have hq2_g : 1500001 ≤ q2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      exact not_lt_of_ge (le_trans (by norm_num : 10 ^ 21 ≤ 113591595 * 2475 * 2477 * 1500001) (by dsimp [n, B2, B1]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 hp_lo) hq1_lo) hq2_g)) hbound
    nlinarith
  obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow (lo := 32) hq2 hq2_c (by decide) (by nlinarith) hP2' hc2' hstep3 1 (le_refl 1)
  have hP3' : ∀ x ∈ P3, x ∣ n ∧ x < n := by simpa [n, pow_one] using hP3
  have hc3' : Covered P3 32 (113490614 * p * q1 * q2) := by simpa [pow_one] using hc3
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_eq : e = (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) - 2 * (113591595 * p) * (q1 * q2) := by
    dsimp [e]; rw [hs_n]; dsimp [n, B2, B1]; ring_nf
  have he_hi : e ≤ 113490614 * p * q1 * q2 := by
    have h2 : (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) ≤ 2 * n + 113490614 * p * q1 * q2 := by
      rw [show 2 * n = 2 * 113591595 * p * q1 * q2 by dsimp [n, B2, B1]; ring]
      have hprod : (p + 1) * (q1 + 1) * (q2 + 1) * (2475 * 2477 * 2479) ≤ (2476 * 2478 * 2480) * (p * q1 * q2) := by
        calc _ = ((p + 1) * 2475) * ((q1 + 1) * 2477) * ((q2 + 1) * 2479) := by ring
          _ ≤ (2476 * p) * (2478 * q1) * (2480 * q2) := Nat.mul_le_mul (Nat.mul_le_mul (by linarith) (by linarith)) (by linarith)
          _ = _ := by ring
      have hc : 227082240 * (2476 * 2478 * 2480) ≤ (2 * 113591595 + 113490614) * (2475 * 2477 * 2479) := by norm_num
      have hfin : (227082240 * (p + 1)) * ((q1 + 1) * (q2 + 1)) * (2475 * 2477 * 2479) ≤ (2 * 113591595 + 113490614) * (p * q1 * q2) * (2475 * 2477 * 2479) := by
        calc _ = 227082240 * ((p + 1) * (q1 + 1) * (q2 + 1) * (2475 * 2477 * 2479)) := by ring
          _ ≤ 227082240 * ((2476 * 2478 * 2480) * (p * q1 * q2)) := Nat.mul_le_mul_left _ hprod
          _ = (227082240 * (2476 * 2478 * 2480)) * (p * q1 * q2) := by ring
          _ ≤ ((2 * 113591595 + 113490614) * (2475 * 2477 * 2479)) * (p * q1 * q2) := Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right (by linarith) (by norm_num : 0 < 2475 * 2477 * 2479)
    dsimp [e]; omega
  obtain ⟨t, ht, hsum⟩ := hc3' e (by omega) he_hi
  exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3' (dvd_refl _) hn_pos)) hsum)

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1
  dsimp only
  intro ⟨h2531, h2687, h2693, h2699, h2903, h2927, h2953, h3011, h3023, h3361⟩ xs ys ⟨hxs, hys, hlen⟩ ⟨hall, hpw⟩ hbound hweird hdef
  have hxsl : xs.length = 7 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at hxsl)
  rcases hxs with _ | ⟨⟨_, h1a, _, h1c⟩, hxs⟩; rcases hxs with _ | ⟨⟨_, h2a, _, h2c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h3a, _, h3c⟩, hxs⟩; rcases hxs with _ | ⟨⟨_, h4a, _, h4c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h5a, _, h5c⟩, hxs⟩; rcases hxs with _ | ⟨⟨_, h6a, _, h6c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h7a, _, h7c⟩, _⟩
  dsimp only at h1a h1c h2a h2c h3a h3c h4a h4c h5a h5c h6a h6c h7a h7c
  subst h1a; subst h2a; subst h3a; subst h4a; subst h5a; subst h6a; subst h7a
  have he1 : e1 = 1 := (h1c rfl).symm; have he2 : e2 = 1 := (h2c rfl).symm
  have he3 : e3 = 1 := (h3c rfl).symm; have he4 : e4 = 1 := (h4c rfl).symm
  have he5 : e5 = 1 := (h5c rfl).symm; have he6 : e6 = 1 := (h6c rfl).symm
  have he7 : e7 = 1 := (h7c rfl).symm
  subst he1; subst he2; subst he3; subst he4; subst he5; subst he6; subst he7
  rcases ys with _ | ⟨⟨q0, f0⟩, _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | _⟩⟩⟩
  all_goals try (exfalso; simp at hlen)
  dsimp only [List.foldr] at hys
  rcases hys with ⟨hq0_lo, _, hq0, _, hf0, hq1_lo, _, hq1, _, hf1, hq2_lo, _, hq2, _, hf2, _⟩
  have hxs7 : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true)]
      [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1)] :=
    List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
    List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
    List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
    List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
    List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
    List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
    List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ List.Forall₂.nil
  have hcall : ∀ (q : ℕ), q.Prime → q0 = q →
      (∀ xs' ys' : List (ℕ × ℕ),
        List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (q, 1, false)] xs' ∧
        (ys'.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) (q + 2)) ∧ ys'.length = 2 →
        ((∀ x ∈ xs' ++ ys', x.1.Prime) ∧ (xs' ++ ys').Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs' ++ ys').map fun (p, e) => p ^ e).prod
        n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False) → False := by
    intro q hqp heq hfn; subst q0
    have hxs8 : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (q, 1, false)]
        [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q, f0)] :=
      List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
      List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
      List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
      List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
      List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
      List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
      List.Forall₂.cons ⟨by norm_num, rfl, le_refl 1, fun _ => rfl⟩ <|
      List.Forall₂.cons ⟨hqp, rfl, hf0, fun h => by cases h⟩ List.Forall₂.nil
    exact hfn [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q, f0)] [(q1, f1), (q2, f2)]
      ⟨hxs8, ⟨hq1_lo, by omega, hq1, hq1.odd_of_ne_two (by omega), hf1, hq2_lo, by omega, hq2, hq2.odd_of_ne_two (by omega), hf2, trivial⟩, rfl⟩
      ⟨by simpa using hall, by simpa using hpw⟩ (by simpa using hbound) (by simpa using hweird) (by simpa using hdef)
  by_cases hge : 3361 ≤ q0
  · exact h3361 [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1)] [(q0, f0), (q1, f1), (q2, f2)]
      ⟨hxs7, ⟨hge, by omega, hq0, hq0.odd_of_ne_two (by omega), hf0, hq1_lo, by omega, hq1, hq1.odd_of_ne_two (by omega), hf1, hq2_lo, by omega, hq2, hq2.odd_of_ne_two (by omega), hf2, trivial⟩, rfl⟩
      ⟨hall, hpw⟩ hbound hweird hdef
  by_cases h2531' : q0 = 2531; · exact hcall 2531 (by norm_num) h2531' h2531
  by_cases h2687' : q0 = 2687; · exact hcall 2687 (by norm_num) h2687' h2687
  by_cases h2693' : q0 = 2693; · exact hcall 2693 (by norm_num) h2693' h2693
  by_cases h2699' : q0 = 2699; · exact hcall 2699 (by norm_num) h2699' h2699
  by_cases h2903' : q0 = 2903; · exact hcall 2903 (by norm_num) h2903' h2903
  by_cases h2927' : q0 = 2927; · exact hcall 2927 (by norm_num) h2927' h2927
  by_cases h2953' : q0 = 2953; · exact hcall 2953 (by norm_num) h2953' h2953
  by_cases h3011' : q0 = 3011; · exact hcall 3011 (by norm_num) h3011' h3011
  by_cases h3023' : q0 = 3023; · exact hcall 3023 (by norm_num) h3023' h3023
  have hn_eq : (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1)] ++ [(q0, f0), (q1, f1), (q2, f2)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod =
      113591595 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; ring
  rw [hn_eq] at hbound hweird
  exact close_2475_mid hq0 hq1 hq2 hq0_lo (by omega)
    ⟨h2531', h2687', h2693', h2699', h2903', h2927', h2953', h3011', h3023'⟩
    hq1_lo hq2_lo hf0 hf1 hf2 hbound hweird

end E470_B4_2475

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := E470_B4_2475.main_proof


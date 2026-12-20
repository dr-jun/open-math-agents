import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

namespace E470_L1_H2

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

private lemma base_cov_313_317 : Covered ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 630 2500 :=
  cov_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] 630 2500 (by decide) (by decide +kernel)
private lemma base_mod12_313_317 : ∀ s, s ≤ 630 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] 630 (by decide) (by decide +kernel)

private lemma cov_313_317_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 31254615 ∧ x < 31254615) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 31254615 ≤ 10 * hi ∧ hi < 31254615 ∧ 62307648 ≤ 31254615 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 31254615 ∧ x < 31254615 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 297663, 496105, 694547, 892989, 1488315, 2083641, 3472735, 4464945, 6250923, 10418205] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 297663, 496105, 694547, 892989, 1488315, 2083641, 3472735, 4464945, 6250923, 10418205] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 297663, 496105, 694547, 892989, 1488315, 2083641, 3472735, 4464945, 6250923, 10418205] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 297663, 496105, 694547, 892989, 1488315, 2083641, 3472735, 4464945, 6250923, 10418205] : List ℕ), v ∣ 31254615 ∧ v < 31254615 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 297663, 496105, 694547, 892989, 1488315, 2083641, 3472735, 4464945, 6250923, 10418205] = some 31052389 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 297663, 496105, 694547, 892989, 1488315, 2083641, 3472735, 4464945, 6250923, 10418205] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 31052389 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 31052389, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 9907712955 ∧ x < 9907712955) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 9907712955 ≤ 10 * hi ∧ hi < 9907712955 ∧ 19751720352 ≤ 9907712955 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 9907712955 ∧ x < 9907712955 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 94359171, 157265285, 220171399, 283077513, 471795855, 660514197, 1100856995, 1415387565, 1981542591, 3302570985] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 94359171, 157265285, 220171399, 283077513, 471795855, 660514197, 1100856995, 1415387565, 1981542591, 3302570985] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 94359171, 157265285, 220171399, 283077513, 471795855, 660514197, 1100856995, 1415387565, 1981542591, 3302570985] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 94359171, 157265285, 220171399, 283077513, 471795855, 660514197, 1100856995, 1415387565, 1981542591, 3302570985] : List ℕ), v ∣ 9907712955 ∧ v < 9907712955 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 94359171, 157265285, 220171399, 283077513, 471795855, 660514197, 1100856995, 1415387565, 1981542591, 3302570985] = some 9844006753 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 94359171, 157265285, 220171399, 283077513, 471795855, 660514197, 1100856995, 1415387565, 1981542591, 3302570985] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 9844006753 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 9844006753, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_1_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3140745006735 ∧ x < 3140745006735) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3140745006735 ≤ 10 * hi ∧ hi < 3140745006735 ∧ 6261295547520 ≤ 3140745006735 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 3140745006735 ∧ x < 3140745006735 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 29911857207, 49853095345, 69794333483, 89735571621, 149559286035, 209383000449, 348971667415, 448677858105, 628149001347, 1046915002245] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 29911857207, 49853095345, 69794333483, 89735571621, 149559286035, 209383000449, 348971667415, 448677858105, 628149001347, 1046915002245] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 29911857207, 49853095345, 69794333483, 89735571621, 149559286035, 209383000449, 348971667415, 448677858105, 628149001347, 1046915002245] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 29911857207, 49853095345, 69794333483, 89735571621, 149559286035, 209383000449, 348971667415, 448677858105, 628149001347, 1046915002245] : List ℕ), v ∣ 3140745006735 ∧ v < 3140745006735 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 29911857207, 49853095345, 69794333483, 89735571621, 149559286035, 209383000449, 348971667415, 448677858105, 628149001347, 1046915002245] = some 3120550540141 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 29911857207, 49853095345, 69794333483, 89735571621, 149559286035, 209383000449, 348971667415, 448677858105, 628149001347, 1046915002245] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 3120550540141 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3120550540141, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_1_4 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 995616167134995 ∧ x < 995616167134995) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 995616167134995 ≤ 10 * hi ∧ hi < 995616167134995 ∧ 1984830688759776 ≤ 995616167134995 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 995616167134995 ∧ x < 995616167134995 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 10098039121, 29911857207, 30294117363, 49853095345, 50490195605, 69794333483, 70686273847, 89735571621, 90882352089, 149559286035, 151470586815, 209383000449, 212058821541, 348971667415, 353431369235, 448677858105, 454411760445, 628149001347, 636176464623, 1046915002245, 1060294107705, 3140745006735, 3160686244873, 3180882323115, 9482058734619, 15803431224365, 22124803714111, 28446176203857, 47410293673095, 66374411142333, 110624018570555, 142230881019285, 199123233426999, 331872055711665] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 10098039121, 29911857207, 30294117363, 49853095345, 50490195605, 69794333483, 70686273847, 89735571621, 90882352089, 149559286035, 151470586815, 209383000449, 212058821541, 348971667415, 353431369235, 448677858105, 454411760445, 628149001347, 636176464623, 1046915002245, 1060294107705, 3140745006735, 3160686244873, 3180882323115, 9482058734619, 15803431224365, 22124803714111, 28446176203857, 47410293673095, 66374411142333, 110624018570555, 142230881019285, 199123233426999, 331872055711665] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 10098039121, 29911857207, 30294117363, 49853095345, 50490195605, 69794333483, 70686273847, 89735571621, 90882352089, 149559286035, 151470586815, 209383000449, 212058821541, 348971667415, 353431369235, 448677858105, 454411760445, 628149001347, 636176464623, 1046915002245, 1060294107705, 3140745006735, 3160686244873, 3180882323115, 9482058734619, 15803431224365, 22124803714111, 28446176203857, 47410293673095, 66374411142333, 110624018570555, 142230881019285, 199123233426999, 331872055711665] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 10098039121, 29911857207, 30294117363, 49853095345, 50490195605, 69794333483, 70686273847, 89735571621, 90882352089, 149559286035, 151470586815, 209383000449, 212058821541, 348971667415, 353431369235, 448677858105, 454411760445, 628149001347, 636176464623, 1046915002245, 1060294107705, 3140745006735, 3160686244873, 3180882323115, 9482058734619, 15803431224365, 22124803714111, 28446176203857, 47410293673095, 66374411142333, 110624018570555, 142230881019285, 199123233426999, 331872055711665] : List ℕ), v ∣ 995616167134995 ∧ v < 995616167134995 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 10098039121, 29911857207, 30294117363, 49853095345, 50490195605, 69794333483, 70686273847, 89735571621, 90882352089, 149559286035, 151470586815, 209383000449, 212058821541, 348971667415, 353431369235, 448677858105, 454411760445, 628149001347, 636176464623, 1046915002245, 1060294107705, 3140745006735, 3160686244873, 3180882323115, 9482058734619, 15803431224365, 22124803714111, 28446176203857, 47410293673095, 66374411142333, 110624018570555, 142230881019285, 199123233426999, 331872055711665] = some 989214521624137 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 98595, 99221, 99855, 100489, 297663, 301467, 496105, 502445, 694547, 703423, 892989, 904401, 1488315, 1507335, 2083641, 2110269, 3472735, 3517115, 4464945, 4522005, 6250923, 6330807, 10418205, 10551345, 31254615, 31453057, 31654035, 31855013, 94359171, 95565039, 157265285, 159275065, 220171399, 222985091, 283077513, 286695117, 471795855, 477825195, 660514197, 668955273, 1100856995, 1114925455, 1415387565, 1433475585, 1981542591, 2006865819, 3302570985, 3344776365, 9907712955, 9970619069, 10034329095, 10098039121, 29911857207, 30294117363, 49853095345, 50490195605, 69794333483, 70686273847, 89735571621, 90882352089, 149559286035, 151470586815, 209383000449, 212058821541, 348971667415, 353431369235, 448677858105, 454411760445, 628149001347, 636176464623, 1046915002245, 1060294107705, 3140745006735, 3160686244873, 3180882323115, 9482058734619, 15803431224365, 22124803714111, 28446176203857, 47410293673095, 66374411142333, 110624018570555, 142230881019285, 199123233426999, 331872055711665] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 989214521624137 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 989214521624137, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 9782694495 ∧ x < 9782694495) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 9782694495 ≤ 10 * hi ∧ hi < 9782694495 ∧ 19502492256 ≤ 9782694495 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 9782694495 ∧ x < 9782694495 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30860235, 31056173, 31254615, 93168519, 155280865, 217393211, 279505557, 465842595, 652179633, 1086966055, 1397527785, 1956538899, 3260898165] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30860235, 31056173, 31254615, 93168519, 155280865, 217393211, 279505557, 465842595, 652179633, 1086966055, 1397527785, 1956538899, 3260898165] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30860235, 31056173, 31254615, 93168519, 155280865, 217393211, 279505557, 465842595, 652179633, 1086966055, 1397527785, 1956538899, 3260898165] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30860235, 31056173, 31254615, 93168519, 155280865, 217393211, 279505557, 465842595, 652179633, 1086966055, 1397527785, 1956538899, 3260898165] : List ℕ), v ∣ 9782694495 ∧ v < 9782694495 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30860235, 31056173, 31254615, 93168519, 155280865, 217393211, 279505557, 465842595, 652179633, 1086966055, 1397527785, 1956538899, 3260898165] = some 9719797117 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30860235, 31056173, 31254615, 93168519, 155280865, 217393211, 279505557, 465842595, 652179633, 1086966055, 1397527785, 1956538899, 3260898165] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 9719797117 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 9719797117, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_2_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3101114154915 ∧ x < 3101114154915) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3101114154915 ≤ 10 * hi ∧ hi < 3101114154915 ∧ 6182351373744 ≤ 3101114154915 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 3101114154915 ∧ x < 3101114154915 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 93168519, 94359171, 155280865, 157265285, 217393211, 220171399, 279505557, 283077513, 465842595, 471795855, 652179633, 660514197, 1086966055, 1100856995, 1397527785, 1415387565, 1956538899, 1981542591, 3260898165, 3302570985, 9782694495, 9844806841, 9907712955, 29534420523, 49224034205, 68913647887, 88603261569, 147672102615, 206740943661, 344568239435, 443016307845, 620222830983, 1033704718305] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 93168519, 94359171, 155280865, 157265285, 217393211, 220171399, 279505557, 283077513, 465842595, 471795855, 652179633, 660514197, 1086966055, 1100856995, 1397527785, 1415387565, 1956538899, 1981542591, 3260898165, 3302570985, 9782694495, 9844806841, 9907712955, 29534420523, 49224034205, 68913647887, 88603261569, 147672102615, 206740943661, 344568239435, 443016307845, 620222830983, 1033704718305] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 93168519, 94359171, 155280865, 157265285, 217393211, 220171399, 279505557, 283077513, 465842595, 471795855, 652179633, 660514197, 1086966055, 1100856995, 1397527785, 1415387565, 1956538899, 1981542591, 3260898165, 3302570985, 9782694495, 9844806841, 9907712955, 29534420523, 49224034205, 68913647887, 88603261569, 147672102615, 206740943661, 344568239435, 443016307845, 620222830983, 1033704718305] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 93168519, 94359171, 155280865, 157265285, 217393211, 220171399, 279505557, 283077513, 465842595, 471795855, 652179633, 660514197, 1086966055, 1100856995, 1397527785, 1415387565, 1956538899, 1981542591, 3260898165, 3302570985, 9782694495, 9844806841, 9907712955, 29534420523, 49224034205, 68913647887, 88603261569, 147672102615, 206740943661, 344568239435, 443016307845, 620222830983, 1033704718305] : List ℕ), v ∣ 3101114154915 ∧ v < 3101114154915 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 93168519, 94359171, 155280865, 157265285, 217393211, 220171399, 279505557, 283077513, 465842595, 471795855, 652179633, 660514197, 1086966055, 1100856995, 1397527785, 1415387565, 1956538899, 1981542591, 3260898165, 3302570985, 9782694495, 9844806841, 9907712955, 29534420523, 49224034205, 68913647887, 88603261569, 147672102615, 206740943661, 344568239435, 443016307845, 620222830983, 1033704718305] = some 3081237218185 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 93168519, 94359171, 155280865, 157265285, 217393211, 220171399, 279505557, 283077513, 465842595, 471795855, 652179633, 660514197, 1086966055, 1100856995, 1397527785, 1415387565, 1956538899, 1981542591, 3260898165, 3302570985, 9782694495, 9844806841, 9907712955, 29534420523, 49224034205, 68913647887, 88603261569, 147672102615, 206740943661, 344568239435, 443016307845, 620222830983, 1033704718305] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 3081237218185 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3081237218185, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_2_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 983053187108055 ∧ x < 983053187108055) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 983053187108055 ≤ 10 * hi ∧ hi < 983053187108055 ∧ 1959805446805440 ≤ 983053187108055 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 983053187108055 ∧ x < 983053187108055 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 31855013, 93168519, 94359171, 95565039, 155280865, 157265285, 159275065, 217393211, 220171399, 222985091, 279505557, 283077513, 286695117, 465842595, 471795855, 477825195, 652179633, 660514197, 668955273, 1086966055, 1100856995, 1114925455, 1397527785, 1415387565, 1433475585, 1956538899, 1981542591, 2006865819, 3260898165, 3302570985, 3344776365, 9782694495, 9844806841, 9907712955, 9970619069, 10034329095, 29534420523, 29911857207, 49224034205, 49853095345, 68913647887, 69794333483, 88603261569, 89735571621, 147672102615, 149559286035, 206740943661, 209383000449, 344568239435, 348971667415, 443016307845, 448677858105, 620222830983, 628149001347, 1033704718305, 1046915002245, 3101114154915, 3120803768597, 3140745006735, 9362411305791, 15604018842985, 21845626380179, 28087233917373, 46812056528955, 65536879140537, 109228131900895, 140436169586865, 196610637421611, 327684395702685] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 31855013, 93168519, 94359171, 95565039, 155280865, 157265285, 159275065, 217393211, 220171399, 222985091, 279505557, 283077513, 286695117, 465842595, 471795855, 477825195, 652179633, 660514197, 668955273, 1086966055, 1100856995, 1114925455, 1397527785, 1415387565, 1433475585, 1956538899, 1981542591, 2006865819, 3260898165, 3302570985, 3344776365, 9782694495, 9844806841, 9907712955, 9970619069, 10034329095, 29534420523, 29911857207, 49224034205, 49853095345, 68913647887, 69794333483, 88603261569, 89735571621, 147672102615, 149559286035, 206740943661, 209383000449, 344568239435, 348971667415, 443016307845, 448677858105, 620222830983, 628149001347, 1033704718305, 1046915002245, 3101114154915, 3120803768597, 3140745006735, 9362411305791, 15604018842985, 21845626380179, 28087233917373, 46812056528955, 65536879140537, 109228131900895, 140436169586865, 196610637421611, 327684395702685] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 31855013, 93168519, 94359171, 95565039, 155280865, 157265285, 159275065, 217393211, 220171399, 222985091, 279505557, 283077513, 286695117, 465842595, 471795855, 477825195, 652179633, 660514197, 668955273, 1086966055, 1100856995, 1114925455, 1397527785, 1415387565, 1433475585, 1956538899, 1981542591, 2006865819, 3260898165, 3302570985, 3344776365, 9782694495, 9844806841, 9907712955, 9970619069, 10034329095, 29534420523, 29911857207, 49224034205, 49853095345, 68913647887, 69794333483, 88603261569, 89735571621, 147672102615, 149559286035, 206740943661, 209383000449, 344568239435, 348971667415, 443016307845, 448677858105, 620222830983, 628149001347, 1033704718305, 1046915002245, 3101114154915, 3120803768597, 3140745006735, 9362411305791, 15604018842985, 21845626380179, 28087233917373, 46812056528955, 65536879140537, 109228131900895, 140436169586865, 196610637421611, 327684395702685] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 31855013, 93168519, 94359171, 95565039, 155280865, 157265285, 159275065, 217393211, 220171399, 222985091, 279505557, 283077513, 286695117, 465842595, 471795855, 477825195, 652179633, 660514197, 668955273, 1086966055, 1100856995, 1114925455, 1397527785, 1415387565, 1433475585, 1956538899, 1981542591, 2006865819, 3260898165, 3302570985, 3344776365, 9782694495, 9844806841, 9907712955, 9970619069, 10034329095, 29534420523, 29911857207, 49224034205, 49853095345, 68913647887, 69794333483, 88603261569, 89735571621, 147672102615, 149559286035, 206740943661, 209383000449, 344568239435, 348971667415, 443016307845, 448677858105, 620222830983, 628149001347, 1033704718305, 1046915002245, 3101114154915, 3120803768597, 3140745006735, 9362411305791, 15604018842985, 21845626380179, 28087233917373, 46812056528955, 65536879140537, 109228131900895, 140436169586865, 196610637421611, 327684395702685] : List ℕ), v ∣ 983053187108055 ∧ v < 983053187108055 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 31855013, 93168519, 94359171, 95565039, 155280865, 157265285, 159275065, 217393211, 220171399, 222985091, 279505557, 283077513, 286695117, 465842595, 471795855, 477825195, 652179633, 660514197, 668955273, 1086966055, 1100856995, 1114925455, 1397527785, 1415387565, 1433475585, 1956538899, 1981542591, 2006865819, 3260898165, 3302570985, 3344776365, 9782694495, 9844806841, 9907712955, 9970619069, 10034329095, 29534420523, 29911857207, 49224034205, 49853095345, 68913647887, 69794333483, 88603261569, 89735571621, 147672102615, 149559286035, 206740943661, 209383000449, 344568239435, 348971667415, 443016307845, 448677858105, 620222830983, 628149001347, 1033704718305, 1046915002245, 3101114154915, 3120803768597, 3140745006735, 9362411305791, 15604018842985, 21845626380179, 28087233917373, 46812056528955, 65536879140537, 109228131900895, 140436169586865, 196610637421611, 327684395702685] = some 976752259696741 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30860235, 31056173, 31254615, 31453057, 31654035, 31855013, 93168519, 94359171, 95565039, 155280865, 157265285, 159275065, 217393211, 220171399, 222985091, 279505557, 283077513, 286695117, 465842595, 471795855, 477825195, 652179633, 660514197, 668955273, 1086966055, 1100856995, 1114925455, 1397527785, 1415387565, 1433475585, 1956538899, 1981542591, 2006865819, 3260898165, 3302570985, 3344776365, 9782694495, 9844806841, 9907712955, 9970619069, 10034329095, 29534420523, 29911857207, 49224034205, 49853095345, 68913647887, 69794333483, 88603261569, 89735571621, 147672102615, 149559286035, 206740943661, 209383000449, 344568239435, 348971667415, 443016307845, 448677858105, 620222830983, 628149001347, 1033704718305, 1046915002245, 3101114154915, 3120803768597, 3140745006735, 9362411305791, 15604018842985, 21845626380179, 28087233917373, 46812056528955, 65536879140537, 109228131900895, 140436169586865, 196610637421611, 327684395702685] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 976752259696741 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 976752259696741, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_3_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3061983376935 ∧ x < 3061983376935) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3061983376935 ≤ 10 * hi ∧ hi < 3061983376935 ∧ 6104280274560 ≤ 3061983376935 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 3061983376935 ∧ x < 3061983376935 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9659253555, 9720582149, 9782694495, 29161746447, 48602910745, 68044075043, 87485239341, 145808732235, 204132225129, 340220375215, 437426196705, 612396675387, 1020661125645] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9659253555, 9720582149, 9782694495, 29161746447, 48602910745, 68044075043, 87485239341, 145808732235, 204132225129, 340220375215, 437426196705, 612396675387, 1020661125645] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9659253555, 9720582149, 9782694495, 29161746447, 48602910745, 68044075043, 87485239341, 145808732235, 204132225129, 340220375215, 437426196705, 612396675387, 1020661125645] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9659253555, 9720582149, 9782694495, 29161746447, 48602910745, 68044075043, 87485239341, 145808732235, 204132225129, 340220375215, 437426196705, 612396675387, 1020661125645] : List ℕ), v ∣ 3061983376935 ∧ v < 3061983376935 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9659253555, 9720582149, 9782694495, 29161746447, 48602910745, 68044075043, 87485239341, 145808732235, 204132225129, 340220375215, 437426196705, 612396675387, 1020661125645] = some 3042296896981 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9659253555, 9720582149, 9782694495, 29161746447, 48602910745, 68044075043, 87485239341, 145808732235, 204132225129, 340220375215, 437426196705, 612396675387, 1020661125645] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 3042296896981 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3042296896981, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_3_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 970648730488395 ∧ x < 970648730488395) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 970648730488395 ≤ 10 * hi ∧ hi < 970648730488395 ∧ 1935076042885440 ≤ 970648730488395 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 970648730488395 ∧ x < 970648730488395 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30664297, 30860235, 31056173, 31254615, 31453057, 31654035, 91992891, 93168519, 94359171, 153321485, 155280865, 157265285, 214650079, 217393211, 220171399, 275978673, 279505557, 283077513, 459964455, 465842595, 471795855, 643950237, 652179633, 660514197, 1073250395, 1086966055, 1100856995, 1379893365, 1397527785, 1415387565, 1931850711, 1956538899, 1981542591, 3219751185, 3260898165, 3302570985, 9659253555, 9720582149, 9782694495, 9844806841, 9907712955, 29161746447, 29534420523, 48602910745, 49224034205, 68044075043, 68913647887, 87485239341, 88603261569, 145808732235, 147672102615, 204132225129, 206740943661, 340220375215, 344568239435, 437426196705, 443016307845, 612396675387, 620222830983, 1020661125645, 1033704718305, 3061983376935, 3081424541233, 3101114154915, 9244273623699, 15407122706165, 21569971788631, 27732820871097, 46221368118495, 64709915365893, 107849858943155, 138664104355485, 194129746097679, 323549576829465] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30664297, 30860235, 31056173, 31254615, 31453057, 31654035, 91992891, 93168519, 94359171, 153321485, 155280865, 157265285, 214650079, 217393211, 220171399, 275978673, 279505557, 283077513, 459964455, 465842595, 471795855, 643950237, 652179633, 660514197, 1073250395, 1086966055, 1100856995, 1379893365, 1397527785, 1415387565, 1931850711, 1956538899, 1981542591, 3219751185, 3260898165, 3302570985, 9659253555, 9720582149, 9782694495, 9844806841, 9907712955, 29161746447, 29534420523, 48602910745, 49224034205, 68044075043, 68913647887, 87485239341, 88603261569, 145808732235, 147672102615, 204132225129, 206740943661, 340220375215, 344568239435, 437426196705, 443016307845, 612396675387, 620222830983, 1020661125645, 1033704718305, 3061983376935, 3081424541233, 3101114154915, 9244273623699, 15407122706165, 21569971788631, 27732820871097, 46221368118495, 64709915365893, 107849858943155, 138664104355485, 194129746097679, 323549576829465] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30664297, 30860235, 31056173, 31254615, 31453057, 31654035, 91992891, 93168519, 94359171, 153321485, 155280865, 157265285, 214650079, 217393211, 220171399, 275978673, 279505557, 283077513, 459964455, 465842595, 471795855, 643950237, 652179633, 660514197, 1073250395, 1086966055, 1100856995, 1379893365, 1397527785, 1415387565, 1931850711, 1956538899, 1981542591, 3219751185, 3260898165, 3302570985, 9659253555, 9720582149, 9782694495, 9844806841, 9907712955, 29161746447, 29534420523, 48602910745, 49224034205, 68044075043, 68913647887, 87485239341, 88603261569, 145808732235, 147672102615, 204132225129, 206740943661, 340220375215, 344568239435, 437426196705, 443016307845, 612396675387, 620222830983, 1020661125645, 1033704718305, 3061983376935, 3081424541233, 3101114154915, 9244273623699, 15407122706165, 21569971788631, 27732820871097, 46221368118495, 64709915365893, 107849858943155, 138664104355485, 194129746097679, 323549576829465] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30664297, 30860235, 31056173, 31254615, 31453057, 31654035, 91992891, 93168519, 94359171, 153321485, 155280865, 157265285, 214650079, 217393211, 220171399, 275978673, 279505557, 283077513, 459964455, 465842595, 471795855, 643950237, 652179633, 660514197, 1073250395, 1086966055, 1100856995, 1379893365, 1397527785, 1415387565, 1931850711, 1956538899, 1981542591, 3219751185, 3260898165, 3302570985, 9659253555, 9720582149, 9782694495, 9844806841, 9907712955, 29161746447, 29534420523, 48602910745, 49224034205, 68044075043, 68913647887, 87485239341, 88603261569, 145808732235, 147672102615, 204132225129, 206740943661, 340220375215, 344568239435, 437426196705, 443016307845, 612396675387, 620222830983, 1020661125645, 1033704718305, 3061983376935, 3081424541233, 3101114154915, 9244273623699, 15407122706165, 21569971788631, 27732820871097, 46221368118495, 64709915365893, 107849858943155, 138664104355485, 194129746097679, 323549576829465] : List ℕ), v ∣ 970648730488395 ∧ v < 970648730488395 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30664297, 30860235, 31056173, 31254615, 31453057, 31654035, 91992891, 93168519, 94359171, 153321485, 155280865, 157265285, 214650079, 217393211, 220171399, 275978673, 279505557, 283077513, 459964455, 465842595, 471795855, 643950237, 652179633, 660514197, 1073250395, 1086966055, 1100856995, 1379893365, 1397527785, 1415387565, 1931850711, 1956538899, 1981542591, 3219751185, 3260898165, 3302570985, 9659253555, 9720582149, 9782694495, 9844806841, 9907712955, 29161746447, 29534420523, 48602910745, 49224034205, 68044075043, 68913647887, 87485239341, 88603261569, 145808732235, 147672102615, 204132225129, 206740943661, 340220375215, 344568239435, 437426196705, 443016307845, 612396675387, 620222830983, 1020661125645, 1033704718305, 3061983376935, 3081424541233, 3101114154915, 9244273623699, 15407122706165, 21569971788631, 27732820871097, 46221368118495, 64709915365893, 107849858943155, 138664104355485, 194129746097679, 323549576829465] = some 964427312396401 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 100489, 293907, 297663, 301467, 489845, 496105, 502445, 685783, 694547, 703423, 881721, 892989, 904401, 1469535, 1488315, 1507335, 2057349, 2083641, 2110269, 3428915, 3472735, 3517115, 4408605, 4464945, 4522005, 6172047, 6250923, 6330807, 10286745, 10418205, 10551345, 30664297, 30860235, 31056173, 31254615, 31453057, 31654035, 91992891, 93168519, 94359171, 153321485, 155280865, 157265285, 214650079, 217393211, 220171399, 275978673, 279505557, 283077513, 459964455, 465842595, 471795855, 643950237, 652179633, 660514197, 1073250395, 1086966055, 1100856995, 1379893365, 1397527785, 1415387565, 1931850711, 1956538899, 1981542591, 3219751185, 3260898165, 3302570985, 9659253555, 9720582149, 9782694495, 9844806841, 9907712955, 29161746447, 29534420523, 48602910745, 49224034205, 68044075043, 68913647887, 87485239341, 88603261569, 145808732235, 147672102615, 204132225129, 206740943661, 340220375215, 344568239435, 437426196705, 443016307845, 612396675387, 620222830983, 1020661125645, 1033704718305, 3061983376935, 3081424541233, 3101114154915, 9244273623699, 15407122706165, 21569971788631, 27732820871097, 46221368118495, 64709915365893, 107849858943155, 138664104355485, 194129746097679, 323549576829465] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 964427312396401 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 964427312396401, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_317_4_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 958400796980655 ∧ x < 958400796980655) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 958400796980655 ≤ 10 * hi ∧ hi < 958400796980655 ∧ 1910639726135712 ≤ 958400796980655 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ 958400796980655 ∧ x < 958400796980655 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9597924961, 9659253555, 9720582149, 9782694495, 28793774883, 29161746447, 47989624805, 48602910745, 67185474727, 68044075043, 86381324649, 87485239341, 143968874415, 145808732235, 201556424181, 204132225129, 335927373635, 340220375215, 431906623245, 437426196705, 604669272543, 612396675387, 1007782120905, 1020661125645, 3023346362715, 3042542212637, 3061983376935, 9127626637911, 15212711063185, 21297795488459, 27382879913733, 45638133189555, 63893386465377, 106488977442295, 136914399568665, 191680159396131, 319466932326885] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ≤ 951) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9597924961, 9659253555, 9720582149, 9782694495, 28793774883, 29161746447, 47989624805, 48602910745, 67185474727, 68044075043, 86381324649, 87485239341, 143968874415, 145808732235, 201556424181, 204132225129, 335927373635, 340220375215, 431906623245, 437426196705, 604669272543, 612396675387, 1007782120905, 1020661125645, 3023346362715, 3042542212637, 3061983376935, 9127626637911, 15212711063185, 21297795488459, 27382879913733, 45638133189555, 63893386465377, 106488977442295, 136914399568665, 191680159396131, 319466932326885] : List ℕ), 951 < w) v hv)
  have hpw : ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9597924961, 9659253555, 9720582149, 9782694495, 28793774883, 29161746447, 47989624805, 48602910745, 67185474727, 68044075043, 86381324649, 87485239341, 143968874415, 145808732235, 201556424181, 204132225129, 335927373635, 340220375215, 431906623245, 437426196705, 604669272543, 612396675387, 1007782120905, 1020661125645, 3023346362715, 3042542212637, 3061983376935, 9127626637911, 15212711063185, 21297795488459, 27382879913733, 45638133189555, 63893386465377, 106488977442295, 136914399568665, 191680159396131, 319466932326885] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9597924961, 9659253555, 9720582149, 9782694495, 28793774883, 29161746447, 47989624805, 48602910745, 67185474727, 68044075043, 86381324649, 87485239341, 143968874415, 145808732235, 201556424181, 204132225129, 335927373635, 340220375215, 431906623245, 437426196705, 604669272543, 612396675387, 1007782120905, 1020661125645, 3023346362715, 3042542212637, 3061983376935, 9127626637911, 15212711063185, 21297795488459, 27382879913733, 45638133189555, 63893386465377, 106488977442295, 136914399568665, 191680159396131, 319466932326885] : List ℕ), v ∣ 958400796980655 ∧ v < 958400796980655 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9597924961, 9659253555, 9720582149, 9782694495, 28793774883, 29161746447, 47989624805, 48602910745, 67185474727, 68044075043, 86381324649, 87485239341, 143968874415, 145808732235, 201556424181, 204132225129, 335927373635, 340220375215, 431906623245, 437426196705, 604669272543, 612396675387, 1007782120905, 1020661125645, 3023346362715, 3042542212637, 3061983376935, 9127626637911, 15212711063185, 21297795488459, 27382879913733, 45638133189555, 63893386465377, 106488977442295, 136914399568665, 191680159396131, 319466932326885] = some 952238929154413 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1585, 2191, 2219, 2817, 2853, 4695, 4755, 6573, 6657, 10955, 11095, 14085, 14265, 19719, 19971, 32865, 33285, 97969, 98595, 99221, 99855, 293907, 297663, 489845, 496105, 685783, 694547, 881721, 892989, 1469535, 1488315, 2057349, 2083641, 3428915, 3472735, 4408605, 4464945, 6172047, 6250923, 10286745, 10418205, 30664297, 30860235, 31056173, 31254615, 91992891, 93168519, 153321485, 155280865, 214650079, 217393211, 275978673, 279505557, 459964455, 465842595, 643950237, 652179633, 1073250395, 1086966055, 1379893365, 1397527785, 1931850711, 1956538899, 3219751185, 3260898165, 9597924961, 9659253555, 9720582149, 9782694495, 28793774883, 29161746447, 47989624805, 48602910745, 67185474727, 68044075043, 86381324649, 87485239341, 143968874415, 145808732235, 201556424181, 204132225129, 335927373635, 340220375215, 431906623245, 437426196705, 604669272543, 612396675387, 1007782120905, 1020661125645, 3023346362715, 3042542212637, 3061983376935, 9127626637911, 15212711063185, 21297795488459, 27382879913733, 45638133189555, 63893386465377, 106488977442295, 136914399568665, 191680159396131, 319466932326885] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset 2500 952238929154413 hP0 base_cov_313_317 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 952238929154413, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_313_317 (e f : ℕ) (he1 : 1 ≤ e) (he5 : e ≤ 5) (hf1 : 1 ≤ f) (hf5 : f ≤ 5)
    (hub : 315 * 313 ^ e * 317 ^ f * (319 * 321) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 315 * 313 ^ e * 317 ^ f ∧ x < 315 * 313 ^ e * 317 ^ f) ∧
      ∃ hi : ℕ, Covered P 630 hi ∧ 9 * (315 * 313 ^ e * 317 ^ f) ≤ 10 * hi ∧ hi < 315 * 313 ^ e * 317 ^ f ∧
      624 * sigmaPE 313 e * sigmaPE 317 f ≤ 315 * 313 ^ e * 317 ^ f + hi + 750 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_313_317_1_1
  · simpa [sigmaPE] using cov_313_317_1_2
  · simpa [sigmaPE] using cov_313_317_1_3
  · simpa [sigmaPE] using cov_313_317_1_4
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_317_2_1
  · simpa [sigmaPE] using cov_313_317_2_2
  · simpa [sigmaPE] using cov_313_317_2_3
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_317_3_1
  · simpa [sigmaPE] using cov_313_317_3_2
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_317_4_1
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub

private lemma close_313_317 (ep f1 q2 f2 q3 f3 : ℕ)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq2_lo : 319 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 317 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hweird : (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 317 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 317 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) :
    False := by
  have hp : (313 : ℕ).Prime := by norm_num
  have hq1 : (317 : ℕ).Prime := by norm_num
  have hq20 := hq2.pos; have hq30 := hq3.pos
  set B1 := 315 * 313 ^ ep * 317 ^ f1
  set B2 := B1 * q2 ^ f2
  set n := B2 * q3 ^ f3
  have hn_eq : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 317 ^ f1 * q2 ^ f2 * q3 ^ f3 = n := by dsimp [n, B2, B1]
  rw [hn_eq] at hn hweird hdef
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hcop_315 : ∀ q : ℕ, q.Prime → 11 ≤ q → q.Coprime 315 := fun q hq hqlo =>
    hq.coprime_iff_not_dvd.mpr fun h => by
      rcases hq.dvd_mul.mp (by simpa using h : q ∣ 3 ^ 2 * 5 * 7) with h1 | h7
      · rcases hq.dvd_mul.mp h1 with h3 | h5
        · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
  have hq2_B1 : q2.Coprime B1 := by
    dsimp [B1]
    exact ((hcop_315 q2 hq2 (by omega)).mul_right (((Nat.coprime_primes hq2 hp).mpr (by omega)).pow_right ep)).mul_right (((Nat.coprime_primes hq2 hq1).mpr (by omega)).pow_right f1)
  have hq3_B2 : q3.Coprime B2 := by
    dsimp [B2, B1]
    exact (((hcop_315 q3 hq3 (by omega)).mul_right (((Nat.coprime_primes hq3 hp).mpr (by omega)).pow_right ep)).mul_right (((Nat.coprime_primes hq3 hq1).mpr (by omega)).pow_right f1)).mul_right (((Nat.coprime_primes hq3 hq2).mpr (by omega)).pow_right f2)
  have hB1_def : B1.Deficient := hdef B1 (Nat.mem_properDivisors.mpr ⟨by dsimp [n, B2]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _, lt_trans (lt_mul_of_one_lt_right hB1_pos (Nat.one_lt_pow (by omega) hq2.one_lt)) (lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq3.one_lt))⟩)
  have hB2_def : B2.Deficient := hdef B2 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq3.one_lt)⟩)
  have h12_sig_315 : 12 ∣ ∑ d ∈ (315 : ℕ).divisors, d := by decide
  have h12_sig_B2 : 12 ∣ ∑ d ∈ B2.divisors, d := by
    have hc : (315 : ℕ).Coprime (313 ^ ep * 317 ^ f1 * q2 ^ f2) :=
      (((hcop_315 313 hp (by omega)).pow_left ep).mul_left ((hcop_315 317 hq1 (by omega)).pow_left f1) |>.mul_left ((hcop_315 q2 hq2 (by omega)).pow_left f2)).symm
    have heq : B2 = 315 * (313 ^ ep * 317 ^ f1 * q2 ^ f2) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_315 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h315_dvd_B1 : 315 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 315 _) _
  have h315_dvd_B2 : 315 ∣ B2 := h315_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 315).mul ((by decide : Odd 313).pow)).mul ((by decide : Odd 317).pow)).mul ((hq2.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq3.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 315 * 313 ^ ep * 317 ^ f1 * (319 * 321) < 10 ^ 21 := by
    have hq2g : 319 ≤ q2 ^ f2 := le_trans hq2_lo (Nat.le_self_pow (by omega) q2)
    have hq3g : 321 ≤ q3 ^ f3 := le_trans (by omega : 321 ≤ q3) (Nat.le_self_pow (by omega) q3)
    calc 315 * 313 ^ ep * 317 ^ f1 * (319 * 321)
        = B1 * (319 * 321) := rfl
      _ ≤ B1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq2g hq3g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have hep_le5 : ep ≤ 5 := by
    by_contra h; have h6 : 6 ≤ ep := by omega
    have hle1 := Nat.mul_le_mul_right (319 * 321) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos h6)) (Nat.pow_le_pow_right hq1.pos hf1))
    have hge1 : 10 ^ 21 ≤ 315 * 313 ^ 6 * 317 ^ 1 * (319 * 321) := by norm_num
    omega
  have hf1_le5 : f1 ≤ 5 := by
    by_contra h; have h6 : 6 ≤ f1 := by omega
    have hle1 := Nat.mul_le_mul_right (319 * 321) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos hep)) (Nat.pow_le_pow_right hq1.pos h6))
    have hge1 : 10 ^ 21 ≤ 315 * 313 ^ 1 * 317 ^ 6 * (319 * 321) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 624 * sigmaPE 313 ep * sigmaPE 317 f1 := by
    dsimp [B1]
    have cp : (315 : ℕ).Coprime (313 ^ ep) := (hcop_315 313 hp (by omega)).symm.pow_right ep
    have cq' : (315 * 313 ^ ep).Coprime (317 ^ f1) :=
      (Nat.Coprime.mul_left (hcop_315 317 hq1 (by omega)).symm (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep)).pow_right f1
    rw [sum_divisors_mul_coprime cq', sum_divisors_mul_coprime cp,
        (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
        sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_313_317 ep f1 hep hep_le5 hf1 hf1_le5 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 750 := by rw [hsB1]; exact hslack1'
  have hq2_ub : q2 ≤ 624 := by
    have hlt_p := sigmaPE_mul_pred_lt (p := 313) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := 317) (e := f1) hq1.two_le
    have hsub : (313 - 1) * (317 - 1) * ∑ d ∈ B1.divisors, d ≤ 624 * 313 * 317 * (313 ^ ep * 317 ^ f1) := by
      rw [hsB1]
      calc (313 - 1) * (317 - 1) * (624 * sigmaPE 313 ep * sigmaPE 317 f1)
          = 624 * ((313 - 1) * sigmaPE 313 ep) * ((317 - 1) * sigmaPE 317 f1) := by ring
        _ ≤ 624 * (313 * 313 ^ ep) * (317 * 317 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * 313 * 317 * (313 ^ ep * 317 ^ f1) := by ring
    have h1 : (313 - 1) * (317 - 1) * (2 * B1) = 62112960 * (313 ^ ep * 317 ^ f1) := by dsimp [B1]; ring
    have hdv1_m : 199056 * (313 ^ ep * 317 ^ f1) ≤ (313 - 1) * (317 - 1) * (2 * B1 - ∑ d ∈ B1.divisors, d) := by
      rw [Nat.mul_sub_left_distrib, h1]; omega
    set sB1 := ∑ d ∈ B1.divisors, d
    set dv1 := 2 * B1 - sB1
    have hsB1_lt : sB1 < 2 * B1 := def_sig hB1_pos hB1_def
    have hsB1_pos : 0 < sB1 := by
      have hmem1 : 1 ∈ B1.divisors := Nat.one_mem_divisors.mpr hB1_pos.ne'
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem1)
    have hsig_n_eq : ∑ d ∈ n.divisors, d = sB1 * sigmaPE q2 f2 * sigmaPE q3 f3 := by
      dsimp [n, B2]
      rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3), sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2),
          sum_divisors_prime_pow_eq_sigmaPE hq2 f2, sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
    have hlt2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
    have hlt3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
    have hlt3' : (q2 - 1) * sigmaPE q3 f3 ≤ q2 * q3 ^ f3 := by
      have hsub3 : (q2 - 1) * q3 ≤ q2 * (q3 - 1) := by
        have := Nat.mul_sub_left_distrib q2 q3 1; have := Nat.mul_sub_right_distrib q2 1 q3; omega
      have ha : (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3) ≤ (q3 - 1) * (q2 * q3 ^ f3) :=
        calc (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3) = (q2 - 1) * ((q3 - 1) * sigmaPE q3 f3) := by ring
          _ ≤ (q2 - 1) * (q3 * q3 ^ f3) := Nat.mul_le_mul_left _ hlt3.le
          _ = ((q2 - 1) * q3) * q3 ^ f3 := by ring
          _ ≤ (q2 * (q3 - 1)) * q3 ^ f3 := Nat.mul_le_mul_right _ hsub3
          _ = (q3 - 1) * (q2 * q3 ^ f3) := by ring
      exact Nat.le_of_mul_le_mul_left ha (by omega)
    have hmul : 2 * B1 * (q2 - 1) ^ 2 < sB1 * q2 ^ 2 := by
      have hlt_a : 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3) < sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) :=
        calc 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3) = (q2 - 1) ^ 2 * (2 * n) := by dsimp [n, B2]; ring
          _ < (q2 - 1) ^ 2 * ∑ d ∈ n.divisors, d := Nat.mul_lt_mul_of_pos_left hsig_gt (Nat.pow_pos (by omega))
          _ = sB1 * ((q2 - 1) * sigmaPE q2 f2) * ((q2 - 1) * sigmaPE q3 f3) := by rw [hsig_n_eq]; ring
          _ < sB1 * (q2 * q2 ^ f2) * (q2 * q3 ^ f3) := Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt2 hsB1_pos) hlt3' (by positivity)
          _ = sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hlt_a
    have hdv1_q2 : dv1 * q2 < 4 * B1 := by
      have h1d : sB1 + dv1 = 2 * B1 := by omega
      have hq2_sq : (q2 - 1) ^ 2 + 2 * q2 = q2 ^ 2 + 1 := by zify [show 1 ≤ q2 by omega]; ring
      have h2d : 2 * B1 * (q2 ^ 2 + 1) < sB1 * q2 ^ 2 + 4 * B1 * q2 := by
        have ha : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 ^ 2 + 1) := by rw [hq2_sq]
        have hb : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 - 1) ^ 2 + 4 * B1 * q2 := by ring
        omega
      have h3d : (sB1 + dv1) * q2 ^ 2 = sB1 * q2 ^ 2 + dv1 * q2 ^ 2 := by ring
      have hsubd : dv1 * q2 ^ 2 < 4 * B1 * q2 := by
        rw [h1d] at h3d
        have h4d : 2 * B1 * (q2 ^ 2 + 1) = 2 * B1 * q2 ^ 2 + 2 * B1 := by ring
        omega
      have hmuld : (dv1 * q2) * q2 < (4 * B1) * q2 := by
        calc (dv1 * q2) * q2 = dv1 * q2 ^ 2 := by ring
          _ < 4 * B1 * q2 := hsubd
      exact Nat.lt_of_mul_lt_mul_right hmuld
    have hq2_final : 199056 * q2 < 124225920 := by
      have hlt_tot : (199056 * q2) * (313 ^ ep * 317 ^ f1) < 124225920 * (313 ^ ep * 317 ^ f1) :=
        calc (199056 * q2) * (313 ^ ep * 317 ^ f1) = 199056 * (313 ^ ep * 317 ^ f1) * q2 := by ring
          _ ≤ (313 - 1) * (317 - 1) * dv1 * q2 := Nat.mul_le_mul_right q2 hdv1_m
          _ = (313 - 1) * (317 - 1) * (dv1 * q2) := by ring
          _ < (313 - 1) * (317 - 1) * (4 * B1) := Nat.mul_lt_mul_of_pos_left hdv1_q2 (by decide)
          _ = 124225920 * (313 ^ ep * 317 ^ f1) := by dsimp [B1]; ring
      exact Nat.lt_of_mul_lt_mul_right hlt_tot
    omega
  have hB1_big : 315 * 313 * 317 ≤ B1 := by
    dsimp [B1]
    calc 315 * 313 * 317 = 315 * (313 * 317) := by ring
      _ ≤ 315 * (313 ^ ep * 317 ^ f1) := Nat.mul_le_mul_left 315 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 313) (Nat.le_self_pow (by omega) 317))
      _ = 315 * 313 ^ ep * 317 ^ f1 := by ring
  have hstep_q2 : 630 * q2 + 630 ≤ hi1 + 1 := by omega
  obtain ⟨P2, hP2, hc2⟩ := cov_mul_qpow_full hq2 hq2_B1 hB1_pos (by decide) (by omega) hratio1 hP1 hc1 hstep_q2 f2 hf2
  set hi2 := hi1 * sigmaPE q2 f2 + B1 * sigmaPE q2 (f2 - 1)
  have hsig_ge_q2 : q2 ^ f2 ≤ sigmaPE q2 f2 := by
    have hf2_eq : f2 = (f2 - 1) + 1 := by omega
    have h1 : sigmaPE q2 ((f2 - 1) + 1) = sigmaPE q2 (f2 - 1) + q2 ^ ((f2 - 1) + 1) := rfl
    rw [← hf2_eq] at h1; omega
  have hhi2_big : 9 * B2 ≤ 10 * hi2 := by
    dsimp [B2, hi2]
    calc 9 * (B1 * q2 ^ f2) = (9 * B1) * q2 ^ f2 := by ring
      _ ≤ (10 * hi1) * sigmaPE q2 f2 := Nat.mul_le_mul hratio1 hsig_ge_q2
      _ = 10 * (hi1 * sigmaPE q2 f2) := by ring
      _ ≤ 10 * (hi1 * sigmaPE q2 f2 + B1 * sigmaPE q2 (f2 - 1)) := Nat.mul_le_mul_left 10 (Nat.le_add_right _ _)
  have hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2 := by
    have hsB2_eq : ∑ d ∈ B2.divisors, d = (∑ d ∈ B1.divisors, d) * sigmaPE q2 f2 := by
      dsimp [B2]; rw [sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2), sum_divisors_prime_pow_eq_sigmaPE hq2 f2]
    have hB2_hi2 : B2 + hi2 = (B1 + hi1) * sigmaPE q2 f2 := by
      have hf2_eq : f2 = (f2 - 1) + 1 := by omega
      have hs : sigmaPE q2 f2 = sigmaPE q2 (f2 - 1) + q2 ^ f2 := by
        have h1 : sigmaPE q2 ((f2 - 1) + 1) = sigmaPE q2 (f2 - 1) + q2 ^ ((f2 - 1) + 1) := rfl
        rwa [← hf2_eq] at h1
      dsimp [B2, hi2]; rw [hs]; ring
    have hdiff_le : (∑ d ∈ B2.divisors, d) - (B2 + hi2) ≤ 750 * sigmaPE q2 f2 := by
      rw [hsB2_eq, hB2_hi2]
      have : (∑ d ∈ B1.divisors, d) * sigmaPE q2 f2 ≤ (B1 + hi1 + 750) * sigmaPE q2 f2 := Nat.mul_le_mul_right _ hslack1
      have : (B1 + hi1 + 750) * sigmaPE q2 f2 = (B1 + hi1) * sigmaPE q2 f2 + 750 * sigmaPE q2 f2 := by ring
      omega
    have hsig_lt : sigmaPE q2 f2 < 2 * q2 ^ f2 := sigmaPE_lt_two_mul_pow hq2.two_le
    calc 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2))
        ≤ 20000 * (750 * sigmaPE q2 f2) := Nat.mul_le_mul_left _ hdiff_le
      _ ≤ 20000 * (750 * (2 * q2 ^ f2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsig_lt.le)
      _ = (30000000) * q2 ^ f2 := by ring
      _ ≤ B1 * q2 ^ f2 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 30000000 ≤ 315 * 313 * 317) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 7 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 7 ≤ 315 * 313 * 317) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 31254615 ∧ x < 31254615 := (by decide : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 317, 939, 951] : List ℕ).toFinset, y ∣ 31254615 ∧ y < 31254615) x hx
    have hd1 : 31254615 ∣ B1 := by
      dsimp [B1]
      calc 31254615 = 315 * 313 ^ 1 * 317 ^ 1 := by norm_num
        _ ∣ 315 * 313 ^ ep * 317 ^ f1 := mul_dvd_mul (mul_dvd_mul_left 315 (Nat.pow_dvd_pow 313 hep)) (Nat.pow_dvd_pow 317 hf1)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))⟩
  by_cases hq3_sm : 630 * q3 + 630 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq3 hq3_B2 (by decide) (by omega) hP2 hc2 hq3_sm f3 hf3
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 630
    · obtain ⟨t, ht, hsum⟩ := base_mod12_313_317 e he0 he_mod12
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 _) hn_pos)) hsum)
    · have he_hi : e ≤ hi2 * q3 ^ f3 := by
        have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ B2.divisors, d) * sigmaPE q3 f3 := by
          dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3), sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
        have hlt3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
        have hsB2_lt := def_sig hB2_pos hB2_def
        have hq3_mul : (q3 - 1) * ∑ d ∈ n.divisors, d ≤ 2 * B2 * q3 * q3 ^ f3 := by
          rw [hsig_n_eq]
          calc (q3 - 1) * ((∑ d ∈ B2.divisors, d) * sigmaPE q3 f3)
              = (∑ d ∈ B2.divisors, d) * ((q3 - 1) * sigmaPE q3 f3) := by ring
            _ ≤ (2 * B2) * (q3 * q3 ^ f3) := Nat.mul_le_mul hsB2_lt.le hlt3.le
            _ = 2 * B2 * q3 * q3 ^ f3 := by ring
        have h2n_eq : (q3 - 1) * (2 * n) = 2 * B2 * (q3 - 1) * q3 ^ f3 := by dsimp [n]; ring
        have hsub_n : (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := by
          dsimp [e]; rw [Nat.mul_sub_left_distrib, h2n_eq]
          have : 2 * B2 * q3 * q3 ^ f3 = 2 * B2 * (q3 - 1) * q3 ^ f3 + 2 * B2 * q3 ^ f3 := by
            zify [show 1 ≤ q3 by omega]; ring
          omega
        have h2b_hi : 2 * B2 ≤ (q3 - 1) * hi2 := by
          have hq3_ge : 299 ≤ q3 - 1 := by omega
          have h10 : (2 * B2) * 10 ≤ ((q3 - 1) * hi2) * 10 := by
            calc (2 * B2) * 10 = 20 * B2 := by ring
              _ ≤ 299 * (9 * B2) := by omega
              _ ≤ (q3 - 1) * (10 * hi2) := Nat.mul_le_mul hq3_ge hhi2_big
              _ = ((q3 - 1) * hi2) * 10 := by ring
          exact Nat.le_of_mul_le_mul_right h10 (by decide)
        exact Nat.le_of_mul_le_mul_left (by
          calc (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := hsub_n
            _ ≤ ((q3 - 1) * hi2) * q3 ^ f3 := Nat.mul_le_mul_right _ h2b_hi
            _ = (q3 - 1) * (hi2 * q3 ^ f3) := by ring) (by omega)
      obtain ⟨t, ht, hsum⟩ := hc3 e (by omega) he_hi
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3 (dvd_refl _) hn_pos)) hsum)
  · have hf3_eq1 : f3 = 1 := by
      by_contra hne; have hf3_ge2 : 2 ≤ f3 := by omega
      have hB2_huge : 315 * 313 * 317 * 319 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq2_lo (Nat.le_self_pow (by omega) q2))
      have hq3_big : 10 ^ 6 ≤ q3 := by
        have : 9 * (315 * 313 * 317 * 319) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (315 * 313 * 317 * 319) * (10 ^ 6) ^ 2 := by norm_num
          _ ≤ B2 * q3 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq3_big 2)
          _ ≤ B2 * q3 ^ f3 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq30 hf3_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf3_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_315_mul_q3 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq3 (by omega) hq3_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_313_317
      h315_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma base_cov_313_331 : Covered ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 630 2500 :=
  cov_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] 630 2500 (by decide) (by decide +kernel)
private lemma base_mod12_313_331 : ∀ s, s ≤ 630 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] 630 (by decide) (by decide +kernel)

private lemma cov_313_331_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 32634945 ∧ x < 32634945) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 32634945 ≤ 10 * hi ∧ hi < 32634945 ∧ 65050752 ≤ 32634945 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 32634945 ∧ x < 32634945 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 310809, 518015, 725221, 932427, 1554045, 2175663, 3626105, 4662135, 6526989, 10878315] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 310809, 518015, 725221, 932427, 1554045, 2175663, 3626105, 4662135, 6526989, 10878315] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 310809, 518015, 725221, 932427, 1554045, 2175663, 3626105, 4662135, 6526989, 10878315] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 310809, 518015, 725221, 932427, 1554045, 2175663, 3626105, 4662135, 6526989, 10878315] : List ℕ), v ∣ 32634945 ∧ v < 32634945 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 310809, 518015, 725221, 932427, 1554045, 2175663, 3626105, 4662135, 6526989, 10878315] = some 32415107 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 310809, 518015, 725221, 932427, 1554045, 2175663, 3626105, 4662135, 6526989, 10878315] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 32415107 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 32415107, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 10802166795 ∧ x < 10802166795) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 10802166795 ≤ 10 * hi ∧ hi < 10802166795 ∧ 21531994848 ≤ 10802166795 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 10802166795 ∧ x < 10802166795 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 102877779, 171462965, 240048151, 308633337, 514388895, 720144453, 1200240755, 1543166685, 2160433359, 3600722265] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 102877779, 171462965, 240048151, 308633337, 514388895, 720144453, 1200240755, 1543166685, 2160433359, 3600722265] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 102877779, 171462965, 240048151, 308633337, 514388895, 720144453, 1200240755, 1543166685, 2160433359, 3600722265] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 102877779, 171462965, 240048151, 308633337, 514388895, 720144453, 1200240755, 1543166685, 2160433359, 3600722265] : List ℕ), v ∣ 10802166795 ∧ v < 10802166795 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 102877779, 171462965, 240048151, 308633337, 514388895, 720144453, 1200240755, 1543166685, 2160433359, 3600722265] = some 10729827353 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 102877779, 171462965, 240048151, 308633337, 514388895, 720144453, 1200240755, 1543166685, 2160433359, 3600722265] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 10729827353 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 10729827353, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_1_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3575517209145 ∧ x < 3575517209145) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3575517209145 ≤ 10 * hi ∧ hi < 3575517209145 ∧ 7127090490624 ≤ 3575517209145 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 3575517209145 ∧ x < 3575517209145 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 34052544849, 56754241415, 79455937981, 102157634547, 170262724245, 238367813943, 397279689905, 510788172735, 715103441829, 1191839069715] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 34052544849, 56754241415, 79455937981, 102157634547, 170262724245, 238367813943, 397279689905, 510788172735, 715103441829, 1191839069715] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 34052544849, 56754241415, 79455937981, 102157634547, 170262724245, 238367813943, 397279689905, 510788172735, 715103441829, 1191839069715] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 34052544849, 56754241415, 79455937981, 102157634547, 170262724245, 238367813943, 397279689905, 510788172735, 715103441829, 1191839069715] : List ℕ), v ∣ 3575517209145 ∧ v < 3575517209145 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 34052544849, 56754241415, 79455937981, 102157634547, 170262724245, 238367813943, 397279689905, 510788172735, 715103441829, 1191839069715] = some 3551573280779 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 34052544849, 56754241415, 79455937981, 102157634547, 170262724245, 238367813943, 397279689905, 510788172735, 715103441829, 1191839069715] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 3551573280779 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3551573280779, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_1_4 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1183496196226995 ∧ x < 1183496196226995) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1183496196226995 ≤ 10 * hi ∧ hi < 1183496196226995 ∧ 2359066952592480 ≤ 1183496196226995 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 1183496196226995 ∧ x < 1183496196226995 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 12003612721, 34052544849, 36010838163, 56754241415, 60018063605, 79455937981, 84025289047, 102157634547, 108032514489, 170262724245, 180054190815, 238367813943, 252075867141, 397279689905, 420126445235, 510788172735, 540162572445, 715103441829, 756227601423, 1191839069715, 1260379335705, 3575517209145, 3757130781673, 3781138007115, 11271392345019, 18785653908365, 26299915471711, 33814177035057, 56356961725095, 78899746415133, 131499577358555, 169070885175285, 236699239245399, 394498732075665] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 12003612721, 34052544849, 36010838163, 56754241415, 60018063605, 79455937981, 84025289047, 102157634547, 108032514489, 170262724245, 180054190815, 238367813943, 252075867141, 397279689905, 420126445235, 510788172735, 540162572445, 715103441829, 756227601423, 1191839069715, 1260379335705, 3575517209145, 3757130781673, 3781138007115, 11271392345019, 18785653908365, 26299915471711, 33814177035057, 56356961725095, 78899746415133, 131499577358555, 169070885175285, 236699239245399, 394498732075665] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 12003612721, 34052544849, 36010838163, 56754241415, 60018063605, 79455937981, 84025289047, 102157634547, 108032514489, 170262724245, 180054190815, 238367813943, 252075867141, 397279689905, 420126445235, 510788172735, 540162572445, 715103441829, 756227601423, 1191839069715, 1260379335705, 3575517209145, 3757130781673, 3781138007115, 11271392345019, 18785653908365, 26299915471711, 33814177035057, 56356961725095, 78899746415133, 131499577358555, 169070885175285, 236699239245399, 394498732075665] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 12003612721, 34052544849, 36010838163, 56754241415, 60018063605, 79455937981, 84025289047, 102157634547, 108032514489, 170262724245, 180054190815, 238367813943, 252075867141, 397279689905, 420126445235, 510788172735, 540162572445, 715103441829, 756227601423, 1191839069715, 1260379335705, 3575517209145, 3757130781673, 3781138007115, 11271392345019, 18785653908365, 26299915471711, 33814177035057, 56356961725095, 78899746415133, 131499577358555, 169070885175285, 236699239245399, 394498732075665] : List ℕ), v ∣ 1183496196226995 ∧ v < 1183496196226995 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 12003612721, 34052544849, 36010838163, 56754241415, 60018063605, 79455937981, 84025289047, 102157634547, 108032514489, 170262724245, 180054190815, 238367813943, 252075867141, 397279689905, 420126445235, 510788172735, 540162572445, 715103441829, 756227601423, 1191839069715, 1260379335705, 3575517209145, 3757130781673, 3781138007115, 11271392345019, 18785653908365, 26299915471711, 33814177035057, 56356961725095, 78899746415133, 131499577358555, 169070885175285, 236699239245399, 394498732075665] = some 1175570756364785 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 98595, 103603, 104265, 109561, 310809, 328683, 518015, 547805, 725221, 766927, 932427, 986049, 1554045, 1643415, 2175663, 2300781, 3626105, 3834635, 4662135, 4930245, 6526989, 6902343, 10878315, 11503905, 32634945, 34292593, 34511715, 36264691, 102877779, 108794073, 171462965, 181323455, 240048151, 253852837, 308633337, 326382219, 514388895, 543970365, 720144453, 761558511, 1200240755, 1269264185, 1543166685, 1631911095, 2160433359, 2284675533, 3600722265, 3807792555, 10802166795, 11350848283, 11423377665, 12003612721, 34052544849, 36010838163, 56754241415, 60018063605, 79455937981, 84025289047, 102157634547, 108032514489, 170262724245, 180054190815, 238367813943, 252075867141, 397279689905, 420126445235, 510788172735, 540162572445, 715103441829, 756227601423, 1191839069715, 1260379335705, 3575517209145, 3757130781673, 3781138007115, 11271392345019, 18785653908365, 26299915471711, 33814177035057, 56356961725095, 78899746415133, 131499577358555, 169070885175285, 236699239245399, 394498732075665] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 1175570756364785 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1175570756364785, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 10214737785 ∧ x < 10214737785) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 10214737785 ≤ 10 * hi ∧ hi < 10214737785 ∧ 20361092544 ≤ 10214737785 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 10214737785 ∧ x < 10214737785 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30860235, 32427739, 32634945, 97283217, 162138695, 226994173, 291849651, 486416085, 680982519, 1134970865, 1459248255, 2042947557, 3404912595] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30860235, 32427739, 32634945, 97283217, 162138695, 226994173, 291849651, 486416085, 680982519, 1134970865, 1459248255, 2042947557, 3404912595] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30860235, 32427739, 32634945, 97283217, 162138695, 226994173, 291849651, 486416085, 680982519, 1134970865, 1459248255, 2042947557, 3404912595] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30860235, 32427739, 32634945, 97283217, 162138695, 226994173, 291849651, 486416085, 680982519, 1134970865, 1459248255, 2042947557, 3404912595] : List ℕ), v ∣ 10214737785 ∧ v < 10214737785 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30860235, 32427739, 32634945, 97283217, 162138695, 226994173, 291849651, 486416085, 680982519, 1134970865, 1459248255, 2042947557, 3404912595] = some 10146354059 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30860235, 32427739, 32634945, 97283217, 162138695, 226994173, 291849651, 486416085, 680982519, 1134970865, 1459248255, 2042947557, 3404912595] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 10146354059 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 10146354059, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_2_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3381078206835 ∧ x < 3381078206835) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3381078206835 ≤ 10 * hi ∧ hi < 3381078206835 ∧ 6739582960656 ≤ 3381078206835 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 3381078206835 ∧ x < 3381078206835 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 97283217, 102877779, 162138695, 171462965, 226994173, 240048151, 291849651, 308633337, 486416085, 514388895, 680982519, 720144453, 1134970865, 1200240755, 1459248255, 1543166685, 2042947557, 2160433359, 3404912595, 3600722265, 10214737785, 10733581609, 10802166795, 32200744827, 53667908045, 75135071263, 96602234481, 161003724135, 225405213789, 375675356315, 483011172405, 676215641367, 1127026068945] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 97283217, 102877779, 162138695, 171462965, 226994173, 240048151, 291849651, 308633337, 486416085, 514388895, 680982519, 720144453, 1134970865, 1200240755, 1459248255, 1543166685, 2042947557, 2160433359, 3404912595, 3600722265, 10214737785, 10733581609, 10802166795, 32200744827, 53667908045, 75135071263, 96602234481, 161003724135, 225405213789, 375675356315, 483011172405, 676215641367, 1127026068945] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 97283217, 102877779, 162138695, 171462965, 226994173, 240048151, 291849651, 308633337, 486416085, 514388895, 680982519, 720144453, 1134970865, 1200240755, 1459248255, 1543166685, 2042947557, 2160433359, 3404912595, 3600722265, 10214737785, 10733581609, 10802166795, 32200744827, 53667908045, 75135071263, 96602234481, 161003724135, 225405213789, 375675356315, 483011172405, 676215641367, 1127026068945] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 97283217, 102877779, 162138695, 171462965, 226994173, 240048151, 291849651, 308633337, 486416085, 514388895, 680982519, 720144453, 1134970865, 1200240755, 1459248255, 1543166685, 2042947557, 2160433359, 3404912595, 3600722265, 10214737785, 10733581609, 10802166795, 32200744827, 53667908045, 75135071263, 96602234481, 161003724135, 225405213789, 375675356315, 483011172405, 676215641367, 1127026068945] : List ℕ), v ∣ 3381078206835 ∧ v < 3381078206835 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 97283217, 102877779, 162138695, 171462965, 226994173, 240048151, 291849651, 308633337, 486416085, 514388895, 680982519, 720144453, 1134970865, 1200240755, 1459248255, 1543166685, 2042947557, 2160433359, 3404912595, 3600722265, 10214737785, 10733581609, 10802166795, 32200744827, 53667908045, 75135071263, 96602234481, 161003724135, 225405213789, 375675356315, 483011172405, 676215641367, 1127026068945] = some 3358504753121 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 97283217, 102877779, 162138695, 171462965, 226994173, 240048151, 291849651, 308633337, 486416085, 514388895, 680982519, 720144453, 1134970865, 1200240755, 1459248255, 1543166685, 2042947557, 2160433359, 3404912595, 3600722265, 10214737785, 10733581609, 10802166795, 32200744827, 53667908045, 75135071263, 96602234481, 161003724135, 225405213789, 375675356315, 483011172405, 676215641367, 1127026068945] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 3358504753121 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3358504753121, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_2_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1119136886462385 ∧ x < 1119136886462385) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1119136886462385 ≤ 10 * hi ∧ hi < 1119136886462385 ∧ 2230802021305728 ≤ 1119136886462385 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 1119136886462385 ∧ x < 1119136886462385 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 36264691, 97283217, 102877779, 108794073, 162138695, 171462965, 181323455, 226994173, 240048151, 253852837, 291849651, 308633337, 326382219, 486416085, 514388895, 543970365, 680982519, 720144453, 761558511, 1134970865, 1200240755, 1269264185, 1459248255, 1543166685, 1631911095, 2042947557, 2160433359, 2284675533, 3404912595, 3600722265, 3807792555, 10214737785, 10733581609, 10802166795, 11350848283, 11423377665, 32200744827, 34052544849, 53667908045, 56754241415, 75135071263, 79455937981, 96602234481, 102157634547, 161003724135, 170262724245, 225405213789, 238367813943, 375675356315, 397279689905, 483011172405, 510788172735, 676215641367, 715103441829, 1127026068945, 1191839069715, 3381078206835, 3552815512579, 3575517209145, 10658446537737, 17764077562895, 24869708588053, 31975339613211, 53292232688685, 74609125764159, 124348542940265, 159876698066055, 223827377292477, 373045628820795] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 36264691, 97283217, 102877779, 108794073, 162138695, 171462965, 181323455, 226994173, 240048151, 253852837, 291849651, 308633337, 326382219, 486416085, 514388895, 543970365, 680982519, 720144453, 761558511, 1134970865, 1200240755, 1269264185, 1459248255, 1543166685, 1631911095, 2042947557, 2160433359, 2284675533, 3404912595, 3600722265, 3807792555, 10214737785, 10733581609, 10802166795, 11350848283, 11423377665, 32200744827, 34052544849, 53667908045, 56754241415, 75135071263, 79455937981, 96602234481, 102157634547, 161003724135, 170262724245, 225405213789, 238367813943, 375675356315, 397279689905, 483011172405, 510788172735, 676215641367, 715103441829, 1127026068945, 1191839069715, 3381078206835, 3552815512579, 3575517209145, 10658446537737, 17764077562895, 24869708588053, 31975339613211, 53292232688685, 74609125764159, 124348542940265, 159876698066055, 223827377292477, 373045628820795] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 36264691, 97283217, 102877779, 108794073, 162138695, 171462965, 181323455, 226994173, 240048151, 253852837, 291849651, 308633337, 326382219, 486416085, 514388895, 543970365, 680982519, 720144453, 761558511, 1134970865, 1200240755, 1269264185, 1459248255, 1543166685, 1631911095, 2042947557, 2160433359, 2284675533, 3404912595, 3600722265, 3807792555, 10214737785, 10733581609, 10802166795, 11350848283, 11423377665, 32200744827, 34052544849, 53667908045, 56754241415, 75135071263, 79455937981, 96602234481, 102157634547, 161003724135, 170262724245, 225405213789, 238367813943, 375675356315, 397279689905, 483011172405, 510788172735, 676215641367, 715103441829, 1127026068945, 1191839069715, 3381078206835, 3552815512579, 3575517209145, 10658446537737, 17764077562895, 24869708588053, 31975339613211, 53292232688685, 74609125764159, 124348542940265, 159876698066055, 223827377292477, 373045628820795] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 36264691, 97283217, 102877779, 108794073, 162138695, 171462965, 181323455, 226994173, 240048151, 253852837, 291849651, 308633337, 326382219, 486416085, 514388895, 543970365, 680982519, 720144453, 761558511, 1134970865, 1200240755, 1269264185, 1459248255, 1543166685, 1631911095, 2042947557, 2160433359, 2284675533, 3404912595, 3600722265, 3807792555, 10214737785, 10733581609, 10802166795, 11350848283, 11423377665, 32200744827, 34052544849, 53667908045, 56754241415, 75135071263, 79455937981, 96602234481, 102157634547, 161003724135, 170262724245, 225405213789, 238367813943, 375675356315, 397279689905, 483011172405, 510788172735, 676215641367, 715103441829, 1127026068945, 1191839069715, 3381078206835, 3552815512579, 3575517209145, 10658446537737, 17764077562895, 24869708588053, 31975339613211, 53292232688685, 74609125764159, 124348542940265, 159876698066055, 223827377292477, 373045628820795] : List ℕ), v ∣ 1119136886462385 ∧ v < 1119136886462385 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 36264691, 97283217, 102877779, 108794073, 162138695, 171462965, 181323455, 226994173, 240048151, 253852837, 291849651, 308633337, 326382219, 486416085, 514388895, 543970365, 680982519, 720144453, 761558511, 1134970865, 1200240755, 1269264185, 1459248255, 1543166685, 1631911095, 2042947557, 2160433359, 2284675533, 3404912595, 3600722265, 3807792555, 10214737785, 10733581609, 10802166795, 11350848283, 11423377665, 32200744827, 34052544849, 53667908045, 56754241415, 75135071263, 79455937981, 96602234481, 102157634547, 161003724135, 170262724245, 225405213789, 238367813943, 375675356315, 397279689905, 483011172405, 510788172735, 676215641367, 715103441829, 1127026068945, 1191839069715, 3381078206835, 3552815512579, 3575517209145, 10658446537737, 17764077562895, 24869708588053, 31975339613211, 53292232688685, 74609125764159, 124348542940265, 159876698066055, 223827377292477, 373045628820795] = some 1111665134842643 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30860235, 32427739, 32634945, 34292593, 34511715, 36264691, 97283217, 102877779, 108794073, 162138695, 171462965, 181323455, 226994173, 240048151, 253852837, 291849651, 308633337, 326382219, 486416085, 514388895, 543970365, 680982519, 720144453, 761558511, 1134970865, 1200240755, 1269264185, 1459248255, 1543166685, 1631911095, 2042947557, 2160433359, 2284675533, 3404912595, 3600722265, 3807792555, 10214737785, 10733581609, 10802166795, 11350848283, 11423377665, 32200744827, 34052544849, 53667908045, 56754241415, 75135071263, 79455937981, 96602234481, 102157634547, 161003724135, 170262724245, 225405213789, 238367813943, 375675356315, 397279689905, 483011172405, 510788172735, 676215641367, 715103441829, 1127026068945, 1191839069715, 3381078206835, 3552815512579, 3575517209145, 10658446537737, 17764077562895, 24869708588053, 31975339613211, 53292232688685, 74609125764159, 124348542940265, 159876698066055, 223827377292477, 373045628820795] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 1111665134842643 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1111665134842643, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_3_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3197212926705 ∧ x < 3197212926705) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3197212926705 ≤ 10 * hi ∧ hi < 3197212926705 ∧ 6373022173440 ≤ 3197212926705 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 3197212926705 ∧ x < 3197212926705 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9659253555, 10149882307, 10214737785, 30449646921, 50749411535, 71049176149, 91348940763, 152248234605, 213147528447, 355245880745, 456744703815, 639442585341, 1065737642235] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9659253555, 10149882307, 10214737785, 30449646921, 50749411535, 71049176149, 91348940763, 152248234605, 213147528447, 355245880745, 456744703815, 639442585341, 1065737642235] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9659253555, 10149882307, 10214737785, 30449646921, 50749411535, 71049176149, 91348940763, 152248234605, 213147528447, 355245880745, 456744703815, 639442585341, 1065737642235] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9659253555, 10149882307, 10214737785, 30449646921, 50749411535, 71049176149, 91348940763, 152248234605, 213147528447, 355245880745, 456744703815, 639442585341, 1065737642235] : List ℕ), v ∣ 3197212926705 ∧ v < 3197212926705 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9659253555, 10149882307, 10214737785, 30449646921, 50749411535, 71049176149, 91348940763, 152248234605, 213147528447, 355245880745, 456744703815, 639442585341, 1065737642235] = some 3175809246035 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9659253555, 10149882307, 10214737785, 30449646921, 50749411535, 71049176149, 91348940763, 152248234605, 213147528447, 355245880745, 456744703815, 639442585341, 1065737642235] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 3175809246035 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3175809246035, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_3_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1058277478739355 ∧ x < 1058277478739355) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1058277478739355 ≤ 10 * hi ∧ hi < 1058277478739355 ∧ 2109489535258560 ≤ 1058277478739355 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 1058277478739355 ∧ x < 1058277478739355 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30664297, 30860235, 32427739, 32634945, 34292593, 34511715, 91992891, 97283217, 102877779, 153321485, 162138695, 171462965, 214650079, 226994173, 240048151, 275978673, 291849651, 308633337, 459964455, 486416085, 514388895, 643950237, 680982519, 720144453, 1073250395, 1134970865, 1200240755, 1379893365, 1459248255, 1543166685, 1931850711, 2042947557, 2160433359, 3219751185, 3404912595, 3600722265, 9659253555, 10149882307, 10214737785, 10733581609, 10802166795, 30449646921, 32200744827, 50749411535, 53667908045, 71049176149, 75135071263, 91348940763, 96602234481, 152248234605, 161003724135, 213147528447, 225405213789, 355245880745, 375675356315, 456744703815, 483011172405, 639442585341, 676215641367, 1065737642235, 1127026068945, 3197212926705, 3359611043617, 3381078206835, 10078833130851, 16798055218085, 23517277305319, 30236499392553, 50394165654255, 70551831915957, 117586386526595, 151182496962765, 211655495747871, 352759159579785] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30664297, 30860235, 32427739, 32634945, 34292593, 34511715, 91992891, 97283217, 102877779, 153321485, 162138695, 171462965, 214650079, 226994173, 240048151, 275978673, 291849651, 308633337, 459964455, 486416085, 514388895, 643950237, 680982519, 720144453, 1073250395, 1134970865, 1200240755, 1379893365, 1459248255, 1543166685, 1931850711, 2042947557, 2160433359, 3219751185, 3404912595, 3600722265, 9659253555, 10149882307, 10214737785, 10733581609, 10802166795, 30449646921, 32200744827, 50749411535, 53667908045, 71049176149, 75135071263, 91348940763, 96602234481, 152248234605, 161003724135, 213147528447, 225405213789, 355245880745, 375675356315, 456744703815, 483011172405, 639442585341, 676215641367, 1065737642235, 1127026068945, 3197212926705, 3359611043617, 3381078206835, 10078833130851, 16798055218085, 23517277305319, 30236499392553, 50394165654255, 70551831915957, 117586386526595, 151182496962765, 211655495747871, 352759159579785] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30664297, 30860235, 32427739, 32634945, 34292593, 34511715, 91992891, 97283217, 102877779, 153321485, 162138695, 171462965, 214650079, 226994173, 240048151, 275978673, 291849651, 308633337, 459964455, 486416085, 514388895, 643950237, 680982519, 720144453, 1073250395, 1134970865, 1200240755, 1379893365, 1459248255, 1543166685, 1931850711, 2042947557, 2160433359, 3219751185, 3404912595, 3600722265, 9659253555, 10149882307, 10214737785, 10733581609, 10802166795, 30449646921, 32200744827, 50749411535, 53667908045, 71049176149, 75135071263, 91348940763, 96602234481, 152248234605, 161003724135, 213147528447, 225405213789, 355245880745, 375675356315, 456744703815, 483011172405, 639442585341, 676215641367, 1065737642235, 1127026068945, 3197212926705, 3359611043617, 3381078206835, 10078833130851, 16798055218085, 23517277305319, 30236499392553, 50394165654255, 70551831915957, 117586386526595, 151182496962765, 211655495747871, 352759159579785] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30664297, 30860235, 32427739, 32634945, 34292593, 34511715, 91992891, 97283217, 102877779, 153321485, 162138695, 171462965, 214650079, 226994173, 240048151, 275978673, 291849651, 308633337, 459964455, 486416085, 514388895, 643950237, 680982519, 720144453, 1073250395, 1134970865, 1200240755, 1379893365, 1459248255, 1543166685, 1931850711, 2042947557, 2160433359, 3219751185, 3404912595, 3600722265, 9659253555, 10149882307, 10214737785, 10733581609, 10802166795, 30449646921, 32200744827, 50749411535, 53667908045, 71049176149, 75135071263, 91348940763, 96602234481, 152248234605, 161003724135, 213147528447, 225405213789, 355245880745, 375675356315, 456744703815, 483011172405, 639442585341, 676215641367, 1065737642235, 1127026068945, 3197212926705, 3359611043617, 3381078206835, 10078833130851, 16798055218085, 23517277305319, 30236499392553, 50394165654255, 70551831915957, 117586386526595, 151182496962765, 211655495747871, 352759159579785] : List ℕ), v ∣ 1058277478739355 ∧ v < 1058277478739355 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30664297, 30860235, 32427739, 32634945, 34292593, 34511715, 91992891, 97283217, 102877779, 153321485, 162138695, 171462965, 214650079, 226994173, 240048151, 275978673, 291849651, 308633337, 459964455, 486416085, 514388895, 643950237, 680982519, 720144453, 1073250395, 1134970865, 1200240755, 1379893365, 1459248255, 1543166685, 1931850711, 2042947557, 2160433359, 3219751185, 3404912595, 3600722265, 9659253555, 10149882307, 10214737785, 10733581609, 10802166795, 30449646921, 32200744827, 50749411535, 53667908045, 71049176149, 75135071263, 91348940763, 96602234481, 152248234605, 161003724135, 213147528447, 225405213789, 355245880745, 375675356315, 456744703815, 483011172405, 639442585341, 676215641367, 1065737642235, 1127026068945, 3197212926705, 3359611043617, 3381078206835, 10078833130851, 16798055218085, 23517277305319, 30236499392553, 50394165654255, 70551831915957, 117586386526595, 151182496962765, 211655495747871, 352759159579785] = some 1051212056518505 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 109561, 293907, 310809, 328683, 489845, 518015, 547805, 685783, 725221, 766927, 881721, 932427, 986049, 1469535, 1554045, 1643415, 2057349, 2175663, 2300781, 3428915, 3626105, 3834635, 4408605, 4662135, 4930245, 6172047, 6526989, 6902343, 10286745, 10878315, 11503905, 30664297, 30860235, 32427739, 32634945, 34292593, 34511715, 91992891, 97283217, 102877779, 153321485, 162138695, 171462965, 214650079, 226994173, 240048151, 275978673, 291849651, 308633337, 459964455, 486416085, 514388895, 643950237, 680982519, 720144453, 1073250395, 1134970865, 1200240755, 1379893365, 1459248255, 1543166685, 1931850711, 2042947557, 2160433359, 3219751185, 3404912595, 3600722265, 9659253555, 10149882307, 10214737785, 10733581609, 10802166795, 30449646921, 32200744827, 50749411535, 53667908045, 71049176149, 75135071263, 91348940763, 96602234481, 152248234605, 161003724135, 213147528447, 225405213789, 355245880745, 375675356315, 456744703815, 483011172405, 639442585341, 676215641367, 1065737642235, 1127026068945, 3197212926705, 3359611043617, 3381078206835, 10078833130851, 16798055218085, 23517277305319, 30236499392553, 50394165654255, 70551831915957, 117586386526595, 151182496962765, 211655495747871, 352759159579785] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 1051212056518505 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1051212056518505, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_331_4_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1000727646058665 ∧ x < 1000727646058665) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1000727646058665 ≤ 10 * hi ∧ hi < 1000727646058665 ∧ 1994755940493888 ≤ 1000727646058665 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ 1000727646058665 ∧ x < 1000727646058665 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9597924961, 9659253555, 10149882307, 10214737785, 28793774883, 30449646921, 47989624805, 50749411535, 67185474727, 71049176149, 86381324649, 91348940763, 143968874415, 152248234605, 201556424181, 213147528447, 335927373635, 355245880745, 431906623245, 456744703815, 604669272543, 639442585341, 1007782120905, 1065737642235, 3023346362715, 3176913162091, 3197212926705, 9530739486273, 15884565810455, 22238392134637, 28592218458819, 47653697431365, 66715176403911, 111191960673185, 142961092294095, 200145529211733, 333575882019555] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9597924961, 9659253555, 10149882307, 10214737785, 28793774883, 30449646921, 47989624805, 50749411535, 67185474727, 71049176149, 86381324649, 91348940763, 143968874415, 152248234605, 201556424181, 213147528447, 335927373635, 355245880745, 431906623245, 456744703815, 604669272543, 639442585341, 1007782120905, 1065737642235, 3023346362715, 3176913162091, 3197212926705, 9530739486273, 15884565810455, 22238392134637, 28592218458819, 47653697431365, 66715176403911, 111191960673185, 142961092294095, 200145529211733, 333575882019555] : List ℕ), 993 < w) v hv)
  have hpw : ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9597924961, 9659253555, 10149882307, 10214737785, 28793774883, 30449646921, 47989624805, 50749411535, 67185474727, 71049176149, 86381324649, 91348940763, 143968874415, 152248234605, 201556424181, 213147528447, 335927373635, 355245880745, 431906623245, 456744703815, 604669272543, 639442585341, 1007782120905, 1065737642235, 3023346362715, 3176913162091, 3197212926705, 9530739486273, 15884565810455, 22238392134637, 28592218458819, 47653697431365, 66715176403911, 111191960673185, 142961092294095, 200145529211733, 333575882019555] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9597924961, 9659253555, 10149882307, 10214737785, 28793774883, 30449646921, 47989624805, 50749411535, 67185474727, 71049176149, 86381324649, 91348940763, 143968874415, 152248234605, 201556424181, 213147528447, 335927373635, 355245880745, 431906623245, 456744703815, 604669272543, 639442585341, 1007782120905, 1065737642235, 3023346362715, 3176913162091, 3197212926705, 9530739486273, 15884565810455, 22238392134637, 28592218458819, 47653697431365, 66715176403911, 111191960673185, 142961092294095, 200145529211733, 333575882019555] : List ℕ), v ∣ 1000727646058665 ∧ v < 1000727646058665 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9597924961, 9659253555, 10149882307, 10214737785, 28793774883, 30449646921, 47989624805, 50749411535, 67185474727, 71049176149, 86381324649, 91348940763, 143968874415, 152248234605, 201556424181, 213147528447, 335927373635, 355245880745, 431906623245, 456744703815, 604669272543, 639442585341, 1007782120905, 1065737642235, 3023346362715, 3176913162091, 3197212926705, 9530739486273, 15884565810455, 22238392134637, 28592218458819, 47653697431365, 66715176403911, 111191960673185, 142961092294095, 200145529211733, 333575882019555] = some 994028294434523 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1655, 2191, 2317, 2817, 2979, 4695, 4965, 6573, 6951, 10955, 11585, 14085, 14895, 19719, 20853, 32865, 34755, 97969, 98595, 103603, 104265, 293907, 310809, 489845, 518015, 685783, 725221, 881721, 932427, 1469535, 1554045, 2057349, 2175663, 3428915, 3626105, 4408605, 4662135, 6172047, 6526989, 10286745, 10878315, 30664297, 30860235, 32427739, 32634945, 91992891, 97283217, 153321485, 162138695, 214650079, 226994173, 275978673, 291849651, 459964455, 486416085, 643950237, 680982519, 1073250395, 1134970865, 1379893365, 1459248255, 1931850711, 2042947557, 3219751185, 3404912595, 9597924961, 9659253555, 10149882307, 10214737785, 28793774883, 30449646921, 47989624805, 50749411535, 67185474727, 71049176149, 86381324649, 91348940763, 143968874415, 152248234605, 201556424181, 213147528447, 335927373635, 355245880745, 431906623245, 456744703815, 604669272543, 639442585341, 1007782120905, 1065737642235, 3023346362715, 3176913162091, 3197212926705, 9530739486273, 15884565810455, 22238392134637, 28592218458819, 47653697431365, 66715176403911, 111191960673185, 142961092294095, 200145529211733, 333575882019555] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset 2500 994028294434523 hP0 base_cov_313_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 994028294434523, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_313_331 (e f : ℕ) (he1 : 1 ≤ e) (he5 : e ≤ 5) (hf1 : 1 ≤ f) (hf5 : f ≤ 5)
    (hub : 315 * 313 ^ e * 331 ^ f * (333 * 335) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 315 * 313 ^ e * 331 ^ f ∧ x < 315 * 313 ^ e * 331 ^ f) ∧
      ∃ hi : ℕ, Covered P 630 hi ∧ 9 * (315 * 313 ^ e * 331 ^ f) ≤ 10 * hi ∧ hi < 315 * 313 ^ e * 331 ^ f ∧
      624 * sigmaPE 313 e * sigmaPE 331 f ≤ 315 * 313 ^ e * 331 ^ f + hi + 750 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_313_331_1_1
  · simpa [sigmaPE] using cov_313_331_1_2
  · simpa [sigmaPE] using cov_313_331_1_3
  · simpa [sigmaPE] using cov_313_331_1_4
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_331_2_1
  · simpa [sigmaPE] using cov_313_331_2_2
  · simpa [sigmaPE] using cov_313_331_2_3
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_331_3_1
  · simpa [sigmaPE] using cov_313_331_3_2
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_331_4_1
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub

private lemma close_313_331 (ep f1 q2 f2 q3 f3 : ℕ)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq2_lo : 333 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hweird : (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) :
    False := by
  have hp : (313 : ℕ).Prime := by norm_num
  have hq1 : (331 : ℕ).Prime := by norm_num
  have hq20 := hq2.pos; have hq30 := hq3.pos
  set B1 := 315 * 313 ^ ep * 331 ^ f1
  set B2 := B1 * q2 ^ f2
  set n := B2 * q3 ^ f3
  have hn_eq : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3 = n := by dsimp [n, B2, B1]
  rw [hn_eq] at hn hweird hdef
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hcop_315 : ∀ q : ℕ, q.Prime → 11 ≤ q → q.Coprime 315 := fun q hq hqlo =>
    hq.coprime_iff_not_dvd.mpr fun h => by
      rcases hq.dvd_mul.mp (by simpa using h : q ∣ 3 ^ 2 * 5 * 7) with h1 | h7
      · rcases hq.dvd_mul.mp h1 with h3 | h5
        · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
  have hq2_B1 : q2.Coprime B1 := by
    dsimp [B1]
    exact ((hcop_315 q2 hq2 (by omega)).mul_right (((Nat.coprime_primes hq2 hp).mpr (by omega)).pow_right ep)).mul_right (((Nat.coprime_primes hq2 hq1).mpr (by omega)).pow_right f1)
  have hq3_B2 : q3.Coprime B2 := by
    dsimp [B2, B1]
    exact (((hcop_315 q3 hq3 (by omega)).mul_right (((Nat.coprime_primes hq3 hp).mpr (by omega)).pow_right ep)).mul_right (((Nat.coprime_primes hq3 hq1).mpr (by omega)).pow_right f1)).mul_right (((Nat.coprime_primes hq3 hq2).mpr (by omega)).pow_right f2)
  have hB1_def : B1.Deficient := hdef B1 (Nat.mem_properDivisors.mpr ⟨by dsimp [n, B2]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _, lt_trans (lt_mul_of_one_lt_right hB1_pos (Nat.one_lt_pow (by omega) hq2.one_lt)) (lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq3.one_lt))⟩)
  have hB2_def : B2.Deficient := hdef B2 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq3.one_lt)⟩)
  have h12_sig_315 : 12 ∣ ∑ d ∈ (315 : ℕ).divisors, d := by decide
  have h12_sig_B2 : 12 ∣ ∑ d ∈ B2.divisors, d := by
    have hc : (315 : ℕ).Coprime (313 ^ ep * 331 ^ f1 * q2 ^ f2) :=
      (((hcop_315 313 hp (by omega)).pow_left ep).mul_left ((hcop_315 331 hq1 (by omega)).pow_left f1) |>.mul_left ((hcop_315 q2 hq2 (by omega)).pow_left f2)).symm
    have heq : B2 = 315 * (313 ^ ep * 331 ^ f1 * q2 ^ f2) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_315 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h315_dvd_B1 : 315 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 315 _) _
  have h315_dvd_B2 : 315 ∣ B2 := h315_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 315).mul ((by decide : Odd 313).pow)).mul ((by decide : Odd 331).pow)).mul ((hq2.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq3.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 315 * 313 ^ ep * 331 ^ f1 * (333 * 335) < 10 ^ 21 := by
    have hq2g : 333 ≤ q2 ^ f2 := le_trans hq2_lo (Nat.le_self_pow (by omega) q2)
    have hq3g : 335 ≤ q3 ^ f3 := le_trans (by omega : 335 ≤ q3) (Nat.le_self_pow (by omega) q3)
    calc 315 * 313 ^ ep * 331 ^ f1 * (333 * 335)
        = B1 * (333 * 335) := rfl
      _ ≤ B1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq2g hq3g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have hep_le5 : ep ≤ 5 := by
    by_contra h; have h6 : 6 ≤ ep := by omega
    have hle1 := Nat.mul_le_mul_right (333 * 335) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos h6)) (Nat.pow_le_pow_right hq1.pos hf1))
    have hge1 : 10 ^ 21 ≤ 315 * 313 ^ 6 * 331 ^ 1 * (333 * 335) := by norm_num
    omega
  have hf1_le5 : f1 ≤ 5 := by
    by_contra h; have h6 : 6 ≤ f1 := by omega
    have hle1 := Nat.mul_le_mul_right (333 * 335) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos hep)) (Nat.pow_le_pow_right hq1.pos h6))
    have hge1 : 10 ^ 21 ≤ 315 * 313 ^ 1 * 331 ^ 6 * (333 * 335) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 624 * sigmaPE 313 ep * sigmaPE 331 f1 := by
    dsimp [B1]
    have cp : (315 : ℕ).Coprime (313 ^ ep) := (hcop_315 313 hp (by omega)).symm.pow_right ep
    have cq' : (315 * 313 ^ ep).Coprime (331 ^ f1) :=
      (Nat.Coprime.mul_left (hcop_315 331 hq1 (by omega)).symm (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep)).pow_right f1
    rw [sum_divisors_mul_coprime cq', sum_divisors_mul_coprime cp,
        (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
        sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_313_331 ep f1 hep hep_le5 hf1 hf1_le5 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 750 := by rw [hsB1]; exact hslack1'
  have hq2_ub : q2 ≤ 599 := by
    have hlt_p := sigmaPE_mul_pred_lt (p := 313) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := 331) (e := f1) hq1.two_le
    have hsub : (313 - 1) * (331 - 1) * ∑ d ∈ B1.divisors, d ≤ 624 * 313 * 331 * (313 ^ ep * 331 ^ f1) := by
      rw [hsB1]
      calc (313 - 1) * (331 - 1) * (624 * sigmaPE 313 ep * sigmaPE 331 f1)
          = 624 * ((313 - 1) * sigmaPE 313 ep) * ((331 - 1) * sigmaPE 331 f1) := by ring
        _ ≤ 624 * (313 * 313 ^ ep) * (331 * 331 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * 313 * 331 * (313 ^ ep * 331 ^ f1) := by ring
    have h1 : (313 - 1) * (331 - 1) * (2 * B1) = 64864800 * (313 ^ ep * 331 ^ f1) := by dsimp [B1]; ring
    have hdv1_m : 216528 * (313 ^ ep * 331 ^ f1) ≤ (313 - 1) * (331 - 1) * (2 * B1 - ∑ d ∈ B1.divisors, d) := by
      rw [Nat.mul_sub_left_distrib, h1]; omega
    set sB1 := ∑ d ∈ B1.divisors, d
    set dv1 := 2 * B1 - sB1
    have hsB1_lt : sB1 < 2 * B1 := def_sig hB1_pos hB1_def
    have hsB1_pos : 0 < sB1 := by
      have hmem1 : 1 ∈ B1.divisors := Nat.one_mem_divisors.mpr hB1_pos.ne'
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem1)
    have hsig_n_eq : ∑ d ∈ n.divisors, d = sB1 * sigmaPE q2 f2 * sigmaPE q3 f3 := by
      dsimp [n, B2]
      rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3), sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2),
          sum_divisors_prime_pow_eq_sigmaPE hq2 f2, sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
    have hlt2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
    have hlt3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
    have hlt3' : (q2 - 1) * sigmaPE q3 f3 ≤ q2 * q3 ^ f3 := by
      have hsub3 : (q2 - 1) * q3 ≤ q2 * (q3 - 1) := by
        have := Nat.mul_sub_left_distrib q2 q3 1; have := Nat.mul_sub_right_distrib q2 1 q3; omega
      have ha : (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3) ≤ (q3 - 1) * (q2 * q3 ^ f3) :=
        calc (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3) = (q2 - 1) * ((q3 - 1) * sigmaPE q3 f3) := by ring
          _ ≤ (q2 - 1) * (q3 * q3 ^ f3) := Nat.mul_le_mul_left _ hlt3.le
          _ = ((q2 - 1) * q3) * q3 ^ f3 := by ring
          _ ≤ (q2 * (q3 - 1)) * q3 ^ f3 := Nat.mul_le_mul_right _ hsub3
          _ = (q3 - 1) * (q2 * q3 ^ f3) := by ring
      exact Nat.le_of_mul_le_mul_left ha (by omega)
    have hmul : 2 * B1 * (q2 - 1) ^ 2 < sB1 * q2 ^ 2 := by
      have hlt_a : 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3) < sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) :=
        calc 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3) = (q2 - 1) ^ 2 * (2 * n) := by dsimp [n, B2]; ring
          _ < (q2 - 1) ^ 2 * ∑ d ∈ n.divisors, d := Nat.mul_lt_mul_of_pos_left hsig_gt (Nat.pow_pos (by omega))
          _ = sB1 * ((q2 - 1) * sigmaPE q2 f2) * ((q2 - 1) * sigmaPE q3 f3) := by rw [hsig_n_eq]; ring
          _ < sB1 * (q2 * q2 ^ f2) * (q2 * q3 ^ f3) := Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt2 hsB1_pos) hlt3' (by positivity)
          _ = sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hlt_a
    have hdv1_q2 : dv1 * q2 < 4 * B1 := by
      have h1d : sB1 + dv1 = 2 * B1 := by omega
      have hq2_sq : (q2 - 1) ^ 2 + 2 * q2 = q2 ^ 2 + 1 := by zify [show 1 ≤ q2 by omega]; ring
      have h2d : 2 * B1 * (q2 ^ 2 + 1) < sB1 * q2 ^ 2 + 4 * B1 * q2 := by
        have ha : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 ^ 2 + 1) := by rw [hq2_sq]
        have hb : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 - 1) ^ 2 + 4 * B1 * q2 := by ring
        omega
      have h3d : (sB1 + dv1) * q2 ^ 2 = sB1 * q2 ^ 2 + dv1 * q2 ^ 2 := by ring
      have hsubd : dv1 * q2 ^ 2 < 4 * B1 * q2 := by
        rw [h1d] at h3d
        have h4d : 2 * B1 * (q2 ^ 2 + 1) = 2 * B1 * q2 ^ 2 + 2 * B1 := by ring
        omega
      have hmuld : (dv1 * q2) * q2 < (4 * B1) * q2 := by
        calc (dv1 * q2) * q2 = dv1 * q2 ^ 2 := by ring
          _ < 4 * B1 * q2 := hsubd
      exact Nat.lt_of_mul_lt_mul_right hmuld
    have hq2_final : 216528 * q2 < 129729600 := by
      have hlt_tot : (216528 * q2) * (313 ^ ep * 331 ^ f1) < 129729600 * (313 ^ ep * 331 ^ f1) :=
        calc (216528 * q2) * (313 ^ ep * 331 ^ f1) = 216528 * (313 ^ ep * 331 ^ f1) * q2 := by ring
          _ ≤ (313 - 1) * (331 - 1) * dv1 * q2 := Nat.mul_le_mul_right q2 hdv1_m
          _ = (313 - 1) * (331 - 1) * (dv1 * q2) := by ring
          _ < (313 - 1) * (331 - 1) * (4 * B1) := Nat.mul_lt_mul_of_pos_left hdv1_q2 (by decide)
          _ = 129729600 * (313 ^ ep * 331 ^ f1) := by dsimp [B1]; ring
      exact Nat.lt_of_mul_lt_mul_right hlt_tot
    omega
  have hB1_big : 315 * 313 * 331 ≤ B1 := by
    dsimp [B1]
    calc 315 * 313 * 331 = 315 * (313 * 331) := by ring
      _ ≤ 315 * (313 ^ ep * 331 ^ f1) := Nat.mul_le_mul_left 315 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 313) (Nat.le_self_pow (by omega) 331))
      _ = 315 * 313 ^ ep * 331 ^ f1 := by ring
  have hstep_q2 : 630 * q2 + 630 ≤ hi1 + 1 := by omega
  obtain ⟨P2, hP2, hc2⟩ := cov_mul_qpow_full hq2 hq2_B1 hB1_pos (by decide) (by omega) hratio1 hP1 hc1 hstep_q2 f2 hf2
  set hi2 := hi1 * sigmaPE q2 f2 + B1 * sigmaPE q2 (f2 - 1)
  have hsig_ge_q2 : q2 ^ f2 ≤ sigmaPE q2 f2 := by
    have hf2_eq : f2 = (f2 - 1) + 1 := by omega
    have h1 : sigmaPE q2 ((f2 - 1) + 1) = sigmaPE q2 (f2 - 1) + q2 ^ ((f2 - 1) + 1) := rfl
    rw [← hf2_eq] at h1; omega
  have hhi2_big : 9 * B2 ≤ 10 * hi2 := by
    dsimp [B2, hi2]
    calc 9 * (B1 * q2 ^ f2) = (9 * B1) * q2 ^ f2 := by ring
      _ ≤ (10 * hi1) * sigmaPE q2 f2 := Nat.mul_le_mul hratio1 hsig_ge_q2
      _ = 10 * (hi1 * sigmaPE q2 f2) := by ring
      _ ≤ 10 * (hi1 * sigmaPE q2 f2 + B1 * sigmaPE q2 (f2 - 1)) := Nat.mul_le_mul_left 10 (Nat.le_add_right _ _)
  have hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2 := by
    have hsB2_eq : ∑ d ∈ B2.divisors, d = (∑ d ∈ B1.divisors, d) * sigmaPE q2 f2 := by
      dsimp [B2]; rw [sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2), sum_divisors_prime_pow_eq_sigmaPE hq2 f2]
    have hB2_hi2 : B2 + hi2 = (B1 + hi1) * sigmaPE q2 f2 := by
      have hf2_eq : f2 = (f2 - 1) + 1 := by omega
      have hs : sigmaPE q2 f2 = sigmaPE q2 (f2 - 1) + q2 ^ f2 := by
        have h1 : sigmaPE q2 ((f2 - 1) + 1) = sigmaPE q2 (f2 - 1) + q2 ^ ((f2 - 1) + 1) := rfl
        rwa [← hf2_eq] at h1
      dsimp [B2, hi2]; rw [hs]; ring
    have hdiff_le : (∑ d ∈ B2.divisors, d) - (B2 + hi2) ≤ 750 * sigmaPE q2 f2 := by
      rw [hsB2_eq, hB2_hi2]
      have : (∑ d ∈ B1.divisors, d) * sigmaPE q2 f2 ≤ (B1 + hi1 + 750) * sigmaPE q2 f2 := Nat.mul_le_mul_right _ hslack1
      have : (B1 + hi1 + 750) * sigmaPE q2 f2 = (B1 + hi1) * sigmaPE q2 f2 + 750 * sigmaPE q2 f2 := by ring
      omega
    have hsig_lt : sigmaPE q2 f2 < 2 * q2 ^ f2 := sigmaPE_lt_two_mul_pow hq2.two_le
    calc 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2))
        ≤ 20000 * (750 * sigmaPE q2 f2) := Nat.mul_le_mul_left _ hdiff_le
      _ ≤ 20000 * (750 * (2 * q2 ^ f2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsig_lt.le)
      _ = (30000000) * q2 ^ f2 := by ring
      _ ≤ B1 * q2 ^ f2 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 30000000 ≤ 315 * 313 * 331) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 7 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 7 ≤ 315 * 313 * 331) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 32634945 ∧ x < 32634945 := (by decide : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 331, 939, 993] : List ℕ).toFinset, y ∣ 32634945 ∧ y < 32634945) x hx
    have hd1 : 32634945 ∣ B1 := by
      dsimp [B1]
      calc 32634945 = 315 * 313 ^ 1 * 331 ^ 1 := by norm_num
        _ ∣ 315 * 313 ^ ep * 331 ^ f1 := mul_dvd_mul (mul_dvd_mul_left 315 (Nat.pow_dvd_pow 313 hep)) (Nat.pow_dvd_pow 331 hf1)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))⟩
  by_cases hq3_sm : 630 * q3 + 630 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq3 hq3_B2 (by decide) (by omega) hP2 hc2 hq3_sm f3 hf3
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 630
    · obtain ⟨t, ht, hsum⟩ := base_mod12_313_331 e he0 he_mod12
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 _) hn_pos)) hsum)
    · have he_hi : e ≤ hi2 * q3 ^ f3 := by
        have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ B2.divisors, d) * sigmaPE q3 f3 := by
          dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3), sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
        have hlt3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
        have hsB2_lt := def_sig hB2_pos hB2_def
        have hq3_mul : (q3 - 1) * ∑ d ∈ n.divisors, d ≤ 2 * B2 * q3 * q3 ^ f3 := by
          rw [hsig_n_eq]
          calc (q3 - 1) * ((∑ d ∈ B2.divisors, d) * sigmaPE q3 f3)
              = (∑ d ∈ B2.divisors, d) * ((q3 - 1) * sigmaPE q3 f3) := by ring
            _ ≤ (2 * B2) * (q3 * q3 ^ f3) := Nat.mul_le_mul hsB2_lt.le hlt3.le
            _ = 2 * B2 * q3 * q3 ^ f3 := by ring
        have h2n_eq : (q3 - 1) * (2 * n) = 2 * B2 * (q3 - 1) * q3 ^ f3 := by dsimp [n]; ring
        have hsub_n : (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := by
          dsimp [e]; rw [Nat.mul_sub_left_distrib, h2n_eq]
          have : 2 * B2 * q3 * q3 ^ f3 = 2 * B2 * (q3 - 1) * q3 ^ f3 + 2 * B2 * q3 ^ f3 := by
            zify [show 1 ≤ q3 by omega]; ring
          omega
        have h2b_hi : 2 * B2 ≤ (q3 - 1) * hi2 := by
          have hq3_ge : 299 ≤ q3 - 1 := by omega
          have h10 : (2 * B2) * 10 ≤ ((q3 - 1) * hi2) * 10 := by
            calc (2 * B2) * 10 = 20 * B2 := by ring
              _ ≤ 299 * (9 * B2) := by omega
              _ ≤ (q3 - 1) * (10 * hi2) := Nat.mul_le_mul hq3_ge hhi2_big
              _ = ((q3 - 1) * hi2) * 10 := by ring
          exact Nat.le_of_mul_le_mul_right h10 (by decide)
        exact Nat.le_of_mul_le_mul_left (by
          calc (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := hsub_n
            _ ≤ ((q3 - 1) * hi2) * q3 ^ f3 := Nat.mul_le_mul_right _ h2b_hi
            _ = (q3 - 1) * (hi2 * q3 ^ f3) := by ring) (by omega)
      obtain ⟨t, ht, hsum⟩ := hc3 e (by omega) he_hi
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3 (dvd_refl _) hn_pos)) hsum)
  · have hf3_eq1 : f3 = 1 := by
      by_contra hne; have hf3_ge2 : 2 ≤ f3 := by omega
      have hB2_huge : 315 * 313 * 331 * 333 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq2_lo (Nat.le_self_pow (by omega) q2))
      have hq3_big : 10 ^ 6 ≤ q3 := by
        have : 9 * (315 * 313 * 331 * 333) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (315 * 313 * 331 * 333) * (10 ^ 6) ^ 2 := by norm_num
          _ ≤ B2 * q3 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq3_big 2)
          _ ≤ B2 * q3 ^ f3 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq30 hf3_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf3_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_315_mul_q3 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq3 (by omega) hq3_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_313_331
      h315_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma base_cov_313_337 : Covered ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 630 2500 :=
  cov_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] 630 2500 (by decide) (by decide +kernel)
private lemma base_mod12_313_337 : ∀ s, s ≤ 630 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] 630 (by decide) (by decide +kernel)

private lemma cov_313_337_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 33226515 ∧ x < 33226515) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 33226515 ≤ 10 * hi ∧ hi < 33226515 ∧ 66226368 ≤ 33226515 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 33226515 ∧ x < 33226515 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 316443, 527405, 738367, 949329, 1582215, 2215101, 3691835, 4746645, 6645303, 11075505] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 316443, 527405, 738367, 949329, 1582215, 2215101, 3691835, 4746645, 6645303, 11075505] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 316443, 527405, 738367, 949329, 1582215, 2215101, 3691835, 4746645, 6645303, 11075505] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 316443, 527405, 738367, 949329, 1582215, 2215101, 3691835, 4746645, 6645303, 11075505] : List ℕ), v ∣ 33226515 ∧ v < 33226515 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 316443, 527405, 738367, 949329, 1582215, 2215101, 3691835, 4746645, 6645303, 11075505] = some 32999129 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 316443, 527405, 738367, 949329, 1582215, 2215101, 3691835, 4746645, 6645303, 11075505] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 32999129 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 32999129, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 11197335555 ∧ x < 11197335555) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 11197335555 ≤ 10 * hi ∧ hi < 11197335555 ∧ 22318481952 ≤ 11197335555 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 11197335555 ∧ x < 11197335555 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 106641291, 177735485, 248829679, 319923873, 533206455, 746489037, 1244148395, 1599619365, 2239467111, 3732445185] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 106641291, 177735485, 248829679, 319923873, 533206455, 746489037, 1244148395, 1599619365, 2239467111, 3732445185] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 106641291, 177735485, 248829679, 319923873, 533206455, 746489037, 1244148395, 1599619365, 2239467111, 3732445185] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 106641291, 177735485, 248829679, 319923873, 533206455, 746489037, 1244148395, 1599619365, 2239467111, 3732445185] : List ℕ), v ∣ 11197335555 ∧ v < 11197335555 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 106641291, 177735485, 248829679, 319923873, 533206455, 746489037, 1244148395, 1599619365, 2239467111, 3732445185] = some 11121145673 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 106641291, 177735485, 248829679, 319923873, 533206455, 746489037, 1244148395, 1599619365, 2239467111, 3732445185] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 11121145673 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 11121145673, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_1_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3773502082035 ∧ x < 3773502082035) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3773502082035 ≤ 10 * hi ∧ hi < 3773502082035 ∧ 7521328613760 ≤ 3773502082035 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 3773502082035 ∧ x < 3773502082035 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 35938115067, 59896858445, 83855601823, 107814345201, 179690575335, 251566805469, 419278009115, 539071726005, 754700416407, 1257834027345] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 35938115067, 59896858445, 83855601823, 107814345201, 179690575335, 251566805469, 419278009115, 539071726005, 754700416407, 1257834027345] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 35938115067, 59896858445, 83855601823, 107814345201, 179690575335, 251566805469, 419278009115, 539071726005, 754700416407, 1257834027345] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 35938115067, 59896858445, 83855601823, 107814345201, 179690575335, 251566805469, 419278009115, 539071726005, 754700416407, 1257834027345] : List ℕ), v ∣ 3773502082035 ∧ v < 3773502082035 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 35938115067, 59896858445, 83855601823, 107814345201, 179690575335, 251566805469, 419278009115, 539071726005, 754700416407, 1257834027345] = some 3747826531001 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 35938115067, 59896858445, 83855601823, 107814345201, 179690575335, 251566805469, 419278009115, 539071726005, 754700416407, 1257834027345] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 3747826531001 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3747826531001, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_1_4 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1271670201645795 ∧ x < 1271670201645795) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1271670201645795 ≤ 10 * hi ∧ hi < 1271670201645795 ∧ 2534687743033056 ≤ 1271670201645795 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 1271670201645795 ∧ x < 1271670201645795 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 12897917761, 35938115067, 38693753283, 59896858445, 64489588805, 83855601823, 90285424327, 107814345201, 116081259849, 179690575335, 193468766415, 251566805469, 270856272981, 419278009115, 451427121635, 539071726005, 580406299245, 754700416407, 812568818943, 1257834027345, 1354281364905, 3773502082035, 4037048259193, 4062844094715, 12111144777579, 20185241295965, 28259337814351, 36333434332737, 60555723887895, 84778013443053, 141296689071755, 181667171663685, 254334040329159, 423890067215265] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 12897917761, 35938115067, 38693753283, 59896858445, 64489588805, 83855601823, 90285424327, 107814345201, 116081259849, 179690575335, 193468766415, 251566805469, 270856272981, 419278009115, 451427121635, 539071726005, 580406299245, 754700416407, 812568818943, 1257834027345, 1354281364905, 3773502082035, 4037048259193, 4062844094715, 12111144777579, 20185241295965, 28259337814351, 36333434332737, 60555723887895, 84778013443053, 141296689071755, 181667171663685, 254334040329159, 423890067215265] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 12897917761, 35938115067, 38693753283, 59896858445, 64489588805, 83855601823, 90285424327, 107814345201, 116081259849, 179690575335, 193468766415, 251566805469, 270856272981, 419278009115, 451427121635, 539071726005, 580406299245, 754700416407, 812568818943, 1257834027345, 1354281364905, 3773502082035, 4037048259193, 4062844094715, 12111144777579, 20185241295965, 28259337814351, 36333434332737, 60555723887895, 84778013443053, 141296689071755, 181667171663685, 254334040329159, 423890067215265] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 12897917761, 35938115067, 38693753283, 59896858445, 64489588805, 83855601823, 90285424327, 107814345201, 116081259849, 179690575335, 193468766415, 251566805469, 270856272981, 419278009115, 451427121635, 539071726005, 580406299245, 754700416407, 812568818943, 1257834027345, 1354281364905, 3773502082035, 4037048259193, 4062844094715, 12111144777579, 20185241295965, 28259337814351, 36333434332737, 60555723887895, 84778013443053, 141296689071755, 181667171663685, 254334040329159, 423890067215265] : List ℕ), v ∣ 1271670201645795 ∧ v < 1271670201645795 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 12897917761, 35938115067, 38693753283, 59896858445, 64489588805, 83855601823, 90285424327, 107814345201, 116081259849, 179690575335, 193468766415, 251566805469, 270856272981, 419278009115, 451427121635, 539071726005, 580406299245, 754700416407, 812568818943, 1257834027345, 1354281364905, 3773502082035, 4037048259193, 4062844094715, 12111144777579, 20185241295965, 28259337814351, 36333434332737, 60555723887895, 84778013443053, 141296689071755, 181667171663685, 254334040329159, 423890067215265] = some 1263017541386537 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 98595, 105481, 106155, 113569, 316443, 340707, 527405, 567845, 738367, 794983, 949329, 1022121, 1582215, 1703535, 2215101, 2384949, 3691835, 3974915, 4746645, 5110605, 6645303, 7154847, 11075505, 11924745, 33226515, 35547097, 35774235, 38272753, 106641291, 114818259, 177735485, 191363765, 248829679, 267909271, 319923873, 344454777, 533206455, 574091295, 746489037, 803727813, 1244148395, 1339546355, 1599619365, 1722273885, 2239467111, 2411183439, 3732445185, 4018639065, 11197335555, 11979371689, 12055917195, 12897917761, 35938115067, 38693753283, 59896858445, 64489588805, 83855601823, 90285424327, 107814345201, 116081259849, 179690575335, 193468766415, 251566805469, 270856272981, 419278009115, 451427121635, 539071726005, 580406299245, 754700416407, 812568818943, 1257834027345, 1354281364905, 3773502082035, 4037048259193, 4062844094715, 12111144777579, 20185241295965, 28259337814351, 36333434332737, 60555723887895, 84778013443053, 141296689071755, 181667171663685, 254334040329159, 423890067215265] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 1263017541386537 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1263017541386537, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 10399899195 ∧ x < 10399899195) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 10399899195 ≤ 10 * hi ∧ hi < 10399899195 ∧ 20729064096 ≤ 10399899195 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 10399899195 ∧ x < 10399899195 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30860235, 33015553, 33226515, 99046659, 165077765, 231108871, 297139977, 495233295, 693326613, 1155544355, 1485699885, 2079979839, 3466633065] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30860235, 33015553, 33226515, 99046659, 165077765, 231108871, 297139977, 495233295, 693326613, 1155544355, 1485699885, 2079979839, 3466633065] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30860235, 33015553, 33226515, 99046659, 165077765, 231108871, 297139977, 495233295, 693326613, 1155544355, 1485699885, 2079979839, 3466633065] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30860235, 33015553, 33226515, 99046659, 165077765, 231108871, 297139977, 495233295, 693326613, 1155544355, 1485699885, 2079979839, 3466633065] : List ℕ), v ∣ 10399899195 ∧ v < 10399899195 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30860235, 33015553, 33226515, 99046659, 165077765, 231108871, 297139977, 495233295, 693326613, 1155544355, 1485699885, 2079979839, 3466633065] = some 10329164177 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30860235, 33015553, 33226515, 99046659, 165077765, 231108871, 297139977, 495233295, 693326613, 1155544355, 1485699885, 2079979839, 3466633065] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 10329164177 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 10329164177, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_2_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3504766028715 ∧ x < 3504766028715) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3504766028715 ≤ 10 * hi ∧ hi < 3504766028715 ∧ 6985755928944 ≤ 3504766028715 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 3504766028715 ∧ x < 3504766028715 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 99046659, 106641291, 165077765, 177735485, 231108871, 248829679, 297139977, 319923873, 495233295, 533206455, 693326613, 746489037, 1155544355, 1244148395, 1485699885, 1599619365, 2079979839, 2239467111, 3466633065, 3732445185, 10399899195, 11126241361, 11197335555, 33378724083, 55631206805, 77883689527, 100136172249, 166893620415, 233651068581, 389418447635, 500680861245, 700953205743, 1168255342905] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 99046659, 106641291, 165077765, 177735485, 231108871, 248829679, 297139977, 319923873, 495233295, 533206455, 693326613, 746489037, 1155544355, 1244148395, 1485699885, 1599619365, 2079979839, 2239467111, 3466633065, 3732445185, 10399899195, 11126241361, 11197335555, 33378724083, 55631206805, 77883689527, 100136172249, 166893620415, 233651068581, 389418447635, 500680861245, 700953205743, 1168255342905] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 99046659, 106641291, 165077765, 177735485, 231108871, 248829679, 297139977, 319923873, 495233295, 533206455, 693326613, 746489037, 1155544355, 1244148395, 1485699885, 1599619365, 2079979839, 2239467111, 3466633065, 3732445185, 10399899195, 11126241361, 11197335555, 33378724083, 55631206805, 77883689527, 100136172249, 166893620415, 233651068581, 389418447635, 500680861245, 700953205743, 1168255342905] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 99046659, 106641291, 165077765, 177735485, 231108871, 248829679, 297139977, 319923873, 495233295, 533206455, 693326613, 746489037, 1155544355, 1244148395, 1485699885, 1599619365, 2079979839, 2239467111, 3466633065, 3732445185, 10399899195, 11126241361, 11197335555, 33378724083, 55631206805, 77883689527, 100136172249, 166893620415, 233651068581, 389418447635, 500680861245, 700953205743, 1168255342905] : List ℕ), v ∣ 3504766028715 ∧ v < 3504766028715 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 99046659, 106641291, 165077765, 177735485, 231108871, 248829679, 297139977, 319923873, 495233295, 533206455, 693326613, 746489037, 1155544355, 1244148395, 1485699885, 1599619365, 2079979839, 2239467111, 3466633065, 3732445185, 10399899195, 11126241361, 11197335555, 33378724083, 55631206805, 77883689527, 100136172249, 166893620415, 233651068581, 389418447635, 500680861245, 700953205743, 1168255342905] = some 3480989899505 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 99046659, 106641291, 165077765, 177735485, 231108871, 248829679, 297139977, 319923873, 495233295, 533206455, 693326613, 746489037, 1155544355, 1244148395, 1485699885, 1599619365, 2079979839, 2239467111, 3466633065, 3732445185, 10399899195, 11126241361, 11197335555, 33378724083, 55631206805, 77883689527, 100136172249, 166893620415, 233651068581, 389418447635, 500680861245, 700953205743, 1168255342905] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 3480989899505 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3480989899505, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_2_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1181106151676955 ∧ x < 1181106151676955) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1181106151676955 ≤ 10 * hi ∧ hi < 1181106151676955 ∧ 2354199809382720 ≤ 1181106151676955 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 1181106151676955 ∧ x < 1181106151676955 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 38272753, 99046659, 106641291, 114818259, 165077765, 177735485, 191363765, 231108871, 248829679, 267909271, 297139977, 319923873, 344454777, 495233295, 533206455, 574091295, 693326613, 746489037, 803727813, 1155544355, 1244148395, 1339546355, 1485699885, 1599619365, 1722273885, 2079979839, 2239467111, 2411183439, 3466633065, 3732445185, 4018639065, 10399899195, 11126241361, 11197335555, 11979371689, 12055917195, 33378724083, 35938115067, 55631206805, 59896858445, 77883689527, 83855601823, 100136172249, 107814345201, 166893620415, 179690575335, 233651068581, 251566805469, 389418447635, 419278009115, 500680861245, 539071726005, 700953205743, 754700416407, 1168255342905, 1257834027345, 3504766028715, 3749543338657, 3773502082035, 11248630015971, 18747716693285, 26246803370599, 33745890047913, 56243150079855, 78740410111797, 131234016852995, 168729450239565, 236221230335391, 393702050558985] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 38272753, 99046659, 106641291, 114818259, 165077765, 177735485, 191363765, 231108871, 248829679, 267909271, 297139977, 319923873, 344454777, 495233295, 533206455, 574091295, 693326613, 746489037, 803727813, 1155544355, 1244148395, 1339546355, 1485699885, 1599619365, 1722273885, 2079979839, 2239467111, 2411183439, 3466633065, 3732445185, 4018639065, 10399899195, 11126241361, 11197335555, 11979371689, 12055917195, 33378724083, 35938115067, 55631206805, 59896858445, 77883689527, 83855601823, 100136172249, 107814345201, 166893620415, 179690575335, 233651068581, 251566805469, 389418447635, 419278009115, 500680861245, 539071726005, 700953205743, 754700416407, 1168255342905, 1257834027345, 3504766028715, 3749543338657, 3773502082035, 11248630015971, 18747716693285, 26246803370599, 33745890047913, 56243150079855, 78740410111797, 131234016852995, 168729450239565, 236221230335391, 393702050558985] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 38272753, 99046659, 106641291, 114818259, 165077765, 177735485, 191363765, 231108871, 248829679, 267909271, 297139977, 319923873, 344454777, 495233295, 533206455, 574091295, 693326613, 746489037, 803727813, 1155544355, 1244148395, 1339546355, 1485699885, 1599619365, 1722273885, 2079979839, 2239467111, 2411183439, 3466633065, 3732445185, 4018639065, 10399899195, 11126241361, 11197335555, 11979371689, 12055917195, 33378724083, 35938115067, 55631206805, 59896858445, 77883689527, 83855601823, 100136172249, 107814345201, 166893620415, 179690575335, 233651068581, 251566805469, 389418447635, 419278009115, 500680861245, 539071726005, 700953205743, 754700416407, 1168255342905, 1257834027345, 3504766028715, 3749543338657, 3773502082035, 11248630015971, 18747716693285, 26246803370599, 33745890047913, 56243150079855, 78740410111797, 131234016852995, 168729450239565, 236221230335391, 393702050558985] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 38272753, 99046659, 106641291, 114818259, 165077765, 177735485, 191363765, 231108871, 248829679, 267909271, 297139977, 319923873, 344454777, 495233295, 533206455, 574091295, 693326613, 746489037, 803727813, 1155544355, 1244148395, 1339546355, 1485699885, 1599619365, 1722273885, 2079979839, 2239467111, 2411183439, 3466633065, 3732445185, 4018639065, 10399899195, 11126241361, 11197335555, 11979371689, 12055917195, 33378724083, 35938115067, 55631206805, 59896858445, 77883689527, 83855601823, 100136172249, 107814345201, 166893620415, 179690575335, 233651068581, 251566805469, 389418447635, 419278009115, 500680861245, 539071726005, 700953205743, 754700416407, 1168255342905, 1257834027345, 3504766028715, 3749543338657, 3773502082035, 11248630015971, 18747716693285, 26246803370599, 33745890047913, 56243150079855, 78740410111797, 131234016852995, 168729450239565, 236221230335391, 393702050558985] : List ℕ), v ∣ 1181106151676955 ∧ v < 1181106151676955 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 38272753, 99046659, 106641291, 114818259, 165077765, 177735485, 191363765, 231108871, 248829679, 267909271, 297139977, 319923873, 344454777, 495233295, 533206455, 574091295, 693326613, 746489037, 803727813, 1155544355, 1244148395, 1339546355, 1485699885, 1599619365, 1722273885, 2079979839, 2239467111, 2411183439, 3466633065, 3732445185, 4018639065, 10399899195, 11126241361, 11197335555, 11979371689, 12055917195, 33378724083, 35938115067, 55631206805, 59896858445, 77883689527, 83855601823, 100136172249, 107814345201, 166893620415, 179690575335, 233651068581, 251566805469, 389418447635, 419278009115, 500680861245, 539071726005, 700953205743, 754700416407, 1168255342905, 1257834027345, 3504766028715, 3749543338657, 3773502082035, 11248630015971, 18747716693285, 26246803370599, 33745890047913, 56243150079855, 78740410111797, 131234016852995, 168729450239565, 236221230335391, 393702050558985] = some 1173093657705041 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30860235, 33015553, 33226515, 35547097, 35774235, 38272753, 99046659, 106641291, 114818259, 165077765, 177735485, 191363765, 231108871, 248829679, 267909271, 297139977, 319923873, 344454777, 495233295, 533206455, 574091295, 693326613, 746489037, 803727813, 1155544355, 1244148395, 1339546355, 1485699885, 1599619365, 1722273885, 2079979839, 2239467111, 2411183439, 3466633065, 3732445185, 4018639065, 10399899195, 11126241361, 11197335555, 11979371689, 12055917195, 33378724083, 35938115067, 55631206805, 59896858445, 77883689527, 83855601823, 100136172249, 107814345201, 166893620415, 179690575335, 233651068581, 251566805469, 389418447635, 419278009115, 500680861245, 539071726005, 700953205743, 754700416407, 1168255342905, 1257834027345, 3504766028715, 3749543338657, 3773502082035, 11248630015971, 18747716693285, 26246803370599, 33745890047913, 56243150079855, 78740410111797, 131234016852995, 168729450239565, 236221230335391, 393702050558985] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 1173093657705041 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1173093657705041, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_3_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3255168448035 ∧ x < 3255168448035) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3255168448035 ≤ 10 * hi ∧ hi < 3255168448035 ∧ 6488197272960 ≤ 3255168448035 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 3255168448035 ∧ x < 3255168448035 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9659253555, 10333868089, 10399899195, 31001604267, 51669340445, 72337076623, 93004812801, 155008021335, 217011229869, 361685383115, 465024064005, 651033689607, 1085056149345] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9659253555, 10333868089, 10399899195, 31001604267, 51669340445, 72337076623, 93004812801, 155008021335, 217011229869, 361685383115, 465024064005, 651033689607, 1085056149345] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9659253555, 10333868089, 10399899195, 31001604267, 51669340445, 72337076623, 93004812801, 155008021335, 217011229869, 361685383115, 465024064005, 651033689607, 1085056149345] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9659253555, 10333868089, 10399899195, 31001604267, 51669340445, 72337076623, 93004812801, 155008021335, 217011229869, 361685383115, 465024064005, 651033689607, 1085056149345] : List ℕ), v ∣ 3255168448035 ∧ v < 3255168448035 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9659253555, 10333868089, 10399899195, 31001604267, 51669340445, 72337076623, 93004812801, 155008021335, 217011229869, 361685383115, 465024064005, 651033689607, 1085056149345] = some 3233028824201 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9659253555, 10333868089, 10399899195, 31001604267, 51669340445, 72337076623, 93004812801, 155008021335, 217011229869, 361685383115, 465024064005, 651033689607, 1085056149345] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 3233028824201 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3233028824201, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_3_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1096991766987795 ∧ x < 1096991766987795) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1096991766987795 ≤ 10 * hi ∧ hi < 1096991766987795 ∧ 2186541676837440 ≤ 1096991766987795 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 1096991766987795 ∧ x < 1096991766987795 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30664297, 30860235, 33015553, 33226515, 35547097, 35774235, 91992891, 99046659, 106641291, 153321485, 165077765, 177735485, 214650079, 231108871, 248829679, 275978673, 297139977, 319923873, 459964455, 495233295, 533206455, 643950237, 693326613, 746489037, 1073250395, 1155544355, 1244148395, 1379893365, 1485699885, 1599619365, 1931850711, 2079979839, 2239467111, 3219751185, 3466633065, 3732445185, 9659253555, 10333868089, 10399899195, 11126241361, 11197335555, 31001604267, 33378724083, 51669340445, 55631206805, 72337076623, 77883689527, 93004812801, 100136172249, 155008021335, 166893620415, 217011229869, 233651068581, 361685383115, 389418447635, 465024064005, 500680861245, 651033689607, 700953205743, 1085056149345, 1168255342905, 3255168448035, 3482513545993, 3504766028715, 10447540637979, 17412567729965, 24377594821951, 31342621913937, 52237703189895, 73132784465853, 121887974109755, 156713109569685, 219398353397559, 365663922329265] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30664297, 30860235, 33015553, 33226515, 35547097, 35774235, 91992891, 99046659, 106641291, 153321485, 165077765, 177735485, 214650079, 231108871, 248829679, 275978673, 297139977, 319923873, 459964455, 495233295, 533206455, 643950237, 693326613, 746489037, 1073250395, 1155544355, 1244148395, 1379893365, 1485699885, 1599619365, 1931850711, 2079979839, 2239467111, 3219751185, 3466633065, 3732445185, 9659253555, 10333868089, 10399899195, 11126241361, 11197335555, 31001604267, 33378724083, 51669340445, 55631206805, 72337076623, 77883689527, 93004812801, 100136172249, 155008021335, 166893620415, 217011229869, 233651068581, 361685383115, 389418447635, 465024064005, 500680861245, 651033689607, 700953205743, 1085056149345, 1168255342905, 3255168448035, 3482513545993, 3504766028715, 10447540637979, 17412567729965, 24377594821951, 31342621913937, 52237703189895, 73132784465853, 121887974109755, 156713109569685, 219398353397559, 365663922329265] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30664297, 30860235, 33015553, 33226515, 35547097, 35774235, 91992891, 99046659, 106641291, 153321485, 165077765, 177735485, 214650079, 231108871, 248829679, 275978673, 297139977, 319923873, 459964455, 495233295, 533206455, 643950237, 693326613, 746489037, 1073250395, 1155544355, 1244148395, 1379893365, 1485699885, 1599619365, 1931850711, 2079979839, 2239467111, 3219751185, 3466633065, 3732445185, 9659253555, 10333868089, 10399899195, 11126241361, 11197335555, 31001604267, 33378724083, 51669340445, 55631206805, 72337076623, 77883689527, 93004812801, 100136172249, 155008021335, 166893620415, 217011229869, 233651068581, 361685383115, 389418447635, 465024064005, 500680861245, 651033689607, 700953205743, 1085056149345, 1168255342905, 3255168448035, 3482513545993, 3504766028715, 10447540637979, 17412567729965, 24377594821951, 31342621913937, 52237703189895, 73132784465853, 121887974109755, 156713109569685, 219398353397559, 365663922329265] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30664297, 30860235, 33015553, 33226515, 35547097, 35774235, 91992891, 99046659, 106641291, 153321485, 165077765, 177735485, 214650079, 231108871, 248829679, 275978673, 297139977, 319923873, 459964455, 495233295, 533206455, 643950237, 693326613, 746489037, 1073250395, 1155544355, 1244148395, 1379893365, 1485699885, 1599619365, 1931850711, 2079979839, 2239467111, 3219751185, 3466633065, 3732445185, 9659253555, 10333868089, 10399899195, 11126241361, 11197335555, 31001604267, 33378724083, 51669340445, 55631206805, 72337076623, 77883689527, 93004812801, 100136172249, 155008021335, 166893620415, 217011229869, 233651068581, 361685383115, 389418447635, 465024064005, 500680861245, 651033689607, 700953205743, 1085056149345, 1168255342905, 3255168448035, 3482513545993, 3504766028715, 10447540637979, 17412567729965, 24377594821951, 31342621913937, 52237703189895, 73132784465853, 121887974109755, 156713109569685, 219398353397559, 365663922329265] : List ℕ), v ∣ 1096991766987795 ∧ v < 1096991766987795 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30664297, 30860235, 33015553, 33226515, 35547097, 35774235, 91992891, 99046659, 106641291, 153321485, 165077765, 177735485, 214650079, 231108871, 248829679, 275978673, 297139977, 319923873, 459964455, 495233295, 533206455, 643950237, 693326613, 746489037, 1073250395, 1155544355, 1244148395, 1379893365, 1485699885, 1599619365, 1931850711, 2079979839, 2239467111, 3219751185, 3466633065, 3732445185, 9659253555, 10333868089, 10399899195, 11126241361, 11197335555, 31001604267, 33378724083, 51669340445, 55631206805, 72337076623, 77883689527, 93004812801, 100136172249, 155008021335, 166893620415, 217011229869, 233651068581, 361685383115, 389418447635, 465024064005, 500680861245, 651033689607, 700953205743, 1085056149345, 1168255342905, 3255168448035, 3482513545993, 3504766028715, 10447540637979, 17412567729965, 24377594821951, 31342621913937, 52237703189895, 73132784465853, 121887974109755, 156713109569685, 219398353397559, 365663922329265] = some 1089549909848921 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 113569, 293907, 316443, 340707, 489845, 527405, 567845, 685783, 738367, 794983, 881721, 949329, 1022121, 1469535, 1582215, 1703535, 2057349, 2215101, 2384949, 3428915, 3691835, 3974915, 4408605, 4746645, 5110605, 6172047, 6645303, 7154847, 10286745, 11075505, 11924745, 30664297, 30860235, 33015553, 33226515, 35547097, 35774235, 91992891, 99046659, 106641291, 153321485, 165077765, 177735485, 214650079, 231108871, 248829679, 275978673, 297139977, 319923873, 459964455, 495233295, 533206455, 643950237, 693326613, 746489037, 1073250395, 1155544355, 1244148395, 1379893365, 1485699885, 1599619365, 1931850711, 2079979839, 2239467111, 3219751185, 3466633065, 3732445185, 9659253555, 10333868089, 10399899195, 11126241361, 11197335555, 31001604267, 33378724083, 51669340445, 55631206805, 72337076623, 77883689527, 93004812801, 100136172249, 155008021335, 166893620415, 217011229869, 233651068581, 361685383115, 389418447635, 465024064005, 500680861245, 651033689607, 700953205743, 1085056149345, 1168255342905, 3255168448035, 3482513545993, 3504766028715, 10447540637979, 17412567729965, 24377594821951, 31342621913937, 52237703189895, 73132784465853, 121887974109755, 156713109569685, 219398353397559, 365663922329265] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 1089549909848921 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1089549909848921, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_313_337_4_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1018867724234955 ∧ x < 1018867724234955) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1018867724234955 ≤ 10 * hi ∧ hi < 1018867724234955 ∧ 2030805746647392 ≤ 1018867724234955 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ 1018867724234955 ∧ x < 1018867724234955 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9597924961, 9659253555, 10333868089, 10399899195, 28793774883, 31001604267, 47989624805, 51669340445, 67185474727, 72337076623, 86381324649, 93004812801, 143968874415, 155008021335, 201556424181, 217011229869, 335927373635, 361685383115, 431906623245, 465024064005, 604669272543, 651033689607, 1007782120905, 1085056149345, 3023346362715, 3234500711857, 3255168448035, 9703502135571, 16172503559285, 22641504982999, 29110506406713, 48517510677855, 67924514948997, 113207524914995, 145552532033565, 203773544846991, 339622574744985] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9597924961, 9659253555, 10333868089, 10399899195, 28793774883, 31001604267, 47989624805, 51669340445, 67185474727, 72337076623, 86381324649, 93004812801, 143968874415, 155008021335, 201556424181, 217011229869, 335927373635, 361685383115, 431906623245, 465024064005, 604669272543, 651033689607, 1007782120905, 1085056149345, 3023346362715, 3234500711857, 3255168448035, 9703502135571, 16172503559285, 22641504982999, 29110506406713, 48517510677855, 67924514948997, 113207524914995, 145552532033565, 203773544846991, 339622574744985] : List ℕ), 1011 < w) v hv)
  have hpw : ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9597924961, 9659253555, 10333868089, 10399899195, 28793774883, 31001604267, 47989624805, 51669340445, 67185474727, 72337076623, 86381324649, 93004812801, 143968874415, 155008021335, 201556424181, 217011229869, 335927373635, 361685383115, 431906623245, 465024064005, 604669272543, 651033689607, 1007782120905, 1085056149345, 3023346362715, 3234500711857, 3255168448035, 9703502135571, 16172503559285, 22641504982999, 29110506406713, 48517510677855, 67924514948997, 113207524914995, 145552532033565, 203773544846991, 339622574744985] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9597924961, 9659253555, 10333868089, 10399899195, 28793774883, 31001604267, 47989624805, 51669340445, 67185474727, 72337076623, 86381324649, 93004812801, 143968874415, 155008021335, 201556424181, 217011229869, 335927373635, 361685383115, 431906623245, 465024064005, 604669272543, 651033689607, 1007782120905, 1085056149345, 3023346362715, 3234500711857, 3255168448035, 9703502135571, 16172503559285, 22641504982999, 29110506406713, 48517510677855, 67924514948997, 113207524914995, 145552532033565, 203773544846991, 339622574744985] : List ℕ), v ∣ 1018867724234955 ∧ v < 1018867724234955 := by decide +kernel
  have hch : chainEnd 630 2500 [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9597924961, 9659253555, 10333868089, 10399899195, 28793774883, 31001604267, 47989624805, 51669340445, 67185474727, 72337076623, 86381324649, 93004812801, 143968874415, 155008021335, 201556424181, 217011229869, 335927373635, 361685383115, 431906623245, 465024064005, 604669272543, 651033689607, 1007782120905, 1085056149345, 3023346362715, 3234500711857, 3255168448035, 9703502135571, 16172503559285, 22641504982999, 29110506406713, 48517510677855, 67924514948997, 113207524914995, 145552532033565, 203773544846991, 339622574744985] = some 1011938022411713 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1565, 1685, 2191, 2359, 2817, 3033, 4695, 5055, 6573, 7077, 10955, 11795, 14085, 15165, 19719, 21231, 32865, 35385, 97969, 98595, 105481, 106155, 293907, 316443, 489845, 527405, 685783, 738367, 881721, 949329, 1469535, 1582215, 2057349, 2215101, 3428915, 3691835, 4408605, 4746645, 6172047, 6645303, 10286745, 11075505, 30664297, 30860235, 33015553, 33226515, 91992891, 99046659, 153321485, 165077765, 214650079, 231108871, 275978673, 297139977, 459964455, 495233295, 643950237, 693326613, 1073250395, 1155544355, 1379893365, 1485699885, 1931850711, 2079979839, 3219751185, 3466633065, 9597924961, 9659253555, 10333868089, 10399899195, 28793774883, 31001604267, 47989624805, 51669340445, 67185474727, 72337076623, 86381324649, 93004812801, 143968874415, 155008021335, 201556424181, 217011229869, 335927373635, 361685383115, 431906623245, 465024064005, 604669272543, 651033689607, 1007782120905, 1085056149345, 3023346362715, 3234500711857, 3255168448035, 9703502135571, 16172503559285, 22641504982999, 29110506406713, 48517510677855, 67924514948997, 113207524914995, 145552532033565, 203773544846991, 339622574744985] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset 2500 1011938022411713 hP0 base_cov_313_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1011938022411713, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_313_337 (e f : ℕ) (he1 : 1 ≤ e) (he5 : e ≤ 5) (hf1 : 1 ≤ f) (hf5 : f ≤ 5)
    (hub : 315 * 313 ^ e * 337 ^ f * (339 * 341) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 315 * 313 ^ e * 337 ^ f ∧ x < 315 * 313 ^ e * 337 ^ f) ∧
      ∃ hi : ℕ, Covered P 630 hi ∧ 9 * (315 * 313 ^ e * 337 ^ f) ≤ 10 * hi ∧ hi < 315 * 313 ^ e * 337 ^ f ∧
      624 * sigmaPE 313 e * sigmaPE 337 f ≤ 315 * 313 ^ e * 337 ^ f + hi + 750 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_313_337_1_1
  · simpa [sigmaPE] using cov_313_337_1_2
  · simpa [sigmaPE] using cov_313_337_1_3
  · simpa [sigmaPE] using cov_313_337_1_4
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_337_2_1
  · simpa [sigmaPE] using cov_313_337_2_2
  · simpa [sigmaPE] using cov_313_337_2_3
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_337_3_1
  · simpa [sigmaPE] using cov_313_337_3_2
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_313_337_4_1
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub

private lemma close_313_337 (ep f1 q2 f2 q3 f3 : ℕ)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq2_lo : 339 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hweird : (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) :
    False := by
  have hp : (313 : ℕ).Prime := by norm_num
  have hq1 : (337 : ℕ).Prime := by norm_num
  have hq20 := hq2.pos; have hq30 := hq3.pos
  set B1 := 315 * 313 ^ ep * 337 ^ f1
  set B2 := B1 * q2 ^ f2
  set n := B2 * q3 ^ f3
  have hn_eq : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3 = n := by dsimp [n, B2, B1]
  rw [hn_eq] at hn hweird hdef
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hcop_315 : ∀ q : ℕ, q.Prime → 11 ≤ q → q.Coprime 315 := fun q hq hqlo =>
    hq.coprime_iff_not_dvd.mpr fun h => by
      rcases hq.dvd_mul.mp (by simpa using h : q ∣ 3 ^ 2 * 5 * 7) with h1 | h7
      · rcases hq.dvd_mul.mp h1 with h3 | h5
        · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
  have hq2_B1 : q2.Coprime B1 := by
    dsimp [B1]
    exact ((hcop_315 q2 hq2 (by omega)).mul_right (((Nat.coprime_primes hq2 hp).mpr (by omega)).pow_right ep)).mul_right (((Nat.coprime_primes hq2 hq1).mpr (by omega)).pow_right f1)
  have hq3_B2 : q3.Coprime B2 := by
    dsimp [B2, B1]
    exact (((hcop_315 q3 hq3 (by omega)).mul_right (((Nat.coprime_primes hq3 hp).mpr (by omega)).pow_right ep)).mul_right (((Nat.coprime_primes hq3 hq1).mpr (by omega)).pow_right f1)).mul_right (((Nat.coprime_primes hq3 hq2).mpr (by omega)).pow_right f2)
  have hB1_def : B1.Deficient := hdef B1 (Nat.mem_properDivisors.mpr ⟨by dsimp [n, B2]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _, lt_trans (lt_mul_of_one_lt_right hB1_pos (Nat.one_lt_pow (by omega) hq2.one_lt)) (lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq3.one_lt))⟩)
  have hB2_def : B2.Deficient := hdef B2 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq3.one_lt)⟩)
  have h12_sig_315 : 12 ∣ ∑ d ∈ (315 : ℕ).divisors, d := by decide
  have h12_sig_B2 : 12 ∣ ∑ d ∈ B2.divisors, d := by
    have hc : (315 : ℕ).Coprime (313 ^ ep * 337 ^ f1 * q2 ^ f2) :=
      (((hcop_315 313 hp (by omega)).pow_left ep).mul_left ((hcop_315 337 hq1 (by omega)).pow_left f1) |>.mul_left ((hcop_315 q2 hq2 (by omega)).pow_left f2)).symm
    have heq : B2 = 315 * (313 ^ ep * 337 ^ f1 * q2 ^ f2) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_315 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h315_dvd_B1 : 315 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 315 _) _
  have h315_dvd_B2 : 315 ∣ B2 := h315_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 315).mul ((by decide : Odd 313).pow)).mul ((by decide : Odd 337).pow)).mul ((hq2.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq3.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 315 * 313 ^ ep * 337 ^ f1 * (339 * 341) < 10 ^ 21 := by
    have hq2g : 339 ≤ q2 ^ f2 := le_trans hq2_lo (Nat.le_self_pow (by omega) q2)
    have hq3g : 341 ≤ q3 ^ f3 := le_trans (by omega : 341 ≤ q3) (Nat.le_self_pow (by omega) q3)
    calc 315 * 313 ^ ep * 337 ^ f1 * (339 * 341)
        = B1 * (339 * 341) := rfl
      _ ≤ B1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq2g hq3g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have hep_le5 : ep ≤ 5 := by
    by_contra h; have h6 : 6 ≤ ep := by omega
    have hle1 := Nat.mul_le_mul_right (339 * 341) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos h6)) (Nat.pow_le_pow_right hq1.pos hf1))
    have hge1 : 10 ^ 21 ≤ 315 * 313 ^ 6 * 337 ^ 1 * (339 * 341) := by norm_num
    omega
  have hf1_le5 : f1 ≤ 5 := by
    by_contra h; have h6 : 6 ≤ f1 := by omega
    have hle1 := Nat.mul_le_mul_right (339 * 341) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos hep)) (Nat.pow_le_pow_right hq1.pos h6))
    have hge1 : 10 ^ 21 ≤ 315 * 313 ^ 1 * 337 ^ 6 * (339 * 341) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 624 * sigmaPE 313 ep * sigmaPE 337 f1 := by
    dsimp [B1]
    have cp : (315 : ℕ).Coprime (313 ^ ep) := (hcop_315 313 hp (by omega)).symm.pow_right ep
    have cq' : (315 * 313 ^ ep).Coprime (337 ^ f1) :=
      (Nat.Coprime.mul_left (hcop_315 337 hq1 (by omega)).symm (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep)).pow_right f1
    rw [sum_divisors_mul_coprime cq', sum_divisors_mul_coprime cp,
        (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
        sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_313_337 ep f1 hep hep_le5 hf1 hf1_le5 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 750 := by rw [hsB1]; exact hslack1'
  have hq2_ub : q2 ≤ 589 := by
    have hlt_p := sigmaPE_mul_pred_lt (p := 313) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := 337) (e := f1) hq1.two_le
    have hsub : (313 - 1) * (337 - 1) * ∑ d ∈ B1.divisors, d ≤ 624 * 313 * 337 * (313 ^ ep * 337 ^ f1) := by
      rw [hsB1]
      calc (313 - 1) * (337 - 1) * (624 * sigmaPE 313 ep * sigmaPE 337 f1)
          = 624 * ((313 - 1) * sigmaPE 313 ep) * ((337 - 1) * sigmaPE 337 f1) := by ring
        _ ≤ 624 * (313 * 313 ^ ep) * (337 * 337 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * 313 * 337 * (313 ^ ep * 337 ^ f1) := by ring
    have h1 : (313 - 1) * (337 - 1) * (2 * B1) = 66044160 * (313 ^ ep * 337 ^ f1) := by dsimp [B1]; ring
    have hdv1_m : 224016 * (313 ^ ep * 337 ^ f1) ≤ (313 - 1) * (337 - 1) * (2 * B1 - ∑ d ∈ B1.divisors, d) := by
      rw [Nat.mul_sub_left_distrib, h1]; omega
    set sB1 := ∑ d ∈ B1.divisors, d
    set dv1 := 2 * B1 - sB1
    have hsB1_lt : sB1 < 2 * B1 := def_sig hB1_pos hB1_def
    have hsB1_pos : 0 < sB1 := by
      have hmem1 : 1 ∈ B1.divisors := Nat.one_mem_divisors.mpr hB1_pos.ne'
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem1)
    have hsig_n_eq : ∑ d ∈ n.divisors, d = sB1 * sigmaPE q2 f2 * sigmaPE q3 f3 := by
      dsimp [n, B2]
      rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3), sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2),
          sum_divisors_prime_pow_eq_sigmaPE hq2 f2, sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
    have hlt2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
    have hlt3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
    have hlt3' : (q2 - 1) * sigmaPE q3 f3 ≤ q2 * q3 ^ f3 := by
      have hsub3 : (q2 - 1) * q3 ≤ q2 * (q3 - 1) := by
        have := Nat.mul_sub_left_distrib q2 q3 1; have := Nat.mul_sub_right_distrib q2 1 q3; omega
      have ha : (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3) ≤ (q3 - 1) * (q2 * q3 ^ f3) :=
        calc (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3) = (q2 - 1) * ((q3 - 1) * sigmaPE q3 f3) := by ring
          _ ≤ (q2 - 1) * (q3 * q3 ^ f3) := Nat.mul_le_mul_left _ hlt3.le
          _ = ((q2 - 1) * q3) * q3 ^ f3 := by ring
          _ ≤ (q2 * (q3 - 1)) * q3 ^ f3 := Nat.mul_le_mul_right _ hsub3
          _ = (q3 - 1) * (q2 * q3 ^ f3) := by ring
      exact Nat.le_of_mul_le_mul_left ha (by omega)
    have hmul : 2 * B1 * (q2 - 1) ^ 2 < sB1 * q2 ^ 2 := by
      have hlt_a : 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3) < sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) :=
        calc 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3) = (q2 - 1) ^ 2 * (2 * n) := by dsimp [n, B2]; ring
          _ < (q2 - 1) ^ 2 * ∑ d ∈ n.divisors, d := Nat.mul_lt_mul_of_pos_left hsig_gt (Nat.pow_pos (by omega))
          _ = sB1 * ((q2 - 1) * sigmaPE q2 f2) * ((q2 - 1) * sigmaPE q3 f3) := by rw [hsig_n_eq]; ring
          _ < sB1 * (q2 * q2 ^ f2) * (q2 * q3 ^ f3) := Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt2 hsB1_pos) hlt3' (by positivity)
          _ = sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hlt_a
    have hdv1_q2 : dv1 * q2 < 4 * B1 := by
      have h1d : sB1 + dv1 = 2 * B1 := by omega
      have hq2_sq : (q2 - 1) ^ 2 + 2 * q2 = q2 ^ 2 + 1 := by zify [show 1 ≤ q2 by omega]; ring
      have h2d : 2 * B1 * (q2 ^ 2 + 1) < sB1 * q2 ^ 2 + 4 * B1 * q2 := by
        have ha : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 ^ 2 + 1) := by rw [hq2_sq]
        have hb : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 - 1) ^ 2 + 4 * B1 * q2 := by ring
        omega
      have h3d : (sB1 + dv1) * q2 ^ 2 = sB1 * q2 ^ 2 + dv1 * q2 ^ 2 := by ring
      have hsubd : dv1 * q2 ^ 2 < 4 * B1 * q2 := by
        rw [h1d] at h3d
        have h4d : 2 * B1 * (q2 ^ 2 + 1) = 2 * B1 * q2 ^ 2 + 2 * B1 := by ring
        omega
      have hmuld : (dv1 * q2) * q2 < (4 * B1) * q2 := by
        calc (dv1 * q2) * q2 = dv1 * q2 ^ 2 := by ring
          _ < 4 * B1 * q2 := hsubd
      exact Nat.lt_of_mul_lt_mul_right hmuld
    have hq2_final : 224016 * q2 < 132088320 := by
      have hlt_tot : (224016 * q2) * (313 ^ ep * 337 ^ f1) < 132088320 * (313 ^ ep * 337 ^ f1) :=
        calc (224016 * q2) * (313 ^ ep * 337 ^ f1) = 224016 * (313 ^ ep * 337 ^ f1) * q2 := by ring
          _ ≤ (313 - 1) * (337 - 1) * dv1 * q2 := Nat.mul_le_mul_right q2 hdv1_m
          _ = (313 - 1) * (337 - 1) * (dv1 * q2) := by ring
          _ < (313 - 1) * (337 - 1) * (4 * B1) := Nat.mul_lt_mul_of_pos_left hdv1_q2 (by decide)
          _ = 132088320 * (313 ^ ep * 337 ^ f1) := by dsimp [B1]; ring
      exact Nat.lt_of_mul_lt_mul_right hlt_tot
    omega
  have hB1_big : 315 * 313 * 337 ≤ B1 := by
    dsimp [B1]
    calc 315 * 313 * 337 = 315 * (313 * 337) := by ring
      _ ≤ 315 * (313 ^ ep * 337 ^ f1) := Nat.mul_le_mul_left 315 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 313) (Nat.le_self_pow (by omega) 337))
      _ = 315 * 313 ^ ep * 337 ^ f1 := by ring
  have hstep_q2 : 630 * q2 + 630 ≤ hi1 + 1 := by omega
  obtain ⟨P2, hP2, hc2⟩ := cov_mul_qpow_full hq2 hq2_B1 hB1_pos (by decide) (by omega) hratio1 hP1 hc1 hstep_q2 f2 hf2
  set hi2 := hi1 * sigmaPE q2 f2 + B1 * sigmaPE q2 (f2 - 1)
  have hsig_ge_q2 : q2 ^ f2 ≤ sigmaPE q2 f2 := by
    have hf2_eq : f2 = (f2 - 1) + 1 := by omega
    have h1 : sigmaPE q2 ((f2 - 1) + 1) = sigmaPE q2 (f2 - 1) + q2 ^ ((f2 - 1) + 1) := rfl
    rw [← hf2_eq] at h1; omega
  have hhi2_big : 9 * B2 ≤ 10 * hi2 := by
    dsimp [B2, hi2]
    calc 9 * (B1 * q2 ^ f2) = (9 * B1) * q2 ^ f2 := by ring
      _ ≤ (10 * hi1) * sigmaPE q2 f2 := Nat.mul_le_mul hratio1 hsig_ge_q2
      _ = 10 * (hi1 * sigmaPE q2 f2) := by ring
      _ ≤ 10 * (hi1 * sigmaPE q2 f2 + B1 * sigmaPE q2 (f2 - 1)) := Nat.mul_le_mul_left 10 (Nat.le_add_right _ _)
  have hgap_small : 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2)) ≤ B2 := by
    have hsB2_eq : ∑ d ∈ B2.divisors, d = (∑ d ∈ B1.divisors, d) * sigmaPE q2 f2 := by
      dsimp [B2]; rw [sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2), sum_divisors_prime_pow_eq_sigmaPE hq2 f2]
    have hB2_hi2 : B2 + hi2 = (B1 + hi1) * sigmaPE q2 f2 := by
      have hf2_eq : f2 = (f2 - 1) + 1 := by omega
      have hs : sigmaPE q2 f2 = sigmaPE q2 (f2 - 1) + q2 ^ f2 := by
        have h1 : sigmaPE q2 ((f2 - 1) + 1) = sigmaPE q2 (f2 - 1) + q2 ^ ((f2 - 1) + 1) := rfl
        rwa [← hf2_eq] at h1
      dsimp [B2, hi2]; rw [hs]; ring
    have hdiff_le : (∑ d ∈ B2.divisors, d) - (B2 + hi2) ≤ 750 * sigmaPE q2 f2 := by
      rw [hsB2_eq, hB2_hi2]
      have : (∑ d ∈ B1.divisors, d) * sigmaPE q2 f2 ≤ (B1 + hi1 + 750) * sigmaPE q2 f2 := Nat.mul_le_mul_right _ hslack1
      have : (B1 + hi1 + 750) * sigmaPE q2 f2 = (B1 + hi1) * sigmaPE q2 f2 + 750 * sigmaPE q2 f2 := by ring
      omega
    have hsig_lt : sigmaPE q2 f2 < 2 * q2 ^ f2 := sigmaPE_lt_two_mul_pow hq2.two_le
    calc 20000 * ((∑ d ∈ B2.divisors, d) - (B2 + hi2))
        ≤ 20000 * (750 * sigmaPE q2 f2) := Nat.mul_le_mul_left _ hdiff_le
      _ ≤ 20000 * (750 * (2 * q2 ^ f2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsig_lt.le)
      _ = (30000000) * q2 ^ f2 := by ring
      _ ≤ B1 * q2 ^ f2 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 30000000 ≤ 315 * 313 * 337) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 7 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 7 ≤ 315 * 313 * 337) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 33226515 ∧ x < 33226515 := (by decide : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 337, 939, 1011] : List ℕ).toFinset, y ∣ 33226515 ∧ y < 33226515) x hx
    have hd1 : 33226515 ∣ B1 := by
      dsimp [B1]
      calc 33226515 = 315 * 313 ^ 1 * 337 ^ 1 := by norm_num
        _ ∣ 315 * 313 ^ ep * 337 ^ f1 := mul_dvd_mul (mul_dvd_mul_left 315 (Nat.pow_dvd_pow 313 hep)) (Nat.pow_dvd_pow 337 hf1)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))⟩
  by_cases hq3_sm : 630 * q3 + 630 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq3 hq3_B2 (by decide) (by omega) hP2 hc2 hq3_sm f3 hf3
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 630
    · obtain ⟨t, ht, hsum⟩ := base_mod12_313_337 e he0 he_mod12
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 _) hn_pos)) hsum)
    · have he_hi : e ≤ hi2 * q3 ^ f3 := by
        have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ B2.divisors, d) * sigmaPE q3 f3 := by
          dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3), sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
        have hlt3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
        have hsB2_lt := def_sig hB2_pos hB2_def
        have hq3_mul : (q3 - 1) * ∑ d ∈ n.divisors, d ≤ 2 * B2 * q3 * q3 ^ f3 := by
          rw [hsig_n_eq]
          calc (q3 - 1) * ((∑ d ∈ B2.divisors, d) * sigmaPE q3 f3)
              = (∑ d ∈ B2.divisors, d) * ((q3 - 1) * sigmaPE q3 f3) := by ring
            _ ≤ (2 * B2) * (q3 * q3 ^ f3) := Nat.mul_le_mul hsB2_lt.le hlt3.le
            _ = 2 * B2 * q3 * q3 ^ f3 := by ring
        have h2n_eq : (q3 - 1) * (2 * n) = 2 * B2 * (q3 - 1) * q3 ^ f3 := by dsimp [n]; ring
        have hsub_n : (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := by
          dsimp [e]; rw [Nat.mul_sub_left_distrib, h2n_eq]
          have : 2 * B2 * q3 * q3 ^ f3 = 2 * B2 * (q3 - 1) * q3 ^ f3 + 2 * B2 * q3 ^ f3 := by
            zify [show 1 ≤ q3 by omega]; ring
          omega
        have h2b_hi : 2 * B2 ≤ (q3 - 1) * hi2 := by
          have hq3_ge : 299 ≤ q3 - 1 := by omega
          have h10 : (2 * B2) * 10 ≤ ((q3 - 1) * hi2) * 10 := by
            calc (2 * B2) * 10 = 20 * B2 := by ring
              _ ≤ 299 * (9 * B2) := by omega
              _ ≤ (q3 - 1) * (10 * hi2) := Nat.mul_le_mul hq3_ge hhi2_big
              _ = ((q3 - 1) * hi2) * 10 := by ring
          exact Nat.le_of_mul_le_mul_right h10 (by decide)
        exact Nat.le_of_mul_le_mul_left (by
          calc (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := hsub_n
            _ ≤ ((q3 - 1) * hi2) * q3 ^ f3 := Nat.mul_le_mul_right _ h2b_hi
            _ = (q3 - 1) * (hi2 * q3 ^ f3) := by ring) (by omega)
      obtain ⟨t, ht, hsum⟩ := hc3 e (by omega) he_hi
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3 (dvd_refl _) hn_pos)) hsum)
  · have hf3_eq1 : f3 = 1 := by
      by_contra hne; have hf3_ge2 : 2 ≤ f3 := by omega
      have hB2_huge : 315 * 313 * 337 * 339 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq2_lo (Nat.le_self_pow (by omega) q2))
      have hq3_big : 10 ^ 6 ≤ q3 := by
        have : 9 * (315 * 313 * 337 * 339) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (315 * 313 * 337 * 339) * (10 ^ 6) ^ 2 := by norm_num
          _ ≤ B2 * q3 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq3_big 2)
          _ ≤ B2 * q3 ^ f3 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq30 hf3_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf3_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_315_mul_q3 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq3 (by omega) hq3_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_313_337
      h315_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2
  dsimp only
  intro xs ys hup ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, _, he3_ex⟩ := h3
  obtain ⟨_, hp5, _, he5_ex⟩ := h5
  obtain ⟨_, hp7, _, he7_ex⟩ := h7
  obtain ⟨_, hpp_eq, hep_le, _⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq hep_le he3_ex he5_ex he7_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, _, hf1_pos, hq2_lo, _, hq2_p, _, hf2_pos, hq3_lo, _, hq3_p, _, hf3_pos⟩ := hys
  have hq1_hi : q1 < 339 := by
    rcases hup with h0 | hhd
    · omega
    · simpa using hhd (q1, f1) rfl
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (313 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 313 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  have hq1_mem : q1 ∈ ([317, 331, 337] : List ℕ) := by
    interval_cases q1 <;> (first | decide | exact absurd hq1_p (by norm_num))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1_mem
  rcases hq1_mem with rfl | rfl | rfl
  · exact close_313_317 ep f1 q2 f2 q3 f3 (by omega) (by omega) hf2_pos hf3_pos hq2_p hq3_p hq2_lo hq3_lo hbound hweird hdef
  · exact close_313_331 ep f1 q2 f2 q3 f3 (by omega) (by omega) hf2_pos hf3_pos hq2_p hq3_p hq2_lo hq3_lo hbound hweird hdef
  · exact close_313_337 ep f1 q2 f2 q3 f3 (by omega) (by omega) hf2_pos hf3_pos hq2_p hq3_p hq2_lo hq3_lo hbound hweird hdef

end E470_L1_H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := E470_L1_H2.main_proof

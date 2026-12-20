import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

namespace E470_L1_H3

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

private lemma base_cov_317_331 : Covered ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 630 2500 :=
  cov_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] 630 2500 (by decide) (by decide +kernel)
private lemma base_mod12_317_331 : ∀ s, s ≤ 630 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] 630 (by decide) (by decide +kernel)

private lemma cov_317_331_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 33052005 ∧ x < 33052005) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 33052005 ≤ 10 * hi ∧ hi < 33052005 ∧ 65879424 ≤ 33052005 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 33052005 ∧ x < 33052005 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 314781, 524635, 734489, 944343, 1573905, 2203467, 3672445, 4721715, 6610401, 11017335] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 314781, 524635, 734489, 944343, 1573905, 2203467, 3672445, 4721715, 6610401, 11017335] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 314781, 524635, 734489, 944343, 1573905, 2203467, 3672445, 4721715, 6610401, 11017335] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 314781, 524635, 734489, 944343, 1573905, 2203467, 3672445, 4721715, 6610401, 11017335] : List ℕ), v ∣ 33052005 ∧ v < 33052005 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 314781, 524635, 734489, 944343, 1573905, 2203467, 3672445, 4721715, 6610401, 11017335] = some 32826703 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 314781, 524635, 734489, 944343, 1573905, 2203467, 3672445, 4721715, 6610401, 11017335] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 32826703 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 32826703, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 10940213655 ∧ x < 10940213655) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 10940213655 ≤ 10 * hi ∧ hi < 10940213655 ∧ 21806287776 ≤ 10940213655 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 10940213655 ∧ x < 10940213655 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 104192511, 173654185, 243115859, 312577533, 520962555, 729347577, 1215579295, 1562887665, 2188042731, 3646737885] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 104192511, 173654185, 243115859, 312577533, 520962555, 729347577, 1215579295, 1562887665, 2188042731, 3646737885] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 104192511, 173654185, 243115859, 312577533, 520962555, 729347577, 1215579295, 1562887665, 2188042731, 3646737885] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 104192511, 173654185, 243115859, 312577533, 520962555, 729347577, 1215579295, 1562887665, 2188042731, 3646737885] : List ℕ), v ∣ 10940213655 ∧ v < 10940213655 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 104192511, 173654185, 243115859, 312577533, 520962555, 729347577, 1215579295, 1562887665, 2188042731, 3646737885] = some 10866073405 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 104192511, 173654185, 243115859, 312577533, 520962555, 729347577, 1215579295, 1562887665, 2188042731, 3646737885] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 10866073405 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 10866073405, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_1_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3621210719805 ∧ x < 3621210719805) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3621210719805 ≤ 10 * hi ∧ hi < 3621210719805 ∧ 7217881452288 ≤ 3621210719805 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 3621210719805 ∧ x < 3621210719805 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 34487721141, 57479535235, 80471349329, 103463163423, 172438605705, 241414047987, 402356746645, 517315817115, 724242143961, 1207070239935] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 34487721141, 57479535235, 80471349329, 103463163423, 172438605705, 241414047987, 402356746645, 517315817115, 724242143961, 1207070239935] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 34487721141, 57479535235, 80471349329, 103463163423, 172438605705, 241414047987, 402356746645, 517315817115, 724242143961, 1207070239935] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 34487721141, 57479535235, 80471349329, 103463163423, 172438605705, 241414047987, 402356746645, 517315817115, 724242143961, 1207070239935] : List ℕ), v ∣ 3621210719805 ∧ v < 3621210719805 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 34487721141, 57479535235, 80471349329, 103463163423, 172438605705, 241414047987, 402356746645, 517315817115, 724242143961, 1207070239935] = some 3596670731767 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 34487721141, 57479535235, 80471349329, 103463163423, 172438605705, 241414047987, 402356746645, 517315817115, 724242143961, 1207070239935] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 3596670731767 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3596670731767, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_1_4 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1198620748255455 ∧ x < 1198620748255455) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1198620748255455 ≤ 10 * hi ∧ hi < 1198620748255455 ∧ 2389118760905760 ≤ 1198620748255455 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 1198620748255455 ∧ x < 1198620748255455 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 12003612721, 34487721141, 36010838163, 57479535235, 60018063605, 80471349329, 84025289047, 103463163423, 108032514489, 172438605705, 180054190815, 241414047987, 252075867141, 402356746645, 420126445235, 517315817115, 540162572445, 724242143961, 756227601423, 1207070239935, 1260379335705, 3621210719805, 3781138007115, 3805145232557, 11415435697671, 19025726162785, 26636016627899, 34246307093013, 57077178488355, 79908049883697, 133180083139495, 171231535465065, 239724149651091, 399540249418485] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 12003612721, 34487721141, 36010838163, 57479535235, 60018063605, 80471349329, 84025289047, 103463163423, 108032514489, 172438605705, 180054190815, 241414047987, 252075867141, 402356746645, 420126445235, 517315817115, 540162572445, 724242143961, 756227601423, 1207070239935, 1260379335705, 3621210719805, 3781138007115, 3805145232557, 11415435697671, 19025726162785, 26636016627899, 34246307093013, 57077178488355, 79908049883697, 133180083139495, 171231535465065, 239724149651091, 399540249418485] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 12003612721, 34487721141, 36010838163, 57479535235, 60018063605, 80471349329, 84025289047, 103463163423, 108032514489, 172438605705, 180054190815, 241414047987, 252075867141, 402356746645, 420126445235, 517315817115, 540162572445, 724242143961, 756227601423, 1207070239935, 1260379335705, 3621210719805, 3781138007115, 3805145232557, 11415435697671, 19025726162785, 26636016627899, 34246307093013, 57077178488355, 79908049883697, 133180083139495, 171231535465065, 239724149651091, 399540249418485] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 12003612721, 34487721141, 36010838163, 57479535235, 60018063605, 80471349329, 84025289047, 103463163423, 108032514489, 172438605705, 180054190815, 241414047987, 252075867141, 402356746645, 420126445235, 517315817115, 540162572445, 724242143961, 756227601423, 1207070239935, 1260379335705, 3621210719805, 3781138007115, 3805145232557, 11415435697671, 19025726162785, 26636016627899, 34246307093013, 57077178488355, 79908049883697, 133180083139495, 171231535465065, 239724149651091, 399540249418485] : List ℕ), v ∣ 1198620748255455 ∧ v < 1198620748255455 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 12003612721, 34487721141, 36010838163, 57479535235, 60018063605, 80471349329, 84025289047, 103463163423, 108032514489, 172438605705, 180054190815, 241414047987, 252075867141, 402356746645, 420126445235, 517315817115, 540162572445, 724242143961, 756227601423, 1207070239935, 1260379335705, 3621210719805, 3781138007115, 3805145232557, 11415435697671, 19025726162785, 26636016627899, 34246307093013, 57077178488355, 79908049883697, 133180083139495, 171231535465065, 239724149651091, 399540249418485] = some 1190498012649589 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 104265, 104927, 109561, 314781, 328683, 524635, 547805, 734489, 766927, 944343, 986049, 1573905, 1643415, 2203467, 2300781, 3672445, 3834635, 4721715, 4930245, 6610401, 6902343, 11017335, 11503905, 33052005, 34511715, 34730837, 36264691, 104192511, 108794073, 173654185, 181323455, 243115859, 253852837, 312577533, 326382219, 520962555, 543970365, 729347577, 761558511, 1215579295, 1269264185, 1562887665, 1631911095, 2188042731, 2284675533, 3646737885, 3807792555, 10940213655, 11423377665, 11495907047, 12003612721, 34487721141, 36010838163, 57479535235, 60018063605, 80471349329, 84025289047, 103463163423, 108032514489, 172438605705, 180054190815, 241414047987, 252075867141, 402356746645, 420126445235, 517315817115, 540162572445, 724242143961, 756227601423, 1207070239935, 1260379335705, 3621210719805, 3781138007115, 3805145232557, 11415435697671, 19025726162785, 26636016627899, 34246307093013, 57077178488355, 79908049883697, 133180083139495, 171231535465065, 239724149651091, 399540249418485] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 1190498012649589 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1190498012649589, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 10477485585 ∧ x < 10477485585) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 10477485585 ≤ 10 * hi ∧ hi < 10477485585 ∧ 20883984576 ≤ 10477485585 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 10477485585 ∧ x < 10477485585 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 33052005, 33261859, 99785577, 166309295, 232833013, 299356731, 498927885, 698499039, 1164165065, 1496783655, 2095497117, 3492495195] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 33052005, 33261859, 99785577, 166309295, 232833013, 299356731, 498927885, 698499039, 1164165065, 1496783655, 2095497117, 3492495195] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 33052005, 33261859, 99785577, 166309295, 232833013, 299356731, 498927885, 698499039, 1164165065, 1496783655, 2095497117, 3492495195] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 33052005, 33261859, 99785577, 166309295, 232833013, 299356731, 498927885, 698499039, 1164165065, 1496783655, 2095497117, 3492495195] : List ℕ), v ∣ 10477485585 ∧ v < 10477485585 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 33052005, 33261859, 99785577, 166309295, 232833013, 299356731, 498927885, 698499039, 1164165065, 1496783655, 2095497117, 3492495195] = some 10406498275 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 33052005, 33261859, 99785577, 166309295, 232833013, 299356731, 498927885, 698499039, 1164165065, 1496783655, 2095497117, 3492495195] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 10406498275 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 10406498275, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_2_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3468047728635 ∧ x < 3468047728635) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3468047728635 ≤ 10 * hi ∧ hi < 3468047728635 ∧ 6912661798224 ≤ 3468047728635 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 3468047728635 ∧ x < 3468047728635 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 99785577, 104192511, 166309295, 173654185, 232833013, 243115859, 299356731, 312577533, 498927885, 520962555, 698499039, 729347577, 1164165065, 1215579295, 1496783655, 1562887665, 2095497117, 2188042731, 3492495195, 3646737885, 10477485585, 10940213655, 11009675329, 33029025987, 55048376645, 77067727303, 99087077961, 165145129935, 231203181909, 385338636515, 495435389805, 693609545727, 1156015909545] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 99785577, 104192511, 166309295, 173654185, 232833013, 243115859, 299356731, 312577533, 498927885, 520962555, 698499039, 729347577, 1164165065, 1215579295, 1496783655, 1562887665, 2095497117, 2188042731, 3492495195, 3646737885, 10477485585, 10940213655, 11009675329, 33029025987, 55048376645, 77067727303, 99087077961, 165145129935, 231203181909, 385338636515, 495435389805, 693609545727, 1156015909545] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 99785577, 104192511, 166309295, 173654185, 232833013, 243115859, 299356731, 312577533, 498927885, 520962555, 698499039, 729347577, 1164165065, 1215579295, 1496783655, 1562887665, 2095497117, 2188042731, 3492495195, 3646737885, 10477485585, 10940213655, 11009675329, 33029025987, 55048376645, 77067727303, 99087077961, 165145129935, 231203181909, 385338636515, 495435389805, 693609545727, 1156015909545] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 99785577, 104192511, 166309295, 173654185, 232833013, 243115859, 299356731, 312577533, 498927885, 520962555, 698499039, 729347577, 1164165065, 1215579295, 1496783655, 1562887665, 2095497117, 2188042731, 3492495195, 3646737885, 10477485585, 10940213655, 11009675329, 33029025987, 55048376645, 77067727303, 99087077961, 165145129935, 231203181909, 385338636515, 495435389805, 693609545727, 1156015909545] : List ℕ), v ∣ 3468047728635 ∧ v < 3468047728635 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 99785577, 104192511, 166309295, 173654185, 232833013, 243115859, 299356731, 312577533, 498927885, 520962555, 698499039, 729347577, 1164165065, 1215579295, 1496783655, 1562887665, 2095497117, 2188042731, 3492495195, 3646737885, 10477485585, 10940213655, 11009675329, 33029025987, 55048376645, 77067727303, 99087077961, 165145129935, 231203181909, 385338636515, 495435389805, 693609545727, 1156015909545] = some 3444614068873 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 99785577, 104192511, 166309295, 173654185, 232833013, 243115859, 299356731, 312577533, 498927885, 520962555, 698499039, 729347577, 1164165065, 1215579295, 1496783655, 1562887665, 2095497117, 2188042731, 3492495195, 3646737885, 10477485585, 10940213655, 11009675329, 33029025987, 55048376645, 77067727303, 99087077961, 165145129935, 231203181909, 385338636515, 495435389805, 693609545727, 1156015909545] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 3444614068873 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3444614068873, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_2_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1147923798178185 ∧ x < 1147923798178185) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1147923798178185 ≤ 10 * hi ∧ hi < 1147923798178185 ∧ 2288091118115712 ≤ 1147923798178185 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 1147923798178185 ∧ x < 1147923798178185 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 36264691, 99785577, 104192511, 108794073, 166309295, 173654185, 181323455, 232833013, 243115859, 253852837, 299356731, 312577533, 326382219, 498927885, 520962555, 543970365, 698499039, 729347577, 761558511, 1164165065, 1215579295, 1269264185, 1496783655, 1562887665, 1631911095, 2095497117, 2188042731, 2284675533, 3492495195, 3646737885, 3807792555, 10477485585, 10940213655, 11009675329, 11423377665, 11495907047, 33029025987, 34487721141, 55048376645, 57479535235, 77067727303, 80471349329, 99087077961, 103463163423, 165145129935, 172438605705, 231203181909, 241414047987, 385338636515, 402356746645, 495435389805, 517315817115, 693609545727, 724242143961, 1156015909545, 1207070239935, 3468047728635, 3621210719805, 3644202533899, 10932607601697, 18221012669495, 25509417737293, 32797822805091, 54663038008485, 76528253211879, 127547088686465, 163989114025455, 229584759635637, 382641266059395] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 36264691, 99785577, 104192511, 108794073, 166309295, 173654185, 181323455, 232833013, 243115859, 253852837, 299356731, 312577533, 326382219, 498927885, 520962555, 543970365, 698499039, 729347577, 761558511, 1164165065, 1215579295, 1269264185, 1496783655, 1562887665, 1631911095, 2095497117, 2188042731, 2284675533, 3492495195, 3646737885, 3807792555, 10477485585, 10940213655, 11009675329, 11423377665, 11495907047, 33029025987, 34487721141, 55048376645, 57479535235, 77067727303, 80471349329, 99087077961, 103463163423, 165145129935, 172438605705, 231203181909, 241414047987, 385338636515, 402356746645, 495435389805, 517315817115, 693609545727, 724242143961, 1156015909545, 1207070239935, 3468047728635, 3621210719805, 3644202533899, 10932607601697, 18221012669495, 25509417737293, 32797822805091, 54663038008485, 76528253211879, 127547088686465, 163989114025455, 229584759635637, 382641266059395] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 36264691, 99785577, 104192511, 108794073, 166309295, 173654185, 181323455, 232833013, 243115859, 253852837, 299356731, 312577533, 326382219, 498927885, 520962555, 543970365, 698499039, 729347577, 761558511, 1164165065, 1215579295, 1269264185, 1496783655, 1562887665, 1631911095, 2095497117, 2188042731, 2284675533, 3492495195, 3646737885, 3807792555, 10477485585, 10940213655, 11009675329, 11423377665, 11495907047, 33029025987, 34487721141, 55048376645, 57479535235, 77067727303, 80471349329, 99087077961, 103463163423, 165145129935, 172438605705, 231203181909, 241414047987, 385338636515, 402356746645, 495435389805, 517315817115, 693609545727, 724242143961, 1156015909545, 1207070239935, 3468047728635, 3621210719805, 3644202533899, 10932607601697, 18221012669495, 25509417737293, 32797822805091, 54663038008485, 76528253211879, 127547088686465, 163989114025455, 229584759635637, 382641266059395] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 36264691, 99785577, 104192511, 108794073, 166309295, 173654185, 181323455, 232833013, 243115859, 253852837, 299356731, 312577533, 326382219, 498927885, 520962555, 543970365, 698499039, 729347577, 761558511, 1164165065, 1215579295, 1269264185, 1496783655, 1562887665, 1631911095, 2095497117, 2188042731, 2284675533, 3492495195, 3646737885, 3807792555, 10477485585, 10940213655, 11009675329, 11423377665, 11495907047, 33029025987, 34487721141, 55048376645, 57479535235, 77067727303, 80471349329, 99087077961, 103463163423, 165145129935, 172438605705, 231203181909, 241414047987, 385338636515, 402356746645, 495435389805, 517315817115, 693609545727, 724242143961, 1156015909545, 1207070239935, 3468047728635, 3621210719805, 3644202533899, 10932607601697, 18221012669495, 25509417737293, 32797822805091, 54663038008485, 76528253211879, 127547088686465, 163989114025455, 229584759635637, 382641266059395] : List ℕ), v ∣ 1147923798178185 ∧ v < 1147923798178185 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 36264691, 99785577, 104192511, 108794073, 166309295, 173654185, 181323455, 232833013, 243115859, 253852837, 299356731, 312577533, 326382219, 498927885, 520962555, 543970365, 698499039, 729347577, 761558511, 1164165065, 1215579295, 1269264185, 1496783655, 1562887665, 1631911095, 2095497117, 2188042731, 2284675533, 3492495195, 3646737885, 3807792555, 10477485585, 10940213655, 11009675329, 11423377665, 11495907047, 33029025987, 34487721141, 55048376645, 57479535235, 77067727303, 80471349329, 99087077961, 103463163423, 165145129935, 172438605705, 231203181909, 241414047987, 385338636515, 402356746645, 495435389805, 517315817115, 693609545727, 724242143961, 1156015909545, 1207070239935, 3468047728635, 3621210719805, 3644202533899, 10932607601697, 18221012669495, 25509417737293, 32797822805091, 54663038008485, 76528253211879, 127547088686465, 163989114025455, 229584759635637, 382641266059395] = some 1140167319936811 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 33052005, 33261859, 34511715, 34730837, 36264691, 99785577, 104192511, 108794073, 166309295, 173654185, 181323455, 232833013, 243115859, 253852837, 299356731, 312577533, 326382219, 498927885, 520962555, 543970365, 698499039, 729347577, 761558511, 1164165065, 1215579295, 1269264185, 1496783655, 1562887665, 1631911095, 2095497117, 2188042731, 2284675533, 3492495195, 3646737885, 3807792555, 10477485585, 10940213655, 11009675329, 11423377665, 11495907047, 33029025987, 34487721141, 55048376645, 57479535235, 77067727303, 80471349329, 99087077961, 103463163423, 165145129935, 172438605705, 231203181909, 241414047987, 385338636515, 402356746645, 495435389805, 517315817115, 693609545727, 724242143961, 1156015909545, 1207070239935, 3468047728635, 3621210719805, 3644202533899, 10932607601697, 18221012669495, 25509417737293, 32797822805091, 54663038008485, 76528253211879, 127547088686465, 163989114025455, 229584759635637, 382641266059395] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 1140167319936811 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1140167319936811, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_3_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3321362930445 ∧ x < 3321362930445) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3321362930445 ≤ 10 * hi ∧ hi < 3321362930445 ∧ 6620223317760 ≤ 3321362930445 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 3321362930445 ∧ x < 3321362930445 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10477485585, 10544009303, 31632027909, 52720046515, 73808065121, 94896083727, 158160139545, 221424195363, 369040325605, 474480418635, 664272586089, 1107120976815] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10477485585, 10544009303, 31632027909, 52720046515, 73808065121, 94896083727, 158160139545, 221424195363, 369040325605, 474480418635, 664272586089, 1107120976815] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10477485585, 10544009303, 31632027909, 52720046515, 73808065121, 94896083727, 158160139545, 221424195363, 369040325605, 474480418635, 664272586089, 1107120976815] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10477485585, 10544009303, 31632027909, 52720046515, 73808065121, 94896083727, 158160139545, 221424195363, 369040325605, 474480418635, 664272586089, 1107120976815] : List ℕ), v ∣ 3321362930445 ∧ v < 3321362930445 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10477485585, 10544009303, 31632027909, 52720046515, 73808065121, 94896083727, 158160139545, 221424195363, 369040325605, 474480418635, 664272586089, 1107120976815] = some 3298860386599 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10477485585, 10544009303, 31632027909, 52720046515, 73808065121, 94896083727, 158160139545, 221424195363, 369040325605, 474480418635, 664272586089, 1107120976815] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 3298860386599 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3298860386599, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_3_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1099371129977295 ∧ x < 1099371129977295) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1099371129977295 ≤ 10 * hi ∧ hi < 1099371129977295 ∧ 2191313858610240 ≤ 1099371129977295 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 1099371129977295 ∧ x < 1099371129977295 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 31855013, 33052005, 33261859, 34511715, 34730837, 95565039, 99785577, 104192511, 159275065, 166309295, 173654185, 222985091, 232833013, 243115859, 286695117, 299356731, 312577533, 477825195, 498927885, 520962555, 668955273, 698499039, 729347577, 1114925455, 1164165065, 1215579295, 1433475585, 1496783655, 1562887665, 2006865819, 2095497117, 2188042731, 3344776365, 3492495195, 3646737885, 10034329095, 10477485585, 10544009303, 10940213655, 11009675329, 31632027909, 33029025987, 52720046515, 55048376645, 73808065121, 77067727303, 94896083727, 99087077961, 158160139545, 165145129935, 221424195363, 231203181909, 369040325605, 385338636515, 474480418635, 495435389805, 664272586089, 693609545727, 1107120976815, 1156015909545, 3321362930445, 3468047728635, 3490067079293, 10470201237879, 17450335396465, 24430469555051, 31410603713637, 52351006189395, 73291408665153, 122152347775255, 157053018568185, 219874225995459, 366457043325765] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 31855013, 33052005, 33261859, 34511715, 34730837, 95565039, 99785577, 104192511, 159275065, 166309295, 173654185, 222985091, 232833013, 243115859, 286695117, 299356731, 312577533, 477825195, 498927885, 520962555, 668955273, 698499039, 729347577, 1114925455, 1164165065, 1215579295, 1433475585, 1496783655, 1562887665, 2006865819, 2095497117, 2188042731, 3344776365, 3492495195, 3646737885, 10034329095, 10477485585, 10544009303, 10940213655, 11009675329, 31632027909, 33029025987, 52720046515, 55048376645, 73808065121, 77067727303, 94896083727, 99087077961, 158160139545, 165145129935, 221424195363, 231203181909, 369040325605, 385338636515, 474480418635, 495435389805, 664272586089, 693609545727, 1107120976815, 1156015909545, 3321362930445, 3468047728635, 3490067079293, 10470201237879, 17450335396465, 24430469555051, 31410603713637, 52351006189395, 73291408665153, 122152347775255, 157053018568185, 219874225995459, 366457043325765] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 31855013, 33052005, 33261859, 34511715, 34730837, 95565039, 99785577, 104192511, 159275065, 166309295, 173654185, 222985091, 232833013, 243115859, 286695117, 299356731, 312577533, 477825195, 498927885, 520962555, 668955273, 698499039, 729347577, 1114925455, 1164165065, 1215579295, 1433475585, 1496783655, 1562887665, 2006865819, 2095497117, 2188042731, 3344776365, 3492495195, 3646737885, 10034329095, 10477485585, 10544009303, 10940213655, 11009675329, 31632027909, 33029025987, 52720046515, 55048376645, 73808065121, 77067727303, 94896083727, 99087077961, 158160139545, 165145129935, 221424195363, 231203181909, 369040325605, 385338636515, 474480418635, 495435389805, 664272586089, 693609545727, 1107120976815, 1156015909545, 3321362930445, 3468047728635, 3490067079293, 10470201237879, 17450335396465, 24430469555051, 31410603713637, 52351006189395, 73291408665153, 122152347775255, 157053018568185, 219874225995459, 366457043325765] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 31855013, 33052005, 33261859, 34511715, 34730837, 95565039, 99785577, 104192511, 159275065, 166309295, 173654185, 222985091, 232833013, 243115859, 286695117, 299356731, 312577533, 477825195, 498927885, 520962555, 668955273, 698499039, 729347577, 1114925455, 1164165065, 1215579295, 1433475585, 1496783655, 1562887665, 2006865819, 2095497117, 2188042731, 3344776365, 3492495195, 3646737885, 10034329095, 10477485585, 10544009303, 10940213655, 11009675329, 31632027909, 33029025987, 52720046515, 55048376645, 73808065121, 77067727303, 94896083727, 99087077961, 158160139545, 165145129935, 221424195363, 231203181909, 369040325605, 385338636515, 474480418635, 495435389805, 664272586089, 693609545727, 1107120976815, 1156015909545, 3321362930445, 3468047728635, 3490067079293, 10470201237879, 17450335396465, 24430469555051, 31410603713637, 52351006189395, 73291408665153, 122152347775255, 157053018568185, 219874225995459, 366457043325765] : List ℕ), v ∣ 1099371129977295 ∧ v < 1099371129977295 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 31855013, 33052005, 33261859, 34511715, 34730837, 95565039, 99785577, 104192511, 159275065, 166309295, 173654185, 222985091, 232833013, 243115859, 286695117, 299356731, 312577533, 477825195, 498927885, 520962555, 668955273, 698499039, 729347577, 1114925455, 1164165065, 1215579295, 1433475585, 1496783655, 1562887665, 2006865819, 2095497117, 2188042731, 3344776365, 3492495195, 3646737885, 10034329095, 10477485585, 10544009303, 10940213655, 11009675329, 31632027909, 33029025987, 52720046515, 55048376645, 73808065121, 77067727303, 94896083727, 99087077961, 158160139545, 165145129935, 221424195363, 231203181909, 369040325605, 385338636515, 474480418635, 495435389805, 664272586089, 693609545727, 1107120976815, 1156015909545, 3321362930445, 3468047728635, 3490067079293, 10470201237879, 17450335396465, 24430469555051, 31410603713637, 52351006189395, 73291408665153, 122152347775255, 157053018568185, 219874225995459, 366457043325765] = some 1091942728632229 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 109561, 301467, 314781, 328683, 502445, 524635, 547805, 703423, 734489, 766927, 904401, 944343, 986049, 1507335, 1573905, 1643415, 2110269, 2203467, 2300781, 3517115, 3672445, 3834635, 4522005, 4721715, 4930245, 6330807, 6610401, 6902343, 10551345, 11017335, 11503905, 31654035, 31855013, 33052005, 33261859, 34511715, 34730837, 95565039, 99785577, 104192511, 159275065, 166309295, 173654185, 222985091, 232833013, 243115859, 286695117, 299356731, 312577533, 477825195, 498927885, 520962555, 668955273, 698499039, 729347577, 1114925455, 1164165065, 1215579295, 1433475585, 1496783655, 1562887665, 2006865819, 2095497117, 2188042731, 3344776365, 3492495195, 3646737885, 10034329095, 10477485585, 10544009303, 10940213655, 11009675329, 31632027909, 33029025987, 52720046515, 55048376645, 73808065121, 77067727303, 94896083727, 99087077961, 158160139545, 165145129935, 221424195363, 231203181909, 369040325605, 385338636515, 474480418635, 495435389805, 664272586089, 693609545727, 1107120976815, 1156015909545, 3321362930445, 3468047728635, 3490067079293, 10470201237879, 17450335396465, 24430469555051, 31410603713637, 52351006189395, 73291408665153, 122152347775255, 157053018568185, 219874225995459, 366457043325765] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 1091942728632229 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1091942728632229, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_331_4_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1052872048951065 ∧ x < 1052872048951065) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1052872048951065 ≤ 10 * hi ∧ hi < 1052872048951065 ∧ 2098610791937088 ≤ 1052872048951065 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ 1052872048951065 ∧ x < 1052872048951065 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10098039121, 10477485585, 10544009303, 30294117363, 31632027909, 50490195605, 52720046515, 70686273847, 73808065121, 90882352089, 94896083727, 151470586815, 158160139545, 212058821541, 221424195363, 353431369235, 369040325605, 454411760445, 474480418635, 636176464623, 664272586089, 1060294107705, 1107120976815, 3180882323115, 3321362930445, 3342450949051, 10027352847153, 16712254745255, 23397156643357, 30082058541459, 50136764235765, 70191469930071, 116985783216785, 150410292707295, 210574409790213, 350957349650355] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ≤ 993) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10098039121, 10477485585, 10544009303, 30294117363, 31632027909, 50490195605, 52720046515, 70686273847, 73808065121, 90882352089, 94896083727, 151470586815, 158160139545, 212058821541, 221424195363, 353431369235, 369040325605, 454411760445, 474480418635, 636176464623, 664272586089, 1060294107705, 1107120976815, 3180882323115, 3321362930445, 3342450949051, 10027352847153, 16712254745255, 23397156643357, 30082058541459, 50136764235765, 70191469930071, 116985783216785, 150410292707295, 210574409790213, 350957349650355] : List ℕ), 993 < w) v hv)
  have hpw : ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10098039121, 10477485585, 10544009303, 30294117363, 31632027909, 50490195605, 52720046515, 70686273847, 73808065121, 90882352089, 94896083727, 151470586815, 158160139545, 212058821541, 221424195363, 353431369235, 369040325605, 454411760445, 474480418635, 636176464623, 664272586089, 1060294107705, 1107120976815, 3180882323115, 3321362930445, 3342450949051, 10027352847153, 16712254745255, 23397156643357, 30082058541459, 50136764235765, 70191469930071, 116985783216785, 150410292707295, 210574409790213, 350957349650355] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10098039121, 10477485585, 10544009303, 30294117363, 31632027909, 50490195605, 52720046515, 70686273847, 73808065121, 90882352089, 94896083727, 151470586815, 158160139545, 212058821541, 221424195363, 353431369235, 369040325605, 454411760445, 474480418635, 636176464623, 664272586089, 1060294107705, 1107120976815, 3180882323115, 3321362930445, 3342450949051, 10027352847153, 16712254745255, 23397156643357, 30082058541459, 50136764235765, 70191469930071, 116985783216785, 150410292707295, 210574409790213, 350957349650355] : List ℕ), v ∣ 1052872048951065 ∧ v < 1052872048951065 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10098039121, 10477485585, 10544009303, 30294117363, 31632027909, 50490195605, 52720046515, 70686273847, 73808065121, 90882352089, 94896083727, 151470586815, 158160139545, 212058821541, 221424195363, 353431369235, 369040325605, 454411760445, 474480418635, 636176464623, 664272586089, 1060294107705, 1107120976815, 3180882323115, 3321362930445, 3342450949051, 10027352847153, 16712254745255, 23397156643357, 30082058541459, 50136764235765, 70191469930071, 116985783216785, 150410292707295, 210574409790213, 350957349650355] = some 1045738742985307 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1655, 2219, 2317, 2853, 2979, 4755, 4965, 6657, 6951, 11095, 11585, 14265, 14895, 19971, 20853, 33285, 34755, 99855, 100489, 104265, 104927, 301467, 314781, 502445, 524635, 703423, 734489, 904401, 944343, 1507335, 1573905, 2110269, 2203467, 3517115, 3672445, 4522005, 4721715, 6330807, 6610401, 10551345, 11017335, 31654035, 31855013, 33052005, 33261859, 95565039, 99785577, 159275065, 166309295, 222985091, 232833013, 286695117, 299356731, 477825195, 498927885, 668955273, 698499039, 1114925455, 1164165065, 1433475585, 1496783655, 2006865819, 2095497117, 3344776365, 3492495195, 10034329095, 10098039121, 10477485585, 10544009303, 30294117363, 31632027909, 50490195605, 52720046515, 70686273847, 73808065121, 90882352089, 94896083727, 151470586815, 158160139545, 212058821541, 221424195363, 353431369235, 369040325605, 454411760445, 474480418635, 636176464623, 664272586089, 1060294107705, 1107120976815, 3180882323115, 3321362930445, 3342450949051, 10027352847153, 16712254745255, 23397156643357, 30082058541459, 50136764235765, 70191469930071, 116985783216785, 150410292707295, 210574409790213, 350957349650355] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset 2500 1045738742985307 hP0 base_cov_317_331 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1045738742985307, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_317_331 (e f : ℕ) (he1 : 1 ≤ e) (he5 : e ≤ 5) (hf1 : 1 ≤ f) (hf5 : f ≤ 5)
    (hub : 315 * 317 ^ e * 331 ^ f * (333 * 335) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 315 * 317 ^ e * 331 ^ f ∧ x < 315 * 317 ^ e * 331 ^ f) ∧
      ∃ hi : ℕ, Covered P 630 hi ∧ 9 * (315 * 317 ^ e * 331 ^ f) ≤ 10 * hi ∧ hi < 315 * 317 ^ e * 331 ^ f ∧
      624 * sigmaPE 317 e * sigmaPE 331 f ≤ 315 * 317 ^ e * 331 ^ f + hi + 750 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_317_331_1_1
  · simpa [sigmaPE] using cov_317_331_1_2
  · simpa [sigmaPE] using cov_317_331_1_3
  · simpa [sigmaPE] using cov_317_331_1_4
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_317_331_2_1
  · simpa [sigmaPE] using cov_317_331_2_2
  · simpa [sigmaPE] using cov_317_331_2_3
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_317_331_3_1
  · simpa [sigmaPE] using cov_317_331_3_2
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_317_331_4_1
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub

private lemma close_317_331 (ep f1 q2 f2 q3 f3 : ℕ)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq2_lo : 333 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hweird : (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) :
    False := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hq1 : (331 : ℕ).Prime := by norm_num
  have hq20 := hq2.pos; have hq30 := hq3.pos
  set B1 := 315 * 317 ^ ep * 331 ^ f1
  set B2 := B1 * q2 ^ f2
  set n := B2 * q3 ^ f3
  have hn_eq : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 331 ^ f1 * q2 ^ f2 * q3 ^ f3 = n := by dsimp [n, B2, B1]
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
    have hc : (315 : ℕ).Coprime (317 ^ ep * 331 ^ f1 * q2 ^ f2) :=
      (((hcop_315 317 hp (by omega)).pow_left ep).mul_left ((hcop_315 331 hq1 (by omega)).pow_left f1) |>.mul_left ((hcop_315 q2 hq2 (by omega)).pow_left f2)).symm
    have heq : B2 = 315 * (317 ^ ep * 331 ^ f1 * q2 ^ f2) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_315 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h315_dvd_B1 : 315 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 315 _) _
  have h315_dvd_B2 : 315 ∣ B2 := h315_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 315).mul ((by decide : Odd 317).pow)).mul ((by decide : Odd 331).pow)).mul ((hq2.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq3.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 315 * 317 ^ ep * 331 ^ f1 * (333 * 335) < 10 ^ 21 := by
    have hq2g : 333 ≤ q2 ^ f2 := le_trans hq2_lo (Nat.le_self_pow (by omega) q2)
    have hq3g : 335 ≤ q3 ^ f3 := le_trans (by omega : 335 ≤ q3) (Nat.le_self_pow (by omega) q3)
    calc 315 * 317 ^ ep * 331 ^ f1 * (333 * 335)
        = B1 * (333 * 335) := rfl
      _ ≤ B1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq2g hq3g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have hep_le5 : ep ≤ 5 := by
    by_contra h; have h6 : 6 ≤ ep := by omega
    have hle1 := Nat.mul_le_mul_right (333 * 335) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos h6)) (Nat.pow_le_pow_right hq1.pos hf1))
    have hge1 : 10 ^ 21 ≤ 315 * 317 ^ 6 * 331 ^ 1 * (333 * 335) := by norm_num
    omega
  have hf1_le5 : f1 ≤ 5 := by
    by_contra h; have h6 : 6 ≤ f1 := by omega
    have hle1 := Nat.mul_le_mul_right (333 * 335) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos hep)) (Nat.pow_le_pow_right hq1.pos h6))
    have hge1 : 10 ^ 21 ≤ 315 * 317 ^ 1 * 331 ^ 6 * (333 * 335) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 624 * sigmaPE 317 ep * sigmaPE 331 f1 := by
    dsimp [B1]
    have cp : (315 : ℕ).Coprime (317 ^ ep) := (hcop_315 317 hp (by omega)).symm.pow_right ep
    have cq' : (315 * 317 ^ ep).Coprime (331 ^ f1) :=
      (Nat.Coprime.mul_left (hcop_315 331 hq1 (by omega)).symm (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep)).pow_right f1
    rw [sum_divisors_mul_coprime cq', sum_divisors_mul_coprime cp,
        (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
        sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_317_331 ep f1 hep hep_le5 hf1 hf1_le5 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 750 := by rw [hsB1]; exact hslack1'
  have hq2_ub : q2 ≤ 591 := by
    have hlt_p := sigmaPE_mul_pred_lt (p := 317) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := 331) (e := f1) hq1.two_le
    have hsub : (317 - 1) * (331 - 1) * ∑ d ∈ B1.divisors, d ≤ 624 * 317 * 331 * (317 ^ ep * 331 ^ f1) := by
      rw [hsB1]
      calc (317 - 1) * (331 - 1) * (624 * sigmaPE 317 ep * sigmaPE 331 f1)
          = 624 * ((317 - 1) * sigmaPE 317 ep) * ((331 - 1) * sigmaPE 331 f1) := by ring
        _ ≤ 624 * (317 * 317 ^ ep) * (331 * 331 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * 317 * 331 * (317 ^ ep * 331 ^ f1) := by ring
    have h1 : (317 - 1) * (331 - 1) * (2 * B1) = 65696400 * (317 ^ ep * 331 ^ f1) := by dsimp [B1]; ring
    have hdv1_m : 221952 * (317 ^ ep * 331 ^ f1) ≤ (317 - 1) * (331 - 1) * (2 * B1 - ∑ d ∈ B1.divisors, d) := by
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
    have hq2_final : 221952 * q2 < 131392800 := by
      have hlt_tot : (221952 * q2) * (317 ^ ep * 331 ^ f1) < 131392800 * (317 ^ ep * 331 ^ f1) :=
        calc (221952 * q2) * (317 ^ ep * 331 ^ f1) = 221952 * (317 ^ ep * 331 ^ f1) * q2 := by ring
          _ ≤ (317 - 1) * (331 - 1) * dv1 * q2 := Nat.mul_le_mul_right q2 hdv1_m
          _ = (317 - 1) * (331 - 1) * (dv1 * q2) := by ring
          _ < (317 - 1) * (331 - 1) * (4 * B1) := Nat.mul_lt_mul_of_pos_left hdv1_q2 (by decide)
          _ = 131392800 * (317 ^ ep * 331 ^ f1) := by dsimp [B1]; ring
      exact Nat.lt_of_mul_lt_mul_right hlt_tot
    omega
  have hB1_big : 315 * 317 * 331 ≤ B1 := by
    dsimp [B1]
    calc 315 * 317 * 331 = 315 * (317 * 331) := by ring
      _ ≤ 315 * (317 ^ ep * 331 ^ f1) := Nat.mul_le_mul_left 315 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 317) (Nat.le_self_pow (by omega) 331))
      _ = 315 * 317 ^ ep * 331 ^ f1 := by ring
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
      _ ≤ B1 * q2 ^ f2 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 30000000 ≤ 315 * 317 * 331) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 7 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 7 ≤ 315 * 317 * 331) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 33052005 ∧ x < 33052005 := (by decide : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 331, 951, 993] : List ℕ).toFinset, y ∣ 33052005 ∧ y < 33052005) x hx
    have hd1 : 33052005 ∣ B1 := by
      dsimp [B1]
      calc 33052005 = 315 * 317 ^ 1 * 331 ^ 1 := by norm_num
        _ ∣ 315 * 317 ^ ep * 331 ^ f1 := mul_dvd_mul (mul_dvd_mul_left 315 (Nat.pow_dvd_pow 317 hep)) (Nat.pow_dvd_pow 331 hf1)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))⟩
  by_cases hq3_sm : 630 * q3 + 630 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq3 hq3_B2 (by decide) (by omega) hP2 hc2 hq3_sm f3 hf3
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 630
    · obtain ⟨t, ht, hsum⟩ := base_mod12_317_331 e he0 he_mod12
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
      have hB2_huge : 315 * 317 * 331 * 333 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq2_lo (Nat.le_self_pow (by omega) q2))
      have hq3_big : 10 ^ 6 ≤ q3 := by
        have : 9 * (315 * 317 * 331 * 333) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (315 * 317 * 331 * 333) * (10 ^ 6) ^ 2 := by norm_num
          _ ≤ B2 * q3 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq3_big 2)
          _ ≤ B2 * q3 ^ f3 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq30 hf3_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf3_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_315_mul_q3 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq3 (by omega) hq3_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_317_331
      h315_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

private lemma base_cov_317_337 : Covered ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 630 2500 :=
  cov_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] 630 2500 (by decide) (by decide +kernel)
private lemma base_mod12_317_337 : ∀ s, s ≤ 630 → s % 12 = 6 → ∃ t ⊆ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] 630 (by decide) (by decide +kernel)

private lemma cov_317_337_1_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 33651135 ∧ x < 33651135) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 33651135 ≤ 10 * hi ∧ hi < 33651135 ∧ 67070016 ≤ 33651135 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 33651135 ∧ x < 33651135 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 320487, 534145, 747803, 961461, 1602435, 2243409, 3739015, 4807305, 6730227, 11217045] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 320487, 534145, 747803, 961461, 1602435, 2243409, 3739015, 4807305, 6730227, 11217045] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 320487, 534145, 747803, 961461, 1602435, 2243409, 3739015, 4807305, 6730227, 11217045] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 320487, 534145, 747803, 961461, 1602435, 2243409, 3739015, 4807305, 6730227, 11217045] : List ℕ), v ∣ 33651135 ∧ v < 33651135 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 320487, 534145, 747803, 961461, 1602435, 2243409, 3739015, 4807305, 6730227, 11217045] = some 33418141 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 320487, 534145, 747803, 961461, 1602435, 2243409, 3739015, 4807305, 6730227, 11217045] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 33418141 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 33418141, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_1_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 11340432495 ∧ x < 11340432495) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 11340432495 ≤ 10 * hi ∧ hi < 11340432495 ∧ 22602793824 ≤ 11340432495 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 11340432495 ∧ x < 11340432495 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 108004119, 180006865, 252009611, 324012357, 540020595, 756028833, 1260048055, 1620061785, 2268086499, 3780144165] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 108004119, 180006865, 252009611, 324012357, 540020595, 756028833, 1260048055, 1620061785, 2268086499, 3780144165] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 108004119, 180006865, 252009611, 324012357, 540020595, 756028833, 1260048055, 1620061785, 2268086499, 3780144165] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 108004119, 180006865, 252009611, 324012357, 540020595, 756028833, 1260048055, 1620061785, 2268086499, 3780144165] : List ℕ), v ∣ 11340432495 ∧ v < 11340432495 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 108004119, 180006865, 252009611, 324012357, 540020595, 756028833, 1260048055, 1620061785, 2268086499, 3780144165] = some 11262360589 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 108004119, 180006865, 252009611, 324012357, 540020595, 756028833, 1260048055, 1620061785, 2268086499, 3780144165] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 11262360589 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 11262360589, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_1_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3821725750815 ∧ x < 3821725750815) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3821725750815 ≤ 10 * hi ∧ hi < 3821725750815 ∧ 7617141717120 ≤ 3821725750815 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 3821725750815 ∧ x < 3821725750815 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 36397388103, 60662313505, 84927238907, 109192164309, 181986940515, 254781716721, 424636194535, 545960821545, 764345150163, 1273908583605] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 36397388103, 60662313505, 84927238907, 109192164309, 181986940515, 254781716721, 424636194535, 545960821545, 764345150163, 1273908583605] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 36397388103, 60662313505, 84927238907, 109192164309, 181986940515, 254781716721, 424636194535, 545960821545, 764345150163, 1273908583605] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 36397388103, 60662313505, 84927238907, 109192164309, 181986940515, 254781716721, 424636194535, 545960821545, 764345150163, 1273908583605] : List ℕ), v ∣ 3821725750815 ∧ v < 3821725750815 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 36397388103, 60662313505, 84927238907, 109192164309, 181986940515, 254781716721, 424636194535, 545960821545, 764345150163, 1273908583605] = some 3795415965565 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 36397388103, 60662313505, 84927238907, 109192164309, 181986940515, 254781716721, 424636194535, 545960821545, 764345150163, 1273908583605] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 3795415965565 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3795415965565, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_1_4 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1287921578024655 ∧ x < 1287921578024655) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1287921578024655 ≤ 10 * hi ∧ hi < 1287921578024655 ∧ 2566976758867872 ≤ 1287921578024655 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 1287921578024655 ∧ x < 1287921578024655 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 12897917761, 36397388103, 38693753283, 60662313505, 64489588805, 84927238907, 90285424327, 109192164309, 116081259849, 181986940515, 193468766415, 254781716721, 270856272981, 424636194535, 451427121635, 545960821545, 580406299245, 764345150163, 812568818943, 1273908583605, 1354281364905, 3821725750815, 4062844094715, 4088639930237, 12265919790711, 20443199651185, 28620479511659, 36797759372133, 61329598953555, 85861438534977, 143102397558295, 183988796860665, 257584315604931, 429307192674885] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 12897917761, 36397388103, 38693753283, 60662313505, 64489588805, 84927238907, 90285424327, 109192164309, 116081259849, 181986940515, 193468766415, 254781716721, 270856272981, 424636194535, 451427121635, 545960821545, 580406299245, 764345150163, 812568818943, 1273908583605, 1354281364905, 3821725750815, 4062844094715, 4088639930237, 12265919790711, 20443199651185, 28620479511659, 36797759372133, 61329598953555, 85861438534977, 143102397558295, 183988796860665, 257584315604931, 429307192674885] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 12897917761, 36397388103, 38693753283, 60662313505, 64489588805, 84927238907, 90285424327, 109192164309, 116081259849, 181986940515, 193468766415, 254781716721, 270856272981, 424636194535, 451427121635, 545960821545, 580406299245, 764345150163, 812568818943, 1273908583605, 1354281364905, 3821725750815, 4062844094715, 4088639930237, 12265919790711, 20443199651185, 28620479511659, 36797759372133, 61329598953555, 85861438534977, 143102397558295, 183988796860665, 257584315604931, 429307192674885] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 12897917761, 36397388103, 38693753283, 60662313505, 64489588805, 84927238907, 90285424327, 109192164309, 116081259849, 181986940515, 193468766415, 254781716721, 270856272981, 424636194535, 451427121635, 545960821545, 580406299245, 764345150163, 812568818943, 1273908583605, 1354281364905, 3821725750815, 4062844094715, 4088639930237, 12265919790711, 20443199651185, 28620479511659, 36797759372133, 61329598953555, 85861438534977, 143102397558295, 183988796860665, 257584315604931, 429307192674885] : List ℕ), v ∣ 1287921578024655 ∧ v < 1287921578024655 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 12897917761, 36397388103, 38693753283, 60662313505, 64489588805, 84927238907, 90285424327, 109192164309, 116081259849, 181986940515, 193468766415, 254781716721, 270856272981, 424636194535, 451427121635, 545960821545, 580406299245, 764345150163, 812568818943, 1273908583605, 1354281364905, 3821725750815, 4062844094715, 4088639930237, 12265919790711, 20443199651185, 28620479511659, 36797759372133, 61329598953555, 85861438534977, 143102397558295, 183988796860665, 257584315604931, 429307192674885] = some 1279055180842477 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 106155, 106829, 113569, 320487, 340707, 534145, 567845, 747803, 794983, 961461, 1022121, 1602435, 1703535, 2243409, 2384949, 3739015, 3974915, 4807305, 5110605, 6730227, 7154847, 11217045, 11924745, 33651135, 35774235, 36001373, 38272753, 108004119, 114818259, 180006865, 191363765, 252009611, 267909271, 324012357, 344454777, 540020595, 574091295, 756028833, 803727813, 1260048055, 1339546355, 1620061785, 1722273885, 2268086499, 2411183439, 3780144165, 4018639065, 11340432495, 12055917195, 12132462701, 12897917761, 36397388103, 38693753283, 60662313505, 64489588805, 84927238907, 90285424327, 109192164309, 116081259849, 181986940515, 193468766415, 254781716721, 270856272981, 424636194535, 451427121635, 545960821545, 580406299245, 764345150163, 812568818943, 1273908583605, 1354281364905, 3821725750815, 4062844094715, 4088639930237, 12265919790711, 20443199651185, 28620479511659, 36797759372133, 61329598953555, 85861438534977, 143102397558295, 183988796860665, 257584315604931, 429307192674885] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 1279055180842477 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1279055180842477, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_2_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 10667409795 ∧ x < 10667409795) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 10667409795 ≤ 10 * hi ∧ hi < 10667409795 ∧ 21261405984 ≤ 10667409795 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 10667409795 ∧ x < 10667409795 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 33651135, 33864793, 101594379, 169323965, 237053551, 304783137, 507971895, 711160653, 1185267755, 1523915685, 2133481959, 3555803265] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 33651135, 33864793, 101594379, 169323965, 237053551, 304783137, 507971895, 711160653, 1185267755, 1523915685, 2133481959, 3555803265] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 33651135, 33864793, 101594379, 169323965, 237053551, 304783137, 507971895, 711160653, 1185267755, 1523915685, 2133481959, 3555803265] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 33651135, 33864793, 101594379, 169323965, 237053551, 304783137, 507971895, 711160653, 1185267755, 1523915685, 2133481959, 3555803265] : List ℕ), v ∣ 10667409795 ∧ v < 10667409795 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 33651135, 33864793, 101594379, 169323965, 237053551, 304783137, 507971895, 711160653, 1185267755, 1523915685, 2133481959, 3555803265] = some 10593995449 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 33651135, 33864793, 101594379, 169323965, 237053551, 304783137, 507971895, 711160653, 1185267755, 1523915685, 2133481959, 3555803265] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 10593995449 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 10593995449, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_2_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3594917100915 ∧ x < 3594917100915) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3594917100915 ≤ 10 * hi ∧ hi < 3594917100915 ∧ 7165156720176 ≤ 3594917100915 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 3594917100915 ∧ x < 3594917100915 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 101594379, 108004119, 169323965, 180006865, 237053551, 252009611, 304783137, 324012357, 507971895, 540020595, 711160653, 756028833, 1185267755, 1260048055, 1523915685, 1620061785, 2133481959, 2268086499, 3555803265, 3780144165, 10667409795, 11340432495, 11412435241, 34237305723, 57062176205, 79887046687, 102711917169, 171186528615, 239661140061, 399435233435, 513559585845, 718983420183, 1198305700305] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 101594379, 108004119, 169323965, 180006865, 237053551, 252009611, 304783137, 324012357, 507971895, 540020595, 711160653, 756028833, 1185267755, 1260048055, 1523915685, 1620061785, 2133481959, 2268086499, 3555803265, 3780144165, 10667409795, 11340432495, 11412435241, 34237305723, 57062176205, 79887046687, 102711917169, 171186528615, 239661140061, 399435233435, 513559585845, 718983420183, 1198305700305] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 101594379, 108004119, 169323965, 180006865, 237053551, 252009611, 304783137, 324012357, 507971895, 540020595, 711160653, 756028833, 1185267755, 1260048055, 1523915685, 1620061785, 2133481959, 2268086499, 3555803265, 3780144165, 10667409795, 11340432495, 11412435241, 34237305723, 57062176205, 79887046687, 102711917169, 171186528615, 239661140061, 399435233435, 513559585845, 718983420183, 1198305700305] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 101594379, 108004119, 169323965, 180006865, 237053551, 252009611, 304783137, 324012357, 507971895, 540020595, 711160653, 756028833, 1185267755, 1260048055, 1523915685, 1620061785, 2133481959, 2268086499, 3555803265, 3780144165, 10667409795, 11340432495, 11412435241, 34237305723, 57062176205, 79887046687, 102711917169, 171186528615, 239661140061, 399435233435, 513559585845, 718983420183, 1198305700305] : List ℕ), v ∣ 3594917100915 ∧ v < 3594917100915 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 101594379, 108004119, 169323965, 180006865, 237053551, 252009611, 304783137, 324012357, 507971895, 540020595, 711160653, 756028833, 1185267755, 1260048055, 1523915685, 1620061785, 2133481959, 2268086499, 3555803265, 3780144165, 10667409795, 11340432495, 11412435241, 34237305723, 57062176205, 79887046687, 102711917169, 171186528615, 239661140061, 399435233435, 513559585845, 718983420183, 1198305700305] = some 3570239618521 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 101594379, 108004119, 169323965, 180006865, 237053551, 252009611, 304783137, 324012357, 507971895, 540020595, 711160653, 756028833, 1185267755, 1260048055, 1523915685, 1620061785, 2133481959, 2268086499, 3555803265, 3780144165, 10667409795, 11340432495, 11412435241, 34237305723, 57062176205, 79887046687, 102711917169, 171186528615, 239661140061, 399435233435, 513559585845, 718983420183, 1198305700305] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 3570239618521 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3570239618521, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_2_3 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1211487063008355 ∧ x < 1211487063008355) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1211487063008355 ≤ 10 * hi ∧ hi < 1211487063008355 ∧ 2414657877602880 ≤ 1211487063008355 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 1211487063008355 ∧ x < 1211487063008355 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 38272753, 101594379, 108004119, 114818259, 169323965, 180006865, 191363765, 237053551, 252009611, 267909271, 304783137, 324012357, 344454777, 507971895, 540020595, 574091295, 711160653, 756028833, 803727813, 1185267755, 1260048055, 1339546355, 1523915685, 1620061785, 1722273885, 2133481959, 2268086499, 2411183439, 3555803265, 3780144165, 4018639065, 10667409795, 11340432495, 11412435241, 12055917195, 12132462701, 34237305723, 36397388103, 57062176205, 60662313505, 79887046687, 84927238907, 102711917169, 109192164309, 171186528615, 181986940515, 239661140061, 254781716721, 399435233435, 424636194535, 513559585845, 545960821545, 718983420183, 764345150163, 1198305700305, 1273908583605, 3594917100915, 3821725750815, 3845990676217, 11537972028651, 19229953381085, 26921934733519, 34613916085953, 57689860143255, 80765804200557, 134609673667595, 173069580429765, 242297412601671, 403829021002785] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 38272753, 101594379, 108004119, 114818259, 169323965, 180006865, 191363765, 237053551, 252009611, 267909271, 304783137, 324012357, 344454777, 507971895, 540020595, 574091295, 711160653, 756028833, 803727813, 1185267755, 1260048055, 1339546355, 1523915685, 1620061785, 1722273885, 2133481959, 2268086499, 2411183439, 3555803265, 3780144165, 4018639065, 10667409795, 11340432495, 11412435241, 12055917195, 12132462701, 34237305723, 36397388103, 57062176205, 60662313505, 79887046687, 84927238907, 102711917169, 109192164309, 171186528615, 181986940515, 239661140061, 254781716721, 399435233435, 424636194535, 513559585845, 545960821545, 718983420183, 764345150163, 1198305700305, 1273908583605, 3594917100915, 3821725750815, 3845990676217, 11537972028651, 19229953381085, 26921934733519, 34613916085953, 57689860143255, 80765804200557, 134609673667595, 173069580429765, 242297412601671, 403829021002785] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 38272753, 101594379, 108004119, 114818259, 169323965, 180006865, 191363765, 237053551, 252009611, 267909271, 304783137, 324012357, 344454777, 507971895, 540020595, 574091295, 711160653, 756028833, 803727813, 1185267755, 1260048055, 1339546355, 1523915685, 1620061785, 1722273885, 2133481959, 2268086499, 2411183439, 3555803265, 3780144165, 4018639065, 10667409795, 11340432495, 11412435241, 12055917195, 12132462701, 34237305723, 36397388103, 57062176205, 60662313505, 79887046687, 84927238907, 102711917169, 109192164309, 171186528615, 181986940515, 239661140061, 254781716721, 399435233435, 424636194535, 513559585845, 545960821545, 718983420183, 764345150163, 1198305700305, 1273908583605, 3594917100915, 3821725750815, 3845990676217, 11537972028651, 19229953381085, 26921934733519, 34613916085953, 57689860143255, 80765804200557, 134609673667595, 173069580429765, 242297412601671, 403829021002785] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 38272753, 101594379, 108004119, 114818259, 169323965, 180006865, 191363765, 237053551, 252009611, 267909271, 304783137, 324012357, 344454777, 507971895, 540020595, 574091295, 711160653, 756028833, 803727813, 1185267755, 1260048055, 1339546355, 1523915685, 1620061785, 1722273885, 2133481959, 2268086499, 2411183439, 3555803265, 3780144165, 4018639065, 10667409795, 11340432495, 11412435241, 12055917195, 12132462701, 34237305723, 36397388103, 57062176205, 60662313505, 79887046687, 84927238907, 102711917169, 109192164309, 171186528615, 181986940515, 239661140061, 254781716721, 399435233435, 424636194535, 513559585845, 545960821545, 718983420183, 764345150163, 1198305700305, 1273908583605, 3594917100915, 3821725750815, 3845990676217, 11537972028651, 19229953381085, 26921934733519, 34613916085953, 57689860143255, 80765804200557, 134609673667595, 173069580429765, 242297412601671, 403829021002785] : List ℕ), v ∣ 1211487063008355 ∧ v < 1211487063008355 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 38272753, 101594379, 108004119, 114818259, 169323965, 180006865, 191363765, 237053551, 252009611, 267909271, 304783137, 324012357, 344454777, 507971895, 540020595, 574091295, 711160653, 756028833, 803727813, 1185267755, 1260048055, 1339546355, 1523915685, 1620061785, 1722273885, 2133481959, 2268086499, 2411183439, 3555803265, 3780144165, 4018639065, 10667409795, 11340432495, 11412435241, 12055917195, 12132462701, 34237305723, 36397388103, 57062176205, 60662313505, 79887046687, 84927238907, 102711917169, 109192164309, 171186528615, 181986940515, 239661140061, 254781716721, 399435233435, 424636194535, 513559585845, 545960821545, 718983420183, 764345150163, 1198305700305, 1273908583605, 3594917100915, 3821725750815, 3845990676217, 11537972028651, 19229953381085, 26921934733519, 34613916085953, 57689860143255, 80765804200557, 134609673667595, 173069580429765, 242297412601671, 403829021002785] = some 1203170814593785 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 33651135, 33864793, 35774235, 36001373, 38272753, 101594379, 108004119, 114818259, 169323965, 180006865, 191363765, 237053551, 252009611, 267909271, 304783137, 324012357, 344454777, 507971895, 540020595, 574091295, 711160653, 756028833, 803727813, 1185267755, 1260048055, 1339546355, 1523915685, 1620061785, 1722273885, 2133481959, 2268086499, 2411183439, 3555803265, 3780144165, 4018639065, 10667409795, 11340432495, 11412435241, 12055917195, 12132462701, 34237305723, 36397388103, 57062176205, 60662313505, 79887046687, 84927238907, 102711917169, 109192164309, 171186528615, 181986940515, 239661140061, 254781716721, 399435233435, 424636194535, 513559585845, 545960821545, 718983420183, 764345150163, 1198305700305, 1273908583605, 3594917100915, 3821725750815, 3845990676217, 11537972028651, 19229953381085, 26921934733519, 34613916085953, 57689860143255, 80765804200557, 134609673667595, 173069580429765, 242297412601671, 403829021002785] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 1203170814593785 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1203170814593785, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_3_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 3381568905015 ∧ x < 3381568905015) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 3381568905015 ≤ 10 * hi ∧ hi < 3381568905015 ∧ 6739865907840 ≤ 3381568905015 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 3381568905015 ∧ x < 3381568905015 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10667409795, 10735139381, 32205418143, 53675696905, 75145975667, 96616254429, 161027090715, 225437927001, 375729878335, 483081272145, 676313781003, 1127189635005] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10667409795, 10735139381, 32205418143, 53675696905, 75145975667, 96616254429, 161027090715, 225437927001, 375729878335, 483081272145, 676313781003, 1127189635005] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10667409795, 10735139381, 32205418143, 53675696905, 75145975667, 96616254429, 161027090715, 225437927001, 375729878335, 483081272145, 676313781003, 1127189635005] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10667409795, 10735139381, 32205418143, 53675696905, 75145975667, 96616254429, 161027090715, 225437927001, 375729878335, 483081272145, 676313781003, 1127189635005] : List ℕ), v ∣ 3381568905015 ∧ v < 3381568905015 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10667409795, 10735139381, 32205418143, 53675696905, 75145975667, 96616254429, 161027090715, 225437927001, 375729878335, 483081272145, 676313781003, 1127189635005] = some 3358297002085 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10667409795, 10735139381, 32205418143, 53675696905, 75145975667, 96616254429, 161027090715, 225437927001, 375729878335, 483081272145, 676313781003, 1127189635005] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 3358297002085 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 3358297002085, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_3_2 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1139588720990055 ∧ x < 1139588720990055) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1139588720990055 ≤ 10 * hi ∧ hi < 1139588720990055 ∧ 2271354751373760 ≤ 1139588720990055 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 1139588720990055 ∧ x < 1139588720990055 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 31855013, 33651135, 33864793, 35774235, 36001373, 95565039, 101594379, 108004119, 159275065, 169323965, 180006865, 222985091, 237053551, 252009611, 286695117, 304783137, 324012357, 477825195, 507971895, 540020595, 668955273, 711160653, 756028833, 1114925455, 1185267755, 1260048055, 1433475585, 1523915685, 1620061785, 2006865819, 2133481959, 2268086499, 3344776365, 3555803265, 3780144165, 10034329095, 10667409795, 10735139381, 11340432495, 11412435241, 32205418143, 34237305723, 53675696905, 57062176205, 75145975667, 79887046687, 96616254429, 102711917169, 161027090715, 171186528615, 225437927001, 239661140061, 375729878335, 399435233435, 483081272145, 513559585845, 676313781003, 718983420183, 1127189635005, 1198305700305, 3381568905015, 3594917100915, 3617741971397, 10853225914191, 18088709856985, 25324193799779, 32559677742573, 54266129570955, 75972581399337, 126620968998895, 162798388712865, 227917744198011, 379862906996685] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 31855013, 33651135, 33864793, 35774235, 36001373, 95565039, 101594379, 108004119, 159275065, 169323965, 180006865, 222985091, 237053551, 252009611, 286695117, 304783137, 324012357, 477825195, 507971895, 540020595, 668955273, 711160653, 756028833, 1114925455, 1185267755, 1260048055, 1433475585, 1523915685, 1620061785, 2006865819, 2133481959, 2268086499, 3344776365, 3555803265, 3780144165, 10034329095, 10667409795, 10735139381, 11340432495, 11412435241, 32205418143, 34237305723, 53675696905, 57062176205, 75145975667, 79887046687, 96616254429, 102711917169, 161027090715, 171186528615, 225437927001, 239661140061, 375729878335, 399435233435, 483081272145, 513559585845, 676313781003, 718983420183, 1127189635005, 1198305700305, 3381568905015, 3594917100915, 3617741971397, 10853225914191, 18088709856985, 25324193799779, 32559677742573, 54266129570955, 75972581399337, 126620968998895, 162798388712865, 227917744198011, 379862906996685] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 31855013, 33651135, 33864793, 35774235, 36001373, 95565039, 101594379, 108004119, 159275065, 169323965, 180006865, 222985091, 237053551, 252009611, 286695117, 304783137, 324012357, 477825195, 507971895, 540020595, 668955273, 711160653, 756028833, 1114925455, 1185267755, 1260048055, 1433475585, 1523915685, 1620061785, 2006865819, 2133481959, 2268086499, 3344776365, 3555803265, 3780144165, 10034329095, 10667409795, 10735139381, 11340432495, 11412435241, 32205418143, 34237305723, 53675696905, 57062176205, 75145975667, 79887046687, 96616254429, 102711917169, 161027090715, 171186528615, 225437927001, 239661140061, 375729878335, 399435233435, 483081272145, 513559585845, 676313781003, 718983420183, 1127189635005, 1198305700305, 3381568905015, 3594917100915, 3617741971397, 10853225914191, 18088709856985, 25324193799779, 32559677742573, 54266129570955, 75972581399337, 126620968998895, 162798388712865, 227917744198011, 379862906996685] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 31855013, 33651135, 33864793, 35774235, 36001373, 95565039, 101594379, 108004119, 159275065, 169323965, 180006865, 222985091, 237053551, 252009611, 286695117, 304783137, 324012357, 477825195, 507971895, 540020595, 668955273, 711160653, 756028833, 1114925455, 1185267755, 1260048055, 1433475585, 1523915685, 1620061785, 2006865819, 2133481959, 2268086499, 3344776365, 3555803265, 3780144165, 10034329095, 10667409795, 10735139381, 11340432495, 11412435241, 32205418143, 34237305723, 53675696905, 57062176205, 75145975667, 79887046687, 96616254429, 102711917169, 161027090715, 171186528615, 225437927001, 239661140061, 375729878335, 399435233435, 483081272145, 513559585845, 676313781003, 718983420183, 1127189635005, 1198305700305, 3381568905015, 3594917100915, 3617741971397, 10853225914191, 18088709856985, 25324193799779, 32559677742573, 54266129570955, 75972581399337, 126620968998895, 162798388712865, 227917744198011, 379862906996685] : List ℕ), v ∣ 1139588720990055 ∧ v < 1139588720990055 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 31855013, 33651135, 33864793, 35774235, 36001373, 95565039, 101594379, 108004119, 159275065, 169323965, 180006865, 222985091, 237053551, 252009611, 286695117, 304783137, 324012357, 477825195, 507971895, 540020595, 668955273, 711160653, 756028833, 1114925455, 1185267755, 1260048055, 1433475585, 1523915685, 1620061785, 2006865819, 2133481959, 2268086499, 3344776365, 3555803265, 3780144165, 10034329095, 10667409795, 10735139381, 11340432495, 11412435241, 32205418143, 34237305723, 53675696905, 57062176205, 75145975667, 79887046687, 96616254429, 102711917169, 161027090715, 171186528615, 225437927001, 239661140061, 375729878335, 399435233435, 483081272145, 513559585845, 676313781003, 718983420183, 1127189635005, 1198305700305, 3381568905015, 3594917100915, 3617741971397, 10853225914191, 18088709856985, 25324193799779, 32559677742573, 54266129570955, 75972581399337, 126620968998895, 162798388712865, 227917744198011, 379862906996685] = some 1131766030382965 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 113569, 301467, 320487, 340707, 502445, 534145, 567845, 703423, 747803, 794983, 904401, 961461, 1022121, 1507335, 1602435, 1703535, 2110269, 2243409, 2384949, 3517115, 3739015, 3974915, 4522005, 4807305, 5110605, 6330807, 6730227, 7154847, 10551345, 11217045, 11924745, 31654035, 31855013, 33651135, 33864793, 35774235, 36001373, 95565039, 101594379, 108004119, 159275065, 169323965, 180006865, 222985091, 237053551, 252009611, 286695117, 304783137, 324012357, 477825195, 507971895, 540020595, 668955273, 711160653, 756028833, 1114925455, 1185267755, 1260048055, 1433475585, 1523915685, 1620061785, 2006865819, 2133481959, 2268086499, 3344776365, 3555803265, 3780144165, 10034329095, 10667409795, 10735139381, 11340432495, 11412435241, 32205418143, 34237305723, 53675696905, 57062176205, 75145975667, 79887046687, 96616254429, 102711917169, 161027090715, 171186528615, 225437927001, 239661140061, 375729878335, 399435233435, 483081272145, 513559585845, 676313781003, 718983420183, 1127189635005, 1198305700305, 3381568905015, 3594917100915, 3617741971397, 10853225914191, 18088709856985, 25324193799779, 32559677742573, 54266129570955, 75972581399337, 126620968998895, 162798388712865, 227917744198011, 379862906996685] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 1131766030382965 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1131766030382965, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_317_337_4_1 :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 1071957342889755 ∧ x < 1071957342889755) ∧ ∃ hi : ℕ, Covered P 630 hi ∧ 9 * 1071957342889755 ≤ 10 * hi ∧ hi < 1071957342889755 ∧ 2136537492996192 ≤ 1071957342889755 + hi + 750 := by
  have hP0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ 1071957342889755 ∧ x < 1071957342889755 := by decide
  have hlt0 : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10098039121, 10667409795, 10735139381, 30294117363, 32205418143, 50490195605, 53675696905, 70686273847, 75145975667, 90882352089, 96616254429, 151470586815, 161027090715, 212058821541, 225437927001, 353431369235, 375729878335, 454411760445, 483081272145, 636176464623, 676313781003, 1060294107705, 1127189635005, 3180882323115, 3381568905015, 3403039183777, 10209117551331, 17015195918885, 23821274286439, 30627352653993, 51045587756655, 71463822859317, 119106371432195, 153136763269965, 214391468577951, 357319114296585] : List ℕ), x < v := by
    intro x hx v hv
    exact lt_of_le_of_lt ((by decide +kernel : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ≤ 1011) x hx) ((by decide +kernel : ∀ w ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10098039121, 10667409795, 10735139381, 30294117363, 32205418143, 50490195605, 53675696905, 70686273847, 75145975667, 90882352089, 96616254429, 151470586815, 161027090715, 212058821541, 225437927001, 353431369235, 375729878335, 454411760445, 483081272145, 636176464623, 676313781003, 1060294107705, 1127189635005, 3180882323115, 3381568905015, 3403039183777, 10209117551331, 17015195918885, 23821274286439, 30627352653993, 51045587756655, 71463822859317, 119106371432195, 153136763269965, 214391468577951, 357319114296585] : List ℕ), 1011 < w) v hv)
  have hpw : ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10098039121, 10667409795, 10735139381, 30294117363, 32205418143, 50490195605, 53675696905, 70686273847, 75145975667, 90882352089, 96616254429, 151470586815, 161027090715, 212058821541, 225437927001, 353431369235, 375729878335, 454411760445, 483081272145, 636176464623, 676313781003, 1060294107705, 1127189635005, 3180882323115, 3381568905015, 3403039183777, 10209117551331, 17015195918885, 23821274286439, 30627352653993, 51045587756655, 71463822859317, 119106371432195, 153136763269965, 214391468577951, 357319114296585] : List ℕ).Pairwise (· < ·) := by decide +kernel
  have hdvd : ∀ v ∈ ([1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10098039121, 10667409795, 10735139381, 30294117363, 32205418143, 50490195605, 53675696905, 70686273847, 75145975667, 90882352089, 96616254429, 151470586815, 161027090715, 212058821541, 225437927001, 353431369235, 375729878335, 454411760445, 483081272145, 636176464623, 676313781003, 1060294107705, 1127189635005, 3180882323115, 3381568905015, 3403039183777, 10209117551331, 17015195918885, 23821274286439, 30627352653993, 51045587756655, 71463822859317, 119106371432195, 153136763269965, 214391468577951, 357319114296585] : List ℕ), v ∣ 1071957342889755 ∧ v < 1071957342889755 := by decide +kernel
  have hch : chainEnd 630 2500 [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10098039121, 10667409795, 10735139381, 30294117363, 32205418143, 50490195605, 53675696905, 70686273847, 75145975667, 90882352089, 96616254429, 151470586815, 161027090715, 212058821541, 225437927001, 353431369235, 375729878335, 454411760445, 483081272145, 636176464623, 676313781003, 1060294107705, 1127189635005, 3180882323115, 3381568905015, 3403039183777, 10209117551331, 17015195918885, 23821274286439, 30627352653993, 51045587756655, 71463822859317, 119106371432195, 153136763269965, 214391468577951, 357319114296585] = some 1064580150105697 := by decide +kernel
  obtain ⟨P, hP, hcov⟩ := cov_of_chain [1585, 1685, 2219, 2359, 2853, 3033, 4755, 5055, 6657, 7077, 11095, 11795, 14265, 15165, 19971, 21231, 33285, 35385, 99855, 100489, 106155, 106829, 301467, 320487, 502445, 534145, 703423, 747803, 904401, 961461, 1507335, 1602435, 2110269, 2243409, 3517115, 3739015, 4522005, 4807305, 6330807, 6730227, 10551345, 11217045, 31654035, 31855013, 33651135, 33864793, 95565039, 101594379, 159275065, 169323965, 222985091, 237053551, 286695117, 304783137, 477825195, 507971895, 668955273, 711160653, 1114925455, 1185267755, 1433475585, 1523915685, 2006865819, 2133481959, 3344776365, 3555803265, 10034329095, 10098039121, 10667409795, 10735139381, 30294117363, 32205418143, 50490195605, 53675696905, 70686273847, 75145975667, 90882352089, 96616254429, 151470586815, 161027090715, 212058821541, 225437927001, 353431369235, 375729878335, 454411760445, 483081272145, 636176464623, 676313781003, 1060294107705, 1127189635005, 3180882323115, 3381568905015, 3403039183777, 10209117551331, 17015195918885, 23821274286439, 30627352653993, 51045587756655, 71463822859317, 119106371432195, 153136763269965, 214391468577951, 357319114296585] ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset 2500 1064580150105697 hP0 base_cov_317_337 (by decide) hpw hlt0 hdvd hch
  exact ⟨P, hP, 1064580150105697, hcov, by norm_num, by norm_num, by norm_num⟩

private lemma cov_all_317_337 (e f : ℕ) (he1 : 1 ≤ e) (he5 : e ≤ 5) (hf1 : 1 ≤ f) (hf5 : f ≤ 5)
    (hub : 315 * 317 ^ e * 337 ^ f * (339 * 341) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 315 * 317 ^ e * 337 ^ f ∧ x < 315 * 317 ^ e * 337 ^ f) ∧
      ∃ hi : ℕ, Covered P 630 hi ∧ 9 * (315 * 317 ^ e * 337 ^ f) ≤ 10 * hi ∧ hi < 315 * 317 ^ e * 337 ^ f ∧
      624 * sigmaPE 317 e * sigmaPE 337 f ≤ 315 * 317 ^ e * 337 ^ f + hi + 750 := by
  interval_cases e <;> interval_cases f
  · simpa [sigmaPE] using cov_317_337_1_1
  · simpa [sigmaPE] using cov_317_337_1_2
  · simpa [sigmaPE] using cov_317_337_1_3
  · simpa [sigmaPE] using cov_317_337_1_4
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_317_337_2_1
  · simpa [sigmaPE] using cov_317_337_2_2
  · simpa [sigmaPE] using cov_317_337_2_3
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_317_337_3_1
  · simpa [sigmaPE] using cov_317_337_3_2
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · simpa [sigmaPE] using cov_317_337_4_1
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub
  · exfalso; norm_num at hub

private lemma close_317_337 (ep f1 q2 f2 q3 f3 : ℕ)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq2_lo : 339 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hn : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hweird : (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) :
    False := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hq1 : (337 : ℕ).Prime := by norm_num
  have hq20 := hq2.pos; have hq30 := hq3.pos
  set B1 := 315 * 317 ^ ep * 337 ^ f1
  set B2 := B1 * q2 ^ f2
  set n := B2 * q3 ^ f3
  have hn_eq : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * 337 ^ f1 * q2 ^ f2 * q3 ^ f3 = n := by dsimp [n, B2, B1]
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
    have hc : (315 : ℕ).Coprime (317 ^ ep * 337 ^ f1 * q2 ^ f2) :=
      (((hcop_315 317 hp (by omega)).pow_left ep).mul_left ((hcop_315 337 hq1 (by omega)).pow_left f1) |>.mul_left ((hcop_315 q2 hq2 (by omega)).pow_left f2)).symm
    have heq : B2 = 315 * (317 ^ ep * 337 ^ f1 * q2 ^ f2) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_315 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h315_dvd_B1 : 315 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 315 _) _
  have h315_dvd_B2 : 315 ∣ B2 := h315_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 315).mul ((by decide : Odd 317).pow)).mul ((by decide : Odd 337).pow)).mul ((hq2.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq3.odd_of_ne_two (by omega)).pow)
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_ub : 315 * 317 ^ ep * 337 ^ f1 * (339 * 341) < 10 ^ 21 := by
    have hq2g : 339 ≤ q2 ^ f2 := le_trans hq2_lo (Nat.le_self_pow (by omega) q2)
    have hq3g : 341 ≤ q3 ^ f3 := le_trans (by omega : 341 ≤ q3) (Nat.le_self_pow (by omega) q3)
    calc 315 * 317 ^ ep * 337 ^ f1 * (339 * 341)
        = B1 * (339 * 341) := rfl
      _ ≤ B1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul hq2g hq3g)
      _ = n := by dsimp [n, B2]; ring
      _ < 10 ^ 21 := hn
  have hep_le5 : ep ≤ 5 := by
    by_contra h; have h6 : 6 ≤ ep := by omega
    have hle1 := Nat.mul_le_mul_right (339 * 341) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos h6)) (Nat.pow_le_pow_right hq1.pos hf1))
    have hge1 : 10 ^ 21 ≤ 315 * 317 ^ 6 * 337 ^ 1 * (339 * 341) := by norm_num
    omega
  have hf1_le5 : f1 ≤ 5 := by
    by_contra h; have h6 : 6 ≤ f1 := by omega
    have hle1 := Nat.mul_le_mul_right (339 * 341) (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos hep)) (Nat.pow_le_pow_right hq1.pos h6))
    have hge1 : 10 ^ 21 ≤ 315 * 317 ^ 1 * 337 ^ 6 * (339 * 341) := by norm_num
    omega
  have hsB1 : ∑ d ∈ B1.divisors, d = 624 * sigmaPE 317 ep * sigmaPE 337 f1 := by
    dsimp [B1]
    have cp : (315 : ℕ).Coprime (317 ^ ep) := (hcop_315 317 hp (by omega)).symm.pow_right ep
    have cq' : (315 * 317 ^ ep).Coprime (337 ^ f1) :=
      (Nat.Coprime.mul_left (hcop_315 337 hq1 (by omega)).symm (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep)).pow_right f1
    rw [sum_divisors_mul_coprime cq', sum_divisors_mul_coprime cp,
        (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
        sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_all_317_337 ep f1 hep hep_le5 hf1 hf1_le5 hB1_ub
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 750 := by rw [hsB1]; exact hslack1'
  have hq2_ub : q2 ≤ 582 := by
    have hlt_p := sigmaPE_mul_pred_lt (p := 317) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := 337) (e := f1) hq1.two_le
    have hsub : (317 - 1) * (337 - 1) * ∑ d ∈ B1.divisors, d ≤ 624 * 317 * 337 * (317 ^ ep * 337 ^ f1) := by
      rw [hsB1]
      calc (317 - 1) * (337 - 1) * (624 * sigmaPE 317 ep * sigmaPE 337 f1)
          = 624 * ((317 - 1) * sigmaPE 317 ep) * ((337 - 1) * sigmaPE 337 f1) := by ring
        _ ≤ 624 * (317 * 317 ^ ep) * (337 * 337 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * 317 * 337 * (317 ^ ep * 337 ^ f1) := by ring
    have h1 : (317 - 1) * (337 - 1) * (2 * B1) = 66890880 * (317 ^ ep * 337 ^ f1) := by dsimp [B1]; ring
    have hdv1_m : 229584 * (317 ^ ep * 337 ^ f1) ≤ (317 - 1) * (337 - 1) * (2 * B1 - ∑ d ∈ B1.divisors, d) := by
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
    have hq2_final : 229584 * q2 < 133781760 := by
      have hlt_tot : (229584 * q2) * (317 ^ ep * 337 ^ f1) < 133781760 * (317 ^ ep * 337 ^ f1) :=
        calc (229584 * q2) * (317 ^ ep * 337 ^ f1) = 229584 * (317 ^ ep * 337 ^ f1) * q2 := by ring
          _ ≤ (317 - 1) * (337 - 1) * dv1 * q2 := Nat.mul_le_mul_right q2 hdv1_m
          _ = (317 - 1) * (337 - 1) * (dv1 * q2) := by ring
          _ < (317 - 1) * (337 - 1) * (4 * B1) := Nat.mul_lt_mul_of_pos_left hdv1_q2 (by decide)
          _ = 133781760 * (317 ^ ep * 337 ^ f1) := by dsimp [B1]; ring
      exact Nat.lt_of_mul_lt_mul_right hlt_tot
    omega
  have hB1_big : 315 * 317 * 337 ≤ B1 := by
    dsimp [B1]
    calc 315 * 317 * 337 = 315 * (317 * 337) := by ring
      _ ≤ 315 * (317 ^ ep * 337 ^ f1) := Nat.mul_le_mul_left 315 (Nat.mul_le_mul (Nat.le_self_pow (by omega) 317) (Nat.le_self_pow (by omega) 337))
      _ = 315 * 317 ^ ep * 337 ^ f1 := by ring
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
      _ ≤ B1 * q2 ^ f2 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 30000000 ≤ 315 * 317 * 337) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 7 ≤ B2 := by
    dsimp [B2]
    exact le_trans (by norm_num : 10 ^ 7 ≤ 315 * 317 * 337) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))
  have hPsm : ∀ x ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 33651135 ∧ x < 33651135 := (by decide : ∀ y ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 317, 337, 951, 1011] : List ℕ).toFinset, y ∣ 33651135 ∧ y < 33651135) x hx
    have hd1 : 33651135 ∣ B1 := by
      dsimp [B1]
      calc 33651135 = 315 * 317 ^ 1 * 337 ^ 1 := by norm_num
        _ ∣ 315 * 317 ^ ep * 337 ^ f1 := mul_dvd_mul (mul_dvd_mul_left 315 (Nat.pow_dvd_pow 317 hep)) (Nat.pow_dvd_pow 337 hf1)
    exact ⟨h0.1.trans (hd1.trans (dvd_mul_right B1 _)), lt_of_lt_of_le h0.2 (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))⟩
  by_cases hq3_sm : 630 * q3 + 630 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq3 hq3_B2 (by decide) (by omega) hP2 hc2 hq3_sm f3 hf3
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e ≤ 630
    · obtain ⟨t, ht, hsum⟩ := base_mod12_317_337 e he0 he_mod12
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
      have hB2_huge : 315 * 317 * 337 * 339 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans hq2_lo (Nat.le_self_pow (by omega) q2))
      have hq3_big : 10 ^ 6 ≤ q3 := by
        have : 9 * (315 * 317 * 337 * 339) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (315 * 317 * 337 * 339) * (10 ^ 6) ^ 2 := by norm_num
          _ ≤ B2 * q3 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq3_big 2)
          _ ≤ B2 * q3 ^ f3 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq30 hf3_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hweird h12_sig_n
    rw [hf3_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_315_mul_q3 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq3 (by omega) hq3_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm base_mod12_317_337
      h315_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3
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
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (317 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  have hq1_mem : q1 ∈ ([331, 337] : List ℕ) := by
    interval_cases q1 <;> (first | decide | exact absurd hq1_p (by norm_num))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1_mem
  rcases hq1_mem with rfl | rfl
  · exact close_317_331 ep f1 q2 f2 q3 f3 (by omega) (by omega) hf2_pos hf3_pos hq2_p hq3_p hq2_lo hq3_lo hbound hweird hdef
  · exact close_317_337 ep f1 q2 f2 q3 f3 (by omega) (by omega) hf2_pos hf3_pos hq2_p hq3_p hq2_lo hq3_lo hbound hweird hdef

end E470_L1_H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := E470_L1_H3.main_proof

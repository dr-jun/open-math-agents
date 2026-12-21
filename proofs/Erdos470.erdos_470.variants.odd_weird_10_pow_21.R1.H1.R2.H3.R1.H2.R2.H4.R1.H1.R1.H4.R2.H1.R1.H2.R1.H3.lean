import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1
import Mathlib

namespace E470_315_317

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
    (hmod : ∀ s, s ≤ 618 → s % 12 = 6 → ∃ t ⊆ Psm, ∑ d ∈ t, d = s)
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
    by_cases h0 : e < 630
    · obtain ⟨t, ht, hsum⟩ := hmod e (by omega) he_mod12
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


private def D0_list : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]
private lemma D0_dvd : ∀ x ∈ D0_list.toFinset, x ∣ 315 := by decide +kernel
private lemma D0_le : ∀ x ∈ D0_list.toFinset, x ≤ 315 := by decide +kernel
private lemma D0_cov_lo : Covered D0_list.toFinset 3 306 :=
  cov_of_dpMask D0_list 3 306 (by decide) (by decide +kernel)
private lemma D0_cov_hi : Covered D0_list.toFinset 318 621 :=
  cov_of_dpMask D0_list 318 621 (by decide) (by decide +kernel)
private lemma D0_cov_mod12 : ∀ s, s ≤ 618 → s % 12 = 6 → ∃ t ⊆ D0_list.toFinset, ∑ d ∈ t, d = s :=
  cov_mod12_of_dpMask D0_list 618 (by decide) (by decide +kernel)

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
    (hp11 : 11 ≤ p) (hq11 : 11 ≤ q) {t1 t2 : ℕ × ℕ × ℕ}
    (hm1 : t1.1 ∣ 315) (hm2 : t2.1 ∣ 315)
    (heq : evalTriple p q t1 = evalTriple p q t2) : t1 = t2 := by
  rcases t1 with ⟨m1, a1, b1⟩; rcases t2 with ⟨m2, a2, b2⟩
  dsimp [evalTriple] at heq
  have hm1_pos : 0 < m1 := Nat.pos_of_dvd_of_pos hm1 (by decide)
  have hm2_pos : 0 < m2 := Nat.pos_of_dvd_of_pos hm2 (by decide)
  have hndvd : ∀ r : ℕ, r.Prime → 11 ≤ r → ∀ m : ℕ, m ∣ 315 → ¬ r ∣ m := fun r hr hr11 m hm hrm => by
    have hcases : r ∣ 3 ^ 2 * 5 * 7 := by simpa using hrm.trans hm
    rcases hr.dvd_mul.mp hcases with h1 | h7
    · rcases hr.dvd_mul.mp h1 with h3 | h5
      · have := Nat.le_of_dvd (by decide) (hr.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    · have := Nat.le_of_dvd (by decide) h7; omega
  have hval_p : a1 = a2 := by
    have hp_nd_q : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    have h := congr_arg (fun n : ℕ => n.factorization p) heq
    simp only [Nat.factorization_mul (mul_ne_zero hm1_pos.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero),
               Nat.factorization_mul hm1_pos.ne' (pow_ne_zero _ hp.ne_zero),
               Nat.factorization_mul (mul_ne_zero hm2_pos.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero),
               Nat.factorization_mul hm2_pos.ne' (pow_ne_zero _ hp.ne_zero),
               Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
               hp.factorization_self, mul_one,
               Nat.factorization_eq_zero_of_not_dvd (hndvd p hp hp11 m1 hm1),
               Nat.factorization_eq_zero_of_not_dvd (hndvd p hp hp11 m2 hm2),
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
               Nat.factorization_eq_zero_of_not_dvd (hndvd q hq hq11 m1 hm1),
               Nat.factorization_eq_zero_of_not_dvd (hndvd q hq hq11 m2 hm2),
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
    (hp11 : 11 ≤ p) (hq11 : 11 ≤ q) :
    ∀ (vs : List (ℕ × ℕ × ℕ)) (T : Finset (ℕ × ℕ × ℕ)) (hi : ℕ),
      (∀ t ∈ T, t.1 ∣ 315) →
      (∀ t ∈ vs, t.1 ∣ 315) →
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
      have := evalTriple_inj hp hq hpq hp11 hq11 (hTd t ht) (hvd v List.mem_cons_self) hteq
      exact hvn (this ▸ ht)
    have hcov' := cov_insert hv_not_im hcov (by omega) hle
    have hnod' := List.nodup_cons.mp hnod
    have heq_im : (insert v T).image (evalTriple p q) = insert (evalTriple p q v) (T.image (evalTriple p q)) :=
      Finset.image_insert _ _ _
    rw [← heq_im] at hcov'
    have hT'd : ∀ t ∈ insert v T, t.1 ∣ 315 := fun t ht =>
      (Finset.mem_insert.mp ht).elim (fun h => h ▸ hvd v List.mem_cons_self) (hTd t)
    have hdisj' : ∀ t ∈ vs, t ∉ insert v T := fun t ht hm =>
      (Finset.mem_insert.mp hm).elim (fun h => hnod'.1 (h ▸ ht)) (hdisj t (List.mem_cons_of_mem _ ht))
    have hres := cov_triples_chain hp hq hpq hp11 hq11 vs (insert v T) (hi + evalTriple p q v)
      hT'd (fun t ht => hvd t (List.mem_cons_of_mem _ ht)) hnod'.2 hdisj' hcov' (by omega) hrest
    have hunion : insert v T ∪ vs.toFinset = T ∪ (v :: vs).toFinset := by ext x; simp
    rw [hunion] at hres
    simpa [triplesEnd] using hres

private lemma cov_S4_sym {p q : ℕ} (hp : p.Prime) (hp_lo : 313 ≤ p) (hp_hi : p ≤ 317)
    (hq_lo : 339 ≤ q) (hq_hi : q ≤ 469) :
    Covered (D0_list.toFinset ∪ {p, q, 3 * p, 3 * q}) 318 (4 * p + 4 * q + 306) := by
  set S4 := D0_list.toFinset ∪ {p, q, 3 * p, 3 * q}
  have hp_nd : ¬ p ∣ 315 := fun h => by
    rcases hp.dvd_mul.mp (by simpa using h : p ∣ 3 ^ 2 * 5 * 7) with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h3 | h5
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    · have := Nat.le_of_dvd (by decide) h7; omega
  have hsh : ∀ a b : ℕ, a ∈ ([0, 1, 3, 4] : List ℕ) → b ∈ ([0, 1, 3, 4] : List ℕ) →
      ∀ lo hi : ℕ, (lo = 3 ∧ hi = 306 ∨ lo = 318 ∧ hi = 621) →
      Covered S4 (a * p + b * q + lo) (a * p + b * q + hi) := by
    intro a b ha hb lo hi hlr s hs1 hs2
    have hD0_r : ∃ t ⊆ D0_list.toFinset, ∑ d ∈ t, d = s - (a * p + b * q) := by
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact D0_cov_lo _ (by omega) (by omega)
      · exact D0_cov_hi _ (by omega) (by omega)
    obtain ⟨t0, ht0, hsum0⟩ := hD0_r
    have hsub_gen : ∀ x : ℕ, ∀ c : ℕ, c ∈ ([0, 1, 3, 4] : List ℕ) → 0 < x →
        ∃ tx : Finset ℕ, tx ⊆ ({x, 3 * x} : Finset ℕ) ∧ ∑ d ∈ tx, d = c * x := by
      intro x c hc hx0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ⟨{x}, by intro y hy; simp at hy; simp [hy], by simp⟩
      · exact ⟨{3 * x}, by intro y hy; simp at hy; simp [hy], by simp⟩
      · exact ⟨{x, 3 * x}, Finset.Subset.refl _, by rw [Finset.sum_pair (by omega)]; ring⟩
    obtain ⟨ta, hta, hsuma⟩ := hsub_gen p a ha (by omega)
    obtain ⟨tb, htb, hsumb⟩ := hsub_gen q b hb (by omega)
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
  have hcov_cur : Covered S4 318 621 := by simpa using hsh 0 0 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  have hseg1 := hsh 0 0 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_1 := max 621 (0 * p + 0 * q + 306)
  have hlo_1 : 0 * p + 0 * q + 3 ≤ 621 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg1 hlo_1
  have hseg2 := hsh 0 1 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_2 := max hi_1 (0 * p + 1 * q + 306)
  have hlo_2 : 0 * p + 1 * q + 3 ≤ hi_1 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg2 hlo_2
  have hseg3 := hsh 1 0 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_3 := max hi_2 (1 * p + 0 * q + 306)
  have hlo_3 : 1 * p + 0 * q + 3 ≤ hi_2 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg3 hlo_3
  have hseg4 := hsh 1 0 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_4 := max hi_3 (1 * p + 0 * q + 621)
  have hlo_4 : 1 * p + 0 * q + 318 ≤ hi_3 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg4 hlo_4
  have hseg5 := hsh 0 1 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_5 := max hi_4 (0 * p + 1 * q + 621)
  have hlo_5 : 0 * p + 1 * q + 318 ≤ hi_4 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg5 hlo_5
  have hseg6 := hsh 1 1 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_6 := max hi_5 (1 * p + 1 * q + 306)
  have hlo_6 : 1 * p + 1 * q + 3 ≤ hi_5 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg6 hlo_6
  have hseg7 := hsh 3 0 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_7 := max hi_6 (3 * p + 0 * q + 306)
  have hlo_7 : 3 * p + 0 * q + 3 ≤ hi_6 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg7 hlo_7
  have hseg8 := hsh 1 1 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_8 := max hi_7 (1 * p + 1 * q + 621)
  have hlo_8 : 1 * p + 1 * q + 318 ≤ hi_7 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg8 hlo_8
  have hseg9 := hsh 3 0 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_9 := max hi_8 (3 * p + 0 * q + 621)
  have hlo_9 : 3 * p + 0 * q + 318 ≤ hi_8 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg9 hlo_9
  have hseg10 := hsh 0 3 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_10 := max hi_9 (0 * p + 3 * q + 306)
  have hlo_10 : 0 * p + 3 * q + 3 ≤ hi_9 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg10 hlo_10
  have hseg11 := hsh 3 1 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_11 := max hi_10 (3 * p + 1 * q + 306)
  have hlo_11 : 3 * p + 1 * q + 3 ≤ hi_10 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg11 hlo_11
  have hseg12 := hsh 4 0 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_12 := max hi_11 (4 * p + 0 * q + 306)
  have hlo_12 : 4 * p + 0 * q + 3 ≤ hi_11 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg12 hlo_12
  have hseg13 := hsh 4 0 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_13 := max hi_12 (4 * p + 0 * q + 621)
  have hlo_13 : 4 * p + 0 * q + 318 ≤ hi_12 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg13 hlo_13
  have hseg14 := hsh 0 3 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_14 := max hi_13 (0 * p + 3 * q + 621)
  have hlo_14 : 0 * p + 3 * q + 318 ≤ hi_13 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg14 hlo_14
  have hseg15 := hsh 0 4 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_15 := max hi_14 (0 * p + 4 * q + 306)
  have hlo_15 : 0 * p + 4 * q + 3 ≤ hi_14 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg15 hlo_15
  have hseg16 := hsh 1 3 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_16 := max hi_15 (1 * p + 3 * q + 306)
  have hlo_16 : 1 * p + 3 * q + 3 ≤ hi_15 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg16 hlo_16
  have hseg17 := hsh 1 3 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_17 := max hi_16 (1 * p + 3 * q + 621)
  have hlo_17 : 1 * p + 3 * q + 318 ≤ hi_16 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg17 hlo_17
  have hseg18 := hsh 0 4 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_18 := max hi_17 (0 * p + 4 * q + 621)
  have hlo_18 : 0 * p + 4 * q + 318 ≤ hi_17 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg18 hlo_18
  have hseg19 := hsh 1 4 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_19 := max hi_18 (1 * p + 4 * q + 306)
  have hlo_19 : 1 * p + 4 * q + 3 ≤ hi_18 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg19 hlo_19
  have hseg20 := hsh 3 1 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_20 := max hi_19 (3 * p + 1 * q + 621)
  have hlo_20 : 3 * p + 1 * q + 318 ≤ hi_19 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg20 hlo_20
  have hseg21 := hsh 3 3 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_21 := max hi_20 (3 * p + 3 * q + 306)
  have hlo_21 : 3 * p + 3 * q + 3 ≤ hi_20 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg21 hlo_21
  have hseg22 := hsh 1 4 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_22 := max hi_21 (1 * p + 4 * q + 621)
  have hlo_22 : 1 * p + 4 * q + 318 ≤ hi_21 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg22 hlo_22
  have hseg23 := hsh 3 3 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_23 := max hi_22 (3 * p + 3 * q + 621)
  have hlo_23 : 3 * p + 3 * q + 318 ≤ hi_22 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg23 hlo_23
  have hseg24 := hsh 3 4 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_24 := max hi_23 (3 * p + 4 * q + 306)
  have hlo_24 : 3 * p + 4 * q + 3 ≤ hi_23 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg24 hlo_24
  have hseg25 := hsh 4 1 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_25 := max hi_24 (4 * p + 1 * q + 306)
  have hlo_25 : 4 * p + 1 * q + 3 ≤ hi_24 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg25 hlo_25
  have hseg26 := hsh 4 1 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_26 := max hi_25 (4 * p + 1 * q + 621)
  have hlo_26 : 4 * p + 1 * q + 318 ≤ hi_25 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg26 hlo_26
  have hseg27 := hsh 4 3 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_27 := max hi_26 (4 * p + 3 * q + 306)
  have hlo_27 : 4 * p + 3 * q + 3 ≤ hi_26 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg27 hlo_27
  have hseg28 := hsh 4 3 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_28 := max hi_27 (4 * p + 3 * q + 621)
  have hlo_28 : 4 * p + 3 * q + 318 ≤ hi_27 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg28 hlo_28
  have hseg29 := hsh 3 4 (by decide) (by decide) 318 621 (Or.inr ⟨rfl, rfl⟩)
  set hi_29 := max hi_28 (3 * p + 4 * q + 621)
  have hlo_29 : 3 * p + 4 * q + 318 ≤ hi_28 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg29 hlo_29
  have hseg30 := hsh 4 4 (by decide) (by decide) 3 306 (Or.inl ⟨rfl, rfl⟩)
  set hi_30 := max hi_29 (4 * p + 4 * q + 306)
  have hlo_30 : 4 * p + 4 * q + 3 ≤ hi_29 + 1 := by omega
  have hcov_cur := cov_union_max hcov_cur hseg30 hlo_30
  exact cov_mono hcov_cur (le_refl 318) (by omega)

private def T_init_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (3, 0, 0), (5, 0, 0), (7, 0, 0), (9, 0, 0), (15, 0, 0), (21, 0, 0), (35, 0, 0), (45, 0, 0), (63, 0, 0), (105, 0, 0), (315, 0, 0), (1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1)]
private lemma T_init_dvd : ∀ t ∈ T_init_list.toFinset, t.1 ∣ 315 := by decide +kernel
private def C11_list : List (ℕ × ℕ × ℕ) := [(5, 1, 0), (5, 0, 1), (7, 1, 0), (7, 0, 1), (9, 1, 0), (9, 0, 1), (15, 1, 0), (15, 0, 1), (21, 1, 0), (21, 0, 1), (35, 1, 0), (35, 0, 1), (45, 1, 0), (45, 0, 1), (63, 1, 0), (63, 0, 1), (105, 1, 0), (105, 0, 1), (315, 1, 0), (315, 0, 1), (1, 1, 1), (3, 1, 1), (5, 1, 1), (7, 1, 1), (9, 1, 1), (15, 1, 1), (21, 1, 1), (35, 1, 1), (45, 1, 1), (63, 1, 1), (105, 1, 1)]
private def T11_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (5, 0, 0), (5, 0, 1), (5, 1, 0), (5, 1, 1), (7, 0, 0), (7, 0, 1), (7, 1, 0), (7, 1, 1), (9, 0, 0), (9, 0, 1), (9, 1, 0), (9, 1, 1), (15, 0, 0), (15, 0, 1), (15, 1, 0), (15, 1, 1), (21, 0, 0), (21, 0, 1), (21, 1, 0), (21, 1, 1), (35, 0, 0), (35, 0, 1), (35, 1, 0), (35, 1, 1), (45, 0, 0), (45, 0, 1), (45, 1, 0), (45, 1, 1), (63, 0, 0), (63, 0, 1), (63, 1, 0), (63, 1, 1), (105, 0, 0), (105, 0, 1), (105, 1, 0), (105, 1, 1), (315, 0, 0), (315, 0, 1), (315, 1, 0)]
private lemma T11_eq : T_init_list.toFinset ∪ C11_list.toFinset = T11_list.toFinset := by decide +kernel
private lemma T11_dvd : ∀ t ∈ T11_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C11_dvd : ∀ t ∈ C11_list, t.1 ∣ 315 := by decide +kernel
private lemma C11_nod : C11_list.Nodup := by decide +kernel
private lemma C11_disj : ∀ t ∈ C11_list, t ∉ T_init_list.toFinset := by decide +kernel
private lemma T11_ok : ∀ t ∈ T11_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 1 ∧ t ≠ (315, 1, 1) := by decide +kernel
private def C21_list : List (ℕ × ℕ × ℕ) := [(1, 2, 0), (3, 2, 0), (5, 2, 0), (7, 2, 0), (9, 2, 0), (15, 2, 0), (21, 2, 0), (35, 2, 0), (45, 2, 0), (63, 2, 0), (105, 2, 0), (315, 2, 0), (315, 1, 1), (1, 2, 1), (3, 2, 1), (5, 2, 1), (7, 2, 1), (9, 2, 1), (15, 2, 1), (21, 2, 1), (35, 2, 1), (45, 2, 1), (63, 2, 1), (105, 2, 1)]
private def T21_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1), (5, 0, 0), (5, 0, 1), (5, 1, 0), (5, 1, 1), (5, 2, 0), (5, 2, 1), (7, 0, 0), (7, 0, 1), (7, 1, 0), (7, 1, 1), (7, 2, 0), (7, 2, 1), (9, 0, 0), (9, 0, 1), (9, 1, 0), (9, 1, 1), (9, 2, 0), (9, 2, 1), (15, 0, 0), (15, 0, 1), (15, 1, 0), (15, 1, 1), (15, 2, 0), (15, 2, 1), (21, 0, 0), (21, 0, 1), (21, 1, 0), (21, 1, 1), (21, 2, 0), (21, 2, 1), (35, 0, 0), (35, 0, 1), (35, 1, 0), (35, 1, 1), (35, 2, 0), (35, 2, 1), (45, 0, 0), (45, 0, 1), (45, 1, 0), (45, 1, 1), (45, 2, 0), (45, 2, 1), (63, 0, 0), (63, 0, 1), (63, 1, 0), (63, 1, 1), (63, 2, 0), (63, 2, 1), (105, 0, 0), (105, 0, 1), (105, 1, 0), (105, 1, 1), (105, 2, 0), (105, 2, 1), (315, 0, 0), (315, 0, 1), (315, 1, 0), (315, 1, 1), (315, 2, 0)]
private lemma T21_eq : T11_list.toFinset ∪ C21_list.toFinset = T21_list.toFinset := by decide +kernel
private lemma T21_dvd : ∀ t ∈ T21_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C21_dvd : ∀ t ∈ C21_list, t.1 ∣ 315 := by decide +kernel
private lemma C21_nod : C21_list.Nodup := by decide +kernel
private lemma C21_disj : ∀ t ∈ C21_list, t ∉ T11_list.toFinset := by decide +kernel
private lemma T21_ok : ∀ t ∈ T21_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 2 ∧ t.2.2 ≤ 1 ∧ t ≠ (315, 2, 1) := by decide +kernel
private def C31_list : List (ℕ × ℕ × ℕ) := [(1, 3, 0), (3, 3, 0), (5, 3, 0), (7, 3, 0), (9, 3, 0), (15, 3, 0), (21, 3, 0), (35, 3, 0), (45, 3, 0), (63, 3, 0), (105, 3, 0), (315, 3, 0), (315, 2, 1), (1, 3, 1), (3, 3, 1), (5, 3, 1), (7, 3, 1), (9, 3, 1), (15, 3, 1), (21, 3, 1), (35, 3, 1), (45, 3, 1), (63, 3, 1), (105, 3, 1)]
private def T31_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1), (1, 3, 0), (1, 3, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1), (5, 0, 0), (5, 0, 1), (5, 1, 0), (5, 1, 1), (5, 2, 0), (5, 2, 1), (5, 3, 0), (5, 3, 1), (7, 0, 0), (7, 0, 1), (7, 1, 0), (7, 1, 1), (7, 2, 0), (7, 2, 1), (7, 3, 0), (7, 3, 1), (9, 0, 0), (9, 0, 1), (9, 1, 0), (9, 1, 1), (9, 2, 0), (9, 2, 1), (9, 3, 0), (9, 3, 1), (15, 0, 0), (15, 0, 1), (15, 1, 0), (15, 1, 1), (15, 2, 0), (15, 2, 1), (15, 3, 0), (15, 3, 1), (21, 0, 0), (21, 0, 1), (21, 1, 0), (21, 1, 1), (21, 2, 0), (21, 2, 1), (21, 3, 0), (21, 3, 1), (35, 0, 0), (35, 0, 1), (35, 1, 0), (35, 1, 1), (35, 2, 0), (35, 2, 1), (35, 3, 0), (35, 3, 1), (45, 0, 0), (45, 0, 1), (45, 1, 0), (45, 1, 1), (45, 2, 0), (45, 2, 1), (45, 3, 0), (45, 3, 1), (63, 0, 0), (63, 0, 1), (63, 1, 0), (63, 1, 1), (63, 2, 0), (63, 2, 1), (63, 3, 0), (63, 3, 1), (105, 0, 0), (105, 0, 1), (105, 1, 0), (105, 1, 1), (105, 2, 0), (105, 2, 1), (105, 3, 0), (105, 3, 1), (315, 0, 0), (315, 0, 1), (315, 1, 0), (315, 1, 1), (315, 2, 0), (315, 2, 1), (315, 3, 0)]
private lemma T31_eq : T21_list.toFinset ∪ C31_list.toFinset = T31_list.toFinset := by decide +kernel
private lemma T31_dvd : ∀ t ∈ T31_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C31_dvd : ∀ t ∈ C31_list, t.1 ∣ 315 := by decide +kernel
private lemma C31_nod : C31_list.Nodup := by decide +kernel
private lemma C31_disj : ∀ t ∈ C31_list, t ∉ T21_list.toFinset := by decide +kernel
private lemma T31_ok : ∀ t ∈ T31_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 3 ∧ t.2.2 ≤ 1 ∧ t ≠ (315, 3, 1) := by decide +kernel
private def C41_list : List (ℕ × ℕ × ℕ) := [(1, 4, 0), (3, 4, 0), (5, 4, 0), (7, 4, 0), (9, 4, 0), (15, 4, 0), (21, 4, 0), (35, 4, 0), (45, 4, 0), (63, 4, 0), (105, 4, 0), (315, 4, 0), (315, 3, 1), (1, 4, 1), (3, 4, 1), (5, 4, 1), (7, 4, 1), (9, 4, 1), (15, 4, 1), (21, 4, 1), (35, 4, 1), (45, 4, 1), (63, 4, 1), (105, 4, 1)]
private def T41_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1), (1, 3, 0), (1, 3, 1), (1, 4, 0), (1, 4, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1), (3, 4, 0), (3, 4, 1), (5, 0, 0), (5, 0, 1), (5, 1, 0), (5, 1, 1), (5, 2, 0), (5, 2, 1), (5, 3, 0), (5, 3, 1), (5, 4, 0), (5, 4, 1), (7, 0, 0), (7, 0, 1), (7, 1, 0), (7, 1, 1), (7, 2, 0), (7, 2, 1), (7, 3, 0), (7, 3, 1), (7, 4, 0), (7, 4, 1), (9, 0, 0), (9, 0, 1), (9, 1, 0), (9, 1, 1), (9, 2, 0), (9, 2, 1), (9, 3, 0), (9, 3, 1), (9, 4, 0), (9, 4, 1), (15, 0, 0), (15, 0, 1), (15, 1, 0), (15, 1, 1), (15, 2, 0), (15, 2, 1), (15, 3, 0), (15, 3, 1), (15, 4, 0), (15, 4, 1), (21, 0, 0), (21, 0, 1), (21, 1, 0), (21, 1, 1), (21, 2, 0), (21, 2, 1), (21, 3, 0), (21, 3, 1), (21, 4, 0), (21, 4, 1), (35, 0, 0), (35, 0, 1), (35, 1, 0), (35, 1, 1), (35, 2, 0), (35, 2, 1), (35, 3, 0), (35, 3, 1), (35, 4, 0), (35, 4, 1), (45, 0, 0), (45, 0, 1), (45, 1, 0), (45, 1, 1), (45, 2, 0), (45, 2, 1), (45, 3, 0), (45, 3, 1), (45, 4, 0), (45, 4, 1), (63, 0, 0), (63, 0, 1), (63, 1, 0), (63, 1, 1), (63, 2, 0), (63, 2, 1), (63, 3, 0), (63, 3, 1), (63, 4, 0), (63, 4, 1), (105, 0, 0), (105, 0, 1), (105, 1, 0), (105, 1, 1), (105, 2, 0), (105, 2, 1), (105, 3, 0), (105, 3, 1), (105, 4, 0), (105, 4, 1), (315, 0, 0), (315, 0, 1), (315, 1, 0), (315, 1, 1), (315, 2, 0), (315, 2, 1), (315, 3, 0), (315, 3, 1), (315, 4, 0)]
private lemma T41_eq : T31_list.toFinset ∪ C41_list.toFinset = T41_list.toFinset := by decide +kernel
private lemma T41_dvd : ∀ t ∈ T41_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C41_dvd : ∀ t ∈ C41_list, t.1 ∣ 315 := by decide +kernel
private lemma C41_nod : C41_list.Nodup := by decide +kernel
private lemma C41_disj : ∀ t ∈ C41_list, t ∉ T31_list.toFinset := by decide +kernel
private lemma T41_ok : ∀ t ∈ T41_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 4 ∧ t.2.2 ≤ 1 ∧ t ≠ (315, 4, 1) := by decide +kernel
private def C12_list : List (ℕ × ℕ × ℕ) := [(1, 0, 2), (3, 0, 2), (5, 0, 2), (7, 0, 2), (9, 0, 2), (15, 0, 2), (21, 0, 2), (35, 0, 2), (45, 0, 2), (63, 0, 2), (105, 0, 2), (315, 1, 1), (315, 0, 2), (1, 1, 2), (3, 1, 2), (5, 1, 2), (7, 1, 2), (9, 1, 2), (15, 1, 2), (21, 1, 2), (35, 1, 2), (45, 1, 2), (63, 1, 2), (105, 1, 2)]
private def T12_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 1), (3, 1, 2), (5, 0, 0), (5, 0, 1), (5, 0, 2), (5, 1, 0), (5, 1, 1), (5, 1, 2), (7, 0, 0), (7, 0, 1), (7, 0, 2), (7, 1, 0), (7, 1, 1), (7, 1, 2), (9, 0, 0), (9, 0, 1), (9, 0, 2), (9, 1, 0), (9, 1, 1), (9, 1, 2), (15, 0, 0), (15, 0, 1), (15, 0, 2), (15, 1, 0), (15, 1, 1), (15, 1, 2), (21, 0, 0), (21, 0, 1), (21, 0, 2), (21, 1, 0), (21, 1, 1), (21, 1, 2), (35, 0, 0), (35, 0, 1), (35, 0, 2), (35, 1, 0), (35, 1, 1), (35, 1, 2), (45, 0, 0), (45, 0, 1), (45, 0, 2), (45, 1, 0), (45, 1, 1), (45, 1, 2), (63, 0, 0), (63, 0, 1), (63, 0, 2), (63, 1, 0), (63, 1, 1), (63, 1, 2), (105, 0, 0), (105, 0, 1), (105, 0, 2), (105, 1, 0), (105, 1, 1), (105, 1, 2), (315, 0, 0), (315, 0, 1), (315, 0, 2), (315, 1, 0), (315, 1, 1)]
private lemma T12_eq : T11_list.toFinset ∪ C12_list.toFinset = T12_list.toFinset := by decide +kernel
private lemma T12_dvd : ∀ t ∈ T12_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C12_dvd : ∀ t ∈ C12_list, t.1 ∣ 315 := by decide +kernel
private lemma C12_nod : C12_list.Nodup := by decide +kernel
private lemma C12_disj : ∀ t ∈ C12_list, t ∉ T11_list.toFinset := by decide +kernel
private lemma T12_ok : ∀ t ∈ T12_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 2 ∧ t ≠ (315, 1, 2) := by decide +kernel
private def C13_list : List (ℕ × ℕ × ℕ) := [(1, 0, 3), (3, 0, 3), (5, 0, 3), (7, 0, 3), (9, 0, 3), (15, 0, 3), (21, 0, 3), (35, 0, 3), (45, 0, 3), (63, 0, 3), (105, 0, 3), (315, 1, 2), (315, 0, 3), (1, 1, 3), (3, 1, 3), (5, 1, 3), (7, 1, 3), (9, 1, 3), (15, 1, 3), (21, 1, 3), (35, 1, 3), (45, 1, 3), (63, 1, 3), (105, 1, 3)]
private def T13_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (5, 0, 0), (5, 0, 1), (5, 0, 2), (5, 0, 3), (5, 1, 0), (5, 1, 1), (5, 1, 2), (5, 1, 3), (7, 0, 0), (7, 0, 1), (7, 0, 2), (7, 0, 3), (7, 1, 0), (7, 1, 1), (7, 1, 2), (7, 1, 3), (9, 0, 0), (9, 0, 1), (9, 0, 2), (9, 0, 3), (9, 1, 0), (9, 1, 1), (9, 1, 2), (9, 1, 3), (15, 0, 0), (15, 0, 1), (15, 0, 2), (15, 0, 3), (15, 1, 0), (15, 1, 1), (15, 1, 2), (15, 1, 3), (21, 0, 0), (21, 0, 1), (21, 0, 2), (21, 0, 3), (21, 1, 0), (21, 1, 1), (21, 1, 2), (21, 1, 3), (35, 0, 0), (35, 0, 1), (35, 0, 2), (35, 0, 3), (35, 1, 0), (35, 1, 1), (35, 1, 2), (35, 1, 3), (45, 0, 0), (45, 0, 1), (45, 0, 2), (45, 0, 3), (45, 1, 0), (45, 1, 1), (45, 1, 2), (45, 1, 3), (63, 0, 0), (63, 0, 1), (63, 0, 2), (63, 0, 3), (63, 1, 0), (63, 1, 1), (63, 1, 2), (63, 1, 3), (105, 0, 0), (105, 0, 1), (105, 0, 2), (105, 0, 3), (105, 1, 0), (105, 1, 1), (105, 1, 2), (105, 1, 3), (315, 0, 0), (315, 0, 1), (315, 0, 2), (315, 0, 3), (315, 1, 0), (315, 1, 1), (315, 1, 2)]
private lemma T13_eq : T12_list.toFinset ∪ C13_list.toFinset = T13_list.toFinset := by decide +kernel
private lemma T13_dvd : ∀ t ∈ T13_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C13_dvd : ∀ t ∈ C13_list, t.1 ∣ 315 := by decide +kernel
private lemma C13_nod : C13_list.Nodup := by decide +kernel
private lemma C13_disj : ∀ t ∈ C13_list, t ∉ T12_list.toFinset := by decide +kernel
private lemma T13_ok : ∀ t ∈ T13_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 3 ∧ t ≠ (315, 1, 3) := by decide +kernel
private def C14_list : List (ℕ × ℕ × ℕ) := [(1, 0, 4), (3, 0, 4), (5, 0, 4), (7, 0, 4), (9, 0, 4), (15, 0, 4), (21, 0, 4), (35, 0, 4), (45, 0, 4), (63, 0, 4), (105, 0, 4), (315, 1, 3), (315, 0, 4), (1, 1, 4), (3, 1, 4), (5, 1, 4), (7, 1, 4), (9, 1, 4), (15, 1, 4), (21, 1, 4), (35, 1, 4), (45, 1, 4), (63, 1, 4), (105, 1, 4)]
private def T14_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 0, 4), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 1, 4), (5, 0, 0), (5, 0, 1), (5, 0, 2), (5, 0, 3), (5, 0, 4), (5, 1, 0), (5, 1, 1), (5, 1, 2), (5, 1, 3), (5, 1, 4), (7, 0, 0), (7, 0, 1), (7, 0, 2), (7, 0, 3), (7, 0, 4), (7, 1, 0), (7, 1, 1), (7, 1, 2), (7, 1, 3), (7, 1, 4), (9, 0, 0), (9, 0, 1), (9, 0, 2), (9, 0, 3), (9, 0, 4), (9, 1, 0), (9, 1, 1), (9, 1, 2), (9, 1, 3), (9, 1, 4), (15, 0, 0), (15, 0, 1), (15, 0, 2), (15, 0, 3), (15, 0, 4), (15, 1, 0), (15, 1, 1), (15, 1, 2), (15, 1, 3), (15, 1, 4), (21, 0, 0), (21, 0, 1), (21, 0, 2), (21, 0, 3), (21, 0, 4), (21, 1, 0), (21, 1, 1), (21, 1, 2), (21, 1, 3), (21, 1, 4), (35, 0, 0), (35, 0, 1), (35, 0, 2), (35, 0, 3), (35, 0, 4), (35, 1, 0), (35, 1, 1), (35, 1, 2), (35, 1, 3), (35, 1, 4), (45, 0, 0), (45, 0, 1), (45, 0, 2), (45, 0, 3), (45, 0, 4), (45, 1, 0), (45, 1, 1), (45, 1, 2), (45, 1, 3), (45, 1, 4), (63, 0, 0), (63, 0, 1), (63, 0, 2), (63, 0, 3), (63, 0, 4), (63, 1, 0), (63, 1, 1), (63, 1, 2), (63, 1, 3), (63, 1, 4), (105, 0, 0), (105, 0, 1), (105, 0, 2), (105, 0, 3), (105, 0, 4), (105, 1, 0), (105, 1, 1), (105, 1, 2), (105, 1, 3), (105, 1, 4), (315, 0, 0), (315, 0, 1), (315, 0, 2), (315, 0, 3), (315, 0, 4), (315, 1, 0), (315, 1, 1), (315, 1, 2), (315, 1, 3)]
private lemma T14_eq : T13_list.toFinset ∪ C14_list.toFinset = T14_list.toFinset := by decide +kernel
private lemma T14_dvd : ∀ t ∈ T14_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C14_dvd : ∀ t ∈ C14_list, t.1 ∣ 315 := by decide +kernel
private lemma C14_nod : C14_list.Nodup := by decide +kernel
private lemma C14_disj : ∀ t ∈ C14_list, t ∉ T13_list.toFinset := by decide +kernel
private lemma T14_ok : ∀ t ∈ T14_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 4 ∧ t ≠ (315, 1, 4) := by decide +kernel
private def C22_list : List (ℕ × ℕ × ℕ) := [(1, 0, 2), (3, 0, 2), (5, 0, 2), (7, 0, 2), (9, 0, 2), (15, 0, 2), (21, 0, 2), (35, 0, 2), (45, 0, 2), (63, 0, 2), (105, 0, 2), (315, 0, 2), (1, 1, 2), (3, 1, 2), (5, 1, 2), (7, 1, 2), (9, 1, 2), (15, 1, 2), (21, 1, 2), (35, 1, 2), (45, 1, 2), (63, 1, 2), (105, 1, 2), (315, 2, 1), (315, 1, 2), (1, 2, 2), (3, 2, 2), (5, 2, 2), (7, 2, 2), (9, 2, 2), (15, 2, 2), (21, 2, 2), (35, 2, 2), (45, 2, 2), (63, 2, 2), (105, 2, 2)]
private def T22_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (5, 0, 0), (5, 0, 1), (5, 0, 2), (5, 1, 0), (5, 1, 1), (5, 1, 2), (5, 2, 0), (5, 2, 1), (5, 2, 2), (7, 0, 0), (7, 0, 1), (7, 0, 2), (7, 1, 0), (7, 1, 1), (7, 1, 2), (7, 2, 0), (7, 2, 1), (7, 2, 2), (9, 0, 0), (9, 0, 1), (9, 0, 2), (9, 1, 0), (9, 1, 1), (9, 1, 2), (9, 2, 0), (9, 2, 1), (9, 2, 2), (15, 0, 0), (15, 0, 1), (15, 0, 2), (15, 1, 0), (15, 1, 1), (15, 1, 2), (15, 2, 0), (15, 2, 1), (15, 2, 2), (21, 0, 0), (21, 0, 1), (21, 0, 2), (21, 1, 0), (21, 1, 1), (21, 1, 2), (21, 2, 0), (21, 2, 1), (21, 2, 2), (35, 0, 0), (35, 0, 1), (35, 0, 2), (35, 1, 0), (35, 1, 1), (35, 1, 2), (35, 2, 0), (35, 2, 1), (35, 2, 2), (45, 0, 0), (45, 0, 1), (45, 0, 2), (45, 1, 0), (45, 1, 1), (45, 1, 2), (45, 2, 0), (45, 2, 1), (45, 2, 2), (63, 0, 0), (63, 0, 1), (63, 0, 2), (63, 1, 0), (63, 1, 1), (63, 1, 2), (63, 2, 0), (63, 2, 1), (63, 2, 2), (105, 0, 0), (105, 0, 1), (105, 0, 2), (105, 1, 0), (105, 1, 1), (105, 1, 2), (105, 2, 0), (105, 2, 1), (105, 2, 2), (315, 0, 0), (315, 0, 1), (315, 0, 2), (315, 1, 0), (315, 1, 1), (315, 1, 2), (315, 2, 0), (315, 2, 1)]
private lemma T22_eq : T21_list.toFinset ∪ C22_list.toFinset = T22_list.toFinset := by decide +kernel
private lemma T22_dvd : ∀ t ∈ T22_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C22_dvd : ∀ t ∈ C22_list, t.1 ∣ 315 := by decide +kernel
private lemma C22_nod : C22_list.Nodup := by decide +kernel
private lemma C22_disj : ∀ t ∈ C22_list, t ∉ T21_list.toFinset := by decide +kernel
private lemma T22_ok : ∀ t ∈ T22_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 2 ∧ t.2.2 ≤ 2 ∧ t ≠ (315, 2, 2) := by decide +kernel
private def C23_list : List (ℕ × ℕ × ℕ) := [(1, 0, 3), (3, 0, 3), (5, 0, 3), (7, 0, 3), (9, 0, 3), (15, 0, 3), (21, 0, 3), (35, 0, 3), (45, 0, 3), (63, 0, 3), (105, 0, 3), (315, 0, 3), (1, 1, 3), (3, 1, 3), (5, 1, 3), (7, 1, 3), (9, 1, 3), (15, 1, 3), (21, 1, 3), (35, 1, 3), (45, 1, 3), (63, 1, 3), (105, 1, 3), (315, 2, 2), (315, 1, 3), (1, 2, 3), (3, 2, 3), (5, 2, 3), (7, 2, 3), (9, 2, 3), (15, 2, 3), (21, 2, 3), (35, 2, 3), (45, 2, 3), (63, 2, 3), (105, 2, 3)]
private def T23_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (5, 0, 0), (5, 0, 1), (5, 0, 2), (5, 0, 3), (5, 1, 0), (5, 1, 1), (5, 1, 2), (5, 1, 3), (5, 2, 0), (5, 2, 1), (5, 2, 2), (5, 2, 3), (7, 0, 0), (7, 0, 1), (7, 0, 2), (7, 0, 3), (7, 1, 0), (7, 1, 1), (7, 1, 2), (7, 1, 3), (7, 2, 0), (7, 2, 1), (7, 2, 2), (7, 2, 3), (9, 0, 0), (9, 0, 1), (9, 0, 2), (9, 0, 3), (9, 1, 0), (9, 1, 1), (9, 1, 2), (9, 1, 3), (9, 2, 0), (9, 2, 1), (9, 2, 2), (9, 2, 3), (15, 0, 0), (15, 0, 1), (15, 0, 2), (15, 0, 3), (15, 1, 0), (15, 1, 1), (15, 1, 2), (15, 1, 3), (15, 2, 0), (15, 2, 1), (15, 2, 2), (15, 2, 3), (21, 0, 0), (21, 0, 1), (21, 0, 2), (21, 0, 3), (21, 1, 0), (21, 1, 1), (21, 1, 2), (21, 1, 3), (21, 2, 0), (21, 2, 1), (21, 2, 2), (21, 2, 3), (35, 0, 0), (35, 0, 1), (35, 0, 2), (35, 0, 3), (35, 1, 0), (35, 1, 1), (35, 1, 2), (35, 1, 3), (35, 2, 0), (35, 2, 1), (35, 2, 2), (35, 2, 3), (45, 0, 0), (45, 0, 1), (45, 0, 2), (45, 0, 3), (45, 1, 0), (45, 1, 1), (45, 1, 2), (45, 1, 3), (45, 2, 0), (45, 2, 1), (45, 2, 2), (45, 2, 3), (63, 0, 0), (63, 0, 1), (63, 0, 2), (63, 0, 3), (63, 1, 0), (63, 1, 1), (63, 1, 2), (63, 1, 3), (63, 2, 0), (63, 2, 1), (63, 2, 2), (63, 2, 3), (105, 0, 0), (105, 0, 1), (105, 0, 2), (105, 0, 3), (105, 1, 0), (105, 1, 1), (105, 1, 2), (105, 1, 3), (105, 2, 0), (105, 2, 1), (105, 2, 2), (105, 2, 3), (315, 0, 0), (315, 0, 1), (315, 0, 2), (315, 0, 3), (315, 1, 0), (315, 1, 1), (315, 1, 2), (315, 1, 3), (315, 2, 0), (315, 2, 1), (315, 2, 2)]
private lemma T23_eq : T22_list.toFinset ∪ C23_list.toFinset = T23_list.toFinset := by decide +kernel
private lemma T23_dvd : ∀ t ∈ T23_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C23_dvd : ∀ t ∈ C23_list, t.1 ∣ 315 := by decide +kernel
private lemma C23_nod : C23_list.Nodup := by decide +kernel
private lemma C23_disj : ∀ t ∈ C23_list, t ∉ T22_list.toFinset := by decide +kernel
private lemma T23_ok : ∀ t ∈ T23_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 2 ∧ t.2.2 ≤ 3 ∧ t ≠ (315, 2, 3) := by decide +kernel
private def C32_list : List (ℕ × ℕ × ℕ) := [(1, 3, 0), (3, 3, 0), (5, 3, 0), (7, 3, 0), (9, 3, 0), (15, 3, 0), (21, 3, 0), (35, 3, 0), (45, 3, 0), (63, 3, 0), (105, 3, 0), (315, 3, 0), (1, 3, 1), (3, 3, 1), (5, 3, 1), (7, 3, 1), (9, 3, 1), (15, 3, 1), (21, 3, 1), (35, 3, 1), (45, 3, 1), (63, 3, 1), (105, 3, 1), (315, 3, 1), (315, 2, 2), (1, 3, 2), (3, 3, 2), (5, 3, 2), (7, 3, 2), (9, 3, 2), (15, 3, 2), (21, 3, 2), (35, 3, 2), (45, 3, 2), (63, 3, 2), (105, 3, 2)]
private def T32_list : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (5, 0, 0), (5, 0, 1), (5, 0, 2), (5, 1, 0), (5, 1, 1), (5, 1, 2), (5, 2, 0), (5, 2, 1), (5, 2, 2), (5, 3, 0), (5, 3, 1), (5, 3, 2), (7, 0, 0), (7, 0, 1), (7, 0, 2), (7, 1, 0), (7, 1, 1), (7, 1, 2), (7, 2, 0), (7, 2, 1), (7, 2, 2), (7, 3, 0), (7, 3, 1), (7, 3, 2), (9, 0, 0), (9, 0, 1), (9, 0, 2), (9, 1, 0), (9, 1, 1), (9, 1, 2), (9, 2, 0), (9, 2, 1), (9, 2, 2), (9, 3, 0), (9, 3, 1), (9, 3, 2), (15, 0, 0), (15, 0, 1), (15, 0, 2), (15, 1, 0), (15, 1, 1), (15, 1, 2), (15, 2, 0), (15, 2, 1), (15, 2, 2), (15, 3, 0), (15, 3, 1), (15, 3, 2), (21, 0, 0), (21, 0, 1), (21, 0, 2), (21, 1, 0), (21, 1, 1), (21, 1, 2), (21, 2, 0), (21, 2, 1), (21, 2, 2), (21, 3, 0), (21, 3, 1), (21, 3, 2), (35, 0, 0), (35, 0, 1), (35, 0, 2), (35, 1, 0), (35, 1, 1), (35, 1, 2), (35, 2, 0), (35, 2, 1), (35, 2, 2), (35, 3, 0), (35, 3, 1), (35, 3, 2), (45, 0, 0), (45, 0, 1), (45, 0, 2), (45, 1, 0), (45, 1, 1), (45, 1, 2), (45, 2, 0), (45, 2, 1), (45, 2, 2), (45, 3, 0), (45, 3, 1), (45, 3, 2), (63, 0, 0), (63, 0, 1), (63, 0, 2), (63, 1, 0), (63, 1, 1), (63, 1, 2), (63, 2, 0), (63, 2, 1), (63, 2, 2), (63, 3, 0), (63, 3, 1), (63, 3, 2), (105, 0, 0), (105, 0, 1), (105, 0, 2), (105, 1, 0), (105, 1, 1), (105, 1, 2), (105, 2, 0), (105, 2, 1), (105, 2, 2), (105, 3, 0), (105, 3, 1), (105, 3, 2), (315, 0, 0), (315, 0, 1), (315, 0, 2), (315, 1, 0), (315, 1, 1), (315, 1, 2), (315, 2, 0), (315, 2, 1), (315, 2, 2), (315, 3, 0), (315, 3, 1)]
private lemma T32_eq : T22_list.toFinset ∪ C32_list.toFinset = T32_list.toFinset := by decide +kernel
private lemma T32_dvd : ∀ t ∈ T32_list.toFinset, t.1 ∣ 315 := by decide +kernel
private lemma C32_dvd : ∀ t ∈ C32_list, t.1 ∣ 315 := by decide +kernel
private lemma C32_nod : C32_list.Nodup := by decide +kernel
private lemma C32_disj : ∀ t ∈ C32_list, t ∉ T22_list.toFinset := by decide +kernel
private lemma T32_ok : ∀ t ∈ T32_list.toFinset, t.1 ∣ 315 ∧ t.2.1 ≤ 3 ∧ t.2.2 ≤ 2 ∧ t ≠ (315, 3, 2) := by decide +kernel

private lemma S4_eq_T_init_image (p q : ℕ) :
    D0_list.toFinset ∪ {p, q, 3 * p, 3 * q} = T_init_list.toFinset.image (evalTriple p q) := by
  have h1 : T_init_list = D0_list.map (fun m => (m, 0, 0)) ++ [(1, 1, 0), (1, 0, 1), (3, 1, 0), (3, 0, 1)] := by decide +kernel
  rw [h1]; ext x; simp [evalTriple]


private lemma cov_T11 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T11_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 98577 * q) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T_init_list.toFinset.image (evalTriple 317 q)) 318 (1574 + 4 * q) := by rw [← S4_eq_T_init_image]; have h := cov_S4_sym hp (p := 317) (q := q) (by decide) (by decide) (by omega) (by omega); exact cov_mono h (le_refl 318) (by ring_nf; omega)
  have hstep : triplesStepOK 317 q 318 (1574 + 4 * q) C11_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C11_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ≤ 2503 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 6 * u ≤ 195763 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 10 * u ≤ 194407 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C11_list T_init_list.toFinset (1574 + 4 * q)
    T_init_dvd C11_dvd C11_nod C11_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 1)]) hstep
  have hend : triplesEnd 317 q (1574 + 4 * q) C11_list = 198114 + 98577 * q := by
    simp only [C11_list, triplesEnd, evalTriple]; ring
  rw [T11_eq, hend] at hraw
  exact hraw


private lemma cov_T21 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T21_list.toFinset.image (evalTriple 317 q)) 318 (62903250 + 31249533 * q) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T11_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 98577 * q) := cov_T11 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (198114 + 98577 * q) C21_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C21_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1278 * u ≤ 62469691 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2546 * u ≤ 62039839 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C21_list T11_list.toFinset (198114 + 98577 * q)
    T11_dvd C21_dvd C21_nod C21_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 1)]) hstep
  have hend : triplesEnd 317 q (198114 + 98577 * q) C21_list = 62903250 + 31249533 * q := by
    simp only [C21_list, triplesEnd, evalTriple]; ring
  rw [T21_eq, hend] at hraw
  exact hraw


private lemma cov_T31 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T31_list.toFinset.image (evalTriple 317 q)) 318 (19940431362 + 9906102585 * q) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T21_list.toFinset.image (evalTriple 317 q)) 318 (62903250 + 31249533 * q) := cov_T21 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (62903250 + 31249533 * q) C31_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C31_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 404502 * u ≤ 19803304867 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 806458 * u ≤ 19667041783 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C31_list T21_list.toFinset (62903250 + 31249533 * q)
    T21_dvd C31_dvd C31_nod C31_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 1)]) hstep
  have hend : triplesEnd 317 q (62903250 + 31249533 * q) C31_list = 19940431362 + 9906102585 * q := by
    simp only [C31_list, triplesEnd, evalTriple]; ring
  rw [T31_eq, hend] at hraw
  exact hraw


private lemma cov_T41 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T41_list.toFinset.image (evalTriple 317 q)) 318 (6321116842866 + 3140234520069 * q) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T31_list.toFinset.image (evalTriple 317 q)) 318 (19940431362 + 9906102585 * q) := cov_T31 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (19940431362 + 9906102585 * q) C41_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C41_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 128226510 * u ≤ 6277648055659 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 255646562 * u ≤ 6234452658031 := by omega
      rw [hqeq]; zify; ring_nf; linarith
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C41_list T31_list.toFinset (19940431362 + 9906102585 * q)
    T31_dvd C41_dvd C41_nod C41_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 1)]) hstep
  have hend : triplesEnd 317 q (19940431362 + 9906102585 * q) C41_list = 6321116842866 + 3140234520069 * q := by
    simp only [C41_list, triplesEnd, evalTriple]; ring
  rw [T41_eq, hend] at hraw
  exact hraw


private lemma cov_T12 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T12_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 198432 * q + 98577 * q ^ 2) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T11_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 98577 * q) := cov_T11 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (198114 + 98577 * q) C12_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C12_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 2 ≤ 97899 * u ^ 1 := by
        calc 1 * u ^ 2 = (1 * u) * u ^ 1 := by ring
          _ ≤ 97899 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2 * u ^ 2 ≤ 97221 * u ^ 1 := by
        calc 2 * u ^ 2 = (2 * u) * u ^ 1 := by ring
          _ ≤ 97221 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 2 ≤ 97899 * u ^ 1 := by
        calc 1 * u ^ 2 = (1 * u) * u ^ 1 := by ring
          _ ≤ 97899 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 6 * u ^ 2 ≤ 194364 * u ^ 1 := by
        calc 6 * u ^ 2 = (6 * u) * u ^ 1 := by ring
          _ ≤ 194364 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 10 * u ^ 2 ≤ 191652 * u ^ 1 := by
        calc 10 * u ^ 2 = (10 * u) * u ^ 1 := by ring
          _ ≤ 191652 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C12_list T11_list.toFinset (198114 + 98577 * q)
    T11_dvd C12_dvd C12_nod C12_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 2)]) hstep
  have hend : triplesEnd 317 q (198114 + 98577 * q) C12_list = 198114 + 198432 * q + 98577 * q ^ 2 := by
    simp only [C12_list, triplesEnd, evalTriple]; ring
  rw [T12_eq, hend] at hraw
  exact hraw


private lemma cov_T13 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T13_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 198432 * q + 198432 * q ^ 2 + 98577 * q ^ 3) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T12_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 198432 * q + 98577 * q ^ 2) := cov_T12 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (198114 + 198432 * q + 98577 * q ^ 2) C13_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C13_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 3 ≤ 97560 * u ^ 2 := by
        calc 1 * u ^ 3 = (1 * u) * u ^ 2 := by ring
          _ ≤ 97560 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2 * u ^ 3 ≤ 96543 * u ^ 2 := by
        calc 2 * u ^ 3 = (2 * u) * u ^ 2 := by ring
          _ ≤ 96543 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 3 ≤ 97560 * u ^ 2 := by
        calc 1 * u ^ 3 = (1 * u) * u ^ 2 := by ring
          _ ≤ 97560 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 6 * u ^ 3 ≤ 192330 * u ^ 2 := by
        calc 6 * u ^ 3 = (6 * u) * u ^ 2 := by ring
          _ ≤ 192330 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 10 * u ^ 3 ≤ 188262 * u ^ 2 := by
        calc 10 * u ^ 3 = (10 * u) * u ^ 2 := by ring
          _ ≤ 188262 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C13_list T12_list.toFinset (198114 + 198432 * q + 98577 * q ^ 2)
    T12_dvd C13_dvd C13_nod C13_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 3)]) hstep
  have hend : triplesEnd 317 q (198114 + 198432 * q + 98577 * q ^ 2) C13_list = 198114 + 198432 * q + 198432 * q ^ 2 + 98577 * q ^ 3 := by
    simp only [C13_list, triplesEnd, evalTriple]; ring
  rw [T13_eq, hend] at hraw
  exact hraw


private lemma cov_T14 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T14_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 198432 * q + 198432 * q ^ 2 + 198432 * q ^ 3 + 98577 * q ^ 4) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T13_list.toFinset.image (evalTriple 317 q)) 318 (198114 + 198432 * q + 198432 * q ^ 2 + 98577 * q ^ 3) := cov_T13 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (198114 + 198432 * q + 198432 * q ^ 2 + 98577 * q ^ 3) C14_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C14_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 4 ≤ 97221 * u ^ 3 := by
        calc 1 * u ^ 4 = (1 * u) * u ^ 3 := by ring
          _ ≤ 97221 * u ^ 3 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 3]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2 * u ^ 4 ≤ 95865 * u ^ 3 := by
        calc 2 * u ^ 4 = (2 * u) * u ^ 3 := by ring
          _ ≤ 95865 * u ^ 3 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 3]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 4 ≤ 97221 * u ^ 3 := by
        calc 1 * u ^ 4 = (1 * u) * u ^ 3 := by ring
          _ ≤ 97221 * u ^ 3 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 3]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 6 * u ^ 4 ≤ 190296 * u ^ 3 := by
        calc 6 * u ^ 4 = (6 * u) * u ^ 3 := by ring
          _ ≤ 190296 * u ^ 3 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 3]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 10 * u ^ 4 ≤ 184872 * u ^ 3 := by
        calc 10 * u ^ 4 = (10 * u) * u ^ 3 := by ring
          _ ≤ 184872 * u ^ 3 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 3]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C14_list T13_list.toFinset (198114 + 198432 * q + 198432 * q ^ 2 + 98577 * q ^ 3)
    T13_dvd C14_dvd C14_nod C14_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 4)]) hstep
  have hend : triplesEnd 317 q (198114 + 198432 * q + 198432 * q ^ 2 + 98577 * q ^ 3) C14_list = 198114 + 198432 * q + 198432 * q ^ 2 + 198432 * q ^ 3 + 98577 * q ^ 4 := by
    simp only [C14_list, triplesEnd, evalTriple]; ring
  rw [T14_eq, hend] at hraw
  exact hraw


private lemma cov_T22 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T22_list.toFinset.image (evalTriple 317 q)) 318 (62903250 + 62903568 * q + 31249533 * q ^ 2) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T21_list.toFinset.image (evalTriple 317 q)) 318 (62903250 + 31249533 * q) := cov_T21 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (62903250 + 31249533 * q) C22_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C22_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 2 ≤ 31248855 * u ^ 1 := by
        calc 1 * u ^ 2 = (1 * u) * u ^ 1 := by ring
          _ ≤ 31248855 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2 * u ^ 2 ≤ 31248177 * u ^ 1 := by
        calc 2 * u ^ 2 = (2 * u) * u ^ 1 := by ring
          _ ≤ 31248177 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 2 ≤ 31248855 * u ^ 1 := by
        calc 1 * u ^ 2 = (1 * u) * u ^ 1 := by ring
          _ ≤ 31248855 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 6 * u ^ 2 ≤ 31245465 * u ^ 1 := by
        calc 6 * u ^ 2 = (6 * u) * u ^ 1 := by ring
          _ ≤ 31245465 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 10 * u ^ 2 ≤ 31242753 * u ^ 1 := by
        calc 10 * u ^ 2 = (10 * u) * u ^ 1 := by ring
          _ ≤ 31242753 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1278 * u ^ 2 ≤ 62037084 * u ^ 1 := by
        calc 1278 * u ^ 2 = (1278 * u) * u ^ 1 := by ring
          _ ≤ 62037084 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2546 * u ^ 2 ≤ 61177380 * u ^ 1 := by
        calc 2546 * u ^ 2 = (2546 * u) * u ^ 1 := by ring
          _ ≤ 61177380 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C22_list T21_list.toFinset (62903250 + 31249533 * q)
    T21_dvd C22_dvd C22_nod C22_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 2)]) hstep
  have hend : triplesEnd 317 q (62903250 + 31249533 * q) C22_list = 62903250 + 62903568 * q + 31249533 * q ^ 2 := by
    simp only [C22_list, triplesEnd, evalTriple]; ring
  rw [T22_eq, hend] at hraw
  exact hraw


private lemma cov_T23 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T23_list.toFinset.image (evalTriple 317 q)) 318 (62903250 + 62903568 * q + 62903568 * q ^ 2 + 31249533 * q ^ 3) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T22_list.toFinset.image (evalTriple 317 q)) 318 (62903250 + 62903568 * q + 31249533 * q ^ 2) := cov_T22 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (62903250 + 62903568 * q + 31249533 * q ^ 2) C23_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C23_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 3 ≤ 31248516 * u ^ 2 := by
        calc 1 * u ^ 3 = (1 * u) * u ^ 2 := by ring
          _ ≤ 31248516 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2 * u ^ 3 ≤ 31247499 * u ^ 2 := by
        calc 2 * u ^ 3 = (2 * u) * u ^ 2 := by ring
          _ ≤ 31247499 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1 * u ^ 3 ≤ 31248516 * u ^ 2 := by
        calc 1 * u ^ 3 = (1 * u) * u ^ 2 := by ring
          _ ≤ 31248516 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 6 * u ^ 3 ≤ 31243431 * u ^ 2 := by
        calc 6 * u ^ 3 = (6 * u) * u ^ 2 := by ring
          _ ≤ 31243431 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 10 * u ^ 3 ≤ 31239363 * u ^ 2 := by
        calc 10 * u ^ 3 = (10 * u) * u ^ 2 := by ring
          _ ≤ 31239363 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 1278 * u ^ 3 ≤ 61603842 * u ^ 2 := by
        calc 1278 * u ^ 3 = (1278 * u) * u ^ 2 := by ring
          _ ≤ 61603842 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 2546 * u ^ 3 ≤ 60314286 * u ^ 2 := by
        calc 2546 * u ^ 3 = (2546 * u) * u ^ 2 := by ring
          _ ≤ 60314286 * u ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 2]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C23_list T22_list.toFinset (62903250 + 62903568 * q + 31249533 * q ^ 2)
    T22_dvd C23_dvd C23_nod C23_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 3)]) hstep
  have hend : triplesEnd 317 q (62903250 + 62903568 * q + 31249533 * q ^ 2) C23_list = 62903250 + 62903568 * q + 62903568 * q ^ 2 + 31249533 * q ^ 3 := by
    simp only [C23_list, triplesEnd, evalTriple]; ring
  rw [T23_eq, hend] at hraw
  exact hraw


private lemma cov_T32 {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466) :
    Covered (T32_list.toFinset.image (evalTriple 317 q)) 318 (19940431362 + 19940431680 * q + 9906102585 * q ^ 2) := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hprev : Covered (T22_list.toFinset.image (evalTriple 317 q)) 318 (62903250 + 62903568 * q + 31249533 * q ^ 2) := cov_T22 hq hq_lo hq_hi
  have hstep : triplesStepOK 317 q 318 (62903250 + 62903568 * q + 31249533 * q ^ 2) C32_list := by
    let u := q - 339
    have hu : u ≤ 130 := by omega
    simp only [C32_list, triplesStepOK, evalTriple, pow_zero, pow_one, mul_one, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 404502 * u ^ 2 ≤ 19666179324 * u ^ 1 := by
        calc 404502 * u ^ 2 = (404502 * u) * u ^ 1 := by ring
          _ ≤ 19666179324 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      have hle_top : 806458 * u ^ 2 ≤ 19393653156 * u ^ 1 := by
        calc 806458 * u ^ 2 = (806458 * u) * u ^ 1 := by ring
          _ ≤ 19393653156 * u ^ 1 := Nat.mul_le_mul_right _ (by omega)
      rw [hqeq]; zify at hle_top ⊢; ring_nf at hle_top ⊢; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑u by omega) 1]
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
    · have hqeq : q = 339 + u := by omega
      rw [hqeq]; ring_nf; omega
  have hraw := cov_triples_chain hp hq (by omega) (by decide) (by omega) C32_list T22_list.toFinset (62903250 + 62903568 * q + 31249533 * q ^ 2)
    T22_dvd C32_dvd C32_nod C32_disj hprev (by nlinarith [Nat.pow_pos hq.pos (n := 2)]) hstep
  have hend : triplesEnd 317 q (62903250 + 62903568 * q + 31249533 * q ^ 2) C32_list = 19940431362 + 19940431680 * q + 9906102585 * q ^ 2 := by
    simp only [C32_list, triplesEnd, evalTriple]; ring
  rw [T32_eq, hend] at hraw
  exact hraw


private lemma cov_315_pq_all {q : ℕ} (hq : q.Prime) (hq_lo : 339 ≤ q) (hq_hi : q ≤ 466)
    (e f : ℕ) (he1 : 1 ≤ e) (he4 : e ≤ 4) (hf1 : 1 ≤ f) (hf4 : f ≤ 4)
    (hub : 315 * 317 ^ e * q ^ f * (341 * 343) < 10 ^ 21) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 315 * 317 ^ e * q ^ f ∧ x < 315 * 317 ^ e * q ^ f) ∧
      ∃ hi : ℕ, Covered P 630 hi ∧ 9 * (315 * 317 ^ e * q ^ f) ≤ 10 * hi ∧ hi < 315 * 317 ^ e * q ^ f ∧
      624 * sigmaPE 317 e * sigmaPE q f ≤ 315 * 317 ^ e * q ^ f + hi + 750 := by
  have hp : (317 : ℕ).Prime := by norm_num
  suffices h : ∃ P : Finset ℕ, (∀ x ∈ P, x ∣ 315 * 317 ^ e * q ^ f ∧ x < 315 * 317 ^ e * q ^ f) ∧
      ∃ hi : ℕ, Covered P 318 hi ∧ 9 * (315 * 317 ^ e * q ^ f) ≤ 10 * hi ∧ hi < 315 * 317 ^ e * q ^ f ∧
      624 * sigmaPE 317 e * sigmaPE q f ≤ 315 * 317 ^ e * q ^ f + hi + 750 by
    obtain ⟨P, hP, hi, hc, hr, hl, hs⟩ := h
    exact ⟨P, hP, hi, cov_mono hc (by decide) (le_refl hi), hr, hl, hs⟩
  interval_cases e <;> interval_cases f
  · refine ⟨T11_list.toFinset.image (evalTriple 317 q), ?_, 198114 + 98577 * q, cov_T11 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T11_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 1 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 1
        · have hap : 317 ^ a < 317 ^ 1 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 1))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 1 := by omega
          subst hae
          have hblt : b < 1 := by
            by_contra hb2
            have : b = 1 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
  · refine ⟨T12_list.toFinset.image (evalTriple 317 q), ?_, 198114 + 198432 * q + 98577 * q ^ 2, cov_T12 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T12_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 1 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 2 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 1
        · have hap : 317 ^ a < 317 ^ 1 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 2))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 1 := by omega
          subst hae
          have hblt : b < 2 := by
            by_contra hb2
            have : b = 2 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
  · refine ⟨T13_list.toFinset.image (evalTriple 317 q), ?_, 198114 + 198432 * q + 198432 * q ^ 2 + 98577 * q ^ 3, cov_T13 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T13_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 1 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 3 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 1
        · have hap : 317 ^ a < 317 ^ 1 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 3))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 1 := by omega
          subst hae
          have hblt : b < 3 := by
            by_contra hb2
            have : b = 3 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 3]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 3]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 3]
  · refine ⟨T14_list.toFinset.image (evalTriple 317 q), ?_, 198114 + 198432 * q + 198432 * q ^ 2 + 198432 * q ^ 3 + 98577 * q ^ 4, cov_T14 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T14_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 1 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 4 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 1
        · have hap : 317 ^ a < 317 ^ 1 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 4))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 1 := by omega
          subst hae
          have hblt : b < 4 := by
            by_contra hb2
            have : b = 4 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 4]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 4]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 4]
  · refine ⟨T21_list.toFinset.image (evalTriple 317 q), ?_, 62903250 + 31249533 * q, cov_T21 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T21_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 2 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 2
        · have hap : 317 ^ a < 317 ^ 2 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 1))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 2 := by omega
          subst hae
          have hblt : b < 1 := by
            by_contra hb2
            have : b = 1 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
  · refine ⟨T22_list.toFinset.image (evalTriple 317 q), ?_, 62903250 + 62903568 * q + 31249533 * q ^ 2, cov_T22 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T22_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 2 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 2 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 2
        · have hap : 317 ^ a < 317 ^ 2 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 2))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 2 := by omega
          subst hae
          have hblt : b < 2 := by
            by_contra hb2
            have : b = 2 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
  · refine ⟨T23_list.toFinset.image (evalTriple 317 q), ?_, 62903250 + 62903568 * q + 62903568 * q ^ 2 + 31249533 * q ^ 3, cov_T23 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T23_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 2 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 3 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 2
        · have hap : 317 ^ a < 317 ^ 2 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 3))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 2 := by omega
          subst hae
          have hblt : b < 3 := by
            by_contra hb2
            have : b = 3 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 3]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 3]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 3]
  · exfalso
    have hqpow : 339 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq_lo 4
    have hge : 10 ^ 21 ≤ 315 * 317 ^ 2 * 339 ^ 4 * (341 * 343) := by norm_num
    have hle := Nat.mul_le_mul_right (341 * 343) (Nat.mul_le_mul_left (315 * 317 ^ 2) hqpow)
    omega
  · refine ⟨T31_list.toFinset.image (evalTriple 317 q), ?_, 19940431362 + 9906102585 * q, cov_T31 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T31_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 3 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 3
        · have hap : 317 ^ a < 317 ^ 3 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 1))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 3 := by omega
          subst hae
          have hblt : b < 1 := by
            by_contra hb2
            have : b = 1 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
  · refine ⟨T32_list.toFinset.image (evalTriple 317 q), ?_, 19940431362 + 19940431680 * q + 9906102585 * q ^ 2, cov_T32 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T32_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 3 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 2 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 3
        · have hap : 317 ^ a < 317 ^ 3 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 2))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 3 := by omega
          subst hae
          have hblt : b < 2 := by
            by_contra hb2
            have : b = 2 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 2]
  · exfalso
    have hqpow : 339 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq_lo 3
    have hge : 10 ^ 21 ≤ 315 * 317 ^ 3 * 339 ^ 3 * (341 * 343) := by norm_num
    have hle := Nat.mul_le_mul_right (341 * 343) (Nat.mul_le_mul_left (315 * 317 ^ 3) hqpow)
    omega
  · exfalso
    have hqpow : 339 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq_lo 4
    have hge : 10 ^ 21 ≤ 315 * 317 ^ 3 * 339 ^ 4 * (341 * 343) := by norm_num
    have hle := Nat.mul_le_mul_right (341 * 343) (Nat.mul_le_mul_left (315 * 317 ^ 3) hqpow)
    omega
  · refine ⟨T41_list.toFinset.image (evalTriple 317 q), ?_, 6321116842866 + 3140234520069 * q, cov_T41 hq hq_lo hq_hi, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨m, a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      have hok := T41_ok (m, a, b) hmem
      dsimp only at hok; dsimp [evalTriple]
      refine ⟨mul_dvd_mul (mul_dvd_mul hok.1 (Nat.pow_dvd_pow 317 hok.2.1)) (Nat.pow_dvd_pow q hok.2.2.1), ?_⟩
      have ha_le : 317 ^ a ≤ 317 ^ 4 := Nat.pow_le_pow_right hp.pos hok.2.1
      have hb_le : q ^ b ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hok.2.2.1
      by_cases h1 : m < 315
      · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m ha_le) hb_le)
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity))
      · have hme : m = 315 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hok.1) (by omega)
        subst hme
        by_cases h2 : a < 4
        · have hap : 317 ^ a < 317 ^ 4 := Nat.pow_lt_pow_right hp.one_lt h2
          have hlt1 := Nat.mul_lt_mul_of_pos_left hap (by decide : 0 < 315)
          have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos (n := 1))
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) hlt2
        · have hae : a = 4 := by omega
          subst hae
          have hblt : b < 1 := by
            by_contra hb2
            have : b = 1 := by omega
            subst this
            exact hok.2.2.2 rfl
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hblt) (by positivity)
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
    · dsimp [sigmaPE]; have : 339 ≤ q := hq_lo; zify; ring_nf; nlinarith [pow_nonneg (show (0 : ℤ) ≤ ↑q by omega) 1]
  · exfalso
    have hqpow : 339 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_lo 2
    have hge : 10 ^ 21 ≤ 315 * 317 ^ 4 * 339 ^ 2 * (341 * 343) := by norm_num
    have hle := Nat.mul_le_mul_right (341 * 343) (Nat.mul_le_mul_left (315 * 317 ^ 4) hqpow)
    omega
  · exfalso
    have hqpow : 339 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq_lo 3
    have hge : 10 ^ 21 ≤ 315 * 317 ^ 4 * 339 ^ 3 * (341 * 343) := by norm_num
    have hle := Nat.mul_le_mul_right (341 * 343) (Nat.mul_le_mul_left (315 * 317 ^ 4) hqpow)
    omega
  · exfalso
    have hqpow : 339 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq_lo 4
    have hge : 10 ^ 21 ≤ 315 * 317 ^ 4 * 339 ^ 4 * (341 * 343) := by norm_num
    have hle := Nat.mul_le_mul_right (341 * 343) (Nat.mul_le_mul_left (315 * 317 ^ 4) hqpow)
    omega

private lemma close_315_317 (ep q1 f1 q2 f2 q3 f3 : ℕ)
    (hep : 1 ≤ ep) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 339 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hbound : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hweird : (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) :
    False := by
  have hp : (317 : ℕ).Prime := by norm_num
  have hq10 := hq1.pos; have hq20 := hq2.pos; have hq30 := hq3.pos
  set B1 := 315 * 317 ^ ep * q1 ^ f1
  set B2 := B1 * q2 ^ f2
  set n := B2 * q3 ^ f3
  have hn_eq : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 = n := by dsimp [n, B2, B1]
  rw [hn_eq] at hbound hweird hdef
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
  have hB2_def : B2.Deficient := hdef B2 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow (by omega) hq3.one_lt)⟩)
  have hsB1 : ∑ d ∈ B1.divisors, d = 624 * sigmaPE 317 ep * sigmaPE q1 f1 := by
    dsimp [B1]
    have cp : (315 : ℕ).Coprime (317 ^ ep) := (hcop_315 317 hp (by decide)).symm.pow_right ep
    have cq1 : (315 * 317 ^ ep).Coprime (q1 ^ f1) :=
      (Nat.Coprime.mul_left (hcop_315 q1 hq1 (by omega)).symm (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep)).pow_right f1
    rw [sum_divisors_mul_coprime cq1, sum_divisors_mul_coprime cp,
        (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
        sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
  have hs_n : ∑ d ∈ n.divisors, d = 624 * sigmaPE 317 ep * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 := by
    dsimp [n, B2]
    rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3),
        sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2),
        hsB1, sum_divisors_prime_pow_eq_sigmaPE hq2 f2, sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  have hq1_347 : 347 ≤ q1 := by
    by_contra hlt
    interval_cases q1 <;> first | omega | (exact absurd hq1 (by norm_num))
  have hq1_ub : q1 ≤ 466 := by
    by_contra hnot
    have hq1g : 467 ≤ q1 := by omega
    have hq2g : 469 ≤ q2 := by omega
    have hq3g : 471 ≤ q3 := by omega
    have hm_ineq : ∀ a b : ℕ, 2 ≤ a → a ≤ b → b * (a - 1) ≤ a * (b - 1) := fun a b ha hab => by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]; nlinarith
    have hprod_lt : (317 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * ∑ d ∈ n.divisors, d <
        624 * 317 * q1 * q2 * q3 * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      rw [hs_n]
      have h1 := sigmaPE_mul_pred_lt (p := 317) (e := ep) (by decide)
      have h2 := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
      have h3 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
      have h4 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
      have hfin := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) (by decide : 0 < 624)
      calc _ = 624 * (((317 - 1) * sigmaPE 317 ep) * ((q1 - 1) * sigmaPE q1 f1) * ((q2 - 1) * sigmaPE q2 f2) * ((q3 - 1) * sigmaPE q3 f3)) := by ring
        _ < 624 * ((317 * 317 ^ ep) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) * (q3 * q3 ^ f3)) := hfin
        _ = _ := by ring
    have hprod_ge : (317 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (2 * 315) * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) <
        624 * 317 * q1 * q2 * q3 * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      have : 2 * n = 2 * 315 * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by dsimp [n, B2, B1]; ring
      rw [mul_assoc]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (this ▸ hsig_gt.le)) hprod_lt
    have hcancel := Nat.lt_of_mul_lt_mul_right hprod_ge
    have hc1 := hm_ineq 467 q1 (by omega) hq1g
    have hc2 := hm_ineq 469 q2 (by omega) hq2g
    have hc3 := hm_ineq 471 q3 (by omega) hq3g
    have hq_mono : q1 * q2 * q3 * (466 * 468 * 470) ≤
        467 * 469 * 471 * ((q1 - 1) * (q2 - 1) * (q3 - 1)) := by
      calc _ = (q1 * 466) * (q2 * 468) * (q3 * 470) := by ring
        _ ≤ (467 * (q1 - 1)) * (469 * (q2 - 1)) * (471 * (q3 - 1)) := Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hc3
        _ = _ := by ring
    have hconst : 624 * 317 * (467 * 469 * 471) ≤ 2 * 315 * (317 - 1) * (466 * 468 * 470) := by norm_num
    have hbad1 := Nat.mul_lt_mul_of_pos_right hcancel (by norm_num : 0 < 466 * 468 * 470)
    have hbad2 : 2 * 315 * (317 - 1) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) * (466 * 468 * 470) <
        624 * 317 * (467 * 469 * 471) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) := by
      have hmid : 2 * 315 * (317 - 1) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) * (466 * 468 * 470) <
          624 * 317 * (q1 * q2 * q3 * (466 * 468 * 470)) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hbad1
      exact lt_of_lt_of_le hmid (by simpa only [mul_assoc] using Nat.mul_le_mul_left (624 * 317) hq_mono)
    have hbad3 := Nat.mul_le_mul_right ((q1 - 1) * (q2 - 1) * (q3 - 1)) hconst
    exact not_lt_of_ge (by
      calc 624 * 317 * (467 * 469 * 471) * ((q1 - 1) * (q2 - 1) * (q3 - 1))
          ≤ 2 * 315 * (317 - 1) * (466 * 468 * 470) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) := hbad3
        _ = 2 * 315 * (317 - 1) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) * (466 * 468 * 470) := by ring) hbad2
  have hub1 : B1 * (341 * 343) < 10 ^ 21 := by
    have hq2g : 341 ≤ q2 := by omega
    have hq3g : 343 ≤ q3 := by omega
    have hle : B1 * (341 * 343) ≤ n := by
      dsimp [n, B2]
      calc B1 * (341 * 343) ≤ B1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left B1 (Nat.mul_le_mul (le_trans hq2g (Nat.le_self_pow (by omega : f2 ≠ 0) q2)) (le_trans hq3g (Nat.le_self_pow (by omega : f3 ≠ 0) q3)))
        _ = B1 * q2 ^ f2 * q3 ^ f3 := by ring
    exact lt_of_le_of_lt hle hbound
  have hep_le4 : ep ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ ep := by omega
    have hge : 10 ^ 21 ≤ 315 * 317 ^ 5 * 339 * (341 * 343) := by norm_num
    have hle : 315 * 317 ^ 5 * 339 * (341 * 343) ≤ B1 * (341 * 343) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hp.pos h5)) (le_trans hq1_lo (Nat.le_self_pow (by omega : f1 ≠ 0) q1)))
    exact not_lt_of_ge (le_trans hge hle) hub1
  have hf1_le4 : f1 ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ f1 := by omega
    have hge : 10 ^ 21 ≤ 315 * 317 * 339 ^ 5 * (341 * 343) := by norm_num
    have hle : 315 * 317 * 339 ^ 5 * (341 * 343) ≤ B1 * (341 * 343) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.le_self_pow (by omega : ep ≠ 0) 317)) (le_trans (Nat.pow_le_pow_left hq1_lo 5) (Nat.pow_le_pow_right hq10 h5)))
    exact not_lt_of_ge (le_trans hge hle) hub1
  have h12_sig_315 : 12 ∣ ∑ d ∈ (315 : ℕ).divisors, d := by decide
  have h12_sig_B2 : 12 ∣ ∑ d ∈ B2.divisors, d := by
    have hc : (315 : ℕ).Coprime (317 ^ ep * q1 ^ f1 * q2 ^ f2) :=
      (((hcop_315 317 hp (by decide)).pow_left ep).mul_left ((hcop_315 q1 hq1 (by omega)).pow_left f1) |>.mul_left ((hcop_315 q2 hq2 (by omega)).pow_left f2)).symm
    have heq : B2 = 315 * (317 ^ ep * q1 ^ f1 * q2 ^ f2) := by dsimp [B2, B1]; ring
    rw [heq, sum_divisors_mul_coprime hc]; exact dvd_mul_of_dvd_left h12_sig_315 _
  have h12_sig_n : 12 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3)]; exact dvd_mul_of_dvd_left h12_sig_B2 _
  have h3_dvd_B1 : 3 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _
  have h3_dvd_B2 : 3 ∣ B2 := h3_dvd_B1.trans (dvd_mul_right B1 _)
  have h315_dvd_B1 : 315 ∣ B1 := by dsimp [B1]; exact dvd_mul_of_dvd_left (dvd_mul_right 315 _) _
  have h315_dvd_B2 : 315 ∣ B2 := h315_dvd_B1.trans (dvd_mul_right B1 _)
  have hodd_B2 : Odd B2 := by
    dsimp [B2, B1]
    exact ((((by decide : Odd 315).mul ((by decide : Odd 317).pow)).mul ((hq1.odd_of_ne_two (by omega)).pow)).mul ((hq2.odd_of_ne_two (by omega)).pow))
  have hodd_n : Odd n := hodd_B2.mul ((hq3.odd_of_ne_two (by omega)).pow)
  have he_mod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
    have h12 : (∑ d ∈ n.divisors, d) % 12 = 0 := Nat.mod_eq_zero_of_dvd h12_sig_n
    have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3_dvd_B2.trans (dvd_mul_right B2 _))
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    omega
  have hB1_big : 34649685 ≤ B1 := by
    dsimp [B1]
    calc 34649685 = 315 * (317 * 347) := by norm_num
      _ ≤ 315 * (317 ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 315 (Nat.mul_le_mul (Nat.le_self_pow (by omega : ep ≠ 0) 317) (le_trans hq1_347 (Nat.le_self_pow (by omega : f1 ≠ 0) q1)))
      _ = 315 * 317 ^ ep * q1 ^ f1 := by ring
  obtain ⟨P1, hP1, hi1, hc1, hratio1, hhi1_lt, hslack1'⟩ := cov_315_pq_all hq1 hq1_lo hq1_ub ep f1 hep hep_le4 hf1 hf1_le4 hub1
  have hslack1 : ∑ d ∈ B1.divisors, d ≤ B1 + hi1 + 750 := by rw [hsB1]; exact hslack1'
  have hq2_ub : q2 ≤ 567 := by
    by_contra hnot
    have hq2g : 568 ≤ q2 := by omega
    have hq3g : 570 ≤ q3 := by omega
    have hm_ineq : ∀ a b : ℕ, 2 ≤ a → a ≤ b → b * (a - 1) ≤ a * (b - 1) := fun a b ha hab => by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]; nlinarith
    have hprod_lt : (317 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * ∑ d ∈ n.divisors, d <
        624 * 317 * q1 * q2 * q3 * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      rw [hs_n]
      have h1 := sigmaPE_mul_pred_lt (p := 317) (e := ep) (by decide)
      have h2 := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
      have h3 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
      have h4 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
      have hfin := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) (by decide : 0 < 624)
      calc _ = 624 * (((317 - 1) * sigmaPE 317 ep) * ((q1 - 1) * sigmaPE q1 f1) * ((q2 - 1) * sigmaPE q2 f2) * ((q3 - 1) * sigmaPE q3 f3)) := by ring
        _ < 624 * ((317 * 317 ^ ep) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) * (q3 * q3 ^ f3)) := hfin
        _ = _ := by ring
    have hprod_ge : (317 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (2 * 315) * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) <
        624 * 317 * q1 * q2 * q3 * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      have : 2 * n = 2 * 315 * (317 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by dsimp [n, B2, B1]; ring
      rw [mul_assoc]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (this ▸ hsig_gt.le)) hprod_lt
    have hcancel := Nat.lt_of_mul_lt_mul_right hprod_ge
    have hc1 := hm_ineq 347 q1 (by decide) hq1_347
    have hc2 := hm_ineq 568 q2 (by omega) hq2g
    have hc3 := hm_ineq 570 q3 (by omega) hq3g
    have hq_mono : q1 * q2 * q3 * (346 * 567 * 569) ≤
        347 * 568 * 570 * ((q1 - 1) * (q2 - 1) * (q3 - 1)) := by
      calc _ = (q1 * 346) * (q2 * 567) * (q3 * 569) := by ring
        _ ≤ (347 * (q1 - 1)) * (568 * (q2 - 1)) * (570 * (q3 - 1)) := Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hc3
        _ = _ := by ring
    have hconst : 624 * 317 * (347 * 568 * 570) ≤ 2 * 315 * (317 - 1) * (346 * 567 * 569) := by norm_num
    have hbad1 := Nat.mul_lt_mul_of_pos_right hcancel (by norm_num : 0 < 346 * 567 * 569)
    have hbad2 : 2 * 315 * (317 - 1) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) * (346 * 567 * 569) <
        624 * 317 * (347 * 568 * 570) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) := by
      have hmid : 2 * 315 * (317 - 1) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) * (346 * 567 * 569) <
          624 * 317 * (q1 * q2 * q3 * (346 * 567 * 569)) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hbad1
      exact lt_of_lt_of_le hmid (by simpa only [mul_assoc] using Nat.mul_le_mul_left (624 * 317) hq_mono)
    have hbad3 := Nat.mul_le_mul_right ((q1 - 1) * (q2 - 1) * (q3 - 1)) hconst
    exact not_lt_of_ge (by
      calc 624 * 317 * (347 * 568 * 570) * ((q1 - 1) * (q2 - 1) * (q3 - 1))
          ≤ 2 * 315 * (317 - 1) * (346 * 567 * 569) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) := hbad3
        _ = 2 * 315 * (317 - 1) * ((q1 - 1) * (q2 - 1) * (q3 - 1)) * (346 * 567 * 569) := by ring) hbad2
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
      _ = 30000000 * q2 ^ f2 := by ring
      _ ≤ B1 * q2 ^ f2 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 30000000 ≤ 34649685) hB1_big)
      _ = B2 := rfl
  have hB2_big : 10 ^ 7 ≤ B2 := by
    dsimp [B2]; exact le_trans (by norm_num : 10 ^ 7 ≤ 34649685) (le_trans hB1_big (Nat.le_mul_of_pos_right B1 (Nat.pow_pos hq20)))
  have hPsm : ∀ x ∈ D0_list.toFinset, x ∣ B2 ∧ x < B2 := fun x hx => by
    have h0 : x ∣ 315 ∧ x ≤ 315 := (by decide +kernel : ∀ y ∈ D0_list.toFinset, y ∣ 315 ∧ y ≤ 315) x hx
    exact ⟨h0.1.trans h315_dvd_B2, by omega⟩
  by_cases hq3_sm : 630 * q3 + 630 ≤ hi2 + 1
  · obtain ⟨P3, hP3, hc3⟩ := cov_mul_qpow hq3 hq3_B2 (by decide) (by omega) hP2 hc2 hq3_sm f3 hf3
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases he0 : e < 630
    · obtain ⟨t, ht, hsum⟩ := D0_cov_mod12 e (by omega) he_mod12
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hPsm (dvd_mul_right B2 _) hn_pos)) hsum)
    · have he_hi : e ≤ hi2 * q3 ^ f3 := by
        have hsig_n_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ B2.divisors, d) * sigmaPE q3 f3 := by
          dsimp [n]; rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3), sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
        have hlt2 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
        have hsB2_lt := def_sig hB2_pos hB2_def
        have hq3_mul : (q3 - 1) * ∑ d ∈ n.divisors, d ≤ 2 * B2 * q3 * q3 ^ f3 := by
          rw [hsig_n_eq]
          calc (q3 - 1) * ((∑ d ∈ B2.divisors, d) * sigmaPE q3 f3) = (∑ d ∈ B2.divisors, d) * ((q3 - 1) * sigmaPE q3 f3) := by ring
            _ ≤ (2 * B2) * (q3 * q3 ^ f3) := Nat.mul_le_mul hsB2_lt.le hlt2.le
            _ = _ := by ring
        have h2n_eq : (q3 - 1) * (2 * n) = 2 * B2 * (q3 - 1) * q3 ^ f3 := by dsimp [n]; ring
        have hsub_n : (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := by
          dsimp [e]; rw [Nat.mul_sub_left_distrib, h2n_eq]
          have : 2 * B2 * q3 * q3 ^ f3 = 2 * B2 * (q3 - 1) * q3 ^ f3 + 2 * B2 * q3 ^ f3 := by zify [show 1 ≤ q3 by omega]; ring
          omega
        have h2b_hi : 2 * B2 ≤ (q3 - 1) * hi2 := by
          have h10 : (2 * B2) * 10 ≤ ((q3 - 1) * hi2) * 10 := by
            calc (2 * B2) * 10 = 20 * B2 := by ring
              _ ≤ 300 * (9 * B2) := by omega
              _ ≤ (q3 - 1) * (10 * hi2) := Nat.mul_le_mul (by omega) hhi2_big
              _ = _ := by ring
          exact Nat.le_of_mul_le_mul_right h10 (by decide)
        exact Nat.le_of_mul_le_mul_left (by
          calc (q3 - 1) * e ≤ 2 * B2 * q3 ^ f3 := hsub_n
            _ ≤ ((q3 - 1) * hi2) * q3 ^ f3 := Nat.mul_le_mul_right _ h2b_hi
            _ = _ := by ring) (by omega)
      obtain ⟨t, ht, hsum⟩ := hc3 e (by omega) he_hi
      exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 (ht.trans (prop_subset_of_dvd hP3 (dvd_refl _) hn_pos)) hsum)
  · have hf3_eq1 : f3 = 1 := by
      by_contra hne
      have hf3_ge2 : 2 ≤ f3 := by omega
      have hB2_huge : 34649685 * 341 ≤ B2 := by
        dsimp [B2]; exact Nat.mul_le_mul hB1_big (le_trans (by omega : 341 ≤ q2) (Nat.le_self_pow (by omega : f2 ≠ 0) q2))
      have hq3_big : 10 ^ 7 ≤ q3 := by
        have : 9 * (34649685 * 341) ≤ 10 * hi2 := le_trans (Nat.mul_le_mul_left 9 hB2_huge) hhi2_big
        omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (34649685 * 341) * (10 ^ 7) ^ 2 := by norm_num
          _ ≤ B2 * q3 ^ 2 := Nat.mul_le_mul hB2_huge (Nat.pow_le_pow_left hq3_big 2)
          _ ≤ B2 * q3 ^ f3 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq30 hf3_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hbound
    dsimp [n] at hweird h12_sig_n
    rw [hf3_eq1, pow_one] at hweird h12_sig_n
    exact not_weird_315_mul_q3 hB2_pos hB2_def (dvd_trans (by decide : 2 ∣ 12) h12_sig_B2)
      hq3 (by omega) hq3_B2 hP2 hc2 hhi2_big hB2_big hgap_small hPsm D0_cov_mod12
      h315_dvd_B2 h12_sig_n h3_dvd_B2 hodd_B2 (by omega) hweird

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H3
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  have hxsl : xs.length = 4 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5', e5'⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp4, ep4⟩, _ | _⟩⟩⟩⟩
  all_goals try (exfalso; simp at hxsl)
  rcases hxs with _ | ⟨⟨_, h3a, _, h3c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h5a, _, h5c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, h7a, _, h7c⟩, hxs⟩
  rcases hxs with _ | ⟨⟨_, hp4a, hp4b, _⟩, hxs⟩
  dsimp at h3a h3c h5a h5c h7a h7c hp4a hp4b
  subst h3a; subst h5a; subst h7a; subst hp4a
  have he3 : e3 = 2 := (h3c rfl).symm
  have he5 : e5' = 1 := (h5c rfl).symm
  have he7 : e7 = 1 := (h7c rfl).symm
  subst he3; subst he5; subst he7
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩
  all_goals try (exfalso; simp at hlen)
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, _, hf1_pos, hq2_lo, _, hq2_p, _, hf2_pos, hq3_lo, _, hq3_p, _, hf3_pos⟩ := hys
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (317 ^ ep4 * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) =
      3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 317 ^ ep4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_317 ep4 q1 f1 q2 f2 q3 f3 hp4b hf1_pos hf2_pos hf3_pos hq1_p hq2_p hq3_p hq1_lo hq2_lo hq3_lo hbound hweird hdef

end E470_315_317

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H3 := E470_315_317.main_proof

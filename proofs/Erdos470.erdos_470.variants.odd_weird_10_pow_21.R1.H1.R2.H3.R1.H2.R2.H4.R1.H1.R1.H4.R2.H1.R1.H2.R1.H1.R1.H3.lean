import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1
import Mathlib

namespace E470_315_R1_H3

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

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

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

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    calc sigmaPE p (e + 2) = sigmaPE p (e + 1) + p ^ (e + 2) := rfl
      _ = (1 + p * sigmaPE p e) + p * p ^ (e + 1) := by rw [ih]; ring
      _ = 1 + p * (sigmaPE p e + p ^ (e + 1)) := by ring
      _ = 1 + p * sigmaPE p (e + 1) := rfl

private lemma sigmaPE_mono_ratio {p a b : ℕ} (_hp : 0 < p) (hab : a ≤ b) :
    sigmaPE p a * p ^ b ≤ sigmaPE p b * p ^ a := by
  induction hab with
  | refl => rfl
  | @step b hab ih =>
    rw [sigmaPE_succ_eq]
    calc sigmaPE p a * p ^ b.succ = p * (sigmaPE p a * p ^ b) := by rw [Nat.pow_succ]; ring
      _ ≤ p * (sigmaPE p b * p ^ a) := Nat.mul_le_mul_left p ih
      _ ≤ (1 + p * sigmaPE p b) * p ^ a := by
          rw [add_mul, one_mul, mul_assoc]; exact Nat.le_add_left _ _

private def FullCov (D : Finset ℕ) (lo : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ (∑ x ∈ D, x) - lo → ∃ t ⊆ D, ∑ d ∈ t, d = s

private lemma fullCov_insert {D : Finset ℕ} {lo v : ℕ}
    (hv : v ∉ D) (hcov : FullCov D lo)
    (hlo : 2 * lo ≤ ∑ x ∈ D, x)
    (hstep : v ≤ (∑ x ∈ D, x) - 2 * lo + 1) :
    FullCov (insert v D) lo := by
  intro s hs_lo hs_hi
  rw [Finset.sum_insert hv] at hs_hi
  by_cases h1 : s ≤ (∑ x ∈ D, x) - lo
  · obtain ⟨t, ht, hsum⟩ := hcov s hs_lo h1
    exact ⟨t, ht.trans (Finset.subset_insert v D), hsum⟩
  · have hsub_lo : lo ≤ s - v := by omega
    have hsub_hi : s - v ≤ (∑ x ∈ D, x) - lo := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (s - v) hsub_lo hsub_hi
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hsum]; omega

private lemma fullCov_compl {D t : Finset ℕ} {s : ℕ}
    (ht : t ⊆ D) (hsum : ∑ d ∈ t, d = s) :
    D \ t ⊆ D ∧ ∑ d ∈ D \ t, d = (∑ x ∈ D, x) - s := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  have h := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

private lemma fullCov_add_qmul {P1 P0 : Finset ℕ} {lo qm : ℕ}
    (hdisj : Disjoint P1 (P0.image (qm * ·)))
    (hlo0 : 0 < lo) (hqm0 : 0 < qm)
    (hcov1 : FullCov P1 lo) (hcov0 : FullCov P0 lo)
    (hS0 : 2 * lo ≤ ∑ x ∈ P0, x)
    (hstep : lo * qm + 2 * lo ≤ (∑ x ∈ P1, x) + 1) :
    FullCov (P1 ∪ P0.image (qm * ·)) lo := by
  set S1 := ∑ x ∈ P1, x
  set S0 := ∑ x ∈ P0, x
  have hsum_img : ∑ x ∈ P0.image (qm * ·), x = qm * S0 := by
    rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hqm0 hab)]
    exact (Finset.mul_sum P0 id qm).symm
  have hS_tot : ∑ x ∈ P1 ∪ P0.image (qm * ·), x = S1 + qm * S0 := by
    rw [Finset.sum_union hdisj, hsum_img]
  intro s hs_lo hs_hi
  rw [hS_tot] at hs_hi
  by_cases h1 : s ≤ S1 - lo
  · obtain ⟨t, ht, hsum⟩ := hcov1 s hs_lo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
  · by_cases hmid : s ≤ (S1 - lo) + qm * (S0 - lo)
    · let k := min (S0 - lo) ((s - lo) / qm)
      let r := s - qm * k
      have hdiv_mod := Nat.div_add_mod (s - lo) qm
      have hmod_lt := Nat.mod_lt (s - lo) hqm0
      have hk_lo : lo ≤ k := by
        dsimp [k]; apply le_min (by omega)
        exact (Nat.le_div_iff_mul_le hqm0).mpr (by omega)
      have hk_hi : k ≤ S0 - lo := min_le_left _ _
      have hqk_le : qm * k ≤ s - lo :=
        (Nat.mul_le_mul_left qm (min_le_right _ _)).trans (Nat.mul_div_le (s - lo) qm)
      have hr_lo : lo ≤ r := by dsimp [r]; omega
      have hr_hi : r ≤ S1 - lo := by
        dsimp [k, r]
        by_cases hcmp : (s - lo) / qm ≤ S0 - lo
        · rw [min_eq_right hcmp]
          have hmod : (s - lo) - qm * ((s - lo) / qm) < qm := by omega
          have hmul_lo : qm ≤ lo * qm := Nat.le_mul_of_pos_left qm hlo0
          omega
        · rw [min_eq_left (by omega)]
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov1 r hr_lo hr_hi
      obtain ⟨t0, ht0, hsum0⟩ := hcov0 k hk_lo hk_hi
      have hdt : Disjoint t1 (t0.image (qm * ·)) := hdisj.mono ht1 (Finset.image_subset_image ht0)
      refine ⟨t1 ∪ t0.image (qm * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht0), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hqm0 hab)]
      have hqsum : ∑ x ∈ t0, qm * x = qm * ∑ x ∈ t0, x := (Finset.mul_sum t0 id qm).symm
      rw [hqsum, hsum0]; dsimp [r]; omega
    · -- Complement trick: S - s ∈ [lo, qm * lo + lo - 1] ⊆ [lo, S1 - lo]
      set s' := S1 + qm * S0 - s
      have hs'_lo : lo ≤ s' := by omega
      have hs'_hi : s' ≤ S1 - lo := by
        have hmul : qm * (S0 - lo) + qm * lo = qm * S0 := by
          rw [← Nat.mul_add]; congr 1; omega
        have hcomm : qm * lo = lo * qm := mul_comm qm lo
        omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov1 s' hs'_lo hs'_hi
      have ht1' : t1 ⊆ P1 ∪ P0.image (qm * ·) := ht1.trans Finset.subset_union_left
      refine ⟨(P1 ∪ P0.image (qm * ·)) \ t1, Finset.sdiff_subset, ?_⟩
      have hc := fullCov_compl ht1' hsum1
      rw [hc.2, hS_tot]; dsimp [s']; omega

private lemma properDivisors_mul_qpow_eq {B q f : ℕ} (hB : 0 < B) (hq : q.Prime) (_hcop : q.Coprime B) :
    (B * q ^ (f + 1)).properDivisors =
      insert (B * q ^ f) ((B * q ^ f).properDivisors ∪ B.properDivisors.image (q ^ (f + 1) * ·)) := by
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  have hq0 : 0 < q := hq.pos
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hpow : q ^ (f + 1) ∣ d
    · right; right
      obtain ⟨d', rfl⟩ := hpow
      refine ⟨d', ⟨?_, ?_⟩, rfl⟩
      · have : q ^ (f + 1) * d' ∣ q ^ (f + 1) * B := by rwa [mul_comm B] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < q ^ (f + 1))).mp this
      · rw [mul_comm B] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
    · have hcop_d : Nat.Coprime (d / Nat.gcd d (q ^ (f + 1))) (q ^ (f + 1) / Nat.gcd d (q ^ (f + 1))) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d (by positivity))
      have hgcd_dvd : Nat.gcd d (q ^ (f + 1)) ∣ q ^ (f + 1) := Nat.gcd_dvd_right _ _
      obtain ⟨k, hk_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hq).mp hgcd_dvd
      have hk_lt : k ≤ f := by
        by_contra hnot
        have hkeq : k = f + 1 := by omega
        rw [hkeq] at hgcd_eq
        exact hpow (hgcd_eq ▸ Nat.gcd_dvd_left d (q ^ (f + 1)))
      have hdv : d ∣ B * q ^ f := by
        have h1 : d = (d / Nat.gcd d (q ^ (f + 1))) * q ^ k := by
          rw [← hgcd_eq]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left d _)).symm
        have h2 : d / Nat.gcd d (q ^ (f + 1)) ∣ B := by
          have hdvd1 : d / Nat.gcd d (q ^ (f + 1)) ∣ B * (q ^ (f + 1) / Nat.gcd d (q ^ (f + 1))) := by
            have := Nat.div_dvd_div (Nat.gcd_dvd_left d (q ^ (f + 1))) hdvd
            have hmul_div : B * q ^ (f + 1) / Nat.gcd d (q ^ (f + 1)) =
                B * (q ^ (f + 1) / Nat.gcd d (q ^ (f + 1))) :=
              Nat.mul_div_assoc B hgcd_dvd
            rwa [hmul_div] at this
          exact hcop_d.dvd_of_dvd_mul_right hdvd1
        rw [h1]
        exact mul_dvd_mul h2 (Nat.pow_dvd_pow q hk_lt)
      have hle : d ≤ B * q ^ f := Nat.le_of_dvd (by positivity) hdv
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · left; rfl
      · right; left; exact ⟨hdv, hlt'⟩
  · rintro (rfl | ⟨hdv, hlt⟩ | ⟨d', ⟨hd', hlt'⟩, rfl⟩)
    · exact ⟨mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ f)), by
        have : B * q ^ (f + 1) = B * q ^ f * q := by ring
        rw [this]; nlinarith [hq.two_le, (by positivity : 0 < B * q ^ f)]⟩
    · exact ⟨hdv.trans (mul_dvd_mul_left B (Nat.pow_dvd_pow q (Nat.le_succ f))),
        lt_of_lt_of_le hlt (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq0 (Nat.le_succ f)))⟩
    · refine ⟨?_, ?_⟩
      · rw [mul_comm B]; exact mul_dvd_mul_left (q ^ (f + 1)) hd'
      · rw [mul_comm B]; exact Nat.mul_lt_mul_of_pos_left hlt' (by positivity)

private lemma fullCov_mul_qpow_odd {B q : ℕ} (hB : 10 ≤ B) (hq : q.Prime) (hq3 : 3 ≤ q) (hcop : q.Coprime B)
    (hcovB : FullCov B.properDivisors 3)
    (hsum_half : B ≤ 2 * ∑ d ∈ B.properDivisors, d)
    (hstep : 3 * q + 5 ≤ ∑ d ∈ B.properDivisors, d) :
    ∀ f : ℕ, 1 ≤ f →
      FullCov (B * q ^ f).properDivisors 3 ∧
      q ^ f * (∑ d ∈ B.properDivisors, d) ≤ ∑ d ∈ (B * q ^ f).properDivisors, d := by
  have hB0 : 0 < B := by omega
  intro f hf
  induction f with
  | zero => omega
  | succ f ih =>
    have hqpow_eq := properDivisors_mul_qpow_eq (f := f) hB0 hq hcop
    set Pprev := (B * q ^ f).properDivisors
    set P0 := B.properDivisors
    set qm := q ^ (f + 1)
    have hcov_prev : FullCov Pprev 3 := by
      cases f with
      | zero => simpa [Pprev] using hcovB
      | succ f' => exact (ih (by omega)).1
    have hSprev_ge : q ^ f * (∑ d ∈ P0, d) ≤ ∑ d ∈ Pprev, d := by
      cases f with
      | zero => simp [Pprev, P0]
      | succ f' => exact (ih (by omega)).2
    have hdisj : Disjoint Pprev (P0.image (qm * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxP hxIm
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxIm
      have hdvd : q ^ (f + 1) ∣ B * q ^ f :=
        dvd_trans (dvd_mul_right _ _) (Nat.mem_properDivisors.mp hxP).1
      have : q ^ f * q ∣ q ^ f * B := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hdvd
      have hqB : q ∣ B := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < q ^ f)).mp this
      have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB)
      exact hq.ne_one this
    have hB_notMem : B * q ^ f ∉ Pprev ∪ P0.image (qm * ·) := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨Nat.self_notMem_properDivisors, ?_⟩
      intro y _ heq
      have hdvd : q ^ (f + 1) ∣ B * q ^ f := ⟨y, heq.symm⟩
      have : q ^ f * q ∣ q ^ f * B := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hdvd
      have hqB : q ∣ B := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < q ^ f)).mp this
      have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB)
      exact hq.ne_one this
    have hstep_add : 3 * qm + 6 ≤ (∑ d ∈ Pprev, d) + 1 := by
      have h1 : q ^ f * (3 * q + 5) ≤ q ^ f * ∑ d ∈ P0, d := Nat.mul_le_mul_left _ hstep
      have h2 : qm = q ^ f * q := by dsimp [qm]; ring
      have hqf_pos : 1 ≤ q ^ f := Nat.one_le_pow f q hq.pos
      nlinarith
    have hcov_u : FullCov (Pprev ∪ P0.image (qm * ·)) 3 :=
      fullCov_add_qmul hdisj (by decide) (by positivity) hcov_prev hcovB (by omega) hstep_add
    have hsum_img : ∑ d ∈ P0.image (qm * ·), d = qm * ∑ d ∈ P0, d := by
      rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < qm) hab)]
      exact (Finset.mul_sum P0 id qm).symm
    have hsum_u : ∑ d ∈ Pprev ∪ P0.image (qm * ·), d = (∑ d ∈ Pprev, d) + qm * ∑ d ∈ P0, d := by
      rw [Finset.sum_union hdisj, hsum_img]
    have hstep_ins : B * q ^ f ≤ (∑ d ∈ Pprev ∪ P0.image (qm * ·), d) - 5 := by
      rw [hsum_u]
      have h1 : B * q ^ f ≤ 2 * (q ^ f * ∑ d ∈ P0, d) :=
        calc B * q ^ f ≤ (2 * ∑ d ∈ P0, d) * q ^ f := Nat.mul_le_mul_right _ hsum_half
          _ = 2 * (q ^ f * ∑ d ∈ P0, d) := by ring
      have h2 : qm = q ^ f * q := by dsimp [qm]; ring
      have h3 : 3 * (q ^ f * ∑ d ∈ P0, d) ≤ qm * ∑ d ∈ P0, d :=
        calc 3 * (q ^ f * ∑ d ∈ P0, d) ≤ q * (q ^ f * ∑ d ∈ P0, d) := Nat.mul_le_mul_right _ hq3
          _ = (q ^ f * q) * ∑ d ∈ P0, d := by ring
          _ = qm * ∑ d ∈ P0, d := by rw [← h2]
      have hqf_pos : 1 ≤ q ^ f := Nat.one_le_pow f q hq.pos
      have hSprev_5 : 5 ≤ ∑ d ∈ Pprev, d := by
        have hP0_14 : 14 ≤ ∑ d ∈ P0, d := by omega
        have := Nat.mul_le_mul hqf_pos hP0_14
        omega
      omega
    have hcov_new : FullCov (B * q ^ (f + 1)).properDivisors 3 := by
      rw [hqpow_eq]
      have h6_u : 6 ≤ ∑ d ∈ Pprev ∪ P0.image (qm * ·), d := by
        rw [hsum_u]
        have hqf_pos : 1 ≤ q ^ f := Nat.one_le_pow f q hq.pos
        have hP0_14 : 14 ≤ ∑ d ∈ P0, d := by omega
        have := Nat.mul_le_mul hqf_pos hP0_14
        omega
      exact fullCov_insert hB_notMem hcov_u h6_u (by omega)
    have hsum_new : q ^ (f + 1) * ∑ d ∈ P0, d ≤ ∑ d ∈ (B * q ^ (f + 1)).properDivisors, d := by
      rw [hqpow_eq, Finset.sum_insert hB_notMem, hsum_u]; dsimp [qm]; omega
    exact ⟨hcov_new, hsum_new⟩

private def findSub : List ℕ → ℕ → Option (List ℕ)
  | [], 0 => some []
  | [], _ + 1 => none
  | x :: xs, s =>
    if x ≤ s then
      match findSub xs (s - x) with
      | some t => some (x :: t)
      | none => findSub xs s
    else findSub xs s

private lemma findSub_sound : ∀ (l : List ℕ) (s : ℕ) (t : List ℕ),
    findSub l s = some t → t.Sublist l ∧ t.sum = s
  | [], 0, t, h => by simp [findSub] at h; subst h; simp
  | [], _ + 1, _, h => by simp [findSub] at h
  | x :: xs, s, t, h => by
    unfold findSub at h
    split_ifs at h with hxs
    · cases hf : findSub xs (s - x) with
      | some t' =>
        rw [hf] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hs, hsum⟩ := findSub_sound xs (s - x) t' hf
        exact ⟨List.Sublist.cons_cons x hs, by simp [hsum]; omega⟩
      | none =>
        rw [hf] at h
        obtain ⟨hs, hsum⟩ := findSub_sound xs s t h
        exact ⟨List.Sublist.cons x hs, hsum⟩
    · obtain ⟨hs, hsum⟩ := findSub_sound xs s t h
      exact ⟨List.Sublist.cons x hs, hsum⟩

private lemma fullCov_315_init : FullCov ({1, 3, 5, 7, 9} : Finset ℕ) 3 := by
  have hall : ∀ s ∈ Finset.Icc 3 22, (findSub [1, 3, 5, 7, 9] s).isSome := by decide
  have hnd : ([1, 3, 5, 7, 9] : List ℕ).Nodup := by decide
  intro s hlo hhi
  have hs_sum : ∑ x ∈ ({1, 3, 5, 7, 9} : Finset ℕ), x = 25 := by decide
  rw [hs_sum] at hhi
  have hsome := hall s (Finset.mem_Icc.mpr ⟨hlo, by omega⟩)
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hsub, htsum⟩ := findSub_sound [1, 3, 5, 7, 9] s t ht
  refine ⟨t.toFinset, ?_, ?_⟩
  · intro x hx
    have hxm : x ∈ [1, 3, 5, 7, 9] := hsub.subset (List.mem_toFinset.mp hx)
    simpa using hxm
  · rw [List.sum_toFinset _ (hsub.nodup hnd), List.map_id', htsum]

private lemma fullCov_315 : FullCov ((315 : ℕ).properDivisors) 3 := by
  have h0 : FullCov ({1, 3, 5, 7, 9} : Finset ℕ) 3 := fullCov_315_init
  have h1 := fullCov_insert (v := 15) (by decide) h0 (by decide) (by decide)
  have h2 := fullCov_insert (v := 21) (by decide) h1 (by decide) (by decide)
  have h3 := fullCov_insert (v := 35) (by decide) h2 (by decide) (by decide)
  have h4 := fullCov_insert (v := 45) (by decide) h3 (by decide) (by decide)
  have h5 := fullCov_insert (v := 63) (by decide) h4 (by decide) (by decide)
  have h6 := fullCov_insert (v := 105) (by decide) h5 (by decide) (by decide)
  have heq : (insert 105 (insert 63 (insert 45 (insert 35 (insert 21 (insert 15 ({1, 3, 5, 7, 9} : Finset ℕ))))))) =
      (315 : ℕ).properDivisors := by decide
  rwa [heq] at h6

private lemma sum_properDivisors_315 : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by decide

private lemma fullCov_315_p4 {p : ℕ} (hp : p.Prime) (hp_lo : 11 ≤ p) (hp_hi : p ≤ 304) :
    ∀ a : ℕ, 1 ≤ a →
      FullCov (315 * p ^ a).properDivisors 3 ∧
      309 * p ^ a ≤ ∑ d ∈ (315 * p ^ a).properDivisors, d := by
  have hcop : p.Coprime 315 := by
    rw [Nat.coprime_comm]
    refine Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)
    intro h
    have := Nat.le_of_dvd (by decide) h
    have hpd : p ∣ 3 ^ 2 * 5 * 7 := by simpa using h
    rcases hp.dvd_mul.mp hpd with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h3 | h5
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    · have := Nat.le_of_dvd (by decide) h7; omega
  have h315_list : (315 : ℕ).properDivisors =
      {1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} := by decide
  have insert_layer : ∀ (S : Finset ℕ) (qm prev : ℕ),
      1 ≤ prev →
      FullCov S 3 →
      309 * prev ≤ ∑ d ∈ S, d →
      qm = p * prev →
      (∀ x ∈ S, x < 315 * prev) →
      (∀ x ∈ S, ¬ qm ∣ x) →
      FullCov (insert (315 * prev) (S ∪ ({1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} : Finset ℕ).image (qm * ·))) 3 ∧
      309 * qm ≤ ∑ d ∈ (insert (315 * prev) (S ∪ ({1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} : Finset ℕ).image (qm * ·))), d := by
    intro S qm prev hprev_pos hcovS hSge hqm hSlt hSndvd
    have hqm_pos : 1 ≤ qm := by rw [hqm]; exact Nat.mul_pos (by omega) hprev_pos
    have hqm_lb : 11 * prev ≤ qm := by rw [hqm]; exact Nat.mul_le_mul_right prev hp_lo
    have hqm_ub : qm ≤ 304 * prev := by rw [hqm]; exact Nat.mul_le_mul_right prev hp_hi
    have hnot : ∀ c : ℕ, 0 < c → qm * c ∉ S := fun c _ h => hSndvd _ h (dvd_mul_right qm c)
    have hstep1 : qm * 1 ≤ (∑ d ∈ S, d) - 5 := by omega
    have hD1 := fullCov_insert (v := qm * 1) (hnot 1 (by decide)) hcovS (by omega) (by omega)
    have hsum1 : ∑ d ∈ insert (qm * 1) S, d = qm + ∑ d ∈ S, d := by
      rw [Finset.sum_insert (hnot 1 (by decide))]; ring
    have h315_not : 315 * prev ∉ insert (qm * 1) S := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, fun h => lt_irrefl _ (hSlt _ h)⟩
      intro heq; rw [hqm, mul_one] at heq
      have : 315 = p := Nat.eq_of_mul_eq_mul_right hprev_pos heq
      omega
    have hD2 := fullCov_insert (v := 315 * prev) h315_not hD1 (by rw [hsum1]; omega)
      (by rw [hsum1]; omega)
    have hsum2 : ∑ d ∈ insert (315 * prev) (insert (qm * 1) S), d = 315 * prev + qm + ∑ d ∈ S, d := by
      rw [Finset.sum_insert h315_not, hsum1]; ring
    have hnot2 : ∀ c : ℕ, 1 < c → qm * c ∉ insert (315 * prev) (insert (qm * 1) S) := by
      intro c hc
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ?_, hnot c (by omega)⟩
      · intro heq; rw [hqm] at heq
        have hpc : p * c = 315 := Nat.eq_of_mul_eq_mul_right hprev_pos (by calc (p * c) * prev = p * prev * c := by ring
          _ = 315 * prev := heq)
        have hp315 : p ∣ 315 := ⟨c, hpc.symm⟩
        exact hp.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl p) hp315))
      · intro heq; nlinarith
    have hnot_step : ∀ (cs : List ℕ) (c : ℕ), (∀ x ∈ cs, x < c) → 1 < c →
        qm * c ∉ cs.foldr (fun k acc => insert (qm * k) acc) (insert (315 * prev) (insert (qm * 1) S)) := by
      intro cs c hlt hc
      induction cs with
      | nil => exact hnot2 c hc
      | cons hd tl ih =>
        simp only [List.foldr_cons, Finset.mem_insert, not_or]
        refine ⟨?_, ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
        have := hlt hd (List.mem_cons_self ..)
        intro heq; nlinarith
    -- Opaque step helper so isDefEq never unfolds nested inserts
    have ins_step : ∀ (D : Finset ℕ) (v sumD : ℕ),
        FullCov D 3 → ∑ d ∈ D, d = sumD → v ∉ D → 6 ≤ sumD → v ≤ sumD - 5 →
        ∃ D' : Finset ℕ, (∀ x, x ∈ D' ↔ x = v ∨ x ∈ D) ∧ FullCov D' 3 ∧ ∑ d ∈ D', d = sumD + v :=
      fun D v sumD hcov hS hv h6 hle =>
        ⟨insert v D, fun x => Finset.mem_insert, fullCov_insert hv hcov (by omega) (by omega),
          by rw [Finset.sum_insert hv, hS]; omega⟩
    have hnot_mem_step : ∀ (D : Finset ℕ) (k : ℕ),
        (∀ c, k < c → qm * c ∉ D) →
        ∀ (D' : Finset ℕ), (∀ x, x ∈ D' ↔ x = qm * k ∨ x ∈ D) →
        ∀ c, k < c → qm * c ∉ D' :=
      fun D k hD D' hiff c hc hmem => by
        rcases (hiff _).mp hmem with heq | hin
        · have := Nat.eq_of_mul_eq_mul_left hqm_pos heq; omega
        · exact hD c hc hin
    have hok : ∀ k c : ℕ, c ≤ k →
        6 ≤ 315 * prev + k * qm + ∑ d ∈ S, d ∧ qm * c ≤ 315 * prev + k * qm + ∑ d ∈ S, d - 5 :=
      fun k c hck => ⟨by omega, by
        have h1 : qm * c ≤ k * qm := by rw [mul_comm qm c]; exact Nat.mul_le_mul_right qm hck
        omega⟩
    have hok1 : 6 ≤ 315 * prev + qm + ∑ d ∈ S, d ∧ qm * 3 ≤ 315 * prev + qm + ∑ d ∈ S, d - 5 :=
      ⟨by omega, by omega⟩
    obtain ⟨S3, hS3_m, hD3, hsum3⟩ := ins_step (insert (315 * prev) (insert (qm * 1) S)) (qm * 3)
      (315 * prev + qm + ∑ d ∈ S, d) hD2 hsum2 (hnot2 3 (by decide)) hok1.1 hok1.2
    have hnot3 : ∀ c, 3 < c → qm * c ∉ S3 := by
      intro c hc hmem
      rcases (hS3_m _).mp hmem with heq | hin
      · have := Nat.eq_of_mul_eq_mul_left hqm_pos heq; omega
      · exact hnot2 c (by omega) hin
    have hok3 : 6 ≤ 315 * prev + 4 * qm + ∑ d ∈ S, d ∧ qm * 5 ≤ 315 * prev + 4 * qm + ∑ d ∈ S, d - 5 :=
      ⟨by omega, by omega⟩
    obtain ⟨S5, hS5_m, hD5, hsum5⟩ := ins_step S3 (qm * 5) (315 * prev + 4 * qm + ∑ d ∈ S, d) hD3 (by rw [hsum3]; ring) (hnot3 5 (by decide)) hok3.1 hok3.2
    have hnot5 := hnot_mem_step S3 5 (fun c hc => hnot3 c (by omega)) S5 hS5_m
    obtain ⟨S7, hS7_m, hD7, hsum7⟩ := ins_step S5 (qm * 7) (315 * prev + 9 * qm + ∑ d ∈ S, d) hD5 (by rw [hsum5]; ring) (hnot5 7 (by decide)) (hok 9 7 (by decide)).1 (hok 9 7 (by decide)).2
    have hnot7 := hnot_mem_step S5 7 (fun c hc => hnot5 c (by omega)) S7 hS7_m
    obtain ⟨S9, hS9_m, hD9, hsum9⟩ := ins_step S7 (qm * 9) (315 * prev + 16 * qm + ∑ d ∈ S, d) hD7 (by rw [hsum7]; ring) (hnot7 9 (by decide)) (hok 16 9 (by decide)).1 (hok 16 9 (by decide)).2
    have hnot9 := hnot_mem_step S7 9 (fun c hc => hnot7 c (by omega)) S9 hS9_m
    obtain ⟨S15, hS15_m, hD15, hsum15⟩ := ins_step S9 (qm * 15) (315 * prev + 25 * qm + ∑ d ∈ S, d) hD9 (by rw [hsum9]; ring) (hnot9 15 (by decide)) (hok 25 15 (by decide)).1 (hok 25 15 (by decide)).2
    have hnot15 := hnot_mem_step S9 15 (fun c hc => hnot9 c (by omega)) S15 hS15_m
    obtain ⟨S21, hS21_m, hD21, hsum21⟩ := ins_step S15 (qm * 21) (315 * prev + 40 * qm + ∑ d ∈ S, d) hD15 (by rw [hsum15]; ring) (hnot15 21 (by decide)) (hok 40 21 (by decide)).1 (hok 40 21 (by decide)).2
    have hnot21 := hnot_mem_step S15 21 (fun c hc => hnot15 c (by omega)) S21 hS21_m
    obtain ⟨S35, hS35_m, hD35, hsum35⟩ := ins_step S21 (qm * 35) (315 * prev + 61 * qm + ∑ d ∈ S, d) hD21 (by rw [hsum21]; ring) (hnot21 35 (by decide)) (hok 61 35 (by decide)).1 (hok 61 35 (by decide)).2
    have hnot35 := hnot_mem_step S21 35 (fun c hc => hnot21 c (by omega)) S35 hS35_m
    obtain ⟨S45, hS45_m, hD45, hsum45⟩ := ins_step S35 (qm * 45) (315 * prev + 96 * qm + ∑ d ∈ S, d) hD35 (by rw [hsum35]; ring) (hnot35 45 (by decide)) (hok 96 45 (by decide)).1 (hok 96 45 (by decide)).2
    have hnot45 := hnot_mem_step S35 45 (fun c hc => hnot35 c (by omega)) S45 hS45_m
    obtain ⟨S63, hS63_m, hD63, hsum63⟩ := ins_step S45 (qm * 63) (315 * prev + 141 * qm + ∑ d ∈ S, d) hD45 (by rw [hsum45]; ring) (hnot45 63 (by decide)) (hok 141 63 (by decide)).1 (hok 141 63 (by decide)).2
    have hnot63 := hnot_mem_step S45 63 (fun c hc => hnot45 c (by omega)) S63 hS63_m
    obtain ⟨S105, hS105_m, hD105, hsum105⟩ := ins_step S63 (qm * 105) (315 * prev + 204 * qm + ∑ d ∈ S, d) hD63 (by rw [hsum63]; ring) (hnot63 105 (by decide)) (hok 204 105 (by decide)).1 (hok 204 105 (by decide)).2
    have hset_eq :
        S105 =
        insert (315 * prev) (S ∪ ({1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} : Finset ℕ).image (qm * ·)) := by
      ext x
      rw [hS105_m, hS63_m, hS45_m, hS35_m, hS21_m, hS15_m, hS9_m, hS7_m, hS5_m, hS3_m]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      constructor
      · intro h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hS
        · right; right; exact ⟨105, by decide, rfl⟩
        · right; right; exact ⟨63, by decide, rfl⟩
        · right; right; exact ⟨45, by decide, rfl⟩
        · right; right; exact ⟨35, by decide, rfl⟩
        · right; right; exact ⟨21, by decide, rfl⟩
        · right; right; exact ⟨15, by decide, rfl⟩
        · right; right; exact ⟨9, by decide, rfl⟩
        · right; right; exact ⟨7, by decide, rfl⟩
        · right; right; exact ⟨5, by decide, rfl⟩
        · right; right; exact ⟨3, by decide, rfl⟩
        · left; rfl
        · right; right; exact ⟨1, by decide, rfl⟩
        · right; left; exact hS
      · rintro (rfl | hS | ⟨c, hc, rfl⟩)
        · simp only [true_or, or_true]
        · simp only [hS, or_true]
        · rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            simp only [true_or, or_true]
    refine ⟨?_, ?_⟩
    · rwa [hset_eq] at hD105
    · rw [← hset_eq, hsum105]
      calc 309 * qm = 204 * qm + qm * 105 := by ring
        _ ≤ 315 * prev + 204 * qm + ∑ d ∈ S, d + qm * 105 := by
            have : 204 * qm ≤ 315 * prev + 204 * qm + ∑ d ∈ S, d :=
              le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
            exact Nat.add_le_add_right this _
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    have hpow_eq := properDivisors_mul_qpow_eq (B := 315) (q := p) (f := a) (by decide) hp hcop
    have hSge : 309 * p ^ a ≤ ∑ d ∈ (315 * p ^ a).properDivisors, d := by
      cases a with
      | zero => simpa using sum_properDivisors_315.symm.le
      | succ a' => exact (ih (by omega)).2
    have hcovS : FullCov (315 * p ^ a).properDivisors 3 := by
      cases a with
      | zero => simpa using fullCov_315
      | succ a' => exact (ih (by omega)).1
    have hSlt : ∀ x ∈ (315 * p ^ a).properDivisors, x < 315 * p ^ a :=
      fun x hx => (Nat.mem_properDivisors.mp hx).2
    have hSndvd : ∀ x ∈ (315 * p ^ a).properDivisors, ¬ p ^ (a + 1) ∣ x := by
      intro x hx hdvd
      have h1 : p ^ (a + 1) ∣ 315 * p ^ a := hdvd.trans (Nat.mem_properDivisors.mp hx).1
      have h2 : p ^ a * p ∣ p ^ a * 315 := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h1
      have hp315 : p ∣ 315 := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < p ^ a)).mp h2
      have := Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl p) hp315)
      exact hp.ne_one this
    have hres := insert_layer (315 * p ^ a).properDivisors (p ^ (a + 1)) (p ^ a)
      (Nat.one_le_pow a p hp.pos) hcovS hSge (by ring) hSlt hSndvd
    rw [← h315_list, ← hpow_eq] at hres
    exact hres

private lemma not_weird_mul_q_of_fullCov {B q : ℕ}
    (hB_lo : 100 ≤ B) (hB_def : B.Deficient)
    (hcovB : FullCov B.properDivisors 3)
    (hsum_half : B ≤ 2 * ∑ d ∈ B.properDivisors, d)
    (hq : q.Prime) (hq_lo : 20 ≤ q) (hcop : q.Coprime B)
    (habund : (B * q).Abundant)
    (he6 : 6 ≤ (∑ d ∈ (B * q).divisors, d) - 2 * (B * q))
    (hdv_ge2 : 2 ≤ 2 * B - ∑ d ∈ B.divisors, d) :
    ¬ (B * q).Weird := by
  intro hw
  have hB0 : 0 < B := by omega
  have hsig_mul : ∑ d ∈ (B * q).divisors, d = (∑ d ∈ B.divisors, d) * (q + 1) := by
    have hsq : ∑ d ∈ q.divisors, d = q + 1 := by
      have := sum_divisors_prime_pow_eq_sigmaPE hq 1
      simp only [pow_one, sigmaPE] at this
      rw [this]; ring
    rw [sum_divisors_mul_coprime hcop.symm, hsq]
  have hsigB_lt : ∑ d ∈ B.divisors, d < 2 * B := def_sig hB0 hB_def
  set sB := ∑ d ∈ B.divisors, d
  set S0 := ∑ d ∈ B.properDivisors, d
  have hps : S0 + B = sB := propsum hB0
  set dv := 2 * B - sB
  have hdv_pos : 1 ≤ dv := by omega
  have hdv_eq : sB + dv = 2 * B := by omega
  have hS0_eq : S0 + dv = B := by omega
  set e := (∑ d ∈ (B * q).divisors, d) - 2 * (B * q)
  have hsig_gt : 2 * (B * q) < sB * (q + 1) := by
    rw [← hsig_mul]; exact Nat.abundant_iff_sum_divisors.mp habund
  have he_eq : e + dv * q = sB := by
    have hmul : sB * (q + 1) + dv * q = 2 * (B * q) + sB := by
      have h1 : sB * (q + 1) = sB * q + sB := by ring
      have h2 : sB * q + dv * q = 2 * (B * q) := by
        calc sB * q + dv * q = (sB + dv) * q := by ring
          _ = (2 * B) * q := by rw [hdv_eq]
          _ = 2 * (B * q) := by ring
      omega
    have he_def : e + 2 * (B * q) = sB * (q + 1) := by
      dsimp [e]; rw [hsig_mul]; exact Nat.sub_add_cancel (le_of_lt hsig_gt)
    omega
  have he_lo : 3 ≤ e := by omega
  have hpp : (B * q).Pseudoperfect := by
    by_cases h1 : e ≤ S0 - 3
    · obtain ⟨t, ht, hsum⟩ := hcovB e he_lo h1
      have hsub : t ⊆ (B * q).properDivisors := by
        intro x hx
        have hx' := Nat.mem_properDivisors.mp (ht hx)
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hx'.1 q, lt_of_lt_of_le hx'.2 (Nat.le_mul_of_pos_right B hq.pos)⟩
      exact pseudoperfect_of_excess_subset habund hsub hsum
    · by_cases h2 : 3 * q + 5 ≤ S0
      · have hfc := (fullCov_mul_qpow_odd (by omega) hq (by omega) hcop hcovB hsum_half h2 1 (by decide)).1
        simp only [pow_one] at hfc
        have hsum_new : ∑ d ∈ (B * q).properDivisors, d = S0 + q * S0 + B := by
          have := propsum (Nat.mul_pos hB0 hq.pos)
          rw [hsig_mul] at this
          have hexp : sB * (q + 1) = S0 + q * S0 + B + B * q := by
            rw [← hps]; ring
          omega
        have he_hi : e ≤ (∑ d ∈ (B * q).properDivisors, d) - 3 := by
          have hdvq : 20 ≤ dv * q := by
            calc 20 = 1 * 20 := by norm_num
              _ ≤ dv * q := Nat.mul_le_mul hdv_pos hq_lo
          rw [hsum_new]; omega
        obtain ⟨t, ht, hsum⟩ := hfc e he_lo he_hi
        exact pseudoperfect_of_excess_subset habund ht hsum
      · -- q > (S0 - 5) / 3 implies dv <= 12
        have hdvq_lt : dv * q < sB := by omega
        have hdv_small : dv ≤ 12 := by
          have h13 : dv * q < 13 * q := by omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h13)
        have hdvq_ge40 : 40 ≤ dv * q := by
          calc 40 = 2 * 20 := by norm_num
            _ ≤ dv * q := Nat.mul_le_mul hdv_ge2 hq_lo
        by_cases h3 : B + 3 ≤ e
        · have hsub_lo : 3 ≤ e - B := by omega
          have hsub_hi : e - B ≤ S0 - 3 := by omega
          obtain ⟨t, ht, hsum⟩ := hcovB (e - B) hsub_lo hsub_hi
          have hB_not : B ∉ t := fun h => Nat.self_notMem_properDivisors (ht h)
          have hsub : insert B t ⊆ (B * q).properDivisors := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hx_eq | hxt
            · rw [hx_eq]; exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right B q, lt_mul_of_one_lt_right hB0 hq.one_lt⟩
            · have hx' := Nat.mem_properDivisors.mp (ht hxt)
              exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hx'.1 q, lt_of_lt_of_le hx'.2 (Nat.le_mul_of_pos_right B hq.pos)⟩
          refine pseudoperfect_of_excess_subset habund hsub ?_
          rw [Finset.sum_insert hB_not, hsum]; omega
        · have hq_not : q ∉ B.properDivisors := by
            intro h
            have hqB : q ∣ B := (Nat.mem_properDivisors.mp h).1
            exact hq.ne_one (Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hqB))
          have hq_ub : 2 * q < B + 3 := by
            have : 2 * q ≤ dv * q := Nat.mul_le_mul_right q hdv_ge2
            omega
          have hsub_lo : 3 ≤ e - q := by omega
          have hsub_hi : e - q ≤ S0 - 3 := by omega
          obtain ⟨t, ht, hsum⟩ := hcovB (e - q) hsub_lo hsub_hi
          have hqt : q ∉ t := fun h => hq_not (ht h)
          have hsub : insert q t ⊆ (B * q).properDivisors := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hx_eq | hxt
            · rw [hx_eq]; exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left q B, by
                rw [mul_comm]; exact lt_mul_of_one_lt_right hq.pos (by omega)⟩
            · have hx' := Nat.mem_properDivisors.mp (ht hxt)
              exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hx'.1 q, lt_of_lt_of_le hx'.2 (Nat.le_mul_of_pos_right B hq.pos)⟩
          refine pseudoperfect_of_excess_subset habund hsub ?_
          rw [Finset.sum_insert hqt, hsum]; omega
  exact hw.2 hpp


private lemma q1_le_1000_of_315 {p ep q1 f1 q2 f2 q3 f3 : ℕ}
    (hp : p.Prime) (hp_lo : 179 ≤ p) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1q2 : q1 + 2 ≤ q2) (hq2q3 : q2 + 2 ≤ q3)
    (hcop_p : (315 : ℕ).Coprime (p ^ ep))
    (hq1_B0 : q1.Coprime (315 * p ^ ep))
    (hq2_B1 : q2.Coprime (315 * p ^ ep * q1 ^ f1))
    (hq3_B2 : q3.Coprime (315 * p ^ ep * q1 ^ f1 * q2 ^ f2))
    (hab : 2 * (315 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) <
      ∑ d ∈ (315 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d) :
    q1 ≤ 1000 := by
  have hp0 := hp.pos; have hq10 := hq1.pos; have hq20 := hq2.pos; have hq30 := hq3.pos
  have hsig_315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide
  have hsig_n_eq : ∑ d ∈ (315 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d =
      624 * sigmaPE p ep * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 := by
    rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3),
        sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2),
        sum_divisors_mul_coprime (hq1_B0.symm.pow_right f1),
        sum_divisors_mul_coprime hcop_p,
        hsig_315, sum_divisors_prime_pow_eq_sigmaPE hp ep,
        sum_divisors_prime_pow_eq_sigmaPE hq1 f1,
        sum_divisors_prime_pow_eq_sigmaPE hq2 f2,
        sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
  have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
  have hlt_1 := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
  have hlt_2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
  have hlt_3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
  have h1 : (q1 - 1) * sigmaPE q2 f2 ≤ q1 * q2 ^ f2 := by
    have hsub_le : (q1 - 1) * q2 ≤ q1 * (q2 - 1) := by
      have := Nat.mul_sub_left_distrib q1 q2 1
      have := Nat.mul_sub_right_distrib q1 1 q2
      omega
    have ha : (q2 - 1) * ((q1 - 1) * sigmaPE q2 f2) ≤ (q2 - 1) * (q1 * q2 ^ f2) :=
      calc (q2 - 1) * ((q1 - 1) * sigmaPE q2 f2)
          = (q1 - 1) * ((q2 - 1) * sigmaPE q2 f2) := by ring
        _ ≤ (q1 - 1) * (q2 * q2 ^ f2) := Nat.mul_le_mul_left _ hlt_2.le
        _ = ((q1 - 1) * q2) * q2 ^ f2 := by ring
        _ ≤ (q1 * (q2 - 1)) * q2 ^ f2 := Nat.mul_le_mul_right _ hsub_le
        _ = (q2 - 1) * (q1 * q2 ^ f2) := by ring
    exact Nat.le_of_mul_le_mul_left ha (by omega)
  have h2 : (q1 - 1) * sigmaPE q3 f3 ≤ q1 * q3 ^ f3 := by
    have hsub_le : (q1 - 1) * q3 ≤ q1 * (q3 - 1) := by
      have := Nat.mul_sub_left_distrib q1 q3 1
      have := Nat.mul_sub_right_distrib q1 1 q3
      omega
    have ha : (q3 - 1) * ((q1 - 1) * sigmaPE q3 f3) ≤ (q3 - 1) * (q1 * q3 ^ f3) :=
      calc (q3 - 1) * ((q1 - 1) * sigmaPE q3 f3)
          = (q1 - 1) * ((q3 - 1) * sigmaPE q3 f3) := by ring
        _ ≤ (q1 - 1) * (q3 * q3 ^ f3) := Nat.mul_le_mul_left _ hlt_3.le
        _ = ((q1 - 1) * q3) * q3 ^ f3 := by ring
        _ ≤ (q1 * (q3 - 1)) * q3 ^ f3 := Nat.mul_le_mul_right _ hsub_le
        _ = (q3 - 1) * (q1 * q3 ^ f3) := by ring
    exact Nat.le_of_mul_le_mul_left ha (by omega)
  have hsig_n_ub : (p - 1) * (q1 - 1) ^ 3 * (∑ d ∈ (315 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d) <
      624 * p * q1 ^ 3 * (p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
    rw [hsig_n_eq]
    calc (p - 1) * (q1 - 1) ^ 3 * (624 * sigmaPE p ep * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3)
        = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) * ((q1 - 1) * sigmaPE q2 f2) * ((q1 - 1) * sigmaPE q3 f3) := by ring
      _ < 624 * (p * p ^ ep) * (q1 * q1 ^ f1) * (q1 * q2 ^ f2) * (q1 * q3 ^ f3) := by
          have h12 : 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) <
              624 * (p * p ^ ep) * (q1 * q1 ^ f1) :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hlt_p (by decide : 0 < 624)) hlt_1
          have h123 : 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) * ((q1 - 1) * sigmaPE q2 f2) <
              624 * (p * p ^ ep) * (q1 * q1 ^ f1) * (q1 * q2 ^ f2) :=
            Nat.mul_lt_mul_of_lt_of_le h12 h1 (by positivity)
          exact Nat.mul_lt_mul_of_lt_of_le h123 h2 (by positivity)
      _ = 624 * p * q1 ^ 3 * (p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by ring
  by_contra hnot
  have hq1_big : 1001 ≤ q1 := by omega
  have hmul : 630 * (p - 1) * (q1 - 1) ^ 3 < 624 * p * q1 ^ 3 := by
    have : 630 * (p - 1) * (q1 - 1) ^ 3 * (p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) <
        624 * p * q1 ^ 3 * (p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      calc 630 * (p - 1) * (q1 - 1) ^ 3 * (p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3)
          = (p - 1) * (q1 - 1) ^ 3 * (2 * (315 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3)) := by ring
        _ < (p - 1) * (q1 - 1) ^ 3 * ∑ d ∈ (315 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d :=
            Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        _ < 624 * p * q1 ^ 3 * (p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := hsig_n_ub
    exact Nat.lt_of_mul_lt_mul_right this
  have hdiv6 : 104 * p * q1 ^ 3 ≤ 105 * (p - 1) * (q1 - 1) ^ 3 := by
    have h1p : 178 * p ≤ 179 * (p - 1) := by omega
    have h2q : 1000 * q1 ≤ 1001 * (q1 - 1) := by omega
    have h2_3 : 1000 ^ 3 * q1 ^ 3 ≤ 1001 ^ 3 * (q1 - 1) ^ 3 := by
      calc 1000 ^ 3 * q1 ^ 3 = (1000 * q1) ^ 3 := by ring
        _ ≤ (1001 * (q1 - 1)) ^ 3 := Nat.pow_le_pow_left h2q 3
        _ = 1001 ^ 3 * (q1 - 1) ^ 3 := by ring
    have hcoeff : 104 * 179 * 1001 ^ 3 ≤ 105 * 178 * 1000 ^ 3 := by decide
    have hlhs : (104 * 179 * 1001 ^ 3) * (p * q1 ^ 3) ≤ (105 * 178 * 1000 ^ 3) * (p * q1 ^ 3) :=
      Nat.mul_le_mul_right _ hcoeff
    have hrhs : (105 * 178 * 1000 ^ 3) * (p * q1 ^ 3) ≤ (105 * 179 * 1001 ^ 3) * ((p - 1) * (q1 - 1) ^ 3) := by
      calc (105 * 178 * 1000 ^ 3) * (p * q1 ^ 3)
          = 105 * (178 * p) * (1000 ^ 3 * q1 ^ 3) := by ring
        _ ≤ 105 * (179 * (p - 1)) * (1001 ^ 3 * (q1 - 1) ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 105 h1p) h2_3
        _ = (105 * 179 * 1001 ^ 3) * ((p - 1) * (q1 - 1) ^ 3) := by ring
    have hcomb : (179 * 1001 ^ 3) * (104 * p * q1 ^ 3) ≤ (179 * 1001 ^ 3) * (105 * (p - 1) * (q1 - 1) ^ 3) := by
      calc (179 * 1001 ^ 3) * (104 * p * q1 ^ 3) = (104 * 179 * 1001 ^ 3) * (p * q1 ^ 3) := by ring
        _ ≤ (105 * 179 * 1001 ^ 3) * ((p - 1) * (q1 - 1) ^ 3) := le_trans hlhs hrhs
        _ = (179 * 1001 ^ 3) * (105 * (p - 1) * (q1 - 1) ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hcomb (by decide)
  have hbad : 624 * p * q1 ^ 3 ≤ 630 * (p - 1) * (q1 - 1) ^ 3 := by
    calc 624 * p * q1 ^ 3 = 6 * (104 * p * q1 ^ 3) := by ring
      _ ≤ 6 * (105 * (p - 1) * (q1 - 1) ^ 3) := Nat.mul_le_mul_left 6 hdiv6
      _ = 630 * (p - 1) * (q1 - 1) ^ 3 := by ring
  exact not_lt_of_ge hbad hmul

private lemma q2_step_of_315 {B1 q2 f2 q3 f3 : ℕ}
    (hB1_pos : 0 < B1) (hB1_def : B1.Deficient)
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq2q3 : q2 + 2 ≤ q3)
    (hq2_B1 : q2.Coprime B1) (hq3_B2 : q3.Coprime (B1 * q2 ^ f2))
    (hab : 2 * (B1 * q2 ^ f2 * q3 ^ f3) < ∑ d ∈ (B1 * q2 ^ f2 * q3 ^ f3).divisors, d)
    (hdv1_ge18 : 18 ≤ 2 * B1 - ∑ d ∈ B1.divisors, d)
    (hS1_big : 2 * B1 + 15 ≤ 3 * ∑ d ∈ B1.properDivisors, d)
    (_hB1_big : 315 * 179 * 181 ≤ B1) :
    3 * q2 + 5 ≤ ∑ d ∈ B1.properDivisors, d := by
  have hq20 := hq2.pos; have hq30 := hq3.pos
  set sB1 := ∑ d ∈ B1.divisors, d
  set dv1 := 2 * B1 - sB1
  have hsB1_lt : sB1 < 2 * B1 := def_sig hB1_pos hB1_def
  have hsB1_pos : 0 < sB1 := by
    have h1 : 1 ∈ B1.divisors := Nat.one_mem_divisors.mpr hB1_pos.ne'
    have hle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1
    change 1 ≤ sB1 at hle; omega
  have heq2 : ∑ d ∈ (B1 * q2 ^ f2 * q3 ^ f3).divisors, d = sB1 * sigmaPE q2 f2 * sigmaPE q3 f3 := by
    rw [sum_divisors_mul_coprime (hq3_B2.symm.pow_right f3),
        sum_divisors_mul_coprime (hq2_B1.symm.pow_right f2),
        sum_divisors_prime_pow_eq_sigmaPE hq2 f2,
        sum_divisors_prime_pow_eq_sigmaPE hq3 f3]
  have hlt_2 := sigmaPE_mul_pred_lt (p := q2) (e := f2) hq2.two_le
  have hlt_3 := sigmaPE_mul_pred_lt (p := q3) (e := f3) hq3.two_le
  have h3 : (q2 - 1) * sigmaPE q3 f3 ≤ q2 * q3 ^ f3 := by
    have hsub_le : (q2 - 1) * q3 ≤ q2 * (q3 - 1) := by
      have := Nat.mul_sub_left_distrib q2 q3 1
      have := Nat.mul_sub_right_distrib q2 1 q3
      omega
    have ha : (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3) ≤ (q3 - 1) * (q2 * q3 ^ f3) :=
      calc (q3 - 1) * ((q2 - 1) * sigmaPE q3 f3)
          = (q2 - 1) * ((q3 - 1) * sigmaPE q3 f3) := by ring
        _ ≤ (q2 - 1) * (q3 * q3 ^ f3) := Nat.mul_le_mul_left _ hlt_3.le
        _ = ((q2 - 1) * q3) * q3 ^ f3 := by ring
        _ ≤ (q2 * (q3 - 1)) * q3 ^ f3 := Nat.mul_le_mul_right _ hsub_le
        _ = (q3 - 1) * (q2 * q3 ^ f3) := by ring
    exact Nat.le_of_mul_le_mul_left ha (by omega)
  have hsig_B1_ub : (q2 - 1) ^ 2 * (∑ d ∈ (B1 * q2 ^ f2 * q3 ^ f3).divisors, d) <
      sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) := by
    rw [heq2]
    calc (q2 - 1) ^ 2 * (sB1 * sigmaPE q2 f2 * sigmaPE q3 f3)
        = sB1 * ((q2 - 1) * sigmaPE q2 f2) * ((q2 - 1) * sigmaPE q3 f3) := by ring
      _ < sB1 * (q2 * q2 ^ f2) * (q2 * q3 ^ f3) :=
          Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt_2 hsB1_pos) h3 (by positivity)
      _ = sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) := by ring
  have hmul : 2 * B1 * (q2 - 1) ^ 2 < sB1 * q2 ^ 2 := by
    have h1 : 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3) < sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) := by
      calc 2 * B1 * (q2 - 1) ^ 2 * (q2 ^ f2 * q3 ^ f3)
          = (q2 - 1) ^ 2 * (2 * (B1 * q2 ^ f2 * q3 ^ f3)) := by ring
        _ < (q2 - 1) ^ 2 * ∑ d ∈ (B1 * q2 ^ f2 * q3 ^ f3).divisors, d :=
            Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by have := hq2.two_le; omega))
        _ < sB1 * q2 ^ 2 * (q2 ^ f2 * q3 ^ f3) := hsig_B1_ub
    exact Nat.lt_of_mul_lt_mul_right h1
  have hdv1_q2 : dv1 * q2 < 4 * B1 := by
    have h1 : sB1 + dv1 = 2 * B1 := by omega
    have hq2_sq : (q2 - 1) ^ 2 + 2 * q2 = q2 ^ 2 + 1 := by
      zify [show 1 ≤ q2 by omega]; ring
    have h2 : 2 * B1 * (q2 ^ 2 + 1) < sB1 * q2 ^ 2 + 4 * B1 * q2 := by
      have ha : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 ^ 2 + 1) := by rw [hq2_sq]
      have hb : 2 * B1 * ((q2 - 1) ^ 2 + 2 * q2) = 2 * B1 * (q2 - 1) ^ 2 + 4 * B1 * q2 := by ring
      omega
    have h3 : (sB1 + dv1) * q2 ^ 2 = sB1 * q2 ^ 2 + dv1 * q2 ^ 2 := by ring
    have hsub : dv1 * q2 ^ 2 < 4 * B1 * q2 := by
      rw [h1] at h3
      have h4 : 2 * B1 * (q2 ^ 2 + 1) = 2 * B1 * q2 ^ 2 + 2 * B1 := by ring
      omega
    have : (dv1 * q2) * q2 < (4 * B1) * q2 := by
      calc (dv1 * q2) * q2 = dv1 * q2 ^ 2 := by ring
        _ < 4 * B1 * q2 := hsub
    exact Nat.lt_of_mul_lt_mul_right this
  have hq2_lt : 9 * q2 < 2 * B1 := by
    have : 18 * q2 ≤ dv1 * q2 := Nat.mul_le_mul_right q2 hdv1_ge18
    omega
  omega

private lemma close_315_case (p : ℕ) (a : ℕ) (hp : p.Prime) (hp_lo : 179 ≤ p) (hp_hi : p ≤ 283)
    (ep : ℕ) (hep : 1 ≤ ep)
    (q1 f1 q2 f2 q3 f3 : ℕ)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3)
    (hpq1 : p + 2 ≤ q1) (hq1q2 : q1 + 2 ≤ q2) (hq2q3 : q2 + 2 ≤ q3)
    (hodd_p : Odd p) (hodd_q1 : Odd q1) (hodd_q2 : Odd q2) (hodd_q3 : Odd q3)
    (hn : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hweird : (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient)
    (hdv1_ok : ∀ (_ : (315 * p ^ ep * q1 ^ f1).Deficient),
      18 ≤ 2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) :
    False := by
  have _ := a; have _ := hodd_p; have _ := hodd_q1; have _ := hodd_q2; have _ := hodd_q3
  set B0 := 315 * p ^ ep
  set B1 := B0 * q1 ^ f1
  set B2 := B1 * q2 ^ f2
  set n := B2 * q3 ^ f3
  have hp0 := hp.pos; have hq10 := hq1.pos; have hq20 := hq2.pos; have hq30 := hq3.pos
  have hn_eq : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * p ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 = n := by dsimp [n, B2, B1, B0]
  rw [hn_eq] at hn hweird hdef
  have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hcop_315_of_gt : ∀ q : ℕ, q.Prime → 11 ≤ q → q.Coprime 315 := fun q hq hqlo =>
    hq.coprime_iff_not_dvd.mpr fun h => by
      rcases hq.dvd_mul.mp (by simpa using h : q ∣ 3 ^ 2 * 5 * 7) with h1 | h7
      · rcases hq.dvd_mul.mp h1 with h3 | h5
        · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
  have hp_315 : p.Coprime 315 := hcop_315_of_gt p hp (by omega)
  have hq1_315 : q1.Coprime 315 := hcop_315_of_gt q1 hq1 (by omega)
  have hq2_315 : q2.Coprime 315 := hcop_315_of_gt q2 hq2 (by omega)
  have hq3_315 : q3.Coprime 315 := hcop_315_of_gt q3 hq3 (by omega)
  have hq1_B0 : q1.Coprime B0 :=
    hq1_315.mul_right (((Nat.coprime_primes hq1 hp).mpr (by omega)).pow_right ep)
  have hq2_B1 : q2.Coprime B1 :=
    (hq2_315.mul_right (((Nat.coprime_primes hq2 hp).mpr (by omega)).pow_right ep)).mul_right
      (((Nat.coprime_primes hq2 hq1).mpr (by omega)).pow_right f1)
  have hq3_B2 : q3.Coprime B2 :=
    ((hq3_315.mul_right (((Nat.coprime_primes hq3 hp).mpr (by omega)).pow_right ep)).mul_right
      (((Nat.coprime_primes hq3 hq1).mpr (by omega)).pow_right f1)).mul_right
      (((Nat.coprime_primes hq3 hq2).mpr (by omega)).pow_right f2)
  have hB1_mem : B1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨by dsimp [n, B2]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_⟩
    calc B1 < B1 * q2 ^ f2 := lt_mul_of_one_lt_right hB1_pos (Nat.one_lt_pow hf2.ne' hq2.one_lt)
      _ = B2 := rfl
      _ < B2 * q3 ^ f3 := lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow hf3.ne' hq3.one_lt)
  have hB2_mem : B2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hB2_pos (Nat.one_lt_pow hf3.ne' hq3.one_lt)⟩
  have hB1_def : B1.Deficient := hdef B1 hB1_mem
  have hB2_def : B2.Deficient := hdef B2 hB2_mem
  have hsig_315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide
  have h6_dvd_sig : ∀ k, (315 : ℕ).Coprime k → 6 ∣ ∑ d ∈ (315 * k).divisors, d := fun k hk => by
    rw [sum_divisors_mul_coprime hk, hsig_315]; exact dvd_mul_of_dvd_left (by decide : 6 ∣ 624) _
  have h6_sig_B2 : 6 ∣ ∑ d ∈ B2.divisors, d := by
    dsimp [B2, B1, B0]; rw [mul_assoc, mul_assoc]
    exact h6_dvd_sig _ ((hp_315.symm.pow_right ep).mul_right ((hq1_315.symm.pow_right f1).mul_right (hq2_315.symm.pow_right f2)))
  have h6_sig_n : 6 ∣ ∑ d ∈ n.divisors, d := by
    dsimp [n, B2, B1, B0]; rw [mul_assoc, mul_assoc, mul_assoc]
    exact h6_dvd_sig _ ((hp_315.symm.pow_right ep).mul_right ((hq1_315.symm.pow_right f1).mul_right ((hq2_315.symm.pow_right f2).mul_right (hq3_315.symm.pow_right f3))))
  have h3_dvd_B2 : 3 ∣ B2 := by
    dsimp [B2, B1, B0]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _) _
  obtain ⟨hcovB0, hsumB0_ge⟩ := fullCov_315_p4 hp (by omega) (by omega) ep hep
  have hsumB0_half : B0 ≤ 2 * ∑ d ∈ B0.properDivisors, d := by dsimp [B0] at *; omega
  have hq1_le_1000 : q1 ≤ 1000 :=
    q1_le_1000_of_315 hp hp_lo hq1 hq2 hq3 hq1q2 hq2q3 (hp_315.symm.pow_right ep) hq1_B0 hq2_B1 hq3_B2
      (Nat.abundant_iff_sum_divisors.mp hweird.1)
  have hstep_q1 : 3 * q1 + 5 ≤ ∑ d ∈ B0.properDivisors, d := by
    have hpe : p ≤ p ^ ep := Nat.le_self_pow (by omega) p
    calc 3 * q1 + 5 ≤ 309 * p := by omega
      _ ≤ 309 * p ^ ep := Nat.mul_le_mul_left 309 hpe
      _ ≤ ∑ d ∈ B0.properDivisors, d := hsumB0_ge
  have hB0_ge10 : 10 ≤ B0 := by
    dsimp [B0]; exact le_trans (by decide : 10 ≤ 315) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp0))
  obtain ⟨hcovB1, hsumB1_ge⟩ := fullCov_mul_qpow_odd hB0_ge10 hq1 (by omega) hq1_B0 hcovB0 hsumB0_half hstep_q1 f1 hf1
  have hsumB1_half : B1 ≤ 2 * ∑ d ∈ B1.properDivisors, d := by
    dsimp [B1]
    calc B0 * q1 ^ f1 = q1 ^ f1 * B0 := by ring
      _ ≤ q1 ^ f1 * (2 * ∑ d ∈ B0.properDivisors, d) := Nat.mul_le_mul_left _ hsumB0_half
      _ = 2 * (q1 ^ f1 * ∑ d ∈ B0.properDivisors, d) := by ring
      _ ≤ 2 * ∑ d ∈ (B0 * q1 ^ f1).properDivisors, d := Nat.mul_le_mul_left 2 hsumB1_ge
  have hS1_ge : 309 * (p ^ ep * q1 ^ f1) ≤ ∑ d ∈ B1.properDivisors, d := by
    calc 309 * (p ^ ep * q1 ^ f1) = q1 ^ f1 * (309 * p ^ ep) := by ring
      _ ≤ q1 ^ f1 * ∑ d ∈ B0.properDivisors, d := Nat.mul_le_mul_left _ hsumB0_ge
      _ ≤ ∑ d ∈ B1.properDivisors, d := hsumB1_ge
  have hB1_eq : B1 = 315 * (p ^ ep * q1 ^ f1) := by dsimp [B1, B0]; ring
  have hB1_big : 315 * 179 * 181 ≤ B1 := by
    rw [hB1_eq]
    have h12 := Nat.mul_le_mul (le_trans (show 179 ≤ p by omega) (Nat.le_self_pow (by omega : ep ≠ 0) p))
      (le_trans (show 181 ≤ q1 by omega) (Nat.le_self_pow hf1.ne' q1))
    calc 315 * 179 * 181 = 315 * (179 * 181) := by ring
      _ ≤ 315 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 315 h12
  have hS1_big : 2 * B1 + 15 ≤ 3 * ∑ d ∈ B1.properDivisors, d := by
    have h12 : 179 * 181 ≤ p ^ ep * q1 ^ f1 :=
      Nat.mul_le_mul (le_trans (show 179 ≤ p by omega) (Nat.le_self_pow (by omega : ep ≠ 0) p))
        (le_trans (show 181 ≤ q1 by omega) (Nat.le_self_pow hf1.ne' q1))
    calc 2 * B1 + 15
        = 630 * (p ^ ep * q1 ^ f1) + 15 := by rw [hB1_eq]; ring
      _ ≤ 630 * (p ^ ep * q1 ^ f1) + 297 * (p ^ ep * q1 ^ f1) :=
          Nat.add_le_add_left (le_trans (by decide : 15 ≤ 297 * (179 * 181)) (Nat.mul_le_mul_left 297 h12)) _
      _ = 3 * (309 * (p ^ ep * q1 ^ f1)) := by ring
      _ ≤ 3 * ∑ d ∈ B1.properDivisors, d := Nat.mul_le_mul_left 3 hS1_ge
  have hq2_step : 3 * q2 + 5 ≤ ∑ d ∈ B1.properDivisors, d :=
    q2_step_of_315 hB1_pos hB1_def hq2 hq3 hq2q3 hq2_B1 hq3_B2
      (Nat.abundant_iff_sum_divisors.mp hweird.1) (hdv1_ok hB1_def) hS1_big hB1_big
  obtain ⟨hcovB2, hsumB2_ge⟩ := fullCov_mul_qpow_odd (by omega) hq2 (by omega) hq2_B1 hcovB1 hsumB1_half hq2_step f2 hf2
  have hsumB2_half : B2 ≤ 2 * ∑ d ∈ B2.properDivisors, d := by
    dsimp [B2]
    calc B1 * q2 ^ f2 = q2 ^ f2 * B1 := by ring
      _ ≤ q2 ^ f2 * (2 * ∑ d ∈ B1.properDivisors, d) := Nat.mul_le_mul_left _ hsumB1_half
      _ = 2 * (q2 ^ f2 * ∑ d ∈ B1.properDivisors, d) := by ring
      _ ≤ 2 * ∑ d ∈ (B1 * q2 ^ f2).properDivisors, d := Nat.mul_le_mul_left 2 hsumB2_ge
  have hB2_big : 315 * 179 * 181 * 183 ≤ B2 := by
    have hp_ge : 179 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
    have hq1_ge : 181 ≤ q1 ^ f1 := le_trans (show 181 ≤ q1 by omega) (Nat.le_self_pow (by omega) q1)
    have hq2_ge : 183 ≤ q2 ^ f2 := le_trans (show 183 ≤ q2 by omega) (Nat.le_self_pow (by omega) q2)
    have h123 := Nat.mul_le_mul (Nat.mul_le_mul hp_ge hq1_ge) hq2_ge
    calc 315 * 179 * 181 * 183 = 315 * (179 * 181 * 183) := by ring
      _ ≤ 315 * (p ^ ep * q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left 315 h123
      _ = B2 := by dsimp [B2, B1, B0]; ring
  by_cases hq3_small : 3 * q3 + 5 ≤ ∑ d ∈ B2.properDivisors, d
  · have hfc := (fullCov_mul_qpow_odd (by omega) hq3 (by omega) hq3_B2 hcovB2 hsumB2_half hq3_small f3 hf3).1
    have hsig_n_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
    set e := (∑ d ∈ n.divisors, d) - 2 * n
    have h6_e : 6 ∣ e := by
      have h6_2n : 6 ∣ 2 * n := by
        have h3n : 3 ∣ n := h3_dvd_B2.trans (dvd_mul_right B2 _)
        rcases h3n with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
      exact (Nat.dvd_sub_iff_left (le_of_lt hsig_n_gt) h6_2n).mpr h6_sig_n
    have he_lo : 3 ≤ e := by have := Nat.le_of_dvd (by omega) h6_e; omega
    have hsum_n_ge : e + 3 ≤ ∑ d ∈ n.properDivisors, d := by
      have := propsum hn_pos
      have hn_ge3 : 3 ≤ n := le_trans (by decide) (le_trans hB2_big (Nat.le_mul_of_pos_right B2 (Nat.pow_pos hq30)))
      omega
    obtain ⟨t, ht, hsum⟩ := hfc e he_lo (by show e ≤ (∑ x ∈ n.properDivisors, x) - 3; omega)
    exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 ht hsum)
  · have hf3_eq1 : f3 = 1 := by
      by_contra hne
      have hf3_ge2 : 2 ≤ f3 := by omega
      have hB2_num : 1867640355 ≤ B2 := le_trans (by norm_num) hB2_big
      have hq3_ge : 10 ^ 8 ≤ q3 := by omega
      have hbig : 10 ^ 21 ≤ n := by
        calc 10 ^ 21 ≤ (315 * 179 * 181 * 183) * (10 ^ 8) ^ 2 := by norm_num
          _ ≤ B2 * q3 ^ 2 := Nat.mul_le_mul hB2_big (Nat.pow_le_pow_left hq3_ge 2)
          _ ≤ B2 * q3 ^ f3 := Nat.mul_le_mul_left B2 (Nat.pow_le_pow_right hq30 hf3_ge2)
          _ = n := rfl
      exact not_lt_of_ge hbig hn
    dsimp [n] at hn hweird hdef h6_sig_n
    rw [hf3_eq1] at hn hweird hdef h6_sig_n
    simp only [pow_one] at hn hweird hdef h6_sig_n
    have hsig_n_gt : 2 * (B2 * q3) < ∑ d ∈ (B2 * q3).divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
    have h6_e : 6 ∣ (∑ d ∈ (B2 * q3).divisors, d) - 2 * (B2 * q3) := by
      have h6_2n : 6 ∣ 2 * (B2 * q3) := by
        rcases h3_dvd_B2.trans (dvd_mul_right B2 q3) with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
      exact (Nat.dvd_sub_iff_left (le_of_lt hsig_n_gt) h6_2n).mpr h6_sig_n
    have he6 : 6 ≤ (∑ d ∈ (B2 * q3).divisors, d) - 2 * (B2 * q3) := Nat.le_of_dvd (by omega) h6_e
    have hdv2_even : 2 ∣ 2 * B2 - ∑ d ∈ B2.divisors, d :=
      (Nat.dvd_sub_iff_left (le_of_lt (def_sig hB2_pos hB2_def)) (dvd_trans (by decide : 2 ∣ 6) h6_sig_B2)).mpr (dvd_mul_right 2 B2)
    have hdv2_ge2 : 2 ≤ 2 * B2 - ∑ d ∈ B2.divisors, d :=
      Nat.le_of_dvd (by have := def_sig hB2_pos hB2_def; omega) hdv2_even
    exact not_weird_mul_q_of_fullCov (by omega) hB2_def hcovB2 hsumB2_half
      hq3 (by omega) hq3_B2 hweird.1 he6 hdv2_ge2 hweird

private lemma conj_0 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (263, 1, false)] 265 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (263 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 263 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 263 1 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 263
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_1 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (181, 3, false)] 183 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (181 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 181 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 181 3 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 181
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
      refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
      exact (hq1.coprime_iff_not_dvd.mpr fun h => by
        rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
        · rcases hq1.dvd_mul.mp h1 with h3 | h5
          · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    by_cases hQ : 249 ≤ q1
    · have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
      have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
      have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
          624 * p * q1 * (p ^ ep * q1 ^ f1) := by
        rw [hsB1]
        calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
            = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
          _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
          _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
      have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by dsimp [p]; omega
      have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
          6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
        have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
        have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
            630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
          rw [← Nat.add_mul, h2]; congr 1; omega
        omega
      have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
        have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
        have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
        have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
        calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
          _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
          _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
              Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega))
    · have hlt_sig := def_sig (by positivity) hB1_def
      rw [hsB1] at hlt_sig ⊢
      have hmono_p := sigmaPE_mono_ratio (p := p) (a := 3) (b := ep) hp.pos (by omega)
      have hmono_q : sigmaPE q1 1 * q1 ^ f1 ≤ sigmaPE q1 f1 * q1 ^ 1 := sigmaPE_mono_ratio hq1.pos hf1_pos
      have h_base : 624 * sigmaPE p 3 * (q1 + 1) < 2 * 315 * p ^ 3 * q1 := by
        have h1 : 624 * sigmaPE p 3 * (q1 + 1) * (p ^ ep * q1 ^ f1) ≤ 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1) := by
          have hs1 : sigmaPE q1 1 = q1 + 1 := by simp [sigmaPE]; ring
          rw [hs1] at hmono_q
          calc 624 * sigmaPE p 3 * (q1 + 1) * (p ^ ep * q1 ^ f1)
              = 624 * (sigmaPE p 3 * p ^ ep) * ((q1 + 1) * q1 ^ f1) := by ring
            _ ≤ 624 * (sigmaPE p ep * p ^ 3) * (sigmaPE q1 f1 * q1 ^ 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 624 hmono_p) hmono_q
            _ = 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1) := by ring
        have h2 : 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1) < 2 * 315 * p ^ 3 * q1 * (p ^ ep * q1 ^ f1) := by
          have hpos_paq : 0 < p ^ 3 * q1 := by positivity
          calc 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1)
              < 2 * (315 * p ^ ep * q1 ^ f1) * (p ^ 3 * q1) := Nat.mul_lt_mul_of_pos_right hlt_sig hpos_paq
            _ = 2 * 315 * p ^ 3 * q1 * (p ^ ep * q1 ^ f1) := by ring
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
      have hsp_a : sigmaPE p 3 = 5962684 := by norm_num [sigmaPE]
      have hq_crit : 248 ≤ q1 := by rw [hsp_a] at h_base; norm_num at h_base; omega
      have hq_mem : q1 ∈ ([] : List ℕ) := by
        have hle : q1 ≤ 248 := by omega
        interval_cases q1 <;> first | decide | (exfalso; norm_num at hq1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem)

private lemma conj_2 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (257, 2, false)] 259 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (257 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 257 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 257 2 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 257
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_3 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (233, 2, false)] 235 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (233 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 233 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 233 2 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 233
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_4 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (241, 2, false)] 243 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (241 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 241 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 241 2 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 241
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_5 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (277, 1, false)] 279 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (277 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 277 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 277 1 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 277
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_6 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (229, 2, false)] 231 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (229 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 229 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 229 2 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 229
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_7 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (179, 3, false)] 181 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (179 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 179 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 179 3 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 179
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
      refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
      exact (hq1.coprime_iff_not_dvd.mpr fun h => by
        rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
        · rcases hq1.dvd_mul.mp h1 with h3 | h5
          · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    by_cases hQ : 253 ≤ q1
    · have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
      have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
      have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
          624 * p * q1 * (p ^ ep * q1 ^ f1) := by
        rw [hsB1]
        calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
            = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
          _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
          _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
      have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by dsimp [p]; omega
      have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
          6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
        have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
        have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
            630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
          rw [← Nat.add_mul, h2]; congr 1; omega
        omega
      have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
        have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
        have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
        have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
        calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
          _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
          _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
              Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega))
    · have hlt_sig := def_sig (by positivity) hB1_def
      rw [hsB1] at hlt_sig ⊢
      have hmono_p := sigmaPE_mono_ratio (p := p) (a := 3) (b := ep) hp.pos (by omega)
      have hmono_q : sigmaPE q1 1 * q1 ^ f1 ≤ sigmaPE q1 f1 * q1 ^ 1 := sigmaPE_mono_ratio hq1.pos hf1_pos
      have h_base : 624 * sigmaPE p 3 * (q1 + 1) < 2 * 315 * p ^ 3 * q1 := by
        have h1 : 624 * sigmaPE p 3 * (q1 + 1) * (p ^ ep * q1 ^ f1) ≤ 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1) := by
          have hs1 : sigmaPE q1 1 = q1 + 1 := by simp [sigmaPE]; ring
          rw [hs1] at hmono_q
          calc 624 * sigmaPE p 3 * (q1 + 1) * (p ^ ep * q1 ^ f1)
              = 624 * (sigmaPE p 3 * p ^ ep) * ((q1 + 1) * q1 ^ f1) := by ring
            _ ≤ 624 * (sigmaPE p ep * p ^ 3) * (sigmaPE q1 f1 * q1 ^ 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 624 hmono_p) hmono_q
            _ = 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1) := by ring
        have h2 : 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1) < 2 * 315 * p ^ 3 * q1 * (p ^ ep * q1 ^ f1) := by
          have hpos_paq : 0 < p ^ 3 * q1 := by positivity
          calc 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 3 * q1)
              < 2 * (315 * p ^ ep * q1 ^ f1) * (p ^ 3 * q1) := Nat.mul_lt_mul_of_pos_right hlt_sig hpos_paq
            _ = 2 * 315 * p ^ 3 * q1 * (p ^ ep * q1 ^ f1) := by ring
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
      have hsp_a : sigmaPE p 3 = 5767560 := by norm_num [sigmaPE]
      have hq_crit : 252 ≤ q1 := by rw [hsp_a] at h_base; norm_num at h_base; omega
      have hq_mem : q1 ∈ ([] : List ℕ) := by
        have hle : q1 ≤ 252 := by omega
        interval_cases q1 <;> first | decide | (exfalso; norm_num at hq1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem)

private lemma conj_8 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (233, 1, true)] 235 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  have hep_eq : ep = 1 := (hep_ex rfl).symm
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (233 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 233 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 233 1 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 233
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_9 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (199, 1, true)] 201 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  have hep_eq : ep = 1 := (hep_ex rfl).symm
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (199 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 199 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 199 1 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 199
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
      refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
      exact (hq1.coprime_iff_not_dvd.mpr fun h => by
        rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
        · rcases hq1.dvd_mul.mp h1 with h3 | h5
          · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    by_cases hQ : 223 ≤ q1
    · have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
      have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
      have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
          624 * p * q1 * (p ^ ep * q1 ^ f1) := by
        rw [hsB1]
        calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
            = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
          _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
          _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
      have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by dsimp [p]; omega
      have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
          6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
        have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
        have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
            630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
          rw [← Nat.add_mul, h2]; congr 1; omega
        omega
      have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
        have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
        have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
        have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
        calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
          _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
          _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
              Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega))
    · have hlt_sig := def_sig (by positivity) hB1_def
      rw [hsB1] at hlt_sig ⊢
      have hmono_p := sigmaPE_mono_ratio (p := p) (a := 1) (b := ep) hp.pos (by omega)
      have hmono_q : sigmaPE q1 1 * q1 ^ f1 ≤ sigmaPE q1 f1 * q1 ^ 1 := sigmaPE_mono_ratio hq1.pos hf1_pos
      have h_base : 624 * sigmaPE p 1 * (q1 + 1) < 2 * 315 * p ^ 1 * q1 := by
        have h1 : 624 * sigmaPE p 1 * (q1 + 1) * (p ^ ep * q1 ^ f1) ≤ 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 1 * q1) := by
          have hs1 : sigmaPE q1 1 = q1 + 1 := by simp [sigmaPE]; ring
          rw [hs1] at hmono_q
          calc 624 * sigmaPE p 1 * (q1 + 1) * (p ^ ep * q1 ^ f1)
              = 624 * (sigmaPE p 1 * p ^ ep) * ((q1 + 1) * q1 ^ f1) := by ring
            _ ≤ 624 * (sigmaPE p ep * p ^ 1) * (sigmaPE q1 f1 * q1 ^ 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 624 hmono_p) hmono_q
            _ = 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 1 * q1) := by ring
        have h2 : 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 1 * q1) < 2 * 315 * p ^ 1 * q1 * (p ^ ep * q1 ^ f1) := by
          have hpos_paq : 0 < p ^ 1 * q1 := by positivity
          calc 624 * sigmaPE p ep * sigmaPE q1 f1 * (p ^ 1 * q1)
              < 2 * (315 * p ^ ep * q1 ^ f1) * (p ^ 1 * q1) := Nat.mul_lt_mul_of_pos_right hlt_sig hpos_paq
            _ = 2 * 315 * p ^ 1 * q1 * (p ^ ep * q1 ^ f1) := by ring
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
      have hsp_a : sigmaPE p 1 = 200 := by norm_num [sigmaPE]
      have hq_crit : 219 ≤ q1 := by rw [hsp_a] at h_base; norm_num at h_base; omega
      have hq_mem : q1 ∈ ([] : List ℕ) := by
        have hle : q1 ≤ 222 := by omega
        interval_cases q1 <;> first | decide | (exfalso; norm_num at hq1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem)

private lemma conj_10 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (223, 1, true)] 225 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  have hep_eq : ep = 1 := (hep_ex rfl).symm
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (223 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 223 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 223 1 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 223
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

private lemma conj_11 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (257, 1, true)] 259 0 3 (10 ^ 21) := by
  dsimp only
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨pp, ep⟩, _ | _⟩⟩⟩⟩
  all_goals try cases hxs
  all_goals try (rename_i h3 hxs1; cases hxs1)
  all_goals try (rename_i h5 hxs2; cases hxs2)
  all_goals try (rename_i h7 hxs3; cases hxs3)
  all_goals try (rename_i hp_s hnil; cases hnil)
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  obtain ⟨_, hp3, he3_le, he3_ex⟩ := h3
  obtain ⟨_, hp5, he5_le, he5_ex⟩ := h5
  obtain ⟨_, hp7, he7_le, he7_ex⟩ := h7
  obtain ⟨hp_prime, hpp_eq, hep_le, hep_ex⟩ := hp_s
  dsimp only at hp3 hp5 hp7 hpp_eq he3_le he5_le he7_le hep_le he3_ex he5_ex he7_ex hep_ex
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbound hweird hdef
  rw [← hp3, ← hp5, ← hp7, ← hpp_eq] at hbound hweird hdef
  have he3 : e3 = 2 := (he3_ex rfl).symm
  have he5 : e5 = 1 := (he5_ex rfl).symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  subst he3; subst he5; subst he7
  have hep_eq : ep = 1 := (hep_ex rfl).symm
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_lo, _, hq1_p, hq1_odd, hf1_pos, hq2_lo, _, hq2_p, hq2_odd, hf2_pos, hq3_lo, _, hq3_p, hq3_odd, hf3_pos⟩ := hys
  have hnorm : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (257 ^ ep * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3))))) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 257 ^ ep * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
  rw [hnorm] at hbound hweird hdef
  exact close_315_case 257 1 (by norm_num) (by decide) (by decide) ep (by omega) q1 f1 q2 f2 q3 f3
    hq1_p hq2_p hq3_p hf1_pos hf2_pos hf3_pos (by omega) hq2_lo hq3_lo
    (by decide) hq1_odd hq2_odd hq3_odd hbound hweird hdef
    (by
    intro hB1_def
    let p : ℕ := 257
    have hp : p.Prime := by norm_num
    have hq1 : q1.Prime := hq1_p
    have hpq1 : p + 2 ≤ q1 := by omega
    have hcop_p : (315 : ℕ).Coprime (p ^ ep) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by norm_num))).pow_right ep
    have hsB1 : ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d = 624 * sigmaPE p ep * sigmaPE q1 f1 := by
      have hcop_q : (315 * p ^ ep).Coprime (q1 ^ f1) := by
        refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp hq1).mpr (by omega)).pow_left ep |>.pow_right f1)
        exact (hq1.coprime_iff_not_dvd.mpr fun h => by
          rcases hq1.dvd_mul.mp (by simpa using h : q1 ∣ 3 ^ 2 * 5 * 7) with h1 | h7
          · rcases hq1.dvd_mul.mp h1 with h3 | h5
            · have := Nat.le_of_dvd (by decide) (hq1.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega).symm.pow_right f1
      rw [sum_divisors_mul_coprime hcop_q, sum_divisors_mul_coprime hcop_p,
          (by decide : ∑ d ∈ (315 : ℕ).divisors, d = 624),
          sum_divisors_prime_pow_eq_sigmaPE hp ep, sum_divisors_prime_pow_eq_sigmaPE hq1 f1]
    have hlt_p := sigmaPE_mul_pred_lt (p := p) (e := ep) hp.two_le
    have hlt_q := sigmaPE_mul_pred_lt (p := q1) (e := f1) hq1.two_le
    have hsub : (p - 1) * (q1 - 1) * (∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≤
        624 * p * q1 * (p ^ ep * q1 ^ f1) := by
      rw [hsB1]
      calc (p - 1) * (q1 - 1) * (624 * sigmaPE p ep * sigmaPE q1 f1)
          = 624 * ((p - 1) * sigmaPE p ep) * ((q1 - 1) * sigmaPE q1 f1) := by ring
        _ ≤ 624 * (p * p ^ ep) * (q1 * q1 ^ f1) := Nat.mul_le_mul (Nat.mul_le_mul_left 624 hlt_p.le) hlt_q.le
        _ = 624 * p * q1 * (p ^ ep * q1 ^ f1) := by ring
    have hgap : 3 ≤ 105 * (p - 1) * (q1 - 1) - 104 * p * q1 := by
      dsimp [p]; omega
    have hdiff_mul : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1) - ∑ d ∈ (315 * p ^ ep * q1 ^ f1).divisors, d) ≥
        6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : (p - 1) * (q1 - 1) * (2 * (315 * p ^ ep * q1 ^ f1)) = 630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by ring
      have h2 : 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) = 630 * (p - 1) * (q1 - 1) - 624 * p * q1 := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      have h3 : 624 * p * q1 * (p ^ ep * q1 ^ f1) + 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) =
          630 * (p - 1) * (q1 - 1) * (p ^ ep * q1 ^ f1) := by
        rw [← Nat.add_mul, h2]; congr 1; omega
      omega
    have h18 : (p - 1) * (q1 - 1) * 18 ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) := by
      have hpe : p - 1 ≤ p ^ ep := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      have hqf : q1 - 1 ≤ q1 ^ f1 := le_trans (by omega) (Nat.le_self_pow (by omega) q1)
      have hpq_ge : (p - 1) * (q1 - 1) ≤ p ^ ep * q1 ^ f1 := Nat.mul_le_mul hpe hqf
      calc (p - 1) * (q1 - 1) * 18 = 18 * ((p - 1) * (q1 - 1)) := by ring
        _ ≤ 18 * (p ^ ep * q1 ^ f1) := Nat.mul_le_mul_left 18 hpq_ge
        _ ≤ 6 * (105 * (p - 1) * (q1 - 1) - 104 * p * q1) * (p ^ ep * q1 ^ f1) :=
            Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h18 hdiff_mul) (Nat.mul_pos (by omega) (by omega)))

theorem main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1.H3
  dsimp only
  exact ⟨conj_0, conj_1, conj_2, conj_3, conj_4, conj_5, conj_6, conj_7, conj_8, conj_9, conj_10, conj_11⟩
end E470_315_R1_H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1.H3 := E470_315_R1_H3.main_proof

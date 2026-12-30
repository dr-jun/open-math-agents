import OMAStatements.S_mo_65799_c2
import Mathlib

namespace OMA.Proof_mo_65799_c2

open OMA.S_mo_65799_c2

private lemma dvd_of_prime_three_mod_four {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    have h0 : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    simpa [Int.cast_add, Int.cast_pow] using h0
  have hx : (x : ZMod p) = 0 := by
    by_contra hxn
    have hyn : (y : ZMod p) ≠ 0 := by
      intro h0; rw [h0] at hz; simp [pow_two] at hz; exact hxn hz
    have hsq : ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2 = -1 := by
      field_simp [hyn]
      linear_combination hz
    have hne := (ZMod.exists_sq_eq_neg_one_iff (p := p)).not.mpr (by omega)
    exact hne ⟨(x : ZMod p) * (y : ZMod p)⁻¹, by rw [← pow_two]; exact hsq.symm⟩
  have hy : (y : ZMod p) = 0 := by
    rw [hx] at hz; simp [pow_two] at hz; exact hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy⟩

private lemma even_padicValNat_of_sum_two_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∀ (N : ℕ) (x y : ℤ), 0 < N → (N : ℤ) = x ^ 2 + y ^ 2 → Even (padicValNat p N) := by
  have : Fact p.Prime := ⟨hp⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x y hNpos hxy
    by_cases hpd : p ∣ N
    · have hpxy : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by rw [← hxy]; exact Int.natCast_dvd_natCast.mpr hpd
      obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := dvd_of_prime_three_mod_four hp hp4 hpxy
      have hp2N : p * p ∣ N := Int.natCast_dvd_natCast.mp ⟨x' ^ 2 + y' ^ 2, by rw [hxy, hx', hy']; push_cast; ring⟩
      have hpos' : 0 < N / (p * p) := Nat.div_pos (Nat.le_of_dvd hNpos hp2N) (mul_pos hp.pos hp.pos)
      have hlt : N / (p * p) < N := Nat.div_lt_self hNpos (by nlinarith [hp.two_le])
      have hxy' : ((N / (p * p) : ℕ) : ℤ) = x' ^ 2 + y' ^ 2 := by
        have h1 : (p : ℤ) * (p : ℤ) * ((N / (p * p) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) * (x' ^ 2 + y' ^ 2) := by
          have hm : (p : ℤ) * (p : ℤ) * ((N / (p * p) : ℕ) : ℤ) = (N : ℤ) := by
            have := Nat.mul_div_cancel' hp2N; exact_mod_cast this
          rw [hm, hxy, hx', hy']; ring
        exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)) h1
      have hev' := ih (N / (p * p)) hlt x' y' hpos' hxy'
      have hval : padicValNat p N = 2 + padicValNat p (N / (p * p)) := by
        have hm : N = (p * p) * (N / (p * p)) := (Nat.mul_div_cancel' hp2N).symm
        conv_lhs => rw [hm]
        rw [padicValNat.mul (mul_ne_zero hp.ne_zero hp.ne_zero) hpos'.ne',
            padicValNat.mul hp.ne_zero hp.ne_zero, padicValNat.self hp.one_lt]
      rw [hval]
      rcases hev' with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    · rw [padicValNat.eq_zero_of_not_dvd hpd]; exact Even.zero

private lemma gauss_norm_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def, pow_two]

private lemma gauss_prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm = p) : Prime π := by
  have hirr : Irreducible π := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
      rw [hnorm] at h1
      have : p = 1 := by omega
      exact hp.ne_one this
    · intro a b hab
      have hn : a.norm * b.norm = p := by
        rw [← Zsqrtd.norm_mul, ← hab, hnorm]
      have ha0 : 0 ≤ a.norm := by rw [gauss_norm_eq]; positivity
      have hb0 : 0 ≤ b.norm := by rw [gauss_norm_eq]; positivity
      have hna : a.norm.natAbs * b.norm.natAbs = p := by
        have := congrArg Int.natAbs hn
        simpa [Int.natAbs_mul] using this
      rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hna.symm⟩ with h1 | hp'
      · left; exact Zsqrtd.norm_eq_one_iff.mp (by omega)
      · right
        have h2 : b.norm.natAbs = 1 := by
          rw [hp'] at hna
          exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [mul_one] using hna)
        exact Zsqrtd.norm_eq_one_iff.mp (by omega)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private lemma gauss_dvd_of_prime_dvd_norm {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (β : GaussianInt) (hd : (p : ℤ) ∣ β.norm) :
    ∃ γ : GaussianInt, γ.norm = p ∧ γ ∣ β := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : ∃ r s : ℕ, r ^ 2 + s ^ 2 = p := Nat.Prime.sq_add_sq (p := p) (by omega)
  rcases hsq with ⟨r, s, hrs⟩
  let π : GaussianInt := ⟨r, s⟩
  have hπn : π.norm = p := by
    rw [gauss_norm_eq]; dsimp [π]; exact_mod_cast hrs
  have hπp : Prime π := gauss_prime_of_norm_prime hp hπn
  have hmul : π * star π = (p : GaussianInt) := by
    have hrsz : (r : ℤ) ^ 2 + (s : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hrs
    ext
    · simp [π, star, pow_two] at hrsz ⊢; linarith
    · simp [π, star]; ring
  have hnorm_mul : β * star β = (β.norm : GaussianInt) := by
    ext <;> (simp [Zsqrtd.norm_def]; try ring)
  have hdvd : π ∣ β * star β := by
    rw [hnorm_mul]
    rcases hd with ⟨k, hk⟩
    refine ⟨star π * (k : GaussianInt), ?_⟩
    rw [← mul_assoc, hmul]
    push_cast [hk]
    rfl
  rcases hπp.dvd_or_dvd hdvd with h | h
  · exact ⟨π, hπn, h⟩
  · refine ⟨star π, ?_, ?_⟩
    · rw [← hπn]; simp [Zsqrtd.norm_def]
    · rcases h with ⟨q, hq⟩
      exact ⟨star q, by simpa using congrArg star hq⟩

private lemma two_dvd_gauss_of_dvd_norm (β : GaussianInt) (hd : (2 : ℤ) ∣ β.norm) :
    (⟨1, 1⟩ : GaussianInt) ∣ β := by
  rw [gauss_norm_eq] at hd
  have hpar : (2 : ℤ) ∣ β.re + β.im := by
    rcases Int.even_or_odd (β.re + β.im) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, by omega⟩
    · exfalso; have : (β.re + β.im) ^ 2 = β.re ^ 2 + β.im ^ 2 + 2 * (β.re * β.im) := by ring
      rw [ht] at this; rcases hd with ⟨k, hk⟩; ring_nf at this; omega
  have hpar2 : (2 : ℤ) ∣ β.im - β.re := by omega
  rcases hpar with ⟨u, hu⟩
  rcases hpar2 with ⟨v, hv⟩
  exact ⟨⟨u, v⟩, by ext <;> simp <;> omega⟩

private lemma split_gaussian : ∀ (A : ℕ) (β : GaussianInt),
    (A : ℤ) ∣ β.norm → (∃ x y : ℤ, (A : ℤ) = x ^ 2 + y ^ 2) →
    ∃ z w : GaussianInt, z * w = β ∧ z.norm = A := by
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro β hA_dvd hA_sq
    by_cases hA0 : A = 0
    · subst hA0
      have h0 : β.norm = 0 := by simpa using hA_dvd
      have hβ0 : β = 0 := by
        rw [gauss_norm_eq] at h0
        ext <;> (change _ = (0 : ℤ); nlinarith)
      exact ⟨0, 0, by simp [hβ0], by simp⟩
    by_cases hA1 : A = 1
    · subst hA1; exact ⟨1, β, by simp, by simp⟩
    obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd hA1
    rcases hA_sq with ⟨x, y, hxy⟩
    have hpxy : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by rw [← hxy]; exact Int.natCast_dvd_natCast.mpr hpA
    have hpβ : (p : ℤ) ∣ β.norm := dvd_trans (Int.natCast_dvd_natCast.mpr hpA) hA_dvd
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨β', hβ'⟩ := two_dvd_gauss_of_dvd_norm β hpβ
      obtain ⟨z0, hz0⟩ := two_dvd_gauss_of_dvd_norm ⟨x, y⟩ (by rw [gauss_norm_eq]; exact hpxy)
      have h2A : (2 : ℤ) * ((A / 2 : ℕ) : ℤ) = (A : ℤ) := by
        have := Nat.mul_div_cancel' hpA; exact_mod_cast this
      have hA'_sq : ∃ x' y' : ℤ, ((A / 2 : ℕ) : ℤ) = x' ^ 2 + y' ^ 2 := by
        refine ⟨z0.re, z0.im, ?_⟩
        have hn : (⟨x, y⟩ : GaussianInt).norm = 2 * z0.norm := by
          rw [hz0, Zsqrtd.norm_mul]; simp [gauss_norm_eq]
        rw [gauss_norm_eq, gauss_norm_eq] at hn
        dsimp at hn
        linarith [hxy, h2A, hn]
      have hA'_dvd : ((A / 2 : ℕ) : ℤ) ∣ β'.norm := by
        have hn : β.norm = 2 * β'.norm := by
          rw [hβ', Zsqrtd.norm_mul]; simp [gauss_norm_eq]
        rcases hA_dvd with ⟨k, hk⟩
        exact ⟨k, by rw [← h2A] at hk; linarith [hn, hk]⟩
      have hlt : A / 2 < A := Nat.div_lt_self (Nat.pos_of_ne_zero hA0) (by omega)
      obtain ⟨z', w, hzw, hz'n⟩ := ih (A / 2) hlt β' hA'_dvd hA'_sq
      refine ⟨⟨1, 1⟩ * z', w, by rw [mul_assoc, hzw, ← hβ'], ?_⟩
      rw [Zsqrtd.norm_mul, hz'n]
      simpa [gauss_norm_eq] using h2A
    · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      by_cases hp4 : p % 4 = 1
      · obtain ⟨γ, hγn, β', hβ'⟩ := gauss_dvd_of_prime_dvd_norm hp hp4 β hpβ
        obtain ⟨δ, hδn, z0, hz0⟩ := gauss_dvd_of_prime_dvd_norm hp hp4 ⟨x, y⟩ (by rw [gauss_norm_eq]; exact hpxy)
        have hpA_int : (p : ℤ) * ((A / p : ℕ) : ℤ) = (A : ℤ) := by
          have := Nat.mul_div_cancel' hpA; exact_mod_cast this
        have hA'_sq : ∃ x' y' : ℤ, ((A / p : ℕ) : ℤ) = x' ^ 2 + y' ^ 2 := by
          refine ⟨z0.re, z0.im, ?_⟩
          have hn : (⟨x, y⟩ : GaussianInt).norm = (p : ℤ) * z0.norm := by
            rw [hz0, Zsqrtd.norm_mul, hδn]
          rw [gauss_norm_eq, gauss_norm_eq] at hn
          exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) (by dsimp at hn; linarith [hxy, hpA_int, hn])
        have hA'_dvd : ((A / p : ℕ) : ℤ) ∣ β'.norm := by
          have hn : β.norm = (p : ℤ) * β'.norm := by
            rw [hβ', Zsqrtd.norm_mul, hγn]
          rcases hA_dvd with ⟨k, hk⟩
          refine ⟨k, mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) ?_⟩
          calc (p : ℤ) * β'.norm = β.norm := hn.symm
            _ = (A : ℤ) * k := hk
            _ = (p : ℤ) * ((A / p : ℕ) : ℤ) * k := by rw [← hpA_int]
            _ = (p : ℤ) * (((A / p : ℕ) : ℤ) * k) := by ring
        have hlt : A / p < A := Nat.div_lt_self (Nat.pos_of_ne_zero hA0) hp.one_lt
        obtain ⟨z', w, hzw, hz'n⟩ := ih (A / p) hlt β' hA'_dvd hA'_sq
        refine ⟨γ * z', w, by rw [mul_assoc, hzw, ← hβ'], ?_⟩
        rw [Zsqrtd.norm_mul, hγn, hz'n, hpA_int]
      · have hp43 : p % 4 = 3 := by omega
        obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := dvd_of_prime_three_mod_four hp hp43 hpxy
        have hp2A : p * p ∣ A :=
          Int.natCast_dvd_natCast.mp ⟨x' ^ 2 + y' ^ 2, by rw [hxy, hx', hy']; push_cast; ring⟩
        have hp2A_int : (p : ℤ) * (p : ℤ) * ((A / (p * p) : ℕ) : ℤ) = (A : ℤ) := by
          have := Nat.mul_div_cancel' hp2A; exact_mod_cast this
        have hA'_sq : ∃ a b : ℤ, ((A / (p * p) : ℕ) : ℤ) = a ^ 2 + b ^ 2 := by
          refine ⟨x', y', ?_⟩
          have hmul : (p : ℤ) * (p : ℤ) * ((A / (p * p) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) * (x' ^ 2 + y' ^ 2) := by
            rw [hp2A_int, hxy, hx', hy']; ring
          exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)) hmul
        obtain ⟨⟨br, hbr⟩, ⟨bi, hbi⟩⟩ := dvd_of_prime_three_mod_four hp hp43 (by rw [← gauss_norm_eq]; exact hpβ)
        let β' : GaussianInt := ⟨br, bi⟩
        have hβ' : β = (p : GaussianInt) * β' := by ext <;> simp [β', hbr, hbi]
        have hn : β.norm = (p : ℤ) * (p : ℤ) * β'.norm := by
          rw [hβ', Zsqrtd.norm_mul]; simp [gauss_norm_eq, pow_two]
        have hA'_dvd : ((A / (p * p) : ℕ) : ℤ) ∣ β'.norm := by
          rcases hA_dvd with ⟨k, hk⟩
          refine ⟨k, mul_left_cancel₀ (mul_ne_zero (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)) ?_⟩
          calc (p : ℤ) * (p : ℤ) * β'.norm = β.norm := hn.symm
            _ = (A : ℤ) * k := hk
            _ = (p : ℤ) * (p : ℤ) * ((A / (p * p) : ℕ) : ℤ) * k := by rw [← hp2A_int]
            _ = (p : ℤ) * (p : ℤ) * (((A / (p * p) : ℕ) : ℤ) * k) := by ring
        have hlt : A / (p * p) < A := Nat.div_lt_self (Nat.pos_of_ne_zero hA0) (by nlinarith [hp.two_le])
        obtain ⟨z', w, hzw, hz'n⟩ := ih (A / (p * p)) hlt β' hA'_dvd hA'_sq
        refine ⟨(p : GaussianInt) * z', w, by rw [mul_assoc, hzw, ← hβ'], ?_⟩
        rw [Zsqrtd.norm_mul, hz'n]
        have hpn : (p : GaussianInt).norm = (p : ℤ) * (p : ℤ) := by simp [gauss_norm_eq, pow_two]
        rw [hpn, hp2A_int]

private lemma sum_two_sq_of_even_val : ∀ (A : ℕ), 0 < A →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (padicValNat p A)) →
    ∃ x y : ℤ, (A : ℤ) = x ^ 2 + y ^ 2 := by
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro hApos hev
    by_cases hA1 : A = 1
    · subst hA1; exact ⟨1, 0, by norm_num⟩
    obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd hA1
    have : Fact p.Prime := ⟨hp⟩
    have hmul_sq : ∀ {U V : ℕ}, (∃ x y : ℤ, (U : ℤ) = x ^ 2 + y ^ 2) →
        (∃ x y : ℤ, (V : ℤ) = x ^ 2 + y ^ 2) →
        ∃ x y : ℤ, ((U * V : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
      rintro U V ⟨x1, y1, h1⟩ ⟨x2, y2, h2⟩
      exact ⟨x1 * x2 - y1 * y2, x1 * y2 + y1 * x2, by push_cast; rw [h1, h2]; ring⟩
    by_cases hp4 : p % 4 = 3
    · have hv_even : Even (padicValNat p A) := hev p hp hp4
      have hv_pos : 0 < padicValNat p A := one_le_padicValNat_of_dvd hApos.ne' hpA
      have h2le : 2 ≤ padicValNat p A := by rcases hv_even with ⟨t, ht⟩; omega
      have hp2A : p * p ∣ A := by rw [← pow_two]; exact (padicValNat_dvd_iff_le hApos.ne').mpr h2le
      have hpos' : 0 < A / (p * p) := Nat.div_pos (Nat.le_of_dvd hApos hp2A) (mul_pos hp.pos hp.pos)
      have hev' : ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (padicValNat q (A / (p * p))) := by
        intro q hq hq4
        have : Fact q.Prime := ⟨hq⟩
        have hmul_eq : A = (p * p) * (A / (p * p)) := (Nat.mul_div_cancel' hp2A).symm
        have hval : padicValNat q A = padicValNat q (p * p) + padicValNat q (A / (p * p)) := by
          conv_lhs => rw [hmul_eq]
          rw [padicValNat.mul (mul_ne_zero hp.ne_zero hp.ne_zero) hpos'.ne']
        have hqpp : Even (padicValNat q (p * p)) := by
          rw [padicValNat.mul hp.ne_zero hp.ne_zero]; exact ⟨padicValNat q p, by ring⟩
        have hqA := hev q hq hq4
        rw [hval] at hqA
        exact (Nat.even_add.mp hqA).mp hqpp
      have hlt : A / (p * p) < A := Nat.div_lt_self hApos (by nlinarith [hp.two_le])
      obtain ⟨x, y, hxy⟩ := ih (A / (p * p)) hlt hpos' hev'
      refine ⟨(p : ℤ) * x, (p : ℤ) * y, ?_⟩
      have hmul_eq : (A : ℤ) = (p : ℤ) * (p : ℤ) * ((A / (p * p) : ℕ) : ℤ) := by
        have := Nat.mul_div_cancel' hp2A; exact_mod_cast this.symm
      rw [hmul_eq, hxy]; ring
    · have hp_sq : ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 := by
        by_cases hp2 : p = 2
        · subst hp2; exact ⟨1, 1, by norm_num⟩
        · obtain ⟨r, s, hrs⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3)
          exact ⟨r, s, by exact_mod_cast hrs.symm⟩
      have hpos' : 0 < A / p := Nat.div_pos (Nat.le_of_dvd hApos hpA) hp.pos
      have hev' : ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (padicValNat q (A / p)) := by
        intro q hq hq4
        have : Fact q.Prime := ⟨hq⟩
        have hqp : q ≠ p := by intro h; subst h; exact hp4 hq4
        have hmul_eq : A = p * (A / p) := (Nat.mul_div_cancel' hpA).symm
        have hval : padicValNat q A = padicValNat q p + padicValNat q (A / p) := by
          conv_lhs => rw [hmul_eq]
          rw [padicValNat.mul hp.ne_zero hpos'.ne']
        have h0 : padicValNat q p = 0 :=
          padicValNat.eq_zero_of_not_dvd (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd))
        rw [h0, zero_add] at hval
        rw [← hval]; exact hev q hq hq4
      have hlt : A / p < A := Nat.div_lt_self hApos hp.one_lt
      have hmul_eq : p * (A / p) = A := Nat.mul_div_cancel' hpA
      rw [← hmul_eq]
      exact hmul_sq hp_sq (ih (A / p) hlt hpos' hev')

private lemma part1 (a b c d : ℤ) :
    (∃ m n p q : ℤ, param m n p q = (a, b, c, d)) ↔
      (a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2 ∧ 2 ∣ b ∧ 2 ∣ c ∧ 0 ≤ d ∧
        (∃ x y : ℤ, d + a = 2 * (x ^ 2 + y ^ 2)) ∧ (∃ u v : ℤ, d - a = 2 * (u ^ 2 + v ^ 2))) := by
  constructor
  · rintro ⟨m, n, p, q, h⟩
    simp only [param, Prod.mk.injEq] at h
    rcases h with ⟨ha, hb, hc, hd⟩
    refine ⟨by rw [← ha, ← hb, ← hc, ← hd]; ring,
            ⟨m * q + n * p, by rw [← hb]⟩,
            ⟨n * q - m * p, by rw [← hc]⟩,
            by rw [← hd]; positivity,
            ⟨m, n, by rw [← hd, ← ha]; ring⟩,
            ⟨p, q, by rw [← hd, ← ha]; ring⟩⟩
  · rintro ⟨heq, ⟨b1, hb1⟩, ⟨c1, hc1⟩, hd0, ⟨x, y, hxy⟩, ⟨u, v, huv⟩⟩
    set A : ℕ := (x ^ 2 + y ^ 2).toNat
    have hA_cast : (A : ℤ) = x ^ 2 + y ^ 2 := Int.toNat_of_nonneg (by positivity)
    set B : ℕ := (u ^ 2 + v ^ 2).toNat
    have hB_cast : (B : ℤ) = u ^ 2 + v ^ 2 := Int.toNat_of_nonneg (by positivity)
    have hAB : (A : ℤ) * (B : ℤ) = b1 ^ 2 + c1 ^ 2 := by
      have h1 : (2 * (A : ℤ)) * (2 * (B : ℤ)) = 4 * (b1 ^ 2 + c1 ^ 2) := by
        rw [hA_cast, hB_cast, ← hxy, ← huv]; rw [hb1, hc1] at heq; nlinarith [heq]
      linarith
    by_cases hA_zero : A = 0
    · have hda0 : d + a = 0 := by rw [hxy, ← hA_cast, hA_zero]; simp
      have hbc0 : b1 ^ 2 + c1 ^ 2 = 0 := by rw [← hAB, hA_zero]; simp
      have hb10 : b1 = 0 := by nlinarith
      have hc10 : c1 = 0 := by nlinarith
      refine ⟨0, 0, u, v, ?_⟩
      simp only [param, Prod.mk.injEq]
      refine ⟨by linarith [huv, hda0], by rw [hb1, hb10]; ring, by rw [hc1, hc10]; ring, by linarith [huv, hda0]⟩
    · let β : GaussianInt := ⟨b1, c1⟩
      have hA_dvd : (A : ℤ) ∣ β.norm := ⟨B, by rw [gauss_norm_eq]; exact hAB.symm⟩
      obtain ⟨z, w, hzw, hzn⟩ := split_gaussian A β hA_dvd ⟨x, y, hA_cast⟩
      have hwn : w.norm = (B : ℤ) := by
        have hmul : (A : ℤ) * w.norm = (A : ℤ) * (B : ℤ) := by
          rw [← hzn, ← Zsqrtd.norm_mul, hzw, gauss_norm_eq]; dsimp [β]; rw [← hAB, hzn]
        exact mul_left_cancel₀ (by exact_mod_cast hA_zero) hmul
      refine ⟨z.re, z.im, -w.im, w.re, ?_⟩
      have hzn' : z.re ^ 2 + z.im ^ 2 = (A : ℤ) := by rwa [gauss_norm_eq] at hzn
      have hwn' : w.re ^ 2 + w.im ^ 2 = (B : ℤ) := by rwa [gauss_norm_eq] at hwn
      have hre : z.re * w.re - z.im * w.im = b1 := by
        have := congrArg Zsqrtd.re hzw; simp [β] at this; linarith
      have him : z.re * w.im + z.im * w.re = c1 := by
        have := congrArg Zsqrtd.im hzw; simpa [β] using this
      simp only [param, Prod.mk.injEq]
      exact ⟨by linarith [hzn', hwn', hA_cast, hB_cast, hxy, huv],
             by linarith [hre, hb1],
             by linarith [him, hc1],
             by linarith [hzn', hwn', hA_cast, hB_cast, hxy, huv]⟩

private lemma mod4_sq_cases (t : ℤ) : t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
  have h1 := Int.emod_nonneg t (by norm_num : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos t (by norm_num : (0 : ℤ) < 4)
  have hsq : t ^ 2 % 4 = (t % 4) ^ 2 % 4 := by rw [pow_two, Int.mul_emod, pow_two]
  rw [hsq]
  interval_cases (t % 4) <;> norm_num

private lemma mod4_sq_zero_iff (t : ℤ) : t ^ 2 % 4 = 0 ↔ Even t := by
  constructor
  · intro h; rcases Int.even_or_odd t with he | ⟨k, hk⟩
    · exact he
    · rw [hk] at h; ring_nf at h; omega
  · rintro ⟨k, hk⟩; rw [hk]; ring_nf; omega

private lemma part2 (a b c d : ℤ) (heq : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2) (hprim : Primitive a b c d) :
    (Odd a ∧ Even b ∧ Even c) ∨ (Even a ∧ Odd b ∧ Even c) ∨ (Even a ∧ Even b ∧ Odd c) := by
  have hsum : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = d ^ 2 % 4 := by rw [heq]
  have ha := mod4_sq_cases a; have hb := mod4_sq_cases b; have hc := mod4_sq_cases c; have hd := mod4_sq_cases d
  rcases Int.even_or_odd a with hae | hao <;>
  rcases Int.even_or_odd b with hbe | hbo <;>
  rcases Int.even_or_odd c with hce | hco
  · exfalso
    have ha4 := (mod4_sq_zero_iff a).mpr hae
    have hb4 := (mod4_sq_zero_iff b).mpr hbe
    have hc4 := (mod4_sq_zero_iff c).mpr hce
    have hde : Even d := (mod4_sq_zero_iff d).mp (by omega)
    have h2u : IsUnit (2 : ℤ) := hprim 2 hae.two_dvd hbe.two_dvd hce.two_dvd hde.two_dvd
    rcases Int.isUnit_iff.mp h2u with h | h <;> norm_num at h
  · exact Or.inr (Or.inr ⟨hae, hbe, hco⟩)
  · exact Or.inr (Or.inl ⟨hae, hbo, hce⟩)
  · exfalso
    have := (mod4_sq_zero_iff a).mpr hae
    have : b ^ 2 % 4 = 1 := hb.resolve_left fun h => (Int.not_even_iff_odd.mpr hbo) ((mod4_sq_zero_iff b).mp h)
    have : c ^ 2 % 4 = 1 := hc.resolve_left fun h => (Int.not_even_iff_odd.mpr hco) ((mod4_sq_zero_iff c).mp h)
    omega
  · exact Or.inl ⟨hao, hbe, hce⟩
  · exfalso
    have : a ^ 2 % 4 = 1 := ha.resolve_left fun h => (Int.not_even_iff_odd.mpr hao) ((mod4_sq_zero_iff a).mp h)
    have := (mod4_sq_zero_iff b).mpr hbe
    have : c ^ 2 % 4 = 1 := hc.resolve_left fun h => (Int.not_even_iff_odd.mpr hco) ((mod4_sq_zero_iff c).mp h)
    omega
  · exfalso
    have : a ^ 2 % 4 = 1 := ha.resolve_left fun h => (Int.not_even_iff_odd.mpr hao) ((mod4_sq_zero_iff a).mp h)
    have : b ^ 2 % 4 = 1 := hb.resolve_left fun h => (Int.not_even_iff_odd.mpr hbo) ((mod4_sq_zero_iff b).mp h)
    have := (mod4_sq_zero_iff c).mpr hce
    omega
  · exfalso
    have : a ^ 2 % 4 = 1 := ha.resolve_left fun h => (Int.not_even_iff_odd.mpr hao) ((mod4_sq_zero_iff a).mp h)
    have : b ^ 2 % 4 = 1 := hb.resolve_left fun h => (Int.not_even_iff_odd.mpr hbo) ((mod4_sq_zero_iff b).mp h)
    have : c ^ 2 % 4 = 1 := hc.resolve_left fun h => (Int.not_even_iff_odd.mpr hco) ((mod4_sq_zero_iff c).mp h)
    omega

private lemma part3 (a b c d : ℤ) (heq : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2)
    (hprim : Primitive a b c d) (hao : Odd a) (hdpos : 0 < d) :
    ∃ m n p q : ℤ, param m n p q = (a, b, c, d) := by
  have hp2 := part2 a b c d heq hprim
  have ⟨hbe, hce⟩ : Even b ∧ Even c := by
    rcases hp2 with ⟨_, hb, hc⟩ | ⟨hae, _, _⟩ | ⟨hae, _, _⟩
    · exact ⟨hb, hc⟩
    · exact False.elim ((Int.not_even_iff_odd.mpr hao) hae)
    · exact False.elim ((Int.not_even_iff_odd.mpr hao) hae)
  have hdo : Odd d := by
    rcases Int.even_or_odd d with hde | h
    · exfalso
      rcases hao with ⟨ka, hka⟩; rcases hbe with ⟨kb, hkb⟩; rcases hce with ⟨kc, hkc⟩; rcases hde with ⟨kd, hkd⟩
      have : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = d ^ 2 % 4 := by rw [heq]
      rw [hka, hkb, hkc, hkd] at this; ring_nf at this; omega
    · exact h
  rcases hbe with ⟨b1, hb1⟩; rcases hce with ⟨c1, hc1⟩
  rcases hdo.add_odd hao with ⟨Ai, hAi⟩
  rcases hdo.sub_odd hao with ⟨Bi, hBi⟩
  have hAi0 : 0 ≤ Ai := by nlinarith [heq, hb1, hc1, hAi, hBi, hdpos]
  have hBi0 : 0 ≤ Bi := by nlinarith [heq, hb1, hc1, hAi, hBi, hdpos]
  set A : ℕ := Ai.toNat
  set B : ℕ := Bi.toNat
  have hAc : (A : ℤ) = Ai := Int.toNat_of_nonneg hAi0
  have hBc : (B : ℤ) = Bi := Int.toNat_of_nonneg hBi0
  have hAB_int : (A : ℤ) * (B : ℤ) = b1 ^ 2 + c1 ^ 2 := by
    rw [hAc, hBc]; rw [hb1, hc1] at heq; nlinarith [heq, hAi, hBi]
  have hnot_both : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ A ∧ p ∣ B) := by
    rintro p hp hp4 ⟨hpA, hpB⟩
    have hpda : (p : ℤ) ∣ d + a := by rw [hAi, ← hAc, ← two_mul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpA) 2
    have hpdm : (p : ℤ) ∣ d - a := by rw [hBi, ← hBc, ← two_mul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpB) 2
    have hp2d : (p : ℤ) ∣ 2 * d := by rw [show 2 * d = (d + a) + (d - a) by ring]; exact dvd_add hpda hpdm
    have hp2a : (p : ℤ) ∣ 2 * a := by rw [show 2 * a = (d + a) - (d - a) by ring]; exact dvd_sub hpda hpdm
    have hp_prime_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hnot2 : ¬ (p : ℤ) ∣ 2 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h)
      omega
    have hpd : (p : ℤ) ∣ d := (hp_prime_int.dvd_or_dvd hp2d).resolve_left hnot2
    have hpa : (p : ℤ) ∣ a := (hp_prime_int.dvd_or_dvd hp2a).resolve_left hnot2
    have hpxy : (p : ℤ) ∣ b1 ^ 2 + c1 ^ 2 := by rw [← hAB_int]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpA) _
    obtain ⟨hpb1, hpc1⟩ := dvd_of_prime_three_mod_four hp hp4 hpxy
    have hpb : (p : ℤ) ∣ b := by rw [hb1]; exact dvd_add hpb1 hpb1
    have hpc : (p : ℤ) ∣ c := by rw [hc1]; exact dvd_add hpc1 hpc1
    have hpu : IsUnit (p : ℤ) := hprim p hpa hpb hpc hpd
    rcases Int.isUnit_iff.mp hpu with h | h <;> omega
  have hev_side : ∀ {X Y : ℕ}, (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ X ∧ p ∣ Y)) →
      (X : ℤ) * (Y : ℤ) = b1 ^ 2 + c1 ^ 2 →
      ∃ x y : ℤ, (X : ℤ) = x ^ 2 + y ^ 2 := by
    intro X Y hnb hXY
    by_cases hX0 : X = 0
    · subst hX0; exact ⟨0, 0, by simp⟩
    · have hXpos : 0 < X := Nat.pos_of_ne_zero hX0
      refine sum_two_sq_of_even_val X hXpos fun p hp hp4 => ?_
      have : Fact p.Prime := ⟨hp⟩
      by_cases hpX : p ∣ X
      · have hpY : ¬ p ∣ Y := fun h => hnb p hp hp4 ⟨hpX, h⟩
        have hY0 : Y ≠ 0 := fun h => hpY (h ▸ dvd_zero p)
        have hval : padicValNat p (X * Y) = padicValNat p X + padicValNat p Y :=
          padicValNat.mul hX0 hY0
        have hYval : padicValNat p Y = 0 := padicValNat.eq_zero_of_not_dvd hpY
        rw [hYval, add_zero] at hval
        rw [← hval]
        exact even_padicValNat_of_sum_two_sq hp hp4 (X * Y) b1 c1 (Nat.mul_pos hXpos (Nat.pos_of_ne_zero hY0)) (by push_cast; exact hXY)
      · rw [padicValNat.eq_zero_of_not_dvd hpX]; exact Even.zero
  obtain ⟨x, y, hxy⟩ := hev_side hnot_both hAB_int
  obtain ⟨u, v, huv⟩ := hev_side (fun p hp hp4 ⟨h1, h2⟩ => hnot_both p hp hp4 ⟨h2, h1⟩) (by rwa [mul_comm])
  exact (part1 a b c d).mpr ⟨heq, ⟨b1, by linarith [hb1]⟩, ⟨c1, by linarith [hc1]⟩, hdpos.le,
    ⟨x, y, by linarith [hAi, hAc, hxy]⟩,
    ⟨u, v, by linarith [hBi, hBc, huv]⟩⟩

end OMA.Proof_mo_65799_c2

theorem OMA.solution : type_of% @OMA.S_mo_65799_c2.main :=
  ⟨OMA.Proof_mo_65799_c2.part1,
   OMA.Proof_mo_65799_c2.part2,
   OMA.Proof_mo_65799_c2.part3⟩

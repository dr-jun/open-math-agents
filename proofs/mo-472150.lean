import OMAStatements.S_mo_472150

namespace OMA.P_mo_472150

private lemma jordan_mul (k a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    OMA.S_mo_472150.jordan k (a * b) = OMA.S_mo_472150.jordan k a * OMA.S_mo_472150.jordan k b := by
  unfold OMA.S_mo_472150.jordan
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]
  push_cast; rw [mul_pow]; ring

private lemma jordan_prime_pow (k p e : ℕ) (hp : p.Prime) :
    OMA.S_mo_472150.jordan k (p ^ e) =
      if e = 0 then 1 else (p : ℚ) ^ (e * k) - (p : ℚ) ^ ((e - 1) * k) := by
  unfold OMA.S_mo_472150.jordan
  by_cases he : e = 0
  · subst he; simp
  · rw [if_neg he, Nat.primeFactors_pow p he, hp.primeFactors, Finset.prod_singleton]
    have hp0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hsplit : (p : ℚ) ^ (e * k) = (p : ℚ) ^ ((e - 1) * k) * (p : ℚ) ^ k := by
      rw [← pow_add]; congr 1
      cases e with | zero => contradiction | succ m => simp [Nat.succ_mul]
    push_cast
    rw [← pow_mul, mul_sub, mul_one, mul_one_div, hsplit, mul_div_cancel_right₀ _ hp0]

private lemma sum_jordan_prime_pow (k p e : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, OMA.S_mo_472150.jordan k d = ((p ^ e : ℕ) : ℚ) ^ k := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [OMA.S_mo_472150.jordan]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, jordan_prime_pow k p (m + 1) hp]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; rw [← pow_mul, ← pow_mul]; ring

private lemma proof (k n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, OMA.S_mo_472150.jordan k d = (n : ℚ) ^ k := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [OMA.S_mo_472150.jordan]
  | prime_pow p e hp he => exact sum_jordan_prime_pow k p e hp
  | coprime a b ha hb hab iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hsplit : ∀ d, d ≠ 0 → d ∣ a * b → d.gcd a * d.gcd b = d := by
      intro d hd0 hd
      have hcop_g : (d.gcd a).Coprime (d.gcd b) :=
        (hab.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      apply Nat.dvd_antisymm (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b))
      have hgd : 0 < d.gcd a := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
      have hd_eq : d = d.gcd a * (d / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
      have ha_eq : a = d.gcd a * (a / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)).symm
      have hdvd_ab : d / d.gcd a ∣ (a / d.gcd a) * b := by
        have : d.gcd a * (d / d.gcd a) ∣ d.gcd a * ((a / d.gcd a) * b) := by
          rw [← hd_eq, ← mul_assoc, ← ha_eq]; exact hd
        exact (mul_dvd_mul_iff_left (ne_of_gt hgd)).mp this
      have hcop_q : (d / d.gcd a).Coprime (a / d.gcd a) := Nat.coprime_div_gcd_div_gcd hgd
      have hdvd_b : d / d.gcd a ∣ b := hcop_q.dvd_of_dvd_mul_left hdvd_ab
      have hdvd_gb : d / d.gcd a ∣ d.gcd b := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) hdvd_b
      calc d = d.gcd a * (d / d.gcd a) := hd_eq
        _ ∣ d.gcd a * d.gcd b := Nat.mul_dvd_mul_left _ hdvd_gb
    have hsum : ∑ d ∈ (a * b).divisors, OMA.S_mo_472150.jordan k d =
        (∑ x ∈ a.divisors, OMA.S_mo_472150.jordan k x) *
        (∑ y ∈ b.divisors, OMA.S_mo_472150.jordan k y) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      apply Finset.sum_bij (fun d _ => (d.gcd a, d.gcd b))
      · intro d hd
        exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ne_of_gt ha0⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, ne_of_gt hb0⟩⟩
      · intro d1 hd1 d2 hd2 heq
        rw [← hsplit d1 (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd1)) (Nat.dvd_of_mem_divisors hd1),
            ← hsplit d2 (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd2)) (Nat.dvd_of_mem_divisors hd2),
            (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      · rintro ⟨x, y⟩ hxy
        have hx := Nat.mem_divisors.mp (Finset.mem_product.mp hxy).1
        have hy := Nat.mem_divisors.mp (Finset.mem_product.mp hxy).2
        refine ⟨x * y, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hx.1 hy.1, Nat.mul_ne_zero (ne_of_gt ha0) (ne_of_gt hb0)⟩, ?_⟩
        apply Prod.ext
        · change (x * y).gcd a = x
          apply Nat.dvd_antisymm
          · exact ((hab.coprime_dvd_left (Nat.gcd_dvd_right (x * y) a)).coprime_dvd_right hy.1).dvd_of_dvd_mul_right (Nat.gcd_dvd_left (x * y) a)
          · exact Nat.dvd_gcd (dvd_mul_right x y) hx.1
        · change (x * y).gcd b = y
          apply Nat.dvd_antisymm
          · exact ((hab.symm.coprime_dvd_left (Nat.gcd_dvd_right (x * y) b)).coprime_dvd_right hx.1).dvd_of_dvd_mul_left (Nat.gcd_dvd_left (x * y) b)
          · exact Nat.dvd_gcd (dvd_mul_left y x) hy.1
      · intro d hd
        have hgd := hsplit d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)) (Nat.dvd_of_mem_divisors hd)
        have hda : d.gcd a ≠ 0 := by intro h0; rw [h0, zero_mul] at hgd; exact Nat.ne_of_gt (Nat.pos_of_mem_divisors hd) hgd.symm
        have hdb : d.gcd b ≠ 0 := by intro h0; rw [h0, mul_zero] at hgd; exact Nat.ne_of_gt (Nat.pos_of_mem_divisors hd) hgd.symm
        have hcop_d : (d.gcd a).Coprime (d.gcd b) :=
          (hab.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
        conv_lhs => rw [← hgd]
        exact jordan_mul k (d.gcd a) (d.gcd b) hda hdb hcop_d
    rw [hsum, iha ha0, ihb hb0]; push_cast; rw [mul_pow]

end OMA.P_mo_472150

theorem OMA.solution : type_of% @OMA.S_mo_472150.main :=
  OMA.P_mo_472150.proof

import OMAStatements.S_mo_415701

theorem OMA.solution : type_of% @OMA.S_mo_415701.main := by
  open IsNilpotent OMA.S_mo_415701 in
  intro R _ _ d x hnil hprod
  have hmul_den : ∀ a : R, IsNilpotent a → a * toddDen a = 1 - exp (-a) := by
    intro a ha
    let n := nilpotencyClass a
    have han : a ^ n = 0 := pow_nilpotencyClass ha
    have hneg_n1 : (-a) ^ (n + 1) = 0 := by
      rw [neg_eq_neg_one_mul, mul_pow, _root_.pow_succ a n, han, zero_mul, mul_zero]
    have hexp : exp (-a) = ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℚ)⁻¹) • (-a) ^ k :=
      exp_eq_sum hneg_n1
    have hsum_shift : 1 - exp (-a) = ∑ k ∈ Finset.range n, (-((k + 1).factorial : ℚ)⁻¹) • (-a) ^ (k + 1) := by
      rw [hexp, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
      rw [show (1 : R) - ((∑ k ∈ Finset.range n, ((k + 1).factorial : ℚ)⁻¹ • (-a) ^ (k + 1)) + 1) =
          -(∑ k ∈ Finset.range n, ((k + 1).factorial : ℚ)⁻¹ • (-a) ^ (k + 1)) by abel,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [neg_smul]
    rw [hsum_shift]
    dsimp only [toddDen]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.pow_succ', ← mul_smul_comm]
    simp [mul_neg, neg_smul]
  have hunit_den : ∀ a : R, IsNilpotent a → IsUnit (toddDen a) := by
    intro a ha
    let n := nilpotencyClass a
    have hnil_neg : IsNilpotent (toddDen a - 1) := by
      by_cases hn : n = 0
      · have ha1 : (1 : R) = 0 := by
          have := pow_nilpotencyClass ha
          rwa [show nilpotencyClass a = 0 from hn, pow_zero] at this
        have : Subsingleton R := subsingleton_of_zero_eq_one ha1.symm
        exact ⟨1, Subsingleton.elim _ _⟩
      · have h1 : toddDen a - 1 = ∑ k ∈ Finset.range (n - 1),
            ((k + 2).factorial : ℚ)⁻¹ • (-a) ^ (k + 1) := by
          have htd : toddDen a = ∑ k ∈ Finset.range n, ((k + 1).factorial : ℚ)⁻¹ • (-a) ^ k := rfl
          rw [htd, show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
          simp [add_assoc]
        have hdvd : a ∣ toddDen a - 1 := by
          rw [h1]
          exact Finset.dvd_sum fun k _ => by
            refine ⟨-(((k + 2).factorial : ℚ)⁻¹ • (-a) ^ k), ?_⟩
            rw [_root_.pow_succ', neg_mul, smul_neg, mul_neg, mul_smul_comm]
        obtain ⟨q, hq⟩ := hdvd
        rw [hq]
        exact Commute.isNilpotent_mul_right (Commute.all a q) ha
    have h := hnil_neg.isUnit_add_one
    simpa [sub_add_cancel] using h
  have h1 : ∀ i : Fin d, toddRoot (x i) * (1 - exp (-x i)) = x i := by
    intro i
    have hinv : toddRoot (x i) * toddDen (x i) = 1 :=
      Ring.inverse_mul_cancel (toddDen (x i)) (hunit_den (x i) (hnil i))
    calc toddRoot (x i) * (1 - exp (-x i))
        = toddRoot (x i) * (x i * toddDen (x i)) := by rw [hmul_den (x i) (hnil i)]
      _ = x i * (toddRoot (x i) * toddDen (x i)) := by ring
      _ = x i := by rw [hinv, mul_one]
  have h2 : (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, (-1 : R) ^ S.card * ∏ i ∈ S, exp (x i))
      * ∏ i, toddRoot (x i) = (-1) ^ d * ∏ i, x i := by
    have hprod_exp : (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
        (-1 : R) ^ S.card * ∏ i ∈ S, exp (x i)) = ∏ i : Fin d, (1 - exp (x i)) := by
      have := Finset.prod_add (s := (Finset.univ : Finset (Fin d)))
        (f := fun i => -exp (x i)) (g := fun _ : Fin d => (1 : R))
      simp only [sub_eq_add_neg, add_comm (1 : R)] at this ⊢
      rw [this]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [Finset.prod_neg]
    have hfactor : ∀ i : Fin d, 1 - exp (x i) = -(exp (x i) * (1 - exp (-x i))) := by
      intro i
      have hinv : exp (x i) * exp (-x i) = 1 := exp_mul_exp_neg_self (hnil i)
      linear_combination -hinv
    have hstep1 : (∏ i : Fin d, (1 - exp (x i))) * ∏ i : Fin d, toddRoot (x i) =
        (-1 : R) ^ d * (∏ i : Fin d, exp (x i)) * ∏ i : Fin d, x i := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ i : Fin d, ((1 - exp (x i)) * toddRoot (x i))
          = ∏ i : Fin d, ((-1 : R) * exp (x i) * (toddRoot (x i) * (1 - exp (-x i)))) :=
            Finset.prod_congr rfl fun i _ => by rw [hfactor i]; ring
        _ = ∏ i : Fin d, ((-1 : R) * exp (x i) * x i) :=
            Finset.prod_congr rfl fun i _ => by rw [h1 i]
        _ = (∏ _ : Fin d, (-1 : R)) * (∏ i : Fin d, exp (x i)) * ∏ i : Fin d, x i := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = (-1 : R) ^ d * (∏ i : Fin d, exp (x i)) * ∏ i : Fin d, x i := by simp
    have hexp_prod : (∏ i : Fin d, exp (x i)) * ∏ i : Fin d, x i = ∏ i : Fin d, x i := by
      have hkill : ∀ j : Fin d, exp (x j) * (∏ i : Fin d, x i) = ∏ i : Fin d, x i := by
        intro j
        have hx_neg : IsNilpotent (x j) := hnil j
        have hexp_eq : exp (x j) = 1 + x j * ∑ k ∈ Finset.range (nilpotencyClass (x j)),
            ((k + 1).factorial : ℚ)⁻¹ • (x j) ^ k := by
          let n := nilpotencyClass (x j)
          have hxn1 : (x j) ^ (n + 1) = 0 := by
            rw [_root_.pow_succ, pow_nilpotencyClass hx_neg, zero_mul]
          rw [exp_eq_sum hxn1, Finset.sum_range_succ']
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
          rw [add_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by
            rw [_root_.pow_succ', ← mul_smul_comm]
        rw [hexp_eq, add_mul, one_mul,
          show (x j * ∑ k ∈ Finset.range (nilpotencyClass (x j)), ((k + 1).factorial : ℚ)⁻¹ • (x j) ^ k) * (∏ i, x i) =
            ((∏ i, x i) * x j) * ∑ k ∈ Finset.range (nilpotencyClass (x j)), ((k + 1).factorial : ℚ)⁻¹ • (x j) ^ k by ring,
          hprod j, zero_mul, add_zero]
      have hgen : ∀ S : Finset (Fin d), (∏ i ∈ S, exp (x i)) * ∏ i : Fin d, x i = ∏ i : Fin d, x i := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, mul_assoc, ih, hkill a]
      exact hgen Finset.univ
    rw [hprod_exp, hstep1, mul_assoc, hexp_prod]
  refine ⟨h1, h2, fun r => ?_⟩
  have hfac : (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
      (-1 : R) ^ S.card * ((r : R) * ∏ i ∈ S, exp (x i))) =
      (r : R) * ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
        (-1 : R) ^ S.card * ∏ i ∈ S, exp (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hfac, mul_assoc, h2]

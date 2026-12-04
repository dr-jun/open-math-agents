import OMAStatements.S_mo_356682

open Finset Polynomial

private def rate : ℕ ↪ ℝ where
  toFun n := (n : ℝ)+1
  inj' := by intro m n h; exact_mod_cast (add_right_cancel h : (m:ℝ)=(n:ℝ))

private theorem weight_eq (c : ℝ) : (1 + max c 0) - (1 + max (-c) 0) = c := by
  rcases le_total 0 c with h|h <;> simp [*]

theorem OMA.solution : type_of% @OMA.S_mo_356682.main := by
  intro T hT
  let p : ℝ[X] := ∏ t ∈ T, (X - C (Real.exp t))
  let N := T.card
  have hn : 0 < N := Finset.card_pos.mpr hT
  have hp : p.Monic := by exact Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hd : p.natDegree = N := by
    rw [show p = ∏ t ∈ T, (X - C (Real.exp t)) by rfl, Polynomial.natDegree_prod]
    · simp [N]
    · intro t _; exact (monic_X_sub_C _).ne_zero
  have hc : p.coeff N = 1 := by rw [← hd]; exact hp
  let A := (range (N+1)).map rate
  let B := (range N).map rate
  let a := fun r : ℝ => if r = rate N then (1:ℝ) else 1 + max (p.coeff ⌊r-1⌋₊) 0
  let b := fun r : ℝ => 1 + max (-p.coeff ⌊r-1⌋₊) 0
  have key (t : ℝ) :
      (∑ r ∈ A, a r * Real.exp (r*t)) - (∑ r ∈ B, b r * Real.exp (r*t)) =
        Real.exp t * p.eval (Real.exp t) := by
    have er (i : ℕ) : Real.exp (rate i*t) = Real.exp t * Real.exp t ^ i := by
      change Real.exp (((i:ℝ)+1)*t) = _
      rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul]; ring
    simp only [A,B,Finset.sum_map,er,Finset.sum_range_succ]
    rw [show p.eval (Real.exp t) = ∑ i ∈ range (N+1), p.coeff i * Real.exp t ^ i by
      simpa [hd] using Polynomial.eval_eq_sum_range (p := p) (Real.exp t)]
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have lower : ∀ i ∈ range N, a (rate i) * (Real.exp t * Real.exp t ^ i) -
        b (rate i) * (Real.exp t * Real.exp t ^ i) = Real.exp t * (p.coeff i * Real.exp t ^ i) := by
      intro i hi
      have hne : rate i ≠ rate N := rate.injective.ne (Finset.mem_range.mp hi).ne
      rw [← sub_mul]
      have hidx : ⌊rate i - 1⌋₊ = i := by
        change ⌊(i : ℝ)+1-1⌋₊ = i
        simp
      have diff : a (rate i)-b (rate i) = p.coeff i := by
        simpa only [a,b,if_neg hne,hidx] using weight_eq (p.coeff i)
      rw [diff]; ring
    have sumLower := Finset.sum_congr rfl lower
    rw [Finset.sum_sub_distrib] at sumLower
    have htop : a (rate N) = 1 := if_pos rfl
    rw [htop, hc, one_mul, one_mul]
    linarith
  have hasK : rate N ∈ A := Finset.mem_map.mpr ⟨N,by simp,rfl⟩
  refine ⟨A,B,a,b,rate N,⟨_, hasK⟩, ⟨rate 0, Finset.mem_map.mpr ⟨0,mem_range.mpr hn,rfl⟩⟩, ?_, ?_, ?_, ?_, hasK, ?_, ?_, ?_, ?_⟩
  · intro r hr; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
    constructor
    · change 0 < (i:ℝ)+1; positivity
    · dsimp [a]; split_ifs <;> positivity
  · intro r hr; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
    constructor
    · change 0 < (i:ℝ)+1; positivity
    · dsimp [b]; positivity
  · simp [A,N]
  · simp [B,N]
  · intro r hr; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    change (i:ℝ)+1 ≤ (N:ℝ)+1
    exact_mod_cast Nat.add_le_add_right hi' 1
  · intro r hr; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
    change (i:ℝ)+1 < (N:ℝ)+1
    exact_mod_cast Nat.add_lt_add_right (mem_range.mp hi) 1
  · intro t ht
    have hz : p.eval (Real.exp t) = 0 := by
      simp only [p, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
      apply Finset.prod_eq_zero ht
      simp
    exact sub_eq_zero.mp (by rw [key,hz,mul_zero])
  · let t := T.max' hT + 1
    have hp' : 0 < p.eval (Real.exp t) := by
      simp only [p, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
      apply Finset.prod_pos
      intro s hs
      have hlt : s < t := by dsimp [t]; linarith [Finset.le_max' T s hs]
      exact sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
    exact ⟨t, fun heq => (mul_pos (Real.exp_pos t) hp').ne' (by rw [← key, heq, sub_self])⟩

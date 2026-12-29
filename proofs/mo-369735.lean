import OMAStatements.S_mo_369735

namespace OMA.P_mo_369735

private lemma oddSum_eq (k : ℕ) : OMA.S_mo_369735.oddSum k = k ^ 2 := by
  induction k with
  | zero => simp [OMA.S_mo_369735.oddSum]
  | succ k ih =>
    unfold OMA.S_mo_369735.oddSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    ring

private lemma both :
    (∀ n : ℕ, OMA.S_mo_369735.alg n = Nat.sqrt n) ∧
    (∀ (n d : ℕ),
      Nat.sqrt (n * 100 ^ d) = Nat.floor (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d)) := by
  constructor
  · intro n
    unfold OMA.S_mo_369735.alg
    have hsq_le : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    apply le_antisymm
    · have hspec := Nat.findGreatest_spec (P := fun k => OMA.S_mo_369735.oddSum k ≤ n) (m := 0) (n := n) (Nat.zero_le n) (by simp [OMA.S_mo_369735.oddSum])
      rw [oddSum_eq] at hspec
      exact Nat.le_sqrt'.mpr hspec
    · exact Nat.le_findGreatest hsq_le (by rw [oddSum_eq]; exact Nat.sqrt_le' n)
  · intro n d
    symm
    apply (Nat.floor_eq_iff (by positivity)).mpr
    have h2 : (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 = ((n * 100 ^ d : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      push_cast
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm d 2]
    constructor
    · have h1 : (Nat.sqrt (n * 100 ^ d) : ℝ) ^ 2 ≤ ((n * 100 ^ d : ℕ) : ℝ) := by
        exact_mod_cast Nat.sqrt_le' (n * 100 ^ d)
      nlinarith [show (0 : ℝ) ≤ (Nat.sqrt (n * 100 ^ d) : ℝ) by positivity,
                 show (0 : ℝ) ≤ Real.sqrt (n : ℝ) * (10 : ℝ) ^ d by positivity]
    · have h1 : ((n * 100 ^ d : ℕ) : ℝ) < ((Nat.sqrt (n * 100 ^ d) : ℝ) + 1) ^ 2 := by
        exact_mod_cast Nat.lt_succ_sqrt' (n * 100 ^ d)
      nlinarith [show (0 : ℝ) ≤ (Nat.sqrt (n * 100 ^ d) : ℝ) by positivity,
                 show (0 : ℝ) ≤ Real.sqrt (n : ℝ) * (10 : ℝ) ^ d by positivity]

end OMA.P_mo_369735

theorem OMA.solution : type_of% @OMA.S_mo_369735.main :=
  OMA.P_mo_369735.both

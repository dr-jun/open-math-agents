import OMAStatements.S_mo_191601

namespace OMA.P_mo_191601

open Polynomial

private lemma proof :
    ∀ n k : ℕ, 0 < n →
      (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i) =
          ∏ d ∈ (k * n + 1).divisors.erase 1, cyclotomic d ℤ ∧
        (∀ m : ℕ, 0 ≤ (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i).coeff m) ∧
        ∀ z : ℂ, z ^ n = 1 →
          aeval z (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i) =
            if z = 1 then ((k * n + 1 : ℕ) : ℂ) else 1 := by
  intro n k _
  set N := k * n + 1
  have hNpos : 0 < N := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hNpos ℤ
    have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr (by omega)
    rw [← Finset.mul_prod_erase N.divisors (fun d => cyclotomic d ℤ) h1mem,
        Polynomial.cyclotomic_one] at hprod
    have hgeom : (∑ i ∈ Finset.range N, (X : ℤ[X]) ^ i) * (X - 1) = X ^ N - 1 :=
      geom_sum_mul (X : ℤ[X]) N
    have hne : (X - 1 : ℤ[X]) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    exact mul_left_cancel₀ hne (by rw [mul_comm (X - 1), hgeom, ← hprod])
  · intro m
    rw [finset_sum_coeff]
    apply Finset.sum_nonneg
    intro i _
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  · intro z hz
    rw [map_sum]
    simp only [map_pow, aeval_X]
    by_cases h1 : z = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      have hgeom : (∑ i ∈ Finset.range N, z ^ i) * (z - 1) = z ^ N - 1 :=
        geom_sum_mul z N
      have hzN : z ^ N = z := by
        show z ^ (k * n + 1) = z
        rw [pow_succ, mul_comm k n, pow_mul, hz, one_pow, one_mul]
      rw [hzN] at hgeom
      exact mul_right_cancel₀ (sub_ne_zero.mpr h1) (by simpa [one_mul] using hgeom)

end OMA.P_mo_191601

theorem OMA.solution : type_of% @OMA.S_mo_191601.main :=
  OMA.P_mo_191601.proof

import OMAStatements.S_mo_414360

namespace OMA.P_mo_414360

private lemma proof : ∀ (R : Type) [Ring R] [Nontrivial R], (∀ u : Rˣ, u = 1) →
    CharP R 2 ∧ Ideal.jacobson (⊥ : Ideal R) = ⊥ := by
  intro R _ _ hu
  have hunit : ∀ x : R, IsUnit x → x = 1 := by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    have := hu u
    simpa using congrArg (fun v : Rˣ => (v : R)) this
  have hchar : CharP R 2 := by
    have hneg1 : (-1 : R) = 1 := hunit (-1) isUnit_one.neg
    have h2 : (2 : R) = 0 := by
      have := congrArg (· + (1 : R)) hneg1
      simp only [neg_add_cancel] at this
      rw [one_add_one_eq_two] at this
      exact this.symm
    refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      by_contra hnd
      have hdiv : n = 2 * (n / 2) + 1 := by omega
      rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one] at hn
      exact one_ne_zero hn
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
  have hjac : Ideal.jacobson (⊥ : Ideal R) = ⊥ := by
    ext x
    constructor
    · intro hx
      change x = 0
      obtain ⟨z, hz⟩ := (Ideal.mem_jacobson_iff.mp hx) 1
      have hzx : z * x + z = 1 := by
        have h0 : z * 1 * x + z - 1 = 0 := hz
        rw [mul_one, sub_eq_zero] at h0
        exact h0
      have hleft : z * (x + 1) = 1 := by
        rw [mul_add, mul_one]; exact hzx
      obtain ⟨u, hu'⟩ := (Ideal.mem_jacobson_iff.mp hx) (-z)
      have huz_raw : u * (-z) * x + u = 1 := by
        have h0 : u * (-z) * x + u - 1 = 0 := hu'
        rw [sub_eq_zero] at h0
        exact h0
      have hnegzx : -(z * x) + 1 = z := by
        rw [← hzx]; abel
      have huz : u * z = 1 := by
        calc u * z = u * (-(z * x) + 1) := by rw [hnegzx]
          _ = u * (-z) * x + u := by noncomm_ring
          _ = 1 := huz_raw
      have hu_eq : u = x + 1 := by
        calc u = u * 1 := (mul_one u).symm
          _ = u * (z * (x + 1)) := by rw [hleft]
          _ = (u * z) * (x + 1) := (mul_assoc u z (x + 1)).symm
          _ = 1 * (x + 1) := by rw [huz]
          _ = x + 1 := one_mul _
      have hright : (x + 1) * z = 1 := by rw [← hu_eq, huz]
      have h1 : x + 1 = 1 := hunit (x + 1) ⟨⟨x + 1, z, hright, hleft⟩, rfl⟩
      simpa using congrArg (· - (1 : R)) h1
    · intro hx
      rw [show x = 0 from hx]
      exact Ideal.zero_mem _
  exact ⟨hchar, hjac⟩

end OMA.P_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main :=
  OMA.P_mo_414360.proof

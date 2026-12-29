import OMAStatements.S_mo_179424

namespace OMA.P_mo_179424

private lemma proof (p : ℕ) (hp : Nat.Prime p) :
    (OMA.S_mo_179424.points p).card = p ∧
    (∀ z ∈ OMA.S_mo_179424.points p, z.1 < p ∧ z.2 < p) ∧
    (∀ a ∈ OMA.S_mo_179424.points p, ∀ b ∈ OMA.S_mo_179424.points p, ∀ c ∈ OMA.S_mo_179424.points p,
      a ≠ b → b ≠ c → c ≠ a →
      (a.1 : ℤ) * ((b.2 : ℤ) - c.2) + (b.1 : ℤ) * ((c.2 : ℤ) - a.2) +
        (c.1 : ℤ) * ((a.2 : ℤ) - b.2) ≠ 0) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_179424.points
    rw [Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1), Finset.card_range]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hzero
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    have hxy : x ≠ y := fun h => hab (by subst h; rfl)
    have hyz : y ≠ z := fun h => hbc (by subst h; rfl)
    have hzx : z ≠ x := fun h => hca (by subst h; rfl)
    have hmod_ne : ∀ u v : ℕ, u < p → v < p → u ≠ v → ((u : ZMod p) - (v : ZMod p)) ≠ 0 := by
      intro u v hu hv huv heq
      have hcast : (u : ZMod p) = (v : ZMod p) := sub_eq_zero.mp heq
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hval
      exact huv hval
    have hcast0 : (((x : ℤ) * (((y ^ 2 % p : ℕ) : ℤ) - ((z ^ 2 % p : ℕ) : ℤ)) +
        (y : ℤ) * (((z ^ 2 % p : ℕ) : ℤ) - ((x ^ 2 % p : ℕ) : ℤ)) +
        (z : ℤ) * (((x ^ 2 % p : ℕ) : ℤ) - ((y ^ 2 % p : ℕ) : ℤ)) : ℤ) : ZMod p) = 0 := by
      rw [hzero, Int.cast_zero]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_mod, Nat.cast_pow] at hcast0
    have hfac : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) = 0 := by
      linear_combination hcast0
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hmod_ne x y (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) hxy h1
      · exact hmod_ne y z (Finset.mem_range.mp hy) (Finset.mem_range.mp hz) hyz h2
    · exact hmod_ne z x (Finset.mem_range.mp hz) (Finset.mem_range.mp hx) hzx h3

end OMA.P_mo_179424

theorem OMA.solution : type_of% @OMA.S_mo_179424.main :=
  OMA.P_mo_179424.proof

import OMAStatements.S_mo_275343

namespace OMA.P_mo_275343

private lemma proof (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ)
    (he : ∀ j, Even (∑ i : Fin n, A i j)) : A.det ≠ 1 ∧ A.det ≠ -1 := by
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map (Int.castRingHom (ZMod 2))
  have hcol : Matrix.vecMul (fun _ => (1 : ZMod 2)) B = 0 := by
    ext j
    change ∑ i : Fin n, (1 : ZMod 2) * (A i j : ZMod 2) = 0
    simp only [one_mul]
    rw [← Int.cast_sum]
    rcases he j with ⟨k, hk⟩
    rw [hk]
    push_cast
    exact CharTwo.add_self_eq_zero _
  have hdetB : B.det = 0 := by
    by_contra hne
    have hinv : IsUnit B.det := isUnit_iff_ne_zero.mpr hne
    have h1 := congr_arg (fun v => Matrix.vecMul v B⁻¹) hcol
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hinv, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    exact one_ne_zero (congr_fun h1 ⟨0, hn⟩)
  have hcast : (A.det : ZMod 2) = 0 := by
    change (Int.castRingHom (ZMod 2)) A.det = 0
    rw [RingHom.map_det]
    exact hdetB
  constructor
  · intro h1; rw [h1] at hcast; simp at hcast
  · intro hm1; rw [hm1] at hcast; simp at hcast

end OMA.P_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main :=
  OMA.P_mo_275343.proof

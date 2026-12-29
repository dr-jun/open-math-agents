import OMAStatements.S_mo_291946

namespace OMA.P_mo_291946

private lemma proof : ∀ z : ℕ,
    (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) = (4 ^ z - ((2 * z).choose z : ℚ)) / 2 := by
  intro z
  have hsum_nat : 2 * (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) + (2 * z).choose z = 4 ^ z := by
    have htot : ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j = 2 ^ (2 * z) :=
      Nat.sum_range_choose (2 * z)
    have h4 : 2 ^ (2 * z) = 4 ^ z := by rw [pow_mul]; norm_num
    rw [h4] at htot
    have hsplit :
        ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j =
        (∑ j ∈ Finset.range z, (2 * z).choose j) + (2 * z).choose z +
        (∑ j ∈ Finset.Icc (z + 1) (2 * z), (2 * z).choose j) := by
      rw [show 2 * z + 1 = (z + 1) + z by omega, Finset.sum_range_add, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_bij (fun i _ => z + 1 + i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb
        exact ⟨b - (z + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
    have hleft : (∑ j ∈ Finset.range z, (2 * z).choose j) =
        ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) := by
      refine Finset.sum_bij (fun j _ => z - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨z - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
    have hright : (∑ j ∈ Finset.Icc (z + 1) (2 * z), (2 * z).choose j) =
        ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) := by
      refine Finset.sum_bij (fun j _ => j - z) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨z + k, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        have hsym := Nat.choose_symm (show j ≤ 2 * z by omega)
        rw [← hsym]; congr 1; omega
    omega
  have hq : (2 : ℚ) * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) +
      ((2 * z).choose z : ℚ) = (4 : ℚ) ^ z := by
    exact_mod_cast hsum_nat
  linarith

end OMA.P_mo_291946

theorem OMA.solution : type_of% @OMA.S_mo_291946.main :=
  OMA.P_mo_291946.proof

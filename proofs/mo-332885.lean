import OMAStatements.S_mo_332885

namespace OMA.P_mo_332885

private lemma proof :
    (∃ z : ℤ√2, z = ⟨1, 1⟩ ∧ Zsqrtd.norm z = -1) ∧
    (∀ z : ℤ√3, Zsqrtd.norm z ≠ -1) := by
  constructor
  · exact ⟨⟨1, 1⟩, rfl, by norm_num [Zsqrtd.norm]⟩
  · intro z hz
    have h : z.re * z.re - 3 * z.im * z.im = -1 := by
      simpa [Zsqrtd.norm, mul_assoc] using hz
    have hcases : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
    have hdiv : z.re = 3 * (z.re / 3) + z.re % 3 := by omega
    set q := z.re / 3
    rcases hcases with h0 | h1 | h2
    · rw [h0, add_zero] at hdiv; rw [hdiv] at h
      have : (3 * q) * (3 * q) - 3 * z.im * z.im = 3 * (3 * q * q - z.im * z.im) := by ring
      rw [this] at h; omega
    · rw [h1] at hdiv; rw [hdiv] at h
      have : (3 * q + 1) * (3 * q + 1) - 3 * z.im * z.im = 3 * (3 * q * q + 2 * q - z.im * z.im) + 1 := by ring
      rw [this] at h; omega
    · rw [h2] at hdiv; rw [hdiv] at h
      have : (3 * q + 2) * (3 * q + 2) - 3 * z.im * z.im = 3 * (3 * q * q + 4 * q + 1 - z.im * z.im) + 1 := by ring
      rw [this] at h; omega

end OMA.P_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main :=
  OMA.P_mo_332885.proof

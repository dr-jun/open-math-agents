import OMAStatements.S_mo_513707

namespace OMA.P_mo_513707

private lemma proof {G : Type*} [AddCommGroup G] (a b c d : G)
    (h1 : -a + b = 0) (h2 : -(3 : ℤ) • b + c + d = 0)
    (h6 : (2 : ℤ) • a - (3 : ℤ) • b + (2 : ℤ) • c = 0)
    (h7 : a - (2 : ℤ) • b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hb : b = a := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h1)
  have hc : c = a := by
    have h7' : a - (2 : ℤ) • a + c = 0 := by rwa [hb] at h7
    have h' : c - a = 0 := by
      calc c - a = a - (2 : ℤ) • a + c := by abel
        _ = 0 := h7'
    exact eq_of_sub_eq_zero h'
  have ha : a = 0 := by
    have h6' : (2 : ℤ) • a - (3 : ℤ) • a + (2 : ℤ) • a = 0 := by rwa [hb, hc] at h6
    calc a = (2 : ℤ) • a - (3 : ℤ) • a + (2 : ℤ) • a := by abel
      _ = 0 := h6'
  have hb0 : b = 0 := hb.trans ha
  have hc0 : c = 0 := hc.trans ha
  have hd0 : d = 0 := by simpa [hb0, hc0] using h2
  exact ⟨ha, hb0, hc0, hd0⟩

end OMA.P_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main :=
  fun a b c d h1 h2 h6 h7 => OMA.P_mo_513707.proof a b c d h1 h2 h6 h7

import OMAStatements.S_mo_169218

namespace OMA.P_mo_169218

open OMA.S_mo_169218

private lemma S3_eq : S3 = {(2, 3, 6), (2, 4, 4), (3, 3, 3)} := by
  ext ⟨a, b, c⟩
  simp only [S3, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, heq⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
    have hmulQ : (b : ℚ) * c + a * c + a * b = a * b * c := by
      field_simp [ha', hb', hc'] at heq; linarith
    have hm : b * c + a * c + a * b = a * b * c := by exact_mod_cast hmulQ
    have h1 : a * b ≤ a * c := Nat.mul_le_mul_left a hbc
    have h2 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
    have ha_le : a ≤ 3 := by
      have : a * (b * c) ≤ 3 * (b * c) := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos hb hc)
    have ha_ge : 2 ≤ a := by
      by_contra hlt; have : a = 1 := by omega
      subst this; nlinarith
    interval_cases a
    · have hb_le : b ≤ 4 := by
        have : b * c ≤ 4 * c := by nlinarith
        exact Nat.le_of_mul_le_mul_right this hc
      have hb_ge : 3 ≤ b := by
        by_contra hlt; have : b = 2 := by omega
        subst this; nlinarith
      interval_cases b
      · have : c = 6 := by omega
        simp [this]
      · have : c = 4 := by omega
        simp [this]
    · have hb_le : b ≤ 3 := by
        have : 2 * (b * c) ≤ 6 * c := by nlinarith
        have : 2 * b ≤ 6 := Nat.le_of_mul_le_mul_right (by linarith : (2 * b) * c ≤ 6 * c) hc
        omega
      have hb_eq : b = 3 := by omega
      subst hb_eq
      have : c = 3 := by omega
      simp [this]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

private lemma S4_eq : S4 = {
    (2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
    (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
    (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} := by
  ext ⟨a, b, c, d⟩
  simp only [S4, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, hcd, heq⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have hd : 0 < d := by omega
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    have hmulQ : (b : ℚ) * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
      field_simp [ha', hb', hc', hd'] at heq; linarith
    have hm : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by exact_mod_cast hmulQ
    have h3 : a * b * c ≤ a * b * d := Nat.mul_le_mul_left (a * b) hcd
    have h2 : a * b * d ≤ a * c * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left a hbc)
    have h1 : a * c * d ≤ b * c * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_right c hab)
    have ha_le : a ≤ 4 := by
      have : a * (b * c * d) ≤ 4 * (b * c * d) := by linarith
      exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos (Nat.mul_pos hb hc) hd)
    have ha_ge : 2 ≤ a := by
      by_contra hlt; have : a = 1 := by omega
      subst this; have : 0 < b * c := Nat.mul_pos hb hc; nlinarith
    interval_cases a
    · have hb_le : b ≤ 6 := by
        have : b * (c * d) ≤ 6 * (c * d) := by nlinarith
        exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos hc hd)
      have hb_ge : 3 ≤ b := by
        by_contra hlt; have : b = 2 := by omega
        subst this; have : 0 < c * d := Nat.mul_pos hc hd; nlinarith
      interval_cases b
      · have hc_le : c ≤ 12 := by
          have : c * d ≤ 12 * d := by nlinarith
          exact Nat.le_of_mul_le_mul_right this hd
        have hc_ge : 7 ≤ c := by
          by_contra hlt; have : c ≤ 6 := by omega
          nlinarith
        interval_cases c <;> simp <;> omega
      · have hc_le : c ≤ 8 := by
          have : c * d ≤ 8 * d := by nlinarith
          exact Nat.le_of_mul_le_mul_right this hd
        have hc_ge : 5 ≤ c := by
          by_contra hlt; have : c ≤ 4 := by omega
          nlinarith
        interval_cases c <;> simp <;> omega
      · have hc_le : c ≤ 6 := by
          have : (3 * c) * d ≤ 20 * d := by nlinarith
          have : 3 * c ≤ 20 := Nat.le_of_mul_le_mul_right this hd
          omega
        interval_cases c <;> simp <;> omega
      · have hc_eq : c = 6 := by
          have : c * d ≤ 6 * d := by nlinarith
          have : c ≤ 6 := Nat.le_of_mul_le_mul_right this hd
          omega
        subst hc_eq; simp; omega
    · have hb_le : b ≤ 4 := by
        have : (2 * b) * (c * d) ≤ 9 * (c * d) := by nlinarith
        have : 2 * b ≤ 9 := Nat.le_of_mul_le_mul_right this (Nat.mul_pos hc hd)
        omega
      interval_cases b
      · have hc_le : c ≤ 6 := by
          have : c * d ≤ 6 * d := by nlinarith
          exact Nat.le_of_mul_le_mul_right this hd
        have hc_ge : 4 ≤ c := by
          by_contra hlt; have : c = 3 := by omega
          subst this; nlinarith
        interval_cases c <;> simp <;> omega
      · have hc_eq : c = 4 := by
          have : (5 * c) * d ≤ 24 * d := by nlinarith
          have : 5 * c ≤ 24 := Nat.le_of_mul_le_mul_right this hd
          omega
        subst hc_eq; simp; omega
    · have hb_eq : b = 4 := by
        have : b * (c * d) ≤ 4 * (c * d) := by nlinarith
        have : b ≤ 4 := Nat.le_of_mul_le_mul_right this (Nat.mul_pos hc hd)
        omega
      subst hb_eq
      have hc_eq : c = 4 := by
        have : c * d ≤ 4 * d := by nlinarith
        have : c ≤ 4 := Nat.le_of_mul_le_mul_right this hd
        omega
      subst hc_eq; simp; omega
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

private lemma proof : S3.ncard = 3 ∧ S4.ncard = 14 := by
  constructor
  · rw [S3_eq]
    rw [show ({(2, 3, 6), (2, 4, 4), (3, 3, 3)} : Set (ℕ × ℕ × ℕ)) =
      (({(2, 3, 6), (2, 4, 4), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) by simp]
    rw [Set.ncard_coe_finset]; decide
  · rw [S4_eq]
    rw [show ({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
      (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
      (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} : Set (ℕ × ℕ × ℕ × ℕ)) =
      (({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
      (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
      (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} : Finset (ℕ × ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ × ℕ)) by simp]
    rw [Set.ncard_coe_finset]; decide

end OMA.P_mo_169218

theorem OMA.solution : type_of% @OMA.S_mo_169218.main :=
  OMA.P_mo_169218.proof

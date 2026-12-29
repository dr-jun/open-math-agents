import OMAStatements.S_mo_425498

namespace OMA.P_mo_425498

private lemma seg_cover (p q z : ℝ) (hp : p ≤ z ∧ z ≤ q ∨ q ≤ z ∧ z ≤ p) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * p + t * q = z := by
  by_cases hpq : p = q
  · subst hpq
    have hz : z = p := by rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · refine ⟨(z - p) / (q - p), ?_, ?_, ?_⟩
    · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : p < q := lt_of_le_of_ne (le_trans h1 h2) hpq
        exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      · have hlt : q < p := lt_of_le_of_ne (le_trans h1 h2) (Ne.symm hpq)
        rw [div_le_one_of_neg (sub_neg.mpr hlt)]; linarith
    · have hne : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
      field_simp [hne]; ring

private lemma proof :
    (∀ a b x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (u = v ∨ u+v = 1) ∧ a*u+b*v = a*x+b*y) ∧
    2*Real.sqrt 2 < 4 := by
  refine ⟨?_, ?_⟩
  · intro a b x y hx0 hx1 hy0 hy1
    set z := a * x + b * y
    have hmin_le : min (min 0 (a + b)) (min a b) ≤ z := by
      have h00 : min (min 0 (a + b)) (min a b) ≤ 0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have h11 : min (min 0 (a + b)) (min a b) ≤ a + b := le_trans (min_le_left _ _) (min_le_right _ _)
      have h10 : min (min 0 (a + b)) (min a b) ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
      have h01 : min (min 0 (a + b)) (min a b) ≤ b := le_trans (min_le_right _ _) (min_le_right _ _)
      rcases le_or_gt 0 a with ha' | ha' <;> rcases le_or_gt 0 b with hb' | hb'
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    have hle_max : z ≤ max (max 0 (a + b)) (max a b) := by
      have h00 : 0 ≤ max (max 0 (a + b)) (max a b) := le_trans (le_max_left 0 (a + b)) (le_max_left _ _)
      have h11 : a + b ≤ max (max 0 (a + b)) (max a b) := le_trans (le_max_right 0 (a + b)) (le_max_left _ _)
      have h10 : a ≤ max (max 0 (a + b)) (max a b) := le_trans (le_max_left a b) (le_max_right _ _)
      have h01 : b ≤ max (max 0 (a + b)) (max a b) := le_trans (le_max_right a b) (le_max_right _ _)
      rcases le_or_gt 0 a with ha' | ha' <;> rcases le_or_gt 0 b with hb' | hb'
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    have hmid : z ≤ max 0 (a + b) ∧ min 0 (a + b) ≤ z ∨ z ≤ max a b ∧ min a b ≤ z := by
      have hm1 : (a + b) / 2 ≤ max 0 (a + b) := by linarith [le_max_left 0 (a + b), le_max_right 0 (a + b)]
      have hm2 : min 0 (a + b) ≤ (a + b) / 2 := by linarith [min_le_left 0 (a + b), min_le_right 0 (a + b)]
      have hm3 : (a + b) / 2 ≤ max a b := by linarith [le_max_left a b, le_max_right a b]
      have hm4 : min a b ≤ (a + b) / 2 := by linarith [min_le_left a b, min_le_right a b]
      rcases le_or_gt z ((a + b) / 2) with hz | hz
      · rcases le_total (min 0 (a + b)) (min a b) with h | h
        · left; exact ⟨le_trans hz hm1, by rwa [min_eq_left h] at hmin_le⟩
        · right; exact ⟨le_trans hz hm3, by rwa [min_eq_right h] at hmin_le⟩
      · rcases le_total (max 0 (a + b)) (max a b) with h | h
        · right; exact ⟨by rwa [max_eq_right h] at hle_max, le_trans hm4 hz.le⟩
        · left; exact ⟨by rwa [max_eq_left h] at hle_max, le_trans hm2 hz.le⟩
    rcases hmid with ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩
    · have hc : 0 ≤ z ∧ z ≤ a + b ∨ a + b ≤ z ∧ z ≤ 0 := by
        rcases le_total 0 (a + b) with h | h
        · left; exact ⟨by rwa [min_eq_left h] at hlo, by rwa [max_eq_right h] at hhi⟩
        · right; exact ⟨by rwa [min_eq_right h] at hlo, by rwa [max_eq_left h] at hhi⟩
      obtain ⟨t, ht0, ht1, ht⟩ := seg_cover 0 (a + b) z hc
      exact ⟨t, t, ht0, ht1, ht0, ht1, Or.inl rfl, by linarith⟩
    · have hc : a ≤ z ∧ z ≤ b ∨ b ≤ z ∧ z ≤ a := by
        rcases le_total a b with h | h
        · left; exact ⟨by rwa [min_eq_left h] at hlo, by rwa [max_eq_right h] at hhi⟩
        · right; exact ⟨by rwa [min_eq_right h] at hlo, by rwa [max_eq_left h] at hhi⟩
      obtain ⟨t, ht0, ht1, ht⟩ := seg_cover a b z hc
      exact ⟨1 - t, t, by linarith, by linarith, ht0, ht1, Or.inr (by ring), by linarith⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end OMA.P_mo_425498

theorem OMA.solution : type_of% @OMA.S_mo_425498.main :=
  OMA.P_mo_425498.proof

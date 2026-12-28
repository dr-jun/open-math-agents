import OMAStatements.S_mo_118616_c2

-- Problem: Cocycles for the right and left regular representations on ℓ₂(G)
-- Source: https://lefttosolve.com/p/mo-118616-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open OMA.S_mo_118616_c2 DihedralGroup

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118616_c2.main) := by
  intro h
  let toZ : ZMod 0 → ℤ := id
  let rZ : ℤ → DihedralGroup 0 := fun i => r i
  let srZ : ℤ → DihedralGroup 0 := fun i => sr i
  let f : DihedralGroup 0 → ℂ := fun x =>
    match x with
    | r i => if (0 : ℤ) ≤ toZ i then 1 else 0
    | sr i => if toZ i < (0 : ℤ) then 1 else 0
  have hmem_of_fin : ∀ u : DihedralGroup 0 → ℂ, u.HasFiniteSupport → Memℓp u 2 := by
    intro u hu
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_of_ne_finset_zero (s := hu.toFinset) fun x hx => by
      have hx0 : u x = 0 := by
        by_contra hne
        exact hx (hu.mem_toFinset.mpr hne)
      simp [hx0]
  have hright : ∀ g : DihedralGroup 0, Memℓp (rightReg g f - f) 2 := by
    intro g
    refine hmem_of_fin _ ?_
    cases g with
    | r j =>
      let k : ℤ := toZ j
      refine (((Set.finite_Icc (-|k|) |k|).image rZ).union
              ((Set.finite_Icc (-|k|) |k|).image srZ)).subset ?_
      intro x hx
      simp only [Function.mem_support, Pi.sub_apply, rightReg, ne_eq] at hx
      cases x with
      | r i =>
        left
        refine ⟨toZ i, ?_, rfl⟩
        by_contra h'
        apply hx
        have hlo : toZ i < -|k| ∨ |k| < toZ i := by
          simp only [Set.mem_Icc, not_and_or, not_le] at h'
          exact h'
        have hb1 : -k ≤ |k| := neg_le_abs k
        have hb2 : k ≤ |k| := le_abs_self k
        have hiff : (0 : ℤ) ≤ toZ i + k ↔ (0 : ℤ) ≤ toZ i := by
          constructor <;> intro hh <;> rcases hlo with h1 | h2 <;> linarith
        change (if (0 : ℤ) ≤ toZ i + k then (1 : ℂ) else 0) -
          (if (0 : ℤ) ≤ toZ i then (1 : ℂ) else 0) = 0
        simp [hiff]
      | sr i =>
        right
        refine ⟨toZ i, ?_, rfl⟩
        by_contra h'
        apply hx
        have hlo : toZ i < -|k| ∨ |k| < toZ i := by
          simp only [Set.mem_Icc, not_and_or, not_le] at h'
          exact h'
        have hb1 : -k ≤ |k| := neg_le_abs k
        have hb2 : k ≤ |k| := le_abs_self k
        have hiff : toZ i + k < (0 : ℤ) ↔ toZ i < (0 : ℤ) := by
          constructor <;> intro hh <;> rcases hlo with h1 | h2 <;> linarith
        change (if toZ i + k < (0 : ℤ) then (1 : ℂ) else 0) -
          (if toZ i < (0 : ℤ) then (1 : ℂ) else 0) = 0
        simp [hiff]
    | sr j =>
      let k : ℤ := toZ j
      refine (((Set.finite_Icc (-|k|) |k|).image rZ).union
              ((Set.finite_Icc (-|k|) |k|).image srZ)).subset ?_
      intro x hx
      simp only [Function.mem_support, Pi.sub_apply, rightReg, ne_eq] at hx
      cases x with
      | r i =>
        left
        refine ⟨toZ i, ?_, rfl⟩
        by_contra h'
        apply hx
        have hlo : toZ i < -|k| ∨ |k| < toZ i := by
          simp only [Set.mem_Icc, not_and_or, not_le] at h'
          exact h'
        have hb1 : -k ≤ |k| := neg_le_abs k
        have hb2 : k ≤ |k| := le_abs_self k
        have hiff : k - toZ i < (0 : ℤ) ↔ (0 : ℤ) ≤ toZ i := by
          constructor <;> intro hh <;> rcases hlo with h1 | h2 <;> linarith
        change (if k - toZ i < (0 : ℤ) then (1 : ℂ) else 0) -
          (if (0 : ℤ) ≤ toZ i then (1 : ℂ) else 0) = 0
        simp [hiff]
      | sr i =>
        right
        refine ⟨toZ i, ?_, rfl⟩
        by_contra h'
        apply hx
        have hlo : toZ i < -|k| ∨ |k| < toZ i := by
          simp only [Set.mem_Icc, not_and_or, not_le] at h'
          exact h'
        have hb1 : -k ≤ |k| := neg_le_abs k
        have hb2 : k ≤ |k| := le_abs_self k
        have hiff : toZ i ≤ k ↔ toZ i < (0 : ℤ) := by
          constructor <;> intro hh <;> rcases hlo with h1 | h2 <;> linarith
        change (if (0 : ℤ) ≤ k - toZ i then (1 : ℂ) else 0) -
          (if toZ i < (0 : ℤ) then (1 : ℂ) else 0) = 0
        simp [hiff]
  have hleft := h (DihedralGroup 0) f hright (sr 0)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hleft
  have hinj : Function.Injective (r : ZMod 0 → DihedralGroup 0) := by
    intro a b hab
    injection hab
  have hcomp : Summable (fun i : ZMod 0 => ‖(leftReg (sr 0) f - f) (r i)‖ ^ (2 : ℝ)) :=
    hleft.comp_injective hinj
  have hconst : ∀ i : ZMod 0, ‖(leftReg (sr 0) f - f) (r i)‖ ^ (2 : ℝ) = 1 := by
    intro i
    change ‖f ((sr (0 : ZMod 0))⁻¹ * r i) - f (r i)‖ ^ (2 : ℝ) = 1
    rw [inv_sr, sr_mul_r, zero_add]
    change ‖(if toZ i < (0 : ℤ) then (1 : ℂ) else 0) - (if (0 : ℤ) ≤ toZ i then (1 : ℂ) else 0)‖ ^ (2 : ℝ) = 1
    by_cases hi : (0 : ℤ) ≤ toZ i
    · have hnot : ¬ toZ i < 0 := not_lt.mpr hi
      simp [hi, hnot]
    · have hlt : toZ i < 0 := lt_of_not_ge hi
      simp [hi, hlt]
  have hsum1 : Summable (fun _ : ZMod 0 => (1 : ℝ)) := hcomp.congr hconst
  have h0 : Filter.Tendsto (fun _ : ZMod 0 => (1 : ℝ)) Filter.cofinite (nhds 0) :=
    hsum1.tendsto_cofinite_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

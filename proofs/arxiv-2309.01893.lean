import OMAStatements.S_arxiv_2309_01893

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hxle hyle hf cg₁ cg₂ mg₁ mg₂ h1 h2 hsign
  have hxy_ne : (x₁, y₁) ≠ (x₂, y₂) := fun heq => by
    rw [heq] at hsign; nlinarith [sq_nonneg (f (x₂, y₂))]
  have hx : x₁ < x₂ := lt_of_le_of_ne hxle fun hxeq => hxy_ne (Prod.ext hxeq <| by
    have hg : g₁ y₁ = g₁ y₂ := by rw [h1, h2, hxeq]
    exact mg₁.elim (fun h => h.injOn (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hg)
      (fun h => h.injOn (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hg))
  have hy : y₁ < y₂ := lt_of_le_of_ne hyle fun hyeq => hxy_ne (Prod.ext (by
    have hg : g₂ x₁ = g₂ x₂ := by rw [← h1, ← h2, hyeq]
    exact mg₂.elim (fun h => h.injOn (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hg)
      (fun h => h.injOn (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hg)) hyeq)
  suffices hmono : ∀ u₁ u₂ : ℝ → ℝ,
      ContinuousOn u₁ (Icc y₁ y₂) → ContinuousOn u₂ (Icc x₁ x₂) →
      StrictMonoOn u₁ (Icc y₁ y₂) → StrictMonoOn u₂ (Icc x₁ x₂) →
      u₁ y₁ = u₂ x₁ → u₁ y₂ = u₂ x₂ →
      ∃ x ∈ Ioo x₁ x₂, ∃ y ∈ Ioo y₁ y₂, f (x, y) = 0 ∧ u₂ x - u₁ y = 0 by
    rcases mg₁ with hm₁ | ha₁ <;> rcases mg₂ with hm₂ | ha₂
    · exact hmono g₁ g₂ cg₁ cg₂ hm₁ hm₂ h1 h2
    · linarith [hm₁ (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hy,
        ha₂ (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hx]
    · linarith [ha₁ (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hy,
        hm₂ (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hx]
    · obtain ⟨x, hxo, y, hyo, hfx, hgx⟩ := hmono (-g₁) (-g₂)
        cg₁.neg cg₂.neg ha₁.neg ha₂.neg (by simp [h1]) (by simp [h2])
      exact ⟨x, hxo, y, hyo, hfx, by simp only [Pi.neg_apply] at hgx; linarith⟩
  intro u₁ u₂ cu₁ cu₂ mu₁ mu₂ hu1 hu2
  have hu1m : ∀ y : Icc y₁ y₂, u₁ y ∈ Icc (u₁ y₁) (u₁ y₂) := fun y =>
    ⟨mu₁.monotoneOn (left_mem_Icc.mpr hyle) y.2 y.2.1,
     mu₁.monotoneOn y.2 (right_mem_Icc.mpr hyle) y.2.2⟩
  have hu2m : ∀ x : Icc x₁ x₂, u₂ x ∈ Icc (u₁ y₁) (u₁ y₂) := fun x =>
    ⟨hu1 ▸ mu₂.monotoneOn (left_mem_Icc.mpr hxle) x.2 x.2.1,
     hu2 ▸ mu₂.monotoneOn x.2 (right_mem_Icc.mpr hxle) x.2.2⟩
  let φ : Icc y₁ y₂ → Icc (u₁ y₁) (u₁ y₂) := fun y => ⟨u₁ y, hu1m y⟩
  have hbij : Function.Bijective φ :=
    ⟨fun a b hab => Subtype.ext (mu₁.injOn a.2 b.2 (congrArg Subtype.val hab)), fun z => by
      obtain ⟨y, hyI, hyz⟩ := intermediate_value_Icc hyle cu₁ z.2
      exact ⟨⟨y, hyI⟩, Subtype.ext hyz⟩⟩
  let e : Icc y₁ y₂ ≃ₜ Icc (u₁ y₁) (u₁ y₂) :=
    (cu₁.domRestrict.subtype_mk hu1m).homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)
  let ψ : Icc x₁ x₂ → ℝ := fun x => (e.symm ⟨u₂ x, hu2m x⟩ : ℝ)
  have hψe : ∀ x : Icc x₁ x₂, u₁ (ψ x) = u₂ x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨u₂ x, hu2m x⟩)
  have hψ1 : ψ ⟨x₁, left_mem_Icc.mpr hxle⟩ = y₁ :=
    mu₁.injOn (e.symm _).2 (left_mem_Icc.mpr hyle) (by rw [hψe, hu1])
  have hψ2 : ψ ⟨x₂, right_mem_Icc.mpr hxle⟩ = y₂ :=
    mu₁.injOn (e.symm _).2 (right_mem_Icc.mpr hyle) (by rw [hψe, hu2])
  let F : Icc x₁ x₂ → ℝ := fun x => f (x.1, ψ x)
  have hFc : Continuous F := hf.comp (continuous_subtype_val.prodMk <|
    continuous_subtype_val.comp <| e.symm.continuous.comp <| cu₂.domRestrict.subtype_mk hu2m)
  have : PreconnectedSpace (Icc x₁ x₂) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hconn : IsPreconnected (range F) := by
    rw [← image_univ]; exact isPreconnected_univ.image F hFc.continuousOn
  have h0mem : (0 : ℝ) ∈ range F := by
    have hm1 : f (x₁, y₁) ∈ range F := ⟨⟨x₁, left_mem_Icc.mpr hxle⟩, by simp [F, hψ1]⟩
    have hm2 : f (x₂, y₂) ∈ range F := ⟨⟨x₂, right_mem_Icc.mpr hxle⟩, by simp [F, hψ2]⟩
    by_cases h1n : f (x₁, y₁) < 0
    · exact hconn.Icc_subset hm1 hm2 ⟨h1n.le, by nlinarith⟩
    · exact hconn.Icc_subset hm2 hm1 ⟨by nlinarith, le_of_not_gt h1n⟩
  obtain ⟨⟨x, hxI⟩, hFx⟩ := h0mem
  change f (x, ψ ⟨x, hxI⟩) = 0 at hFx
  have hx1 : x ≠ x₁ := fun h => by subst h; rw [hψ1] at hFx; rw [hFx, zero_mul] at hsign; linarith
  have hx2 : x ≠ x₂ := fun h => by subst h; rw [hψ2] at hFx; rw [hFx, mul_zero] at hsign; linarith
  have hxo : x ∈ Ioo x₁ x₂ := ⟨lt_of_le_of_ne hxI.1 hx1.symm, lt_of_le_of_ne hxI.2 hx2⟩
  set y := ψ ⟨x, hxI⟩
  have hyI : y ∈ Icc y₁ y₂ := (e.symm _).2
  have hgu : u₁ y = u₂ x := hψe ⟨x, hxI⟩
  have hyo : y ∈ Ioo y₁ y₂ :=
    ⟨lt_of_le_of_ne hyI.1 fun h => by
        have := mu₂ (left_mem_Icc.mpr hxle) hxI hxo.1; rw [← h, hu1] at hgu; linarith,
     lt_of_le_of_ne hyI.2 fun h => by
        have := mu₂ hxI (right_mem_Icc.mpr hxle) hxo.2; rw [h, hu2] at hgu; linarith⟩
  exact ⟨x, hxo, y, hyo, hFx, sub_eq_zero.mpr hgu.symm⟩

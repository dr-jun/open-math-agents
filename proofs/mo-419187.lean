import OMAStatements.S_mo_419187

open OMA.S_mo_419187

private lemma conj_zpow {G : Type} [Group G] (g a : G) (m : ℤ) :
    (g * a * g⁻¹) ^ m = g * a ^ m * g⁻¹ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, ih, zpow_add_one]
    simp [mul_assoc]
  | pred k ih =>
    rw [zpow_sub_one, ih, zpow_sub_one]
    simp [mul_assoc]

theorem main :
    (∀ (B : Type) [Group B] (s₁ s₂ f : B) (l : ℤ) (Phi : B →* B),
      s₁ * s₂ * s₁ = s₂ * s₁ * s₂ → (s₁ * s₂) ^ 3 = 1 →
      Phi s₁ = s₁ ^ l → Phi s₂ = f⁻¹ * s₂ ^ l * f →
      (s₁ ^ 2 * s₂ ^ 2)⁻¹ = s₂⁻¹ * s₁ ^ 2 * s₂ ∧
      InertiaConj Phi l (s₁ ^ 2) 1 ∧
      InertiaConj Phi l (s₂ ^ 2) f⁻¹ ∧
      InertiaConj Phi l (s₁ ^ 2 * s₂ ^ 2)⁻¹ (f⁻¹ * s₂ ^ (-l) * f * s₂) ∧
      (Odd l → f ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) →
        f⁻¹ * s₂ ^ (-l) * f * s₂ ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B))) ∧
    (∀ (G : Type) [Group G] (phi : G →* G) (l : ℤ) (a g : G),
      InertiaConj phi l a g → ∀ c : G, Commute c a → Commute (g⁻¹ * phi c * g) (a ^ l)) ∧
    (∀ (G : Type) [Group G] (phi psi : G →* G) (l m : ℤ) (a g k : G),
      InertiaConj phi l a g → InertiaConj psi m a k →
      InertiaConj (phi.comp psi) (l * m) a (phi k * g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B _ s₁ s₂ f l Phi hbr h3 h1 h2
    have hz : (s₁ ^ 2 * s₂ ^ 2)⁻¹ = s₂⁻¹ * s₁ ^ 2 * s₂ := by
      have hprod : s₁ * s₂ * s₁ * s₂ * s₁ * s₂ = 1 := by
        have := h3; simp only [pow_succ, pow_zero, one_mul, mul_assoc] at this ⊢; exact this
      have hsq : s₁ * s₂ ^ 2 * s₁ * s₂ ^ 2 = 1 := by
        have hstep : s₁ * s₂ * (s₂ * s₁ * s₂) * s₂ = 1 := by
          rw [← hbr]; simpa [mul_assoc] using hprod
        simpa [sq, mul_assoc] using hstep
      have hinv : (s₁ ^ 2 * s₂ ^ 2)⁻¹ = s₁ * s₂ ^ 2 * s₁⁻¹ := by
        symm
        apply eq_inv_of_mul_eq_one_right
        calc s₁ ^ 2 * s₂ ^ 2 * (s₁ * s₂ ^ 2 * s₁⁻¹)
            = s₁ * (s₁ * s₂ ^ 2 * s₁ * s₂ ^ 2) * s₁⁻¹ := by simp [sq, mul_assoc]
          _ = 1 := by rw [hsq, mul_one, mul_inv_cancel]
      rw [hinv]
      apply mul_left_cancel (a := s₂)
      apply mul_right_cancel (b := s₁)
      calc s₂ * (s₁ * s₂ ^ 2 * s₁⁻¹) * s₁
          = s₂ * s₁ * s₂ * s₂ := by simp [sq, mul_assoc]
        _ = s₁ * s₂ * s₁ * s₂ := by rw [hbr]
        _ = s₁ * (s₂ * s₁ * s₂) := by simp [mul_assoc]
        _ = s₁ * (s₁ * s₂ * s₁) := by rw [← hbr]
        _ = s₂ * (s₂⁻¹ * s₁ ^ 2 * s₂) * s₁ := by simp [sq, mul_assoc]
    have hI1 : InertiaConj Phi l (s₁ ^ 2) 1 := by
      simp only [InertiaConj, map_pow, h1, one_mul, inv_one, mul_one]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    have hI2 : InertiaConj Phi l (s₂ ^ 2) f⁻¹ := by
      simp only [InertiaConj, map_pow, h2, inv_inv]
      have hconj : (f⁻¹ * s₂ ^ l * f) ^ 2 = f⁻¹ * (s₂ ^ l) ^ 2 * f := by
        simp [sq, mul_assoc]
      rw [hconj, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    have hI3 : InertiaConj Phi l (s₁ ^ 2 * s₂ ^ 2)⁻¹ (f⁻¹ * s₂ ^ (-l) * f * s₂) := by
      have hphi1 : Phi (s₁ ^ 2) = (s₁ ^ 2) ^ l := by
        simpa [InertiaConj] using hI1
      have hcz : (s₂⁻¹ * s₁ ^ 2 * s₂) ^ l = s₂⁻¹ * (s₁ ^ 2) ^ l * s₂ := by
        simpa using conj_zpow s₂⁻¹ (s₁ ^ 2) l
      rw [InertiaConj, hz, map_mul, map_mul, map_inv, h2, hphi1, hcz]
      have hinv2 : (f⁻¹ * s₂ ^ l * f)⁻¹ = f⁻¹ * s₂ ^ (-l) * f := by
        simp [mul_assoc, zpow_neg]
      rw [hinv2]
      simp [mul_assoc]
    refine ⟨hz, hI1, hI2, hI3, fun hodd hf => ?_⟩
    obtain ⟨k, rfl⟩ := hodd
    let H : Subgroup B := Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B)
    have hconj_H : ∀ x ∈ H, s₂⁻¹ * x * s₂ ∈ H := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · rw [← hz]; exact H.inv_mem (H.mul_mem (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp)))
        · have : s₂⁻¹ * s₂ ^ 2 * s₂ = s₂ ^ 2 := by simp [sq]
          rw [this]; exact Subgroup.subset_closure (by simp)
      | one => simp
      | mul a b _ _ iha ihb =>
        have : s₂⁻¹ * (a * b) * s₂ = (s₂⁻¹ * a * s₂) * (s₂⁻¹ * b * s₂) := by simp [mul_assoc]
        rw [this]; exact H.mul_mem iha ihb
      | inv a _ iha =>
        have : s₂⁻¹ * a⁻¹ * s₂ = (s₂⁻¹ * a * s₂)⁻¹ := by simp [mul_assoc]
        rw [this]; exact H.inv_mem iha
    have hs2_pow : s₂ ^ (-(2 * k + 1)) = (s₂ ^ 2) ^ (-k) * s₂⁻¹ := by
      rw [show -(2 * k + 1) = (2 : ℤ) * (-k) + (-1) by ring, zpow_add, zpow_mul, zpow_neg_one]
      norm_cast
    rw [hs2_pow, show f⁻¹ * ((s₂ ^ 2) ^ (-k) * s₂⁻¹) * f * s₂ =
        f⁻¹ * (s₂ ^ 2) ^ (-k) * (s₂⁻¹ * f * s₂) by simp [mul_assoc]]
    exact H.mul_mem (H.mul_mem (H.inv_mem hf)
      (H.zpow_mem (Subgroup.subset_closure (by simp)) (-k))) (hconj_H f hf)
  · intro G _ phi l a g hI c hc
    have hca : phi c * (g * a ^ l * g⁻¹) = (g * a ^ l * g⁻¹) * phi c := by
      rw [← hI]
      change phi c * phi a = phi a * phi c
      rw [← map_mul, hc.eq, map_mul]
    change (g⁻¹ * phi c * g) * a ^ l = a ^ l * (g⁻¹ * phi c * g)
    calc g⁻¹ * phi c * g * a ^ l
        = g⁻¹ * (phi c * (g * a ^ l * g⁻¹)) * g := by simp [mul_assoc]
      _ = g⁻¹ * ((g * a ^ l * g⁻¹) * phi c) * g := by rw [hca]
      _ = a ^ l * (g⁻¹ * phi c * g) := by simp [mul_assoc]
  · intro G _ phi psi l m a g k hI1 hI2
    simp only [InertiaConj, MonoidHom.comp_apply] at hI1 hI2 ⊢
    rw [hI2, map_mul, map_mul, map_inv, map_zpow, hI1, conj_zpow g (a ^ l) m, ← zpow_mul]
    simp [mul_assoc]

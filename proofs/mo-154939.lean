import OMAStatements.S_mo_154939

namespace OMA.P_mo_154939

private lemma proof :
    (∀ k : ℕ, Odd k → ∀ σ c₁ c₂ : Equiv.Perm (Fin (2 * k)),
      σ.cycleType = Multiset.replicate k 2 → c₁.cycleType = {2 * k} →
      c₂.cycleType = {2 * k} → c₁ * c₂ ≠ σ) ∧
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧
        p.1 * p.2 = Equiv.swap 0 1 * Equiv.swap 2 3)).card = 2 := by
  constructor
  · intro k hk σ c₁ c₂ hσ hc1 hc2 heq
    have hsσ : Equiv.Perm.sign σ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hσ]
      simp only [Multiset.sum_replicate, nsmul_eq_mul, Multiset.card_replicate]
      obtain ⟨t, rfl⟩ := hk
      have hpow : (-(1 : ℤˣ)) ^ (↑(2 * t + 1) * 2 + (2 * t + 1) : ℕ) = -1 := by
        rw [show (2 * t + 1) * 2 + (2 * t + 1) = 2 * (3 * t + 1) + 1 by ring, pow_succ, pow_mul]
        norm_num
      exact_mod_cast hpow
    have hsc1 : Equiv.Perm.sign c₁ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hc1]
      simp only [Multiset.sum_singleton, Multiset.card_singleton]
      rw [pow_succ, pow_mul]; norm_num
    have hsc2 : Equiv.Perm.sign c₂ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hc2]
      simp only [Multiset.sum_singleton, Multiset.card_singleton]
      rw [pow_succ, pow_mul]; norm_num
    have := congrArg Equiv.Perm.sign heq
    rw [map_mul, hsc1, hsc2, hsσ] at this
    exact absurd this (by decide)
  · have hiff4 : ∀ σ : Equiv.Perm (Fin 4), σ.cycleType = {4} ↔
        σ 0 ≠ 0 ∧ σ (σ 0) ≠ 0 ∧ σ (σ (σ 0)) ≠ 0 := by
      intro σ
      constructor
      · intro hct
        have hcyc : σ.IsCycle := by
          rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
        have hcard : σ.support.card = 4 := by
          rw [← Equiv.Perm.sum_cycleType, hct]; simp
        have hmem0 : (0 : Fin 4) ∈ σ.support := by
          have : σ.support = Finset.univ := Finset.eq_univ_of_card σ.support (by simp [hcard])
          rw [this]; exact Finset.mem_univ 0
        have hne0 : σ 0 ≠ 0 := Equiv.Perm.mem_support.mp hmem0
        have hord : orderOf σ = 4 := by rw [← Equiv.Perm.lcm_cycleType, hct]; simp
        refine ⟨hne0, ?_, ?_⟩
        · intro h2
          have hpow2 : ∀ x ∈ σ.support, (σ ^ 2) x = x := by
            intro x hx
            obtain ⟨m, hm⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hmem0) (Equiv.Perm.mem_support.mp hx)
            rw [← hm]
            have hcomm : (σ ^ 2) ((σ ^ m) 0) = (σ ^ m) ((σ ^ 2) 0) := by
              rw [show (σ ^ 2) = σ ^ (2 : ℤ) from (zpow_natCast σ 2).symm]
              change (σ ^ (2 : ℤ) * σ ^ m) 0 = (σ ^ m * σ ^ (2 : ℤ)) 0
              rw [← zpow_add, ← zpow_add, add_comm]
            have h2' : (σ ^ 2) 0 = 0 := by
              rw [pow_two]; exact h2
            rw [hcomm, h2']
          have hsq : σ ^ 2 = 1 := by
            ext x
            by_cases hx : x ∈ σ.support
            · exact congrArg Fin.val (hpow2 x hx)
            · simp only [Equiv.Perm.mem_support, not_not] at hx
              exact congrArg Fin.val (show (σ ^ 2) x = x by rw [pow_two]; change σ (σ x) = x; rw [hx, hx])
          have hdvd : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
          have := Nat.le_of_dvd (by norm_num) hdvd; omega
        · intro h3
          have hpow3 : ∀ x ∈ σ.support, (σ ^ 3) x = x := by
            intro x hx
            obtain ⟨m, hm⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hmem0) (Equiv.Perm.mem_support.mp hx)
            rw [← hm]
            have hcomm : (σ ^ 3) ((σ ^ m) 0) = (σ ^ m) ((σ ^ 3) 0) := by
              rw [show (σ ^ 3) = σ ^ (3 : ℤ) from (zpow_natCast σ 3).symm]
              change (σ ^ (3 : ℤ) * σ ^ m) 0 = (σ ^ m * σ ^ (3 : ℤ)) 0
              rw [← zpow_add, ← zpow_add, add_comm]
            have h3' : (σ ^ 3) 0 = 0 := by
              rw [pow_succ, pow_two]; exact h3
            rw [hcomm, h3']
          have hcu : σ ^ 3 = 1 := by
            ext x
            by_cases hx : x ∈ σ.support
            · exact congrArg Fin.val (hpow3 x hx)
            · simp only [Equiv.Perm.mem_support, not_not] at hx
              exact congrArg Fin.val (show (σ ^ 3) x = x by rw [pow_succ, pow_two]; change σ (σ (σ x)) = x; rw [hx, hx, hx])
          have hdvd : orderOf σ ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hcu
          have := Nat.le_of_dvd (by norm_num) hdvd; omega
      · rintro ⟨h1, h2, h3⟩
        have h12 : σ (σ 0) ≠ σ 0 := fun e => h1 (σ.injective e)
        have h13 : σ (σ (σ 0)) ≠ σ 0 := fun e => h2 (σ.injective e)
        have h23 : σ (σ (σ 0)) ≠ σ (σ 0) := fun e => h12 (σ.injective e)
        have hall : ∀ x : Fin 4, x = 0 ∨ x = σ 0 ∨ x = σ (σ 0) ∨ x = σ (σ (σ 0)) := by
          intro x
          by_contra hnx
          push Not at hnx
          obtain ⟨hx0, hx1, hx2, hx3⟩ := hnx
          have hcard : ({0, σ 0, σ (σ 0), σ (σ (σ 0)), x} : Finset (Fin 4)).card = 5 := by
            simp [h1.symm, h2.symm, h3.symm, hx0.symm, h12.symm, h13.symm, hx1.symm, h23.symm, hx2.symm, hx3.symm]
          have hle : ({0, σ 0, σ (σ 0), σ (σ (σ 0)), x} : Finset (Fin 4)).card ≤ 4 := by
            simpa using Finset.card_le_univ ({0, σ 0, σ (σ 0), σ (σ (σ 0)), x} : Finset (Fin 4))
          omega
        have h4 : σ (σ (σ (σ 0))) = 0 := by
          rcases hall (σ (σ (σ (σ 0)))) with h | h | h | h
          · exact h
          · exact absurd (σ.injective h) h3
          · exact absurd (σ.injective h) h13
          · exact absurd (σ.injective h) h23
        have hcyc : σ.IsCycle := by
          refine ⟨0, h1, fun y _ => ?_⟩
          rcases hall y with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        rw [hcyc.cycleType]
        have hsupp : σ.support = Finset.univ := by
          ext x; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
          rcases hall x with rfl | rfl | rfl | rfl
          · exact h1
          · exact h12
          · exact h23
          · rw [h4]; exact h3.symm
        simp [hsupp]
    let c1 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
    let c2 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2
    let tgt : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    have f4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      intro x; match x with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
    have hset : Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
        p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧ p.1 * p.2 = tgt) = {(c1, c1), (c2, c2)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, hiff4]
      constructor
      · rintro ⟨⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩, hab⟩
        have hb_eq : b = a⁻¹ * tgt := eq_inv_mul_of_mul_eq hab
        have hba : ∀ x, a (b x) = tgt x := fun x => by rw [hb_eq]; change a (a⁻¹ (tgt x)) = tgt x; simp
        have ht0 : tgt 0 = 1 := by simp [tgt, Equiv.swap_apply_def]
        have ht2 : tgt 2 = 3 := by simp [tgt, Equiv.swap_apply_def]
        have ht3 : tgt 3 = 2 := by simp [tgt, Equiv.swap_apply_def]
        have ha0_cases : a 0 = 2 ∨ a 0 = 3 := by
          rcases f4 (a 0) with h | h | h | h
          · exact absurd h ha1
          · exact absurd (a.injective ((hba 0).trans (ht0.trans h.symm))) hb1
          · exact Or.inl h
          · exact Or.inr h
        rcases ha0_cases with ha0 | ha0
        · have ha2_val : a 2 = 1 := by
            rcases f4 (a 2) with h | h | h | h
            · exact absurd (by rw [ha0, h]) ha2
            · exact h
            · exact absurd (a.injective (h.trans ha0.symm)) (by decide)
            · have ha3_val : a 3 = 1 := by
                rcases f4 (a 3) with k | k | k | k
                · exact absurd (by rw [ha0, h, k]) ha3
                · exact k
                · exact absurd (a.injective (k.trans ha0.symm)) (by decide)
                · exact absurd (a.injective (k.trans h.symm)) (by decide)
              have hb0_v : b 0 = 3 := a.injective ((hba 0).trans (ht0.trans ha3_val.symm))
              have hb3_v : b 3 = 0 := a.injective ((hba 3).trans (ht3.trans ha0.symm))
              exact absurd (by rw [hb0_v, hb3_v]) hb2
          have ha1_val : a 1 = 3 := by
            rcases f4 (a 1) with k | k | k | k
            · exact absurd (by rw [ha0, ha2_val, k]) ha3
            · exact absurd (a.injective (k.trans ha2_val.symm)) (by decide)
            · exact absurd (a.injective (k.trans ha0.symm)) (by decide)
            · exact k
          have ha3_val : a 3 = 0 := by
            rcases f4 (a 3) with k | k | k | k
            · exact k
            · exact absurd (a.injective (k.trans ha2_val.symm)) (by decide)
            · exact absurd (a.injective (k.trans ha0.symm)) (by decide)
            · exact absurd (a.injective (k.trans ha1_val.symm)) (by decide)
          have ha_eq : a = c1 := by ext i; fin_cases i <;> simp [ha0, ha1_val, ha2_val, ha3_val, c1, Equiv.swap_apply_def]
          left; refine ⟨ha_eq, ?_⟩
          rw [ha_eq] at hb_eq; rw [hb_eq]; ext i; fin_cases i <;> simp [c1, tgt, Equiv.swap_apply_def]
        · have ha3_val : a 3 = 1 := by
            rcases f4 (a 3) with h | h | h | h
            · exact absurd (by rw [ha0, h]) ha2
            · exact h
            · have ha2_val : a 2 = 1 := by
                rcases f4 (a 2) with k | k | k | k
                · exact absurd (by rw [ha0, h, k]) ha3
                · exact k
                · exact absurd (a.injective (k.trans h.symm)) (by decide)
                · exact absurd (a.injective (k.trans ha0.symm)) (by decide)
              have hb0_v : b 0 = 2 := a.injective ((hba 0).trans (ht0.trans ha2_val.symm))
              have hb2_v : b 2 = 0 := a.injective ((hba 2).trans (ht2.trans ha0.symm))
              exact absurd (by rw [hb0_v, hb2_v]) hb2
            · exact absurd (a.injective (h.trans ha0.symm)) (by decide)
          have ha1_val : a 1 = 2 := by
            rcases f4 (a 1) with k | k | k | k
            · exact absurd (by rw [ha0, ha3_val, k]) ha3
            · exact absurd (a.injective (k.trans ha3_val.symm)) (by decide)
            · exact k
            · exact absurd (a.injective (k.trans ha0.symm)) (by decide)
          have ha2_val : a 2 = 0 := by
            rcases f4 (a 2) with k | k | k | k
            · exact k
            · exact absurd (a.injective (k.trans ha3_val.symm)) (by decide)
            · exact absurd (a.injective (k.trans ha1_val.symm)) (by decide)
            · exact absurd (a.injective (k.trans ha0.symm)) (by decide)
          have ha_eq : a = c2 := by ext i; fin_cases i <;> simp [ha0, ha1_val, ha2_val, ha3_val, c2, Equiv.swap_apply_def]
          right; refine ⟨ha_eq, ?_⟩
          rw [ha_eq] at hb_eq; rw [hb_eq]; ext i; fin_cases i <;> simp [c2, tgt, Equiv.swap_apply_def]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨?_, ?_, ?_⟩
          · simp [c1, Equiv.swap_apply_def]
          · simp [c1, Equiv.swap_apply_def]
          · ext i; fin_cases i <;> simp [c1, tgt, Equiv.swap_apply_def]
        · refine ⟨?_, ?_, ?_⟩
          · simp [c2, Equiv.swap_apply_def]
          · simp [c2, Equiv.swap_apply_def]
          · ext i; fin_cases i <;> simp [c2, tgt, Equiv.swap_apply_def]
    rw [hset]
    have hne : (c1, c1) ≠ (c2, c2) := by
      intro h
      have := congrArg (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) => p.1 0) h
      simp [c1, c2, Equiv.swap_apply_def] at this
    rw [Finset.card_pair hne]

end OMA.P_mo_154939

theorem OMA.solution : type_of% @OMA.S_mo_154939.main :=
  OMA.P_mo_154939.proof

import OMAStatements.S_mo_121037_c2

-- Problem: Power bounds for difference sets of sets of intermediate density
-- Source: https://lefttosolve.com/p/mo-121037-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open scoped Pointwise
open Filter

namespace OMA.Mo121037C2

private lemma exists_superset_card_of_le {α : Type*} [DecidableEq α] {B U : Finset α}
    (hBU : B ⊆ U) (t : ℕ) (h1 : B.card ≤ t) (h2 : t ≤ U.card) :
    ∃ A : Finset α, B ⊆ A ∧ A ⊆ U ∧ A.card = t := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
  induction d generalizing t with
  | zero => exact ⟨B, Finset.Subset.rfl, hBU, by omega⟩
  | succ d ih =>
    obtain ⟨A, hBA, hAU, hAc⟩ := ih (B.card + d) (by omega) (by omega) rfl
    have hne : (U \ A).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAU]; omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
    refine ⟨insert x A, hBA.trans (Finset.subset_insert x A),
      Finset.insert_subset hxU hAU, ?_⟩
    rw [Finset.card_insert_eq_ite, if_neg hxA, hAc]; omega

private lemma exists_enlarged {n : ℕ} {B : Finset ℤ} {α γ : ℝ} (hn : 1 ≤ n)
    (hBsub : B ⊆ Finset.Icc 1 (n : ℤ)) (hBcard : (B.card : ℝ) ≤ (n : ℝ) ^ γ)
    (hα_lt : (n : ℝ) ^ α + 1 ≤ (n : ℝ) ^ γ) (hγ1 : γ ≤ 1) (_hα0 : 0 ≤ α) :
    ∃ A : Finset ℤ, B ⊆ A ∧ A ⊆ Finset.Icc 1 (n : ℤ) ∧
      (n : ℝ) ^ α ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ (n : ℝ) ^ γ := by
  set t : ℕ := max B.card ⌈(n : ℝ) ^ α⌉₊
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hceil_le_γ : (⌈(n : ℝ) ^ α⌉₊ : ℝ) ≤ (n : ℝ) ^ γ :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) α)).le.trans hα_lt
  have hγ_le_n : (n : ℝ) ^ γ ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 hγ1
  have ht_le_n : t ≤ (Finset.Icc (1 : ℤ) (n : ℤ)).card := by
    rw [Int.card_Icc]
    have hcard_eq : ((n : ℤ) + 1 - 1).toNat = n := by omega
    rw [hcard_eq]
    refine max_le ?_ ?_
    · exact (Finset.card_le_card hBsub).trans (by rw [Int.card_Icc]; omega)
    · exact_mod_cast hceil_le_γ.trans hγ_le_n
  obtain ⟨A, hBA, hAsub, hAcard'⟩ := exists_superset_card_of_le hBsub t (le_max_left _ _) ht_le_n
  refine ⟨A, hBA, hAsub, ?_, ?_⟩
  · rw [hAcard']
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right B.card ⌈(n : ℝ) ^ α⌉₊)
  · rw [hAcard']
    have ht_real : (t : ℝ) = max (B.card : ℝ) (⌈(n : ℝ) ^ α⌉₊ : ℝ) := by
      simp [t]
    rw [ht_real]
    exact max_le hBcard hceil_le_γ

private lemma eventually_not_le_rpow {C α γ β : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hα0 : 0 ≤ α) (hαγ : α < γ) (hk : 2 ≤ k)
    (hβ1 : β < 1) (hβk : β < (k : ℝ) * γ) :
    ∃ m : ℕ, 2 ≤ m ∧
      let n : ℕ := max (m ^ k) ⌈((k * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
      (n : ℝ) ^ α + 1 ≤ (n : ℝ) ^ γ ∧
      C * (n : ℝ) ^ β < (m : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := by positivity
  -- Choose ε > 0 so both k * β and β / γ are ≤ k - ε
  set δ1 : ℝ := (k : ℝ) * (1 - β)
  set δ2 : ℝ := (k : ℝ) - β / γ
  have hδ1 : 0 < δ1 := by nlinarith
  have hδ2 : 0 < δ2 := by
    have : β / γ < (k : ℝ) := (div_lt_iff₀ hγ0).mpr hβk
    linarith
  set δ : ℝ := min (min δ1 δ2) (k : ℝ)
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) hk_pos
  have hδ_le_k : δ ≤ (k : ℝ) := min_le_right _ _
  have hbound_n : ∀ m : ℕ, 2 ≤ m →
      let n : ℕ := max (m ^ k) ⌈((k * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
      (n : ℝ) ≤ max ((m : ℝ) ^ k) (2 * ((k : ℝ) * (m : ℝ)) ^ (1 / γ)) := by
    intro m hm
    have hkm_ge : (1 : ℝ) ≤ ((k * m : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ k * m)
    have hkm1 : (1 : ℝ) ≤ ((k * m : ℕ) : ℝ) ^ (1 / γ) :=
      Real.one_le_rpow hkm_ge (by positivity)
    change ((max (m ^ k) ⌈((k * m : ℕ) : ℝ) ^ (1 / γ)⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · rw [Nat.cast_pow]; exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((k * m : ℕ) : ℝ) ^ (1 / γ))).le
      push_cast at hceil hkm1 ⊢
      linarith
  have hβ_exp : ∀ m : ℕ, 2 ≤ m →
      let n : ℕ := max (m ^ k) ⌈((k * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
      C' * (n : ℝ) ^ β ≤
        C' * max (1 : ℝ) ((2 * (k : ℝ) ^ (1 / γ)) ^ (max β 0)) * (m : ℝ) ^ ((k : ℝ) - δ) := by
    intro m hm
    set n : ℕ := max (m ^ k) ⌈((k * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ m ^ k := Nat.one_le_pow k m (by omega)
      exact_mod_cast this.trans (le_max_left _ _)
    have hβ_le : (n : ℝ) ^ β ≤ (n : ℝ) ^ (max β 0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left β 0)
    have hβ0_nonneg : 0 ≤ max β 0 := le_max_right β 0
    have hle_max := hbound_n m hm
    have h1 : (n : ℝ) ^ (max β 0) ≤
        (max ((m : ℝ) ^ k) (2 * ((k : ℝ) * (m : ℝ)) ^ (1 / γ))) ^ (max β 0) :=
      Real.rpow_le_rpow (by positivity) hle_max hβ0_nonneg
    have hmax_pow :
        max ((m : ℝ) ^ k) (2 * ((k : ℝ) * (m : ℝ)) ^ (1 / γ)) ^ (max β 0) ≤
        max (1 : ℝ) ((2 * (k : ℝ) ^ (1 / γ)) ^ (max β 0)) * (m : ℝ) ^ ((k : ℝ) - δ) := by
      set M : ℝ := max (1 : ℝ) ((2 * (k : ℝ) ^ (1 / γ)) ^ (max β 0))
      have hM1 : 1 ≤ M := le_max_left _ _
      by_cases hcmp : (m : ℝ) ^ k ≤ 2 * ((k : ℝ) * (m : ℝ)) ^ (1 / γ)
      · rw [max_eq_right hcmp]
        have hmul : 2 * ((k : ℝ) * (m : ℝ)) ^ (1 / γ) =
            (2 * (k : ℝ) ^ (1 / γ)) * (m : ℝ) ^ (1 / γ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        rw [hmul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
        have hδle : δ ≤ (k : ℝ) - β / γ := (min_le_left _ _).trans (min_le_right _ _)
        have hmax_le : (1 / γ) * max β 0 ≤ (k : ℝ) - δ := by
          by_cases hb : 0 ≤ β
          · rw [max_eq_left hb]
            have h1 : 1 / γ * β = β / γ := by ring
            linarith
          · rw [max_eq_right (le_of_not_ge hb), mul_zero]
            linarith
        exact hmax_le
      · rw [max_eq_left (le_of_not_ge hcmp)]
        rw [← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul (by positivity)]
        have hle_m : (m : ℝ) ^ ((k : ℝ) * max β 0) ≤ (m : ℝ) ^ ((k : ℝ) - δ) := by
          refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
          have hδle : δ ≤ (k : ℝ) * (1 - β) := (min_le_left _ _).trans (min_le_left _ _)
          by_cases hb : 0 ≤ β
          · rw [max_eq_left hb]; linarith
          · rw [max_eq_right (le_of_not_ge hb), mul_zero]
            linarith
        calc (m : ℝ) ^ ((k : ℝ) * max β 0)
            ≤ 1 * (m : ℝ) ^ ((k : ℝ) - δ) := by linarith
          _ ≤ M * (m : ℝ) ^ ((k : ℝ) - δ) :=
              mul_le_mul_of_nonneg_right hM1 (by positivity)
    calc C' * (n : ℝ) ^ β
        ≤ C' * (n : ℝ) ^ (max β 0) := mul_le_mul_of_nonneg_left hβ_le hC'_pos.le
      _ ≤ C' * max ((m : ℝ) ^ k) (2 * ((k : ℝ) * (m : ℝ)) ^ (1 / γ)) ^ (max β 0) :=
          mul_le_mul_of_nonneg_left h1 hC'_pos.le
      _ ≤ C' * (max (1 : ℝ) ((2 * (k : ℝ) ^ (1 / γ)) ^ (max β 0)) * (m : ℝ) ^ ((k : ℝ) - δ)) :=
          mul_le_mul_of_nonneg_left hmax_pow hC'_pos.le
      _ = C' * max (1 : ℝ) ((2 * (k : ℝ) ^ (1 / γ)) ^ (max β 0)) * (m : ℝ) ^ ((k : ℝ) - δ) := by
          ring
  set Aconst : ℝ := C' * max (1 : ℝ) ((2 * (k : ℝ) ^ (1 / γ)) ^ (max β 0))
  have h1_ev : ∀ᶠ m : ℕ in atTop, Aconst < (m : ℝ) ^ δ := by
    have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_gt_atTop Aconst
  have h2_ev : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) * (γ - α)) := by
    have hpos : 0 < (k : ℝ) * (γ - α) := mul_pos hk_pos (sub_pos.mpr hαγ)
    have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ ((k : ℝ) * (γ - α))) atTop atTop :=
      (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 2
  obtain ⟨m, hm2, hmA, hm2p⟩ := (eventually_ge_atTop 2 |>.and (h1_ev.and h2_ev)).exists
  refine ⟨m, hm2, ?_, ?_⟩
  · set n : ℕ := max (m ^ k) ⌈((k * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hmk_le : (m : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast le_max_left (m ^ k) _
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := (one_le_pow₀ hm1).trans hmk_le
    have hnα1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα0
    have hn_gap : (2 : ℝ) ≤ (n : ℝ) ^ (γ - α) := by
      have hsub : (m : ℝ) ^ ((k : ℝ) * (γ - α)) ≤ (n : ℝ) ^ (γ - α) := by
        rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) hmk_le (sub_pos.mpr hαγ).le
      exact hm2p.trans hsub
    have hprod : (n : ℝ) ^ γ = (n : ℝ) ^ α * (n : ℝ) ^ (γ - α) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    rw [hprod]
    nlinarith
  · set n : ℕ := max (m ^ k) ⌈((k * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hC_le : C * (n : ℝ) ^ β ≤ C' * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hstep := hβ_exp m hm2
    have hfin : Aconst * (m : ℝ) ^ ((k : ℝ) - δ) < (m : ℝ) ^ k := by
      rw [← Real.rpow_natCast (m : ℝ) k]
      have hsplit : (m : ℝ) ^ (k : ℝ) = (m : ℝ) ^ δ * (m : ℝ) ^ ((k : ℝ) - δ) := by
        rw [← Real.rpow_add hm_pos]; ring_nf
      rw [hsplit]
      exact mul_lt_mul_of_pos_right hmA (by positivity)
    exact (hC_le.trans hstep).trans_lt hfin

private lemma card_sub_le_mul (X Y : Finset ℤ) : (X - Y).card ≤ X.card * Y.card := by
  have heq : X - Y = (X ×ˢ Y).image (fun p : ℤ × ℤ => p.1 - p.2) := by
    ext z; simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [heq]
  exact Finset.card_image_le.trans (by rw [Finset.card_product])

private lemma card_add_le_mul (X Y : Finset ℤ) : (X + Y).card ≤ X.card * Y.card := by
  have heq : X + Y = (X ×ˢ Y).image (fun p : ℤ × ℤ => p.1 + p.2) := by
    ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [heq]
  exact Finset.card_image_le.trans (by rw [Finset.card_product])

end OMA.Mo121037C2

open OMA.S_mo_121037_c2 OMA.Mo121037C2

theorem OMA.solution : type_of% @OMA.S_mo_121037_c2.main := by
  intro α γ β hα0 hαγ hγ1
  have hγ0 : 0 < γ := lt_of_le_of_lt hα0 hαγ
  have hmono_pb : ∀ F β1 β2, β1 ≤ β2 → PowerBound F α γ β1 → PowerBound F α γ β2 := by
    rintro F β1 β2 hβ ⟨C, hC⟩
    refine ⟨max C 0, fun n hn A hAs hAl hAu => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 := hC n hn A hAs hAl hAu
    have h2 : C * (n : ℝ) ^ β1 ≤ max C 0 * (n : ℝ) ^ β1 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 : max C 0 * (n : ℝ) ^ β1 ≤ max C 0 * (n : ℝ) ^ β2 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hβ) (le_max_right _ _)
    exact (h1.trans h2).trans h3
  have hpow_card : ∀ (n : ℕ) (A : Finset ℤ) (k : ℕ), 1 ≤ n →
      (A.card : ℝ) ≤ (n : ℝ) ^ γ → (A.card : ℝ) ^ k ≤ (n : ℝ) ^ ((k : ℝ) * γ) := by
    intro n A k hn hAu
    calc (A.card : ℝ) ^ k
        ≤ ((n : ℝ) ^ γ) ^ k := pow_le_pow_left₀ (by positivity) hAu k
      _ = (n : ℝ) ^ ((k : ℝ) * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: A - A
    constructor
    · intro ⟨C, hC⟩
      by_contra hlt
      push Not at hlt
      have hβ1 : β < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hβ2 : β < (2 : ℕ) * γ := by simpa using lt_of_lt_of_le hlt (min_le_right _ _)
      obtain ⟨m, hm2, hgap, hbad⟩ :=
        eventually_not_le_rpow (C := C) hγ0 hα0 hαγ (k := 2) (by norm_num) hβ1 hβ2
      set n : ℕ := max (m ^ 2) ⌈((2 * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
      have hn : 1 ≤ n := (Nat.one_le_pow 2 m (by omega)).trans (le_max_left _ _)
      set B : Finset ℤ := Finset.Icc 1 (m : ℤ) ∪
        (Finset.Icc 1 (m : ℤ)).image (fun i => i * (m : ℤ))
      have hBsub : B ⊆ Finset.Icc 1 (n : ℤ) := by
        intro x hx
        have hmn : m ^ 2 ≤ n := le_max_left _ _
        simp only [B, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hx ⊢
        rcases hx with ⟨h1, h2⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩
        · exact ⟨h1, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      have hBcard : (B.card : ℝ) ≤ (n : ℝ) ^ γ := by
        have hc : B.card ≤ 2 * m := by
          calc B.card
              ≤ (Finset.Icc (1 : ℤ) m).card +
                ((Finset.Icc (1 : ℤ) m).image (fun i => i * (m : ℤ))).card := Finset.card_union_le _ _
            _ ≤ (Finset.Icc (1 : ℤ) m).card + (Finset.Icc (1 : ℤ) m).card :=
                Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * m := by rw [Int.card_Icc]; omega
        have hle : ((2 * m : ℕ) : ℝ) ≤ (n : ℝ) ^ γ := by
          have : ((2 * m : ℕ) : ℝ) ^ (1 / γ) ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (m ^ 2) _)
          have := Real.rpow_le_rpow (by positivity) this hγ0.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one] at this
        exact (by exact_mod_cast hc : (B.card : ℝ) ≤ ((2 * m : ℕ) : ℝ)).trans hle
      obtain ⟨A, hBA, hAsub, hAl, hAu⟩ := exists_enlarged hn hBsub hBcard hgap hγ1 hα0
      have hcard_lb : m ^ 2 ≤ (A - A).card := by
        let S : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc (1 : ℤ) m
        let g : ℤ × ℤ → ℤ := fun p => p.1 * (m : ℤ) - p.2
        have hsub : S.image g ⊆ A - A := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, S, g] at hx
          rcases hx with ⟨⟨i, j⟩, ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, rfl⟩
          exact Finset.sub_mem_sub
            (hBA (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hi2⟩))))
            (hBA (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)))
        have hinj : Set.InjOn g (S : Set (ℤ × ℤ)) := by
          rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, S] at h1 h2
          simp only [g] at heq
          have hj : j1 = j2 := by
            have hd : (m : ℤ) ∣ j1 - j2 := ⟨i1 - i2, by linarith⟩
            rcases hd with ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            rw [hq0, mul_zero] at hq; linarith
          have hi : i1 = i2 := by nlinarith
          exact Prod.ext hi hj
        calc m ^ 2
            = S.card := by
                have hI : (Finset.Icc (1 : ℤ) m).card = m := by rw [Int.card_Icc]; omega
                simp [S, hI, sq]
          _ = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (A - A).card := Finset.card_le_card hsub
      have hup := hC n hn A hAsub hAl hAu
      have hlb : (m : ℝ) ^ 2 ≤ ((A - A).card : ℝ) := by exact_mod_cast hcard_lb
      exact not_lt_of_ge (hlb.trans hup) hbad
    · intro hβ
      refine hmono_pb _ (min 1 (2 * γ)) β hβ ?_
      rcases le_total 1 (2 * γ) with hle | hle
      · rw [min_eq_left hle]
        refine ⟨3, fun n hn A hAs _ _ => ?_⟩
        have hsub : A - A ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
          intro x hx
          rcases Finset.mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
          have ha' := Finset.mem_Icc.mp (hAs ha)
          have hb' := Finset.mem_Icc.mp (hAs hb)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hc : (A - A).card ≤ 3 * n := (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        calc ((A - A).card : ℝ) ≤ (3 * n : ℝ) := by exact_mod_cast hc
          _ = 3 * (n : ℝ) ^ (1 : ℝ) := by simp
      · rw [min_eq_right hle]
        refine ⟨1, fun n hn A _ _ hAu => ?_⟩
        have hc : (A - A).card ≤ A.card ^ 2 := by
          simpa [sq] using card_sub_le_mul A A
        have := (by exact_mod_cast hc : ((A - A).card : ℝ) ≤ (A.card : ℝ) ^ 2).trans (hpow_card n A 2 hn hAu)
        simpa using this
  · -- Part 2: (A + A) - A
    constructor
    · intro ⟨C, hC⟩
      by_contra hlt
      push Not at hlt
      have hβ1 : β < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hβ3 : β < (3 : ℕ) * γ := by simpa using lt_of_lt_of_le hlt (min_le_right _ _)
      obtain ⟨m, hm2, hgap, hbad⟩ :=
        eventually_not_le_rpow (C := C) hγ0 hα0 hαγ (k := 3) (by norm_num) hβ1 hβ3
      set n : ℕ := max (m ^ 3) ⌈((3 * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
      have hn : 1 ≤ n := (Nat.one_le_pow 3 m (by omega)).trans (le_max_left _ _)
      set B : Finset ℤ := Finset.Icc 1 (m : ℤ) ∪
        (Finset.Icc 1 (m : ℤ)).image (fun i => i * (m : ℤ)) ∪
        (Finset.Icc 1 (m : ℤ)).image (fun i => i * (m : ℤ) ^ 2)
      have hBsub : B ⊆ Finset.Icc 1 (n : ℤ) := by
        intro x hx
        have hmn : (m : ℤ) ^ 3 ≤ (n : ℤ) := by exact_mod_cast le_max_left (m ^ 3) _
        have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hm_sq : (m : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
        have hm_cu : (m : ℤ) ^ 2 ≤ (m : ℤ) ^ 3 := by nlinarith
        simp only [B, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hx ⊢
        rcases hx with (⟨h1, h2⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | ⟨i, ⟨hi1, hi2⟩, rfl⟩
        · exact ⟨h1, by linarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      have hBcard : (B.card : ℝ) ≤ (n : ℝ) ^ γ := by
        have hc : B.card ≤ 3 * m := by
          have h1 := Finset.card_union_le
            (Finset.Icc (1 : ℤ) m ∪ (Finset.Icc (1 : ℤ) m).image (fun i => i * (m : ℤ)))
            ((Finset.Icc (1 : ℤ) m).image (fun i => i * (m : ℤ) ^ 2))
          have h2 := Finset.card_union_le
            (Finset.Icc (1 : ℤ) m)
            ((Finset.Icc (1 : ℤ) m).image (fun i => i * (m : ℤ)))
          have hi1 := Finset.card_image_le (s := Finset.Icc (1 : ℤ) m) (f := fun i => i * (m : ℤ))
          have hi2 := Finset.card_image_le (s := Finset.Icc (1 : ℤ) m) (f := fun i => i * (m : ℤ) ^ 2)
          have hI : (Finset.Icc (1 : ℤ) m).card = m := by rw [Int.card_Icc]; omega
          dsimp only [B]
          omega
        have hle : ((3 * m : ℕ) : ℝ) ≤ (n : ℝ) ^ γ := by
          have : ((3 * m : ℕ) : ℝ) ^ (1 / γ) ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (m ^ 3) _)
          have := Real.rpow_le_rpow (by positivity) this hγ0.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one] at this
        exact (by exact_mod_cast hc : (B.card : ℝ) ≤ ((3 * m : ℕ) : ℝ)).trans hle
      obtain ⟨A, hBA, hAsub, hAl, hAu⟩ := exists_enlarged hn hBsub hBcard hgap hγ1 hα0
      have hcard_lb : m ^ 3 ≤ ((A + A) - A).card := by
        let S : Finset ((ℤ × ℤ) × ℤ) :=
          (Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc (1 : ℤ) m) ×ˢ Finset.Icc (1 : ℤ) m
        let g : (ℤ × ℤ) × ℤ → ℤ := fun p => p.1.1 * (m : ℤ) ^ 2 + p.1.2 * (m : ℤ) - p.2
        have hsub : S.image g ⊆ (A + A) - A := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, S, g] at hx
          rcases hx with ⟨⟨⟨i, j⟩, l⟩, ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, ⟨hl1, hl2⟩⟩, rfl⟩
          refine Finset.sub_mem_sub (Finset.add_mem_add ?_ ?_) ?_
          · exact hBA (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)))
          · exact hBA (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, hj2⟩))))
          · exact hBA (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hl1, hl2⟩)))
        have hinj : Set.InjOn g (S : Set ((ℤ × ℤ) × ℤ)) := by
          rintro ⟨⟨i1, j1⟩, l1⟩ h1 ⟨⟨i2, j2⟩, l2⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, S] at h1 h2
          simp only [g] at heq
          have hl : l1 = l2 := by
            have hd : (m : ℤ) ∣ l1 - l2 := ⟨(i1 - i2) * m + (j1 - j2), by ring_nf; linarith⟩
            rcases hd with ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            rw [hq0, mul_zero] at hq; linarith
          have hj : j1 = j2 := by
            have hd : (m : ℤ) ∣ j1 - j2 := ⟨i2 - i1, by nlinarith⟩
            rcases hd with ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            rw [hq0, mul_zero] at hq; linarith
          have hi : i1 = i2 := by nlinarith
          exact Prod.ext (Prod.ext hi hj) hl
        calc m ^ 3
            = S.card := by
                have hI : (Finset.Icc (1 : ℤ) m).card = m := by rw [Int.card_Icc]; omega
                simp [S, hI]; ring
          _ = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((A + A) - A).card := Finset.card_le_card hsub
      have hup := hC n hn A hAsub hAl hAu
      have hlb : (m : ℝ) ^ 3 ≤ (((A + A) - A).card : ℝ) := by exact_mod_cast hcard_lb
      exact not_lt_of_ge (hlb.trans hup) hbad
    · intro hβ
      refine hmono_pb _ (min 1 (3 * γ)) β hβ ?_
      rcases le_total 1 (3 * γ) with hle | hle
      · rw [min_eq_left hle]
        refine ⟨4, fun n hn A hAs _ _ => ?_⟩
        have hsub : (A + A) - A ⊆ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ)) := by
          intro x hx
          rcases Finset.mem_sub.mp hx with ⟨ab, hab, c, hc, rfl⟩
          rcases Finset.mem_add.mp hab with ⟨a, ha, b, hb, rfl⟩
          have ha' := Finset.mem_Icc.mp (hAs ha)
          have hb' := Finset.mem_Icc.mp (hAs hb)
          have hc' := Finset.mem_Icc.mp (hAs hc)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hc : ((A + A) - A).card ≤ 4 * n :=
          (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
        calc (((A + A) - A).card : ℝ) ≤ (4 * n : ℝ) := by exact_mod_cast hc
          _ = 4 * (n : ℝ) ^ (1 : ℝ) := by simp
      · rw [min_eq_right hle]
        refine ⟨1, fun n hn A _ _ hAu => ?_⟩
        have hc : ((A + A) - A).card ≤ A.card ^ 3 := by
          calc ((A + A) - A).card
              ≤ (A + A).card * A.card := card_sub_le_mul (A + A) A
            _ ≤ (A.card * A.card) * A.card := Nat.mul_le_mul_right _ (card_add_le_mul A A)
            _ = A.card ^ 3 := by ring
        have := (by exact_mod_cast hc : (((A + A) - A).card : ℝ) ≤ (A.card : ℝ) ^ 3).trans (hpow_card n A 3 hn hAu)
        simpa using this
  · -- Part 3: 2·A - A
    constructor
    · intro ⟨C, hC⟩
      by_contra hlt
      push Not at hlt
      have hβ1 : β < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hβ2 : β < (2 : ℕ) * γ := by simpa using lt_of_lt_of_le hlt (min_le_right _ _)
      obtain ⟨m, hm2, hgap, hbad⟩ :=
        eventually_not_le_rpow (C := C) hγ0 hα0 hαγ (k := 2) (by norm_num) hβ1 hβ2
      set n : ℕ := max (m ^ 2) ⌈((2 * m : ℕ) : ℝ) ^ (1 / γ)⌉₊
      have hn : 1 ≤ n := (Nat.one_le_pow 2 m (by omega)).trans (le_max_left _ _)
      set B : Finset ℤ := Finset.Icc 1 (m : ℤ) ∪
        (Finset.Icc 1 (m : ℤ)).image (fun i => i * (m : ℤ))
      have hBsub : B ⊆ Finset.Icc 1 (n : ℤ) := by
        intro x hx
        have hmn : m ^ 2 ≤ n := le_max_left _ _
        simp only [B, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hx ⊢
        rcases hx with ⟨h1, h2⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩
        · exact ⟨h1, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      have hBcard : (B.card : ℝ) ≤ (n : ℝ) ^ γ := by
        have hc : B.card ≤ 2 * m := by
          calc B.card
              ≤ (Finset.Icc (1 : ℤ) m).card +
                ((Finset.Icc (1 : ℤ) m).image (fun i => i * (m : ℤ))).card := Finset.card_union_le _ _
            _ ≤ (Finset.Icc (1 : ℤ) m).card + (Finset.Icc (1 : ℤ) m).card :=
                Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * m := by rw [Int.card_Icc]; omega
        have hle : ((2 * m : ℕ) : ℝ) ≤ (n : ℝ) ^ γ := by
          have : ((2 * m : ℕ) : ℝ) ^ (1 / γ) ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (m ^ 2) _)
          have := Real.rpow_le_rpow (by positivity) this hγ0.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one] at this
        exact (by exact_mod_cast hc : (B.card : ℝ) ≤ ((2 * m : ℕ) : ℝ)).trans hle
      obtain ⟨A, hBA, hAsub, hAl, hAu⟩ := exists_enlarged hn hBsub hBcard hgap hγ1 hα0
      have hcard_lb : m ^ 2 ≤ (A.image (fun a => 2 * a) - A).card := by
        let S : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc (1 : ℤ) m
        let g : ℤ × ℤ → ℤ := fun p => 2 * (p.1 * (m : ℤ)) - p.2
        have hsub : S.image g ⊆ A.image (fun a => 2 * a) - A := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, S, g] at hx
          rcases hx with ⟨⟨i, j⟩, ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, rfl⟩
          refine Finset.sub_mem_sub (Finset.mem_image_of_mem _ ?_) ?_
          · exact hBA (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)))
          · exact hBA (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hj1, hj2⟩))
        have hinj : Set.InjOn g (S : Set (ℤ × ℤ)) := by
          rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, S] at h1 h2
          simp only [g] at heq
          have hj : j1 = j2 := by
            have hd : (m : ℤ) ∣ j1 - j2 := ⟨2 * (i1 - i2), by linarith⟩
            rcases hd with ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            rw [hq0, mul_zero] at hq; linarith
          have hi : i1 = i2 := by nlinarith
          exact Prod.ext hi hj
        have hI : (Finset.Icc (1 : ℤ) m).card = m := by rw [Int.card_Icc]; omega
        have hScard : S.card = m ^ 2 := by simp [S, hI, sq]
        have hle := hScard.symm.trans_le ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub))
        have heq_set : (A.image (fun a => 2 * a) - A) = (A.image (fun a => 2 * a) - A) := rfl
        exact hle.trans (le_of_eq (by congr 1))
      have hup := hC n hn A hAsub hAl hAu
      have hlb : (m : ℝ) ^ 2 ≤ ((A.image (fun a => 2 * a) - A).card : ℝ) := by exact_mod_cast hcard_lb
      exact not_lt_of_ge (hlb.trans hup) hbad
    · intro hβ
      refine hmono_pb _ (min 1 (2 * γ)) β hβ ?_
      rcases le_total 1 (2 * γ) with hle | hle
      · rw [min_eq_left hle]
        refine ⟨4, fun n hn A hAs _ _ => ?_⟩
        have hsub : A.image (fun a => 2 * a) - A ⊆ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ)) := by
          intro x hx
          rcases Finset.mem_sub.mp hx with ⟨a2, ha2, b, hb, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨a, ha, rfl⟩
          have ha' := Finset.mem_Icc.mp (hAs ha)
          have hb' := Finset.mem_Icc.mp (hAs hb)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hc : (A.image (fun a => 2 * a) - A).card ≤ 4 * n :=
          (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
        calc ((A.image (fun a => 2 * a) - A).card : ℝ) ≤ (4 * n : ℝ) := by exact_mod_cast hc
          _ = 4 * (n : ℝ) ^ (1 : ℝ) := by simp
      · rw [min_eq_right hle]
        refine ⟨1, fun n hn A _ _ hAu => ?_⟩
        have hc : (A.image (fun a => 2 * a) - A).card ≤ A.card ^ 2 := by
          calc (A.image (fun a => 2 * a) - A).card
              ≤ (A.image (fun a => 2 * a)).card * A.card := card_sub_le_mul _ _
            _ ≤ A.card * A.card := Nat.mul_le_mul_right _ Finset.card_image_le
            _ = A.card ^ 2 := by ring
        have := (by exact_mod_cast hc : ((A.image (fun a => 2 * a) - A).card : ℝ) ≤ (A.card : ℝ) ^ 2).trans (hpow_card n A 2 hn hAu)
        simpa using this

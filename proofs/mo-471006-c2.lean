import OMAStatements.S_mo_471006_c2

-- Problem: Irreducible polynomials with roots in (0, K) and fixed absolute trace
-- Source: https://lefttosolve.com/p/mo-471006-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Polynomial OMA.S_mo_471006_c2

namespace OMA.Mo471006C2

/-- `f 0 = X - 2`, `f (r + 1) = (f r)^2 - 2`, so `f r (2 + 2 cos θ) = 2 cos (2^r θ)`. -/
private noncomputable def cheb : ℕ → ℤ[X]
  | 0 => X - 2
  | r + 1 => (cheb r) ^ 2 - 2

private lemma cheb_eval_cos (r : ℕ) (θ : ℝ) :
    ((cheb r).map (Int.castRingHom ℝ)).eval (2 + 2 * Real.cos θ) =
      2 * Real.cos ((2 : ℝ) ^ r * θ) := by
  induction r with
  | zero =>
    simp [cheb]
  | succ r ih =>
    rw [cheb, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_ofNat,
      eval_sub, eval_pow, eval_ofNat, ih]
    rw [show (2 : ℝ) ^ (r + 1) * θ = 2 * ((2 : ℝ) ^ r * θ) by rw [pow_succ]; ring,
      Real.cos_two_mul]
    ring

private lemma cheb_monic_deg (r : ℕ) : (cheb r).Monic ∧ (cheb r).natDegree = 2 ^ r := by
  induction r with
  | zero =>
    constructor
    · simp only [cheb]; exact monic_X_sub_C 2
    · simp only [cheb, show (2 : ℤ[X]) = C 2 by rfl, pow_zero]
      exact natDegree_X_sub_C 2
  | succ r ih =>
    rcases ih with ⟨hm, hd⟩
    have hpow_m : ((cheb r) ^ 2).Monic := hm.pow 2
    have hpow_d : ((cheb r) ^ 2).natDegree = 2 * 2 ^ r := by
      rw [hm.natDegree_pow, hd]
    have h2_d : (2 : ℤ[X]).natDegree = 0 := by
      rw [show (2 : ℤ[X]) = C 2 by rfl]; exact natDegree_C 2
    have hdeg_lt : (2 : ℤ[X]).degree < ((cheb r) ^ 2).degree := by
      rw [degree_eq_natDegree hpow_m.ne_zero, hpow_d]
      have h2 : (2 : ℤ[X]).degree ≤ 0 := by
        rw [show (2 : ℤ[X]) = C 2 by rfl]; exact degree_C_le
      calc (2 : ℤ[X]).degree ≤ 0 := h2
        _ < ((2 * 2 ^ r : ℕ) : WithBot ℕ) := by
            exact_mod_cast (by positivity : 0 < 2 * 2 ^ r)
    constructor
    · rw [cheb]; exact hpow_m.sub_of_left hdeg_lt
    · rw [cheb, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h2_d, hpow_d]; positivity),
        hpow_d, pow_succ, mul_comm]

private lemma cheb_monic (r : ℕ) : (cheb r).Monic := (cheb_monic_deg r).1

private lemma cheb_natDegree (r : ℕ) : (cheb r).natDegree = 2 ^ r := (cheb_monic_deg r).2

private lemma cheb_coeff_zero (r : ℕ) (hr : 1 ≤ r) : (cheb r).coeff 0 = 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r
    · rw [cheb, cheb, sq, coeff_sub, mul_coeff_zero,
        show (2 : ℤ[X]) = C 2 by rfl, coeff_sub, coeff_X_zero, coeff_C_zero]
      norm_num
    · have h0 : (cheb (r + 1)).coeff 0 = 2 := ih (by omega)
      rw [cheb, sq, coeff_sub, mul_coeff_zero, h0, show (2 : ℤ[X]) = C 2 by rfl, coeff_C_zero]
      norm_num

private lemma cheb_coeff_second (r : ℕ) : (cheb r).coeff (2 ^ r - 1) = -2 * (2 ^ r : ℤ) := by
  induction r with
  | zero =>
    simp [cheb]
  | succ r ih =>
    have hd : (cheb r).natDegree = 2 ^ r := cheb_natDegree r
    have hlc : (cheb r).coeff (2 ^ r) = 1 := by rw [← hd]; exact (cheb_monic r).leadingCoeff
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hidx : 2 ^ (r + 1) - 1 = 2 ^ r + (2 ^ r - 1) := by rw [pow_succ]; omega
    simp only [cheb, coeff_sub]
    have hc2 : (2 : ℤ[X]).coeff (2 ^ (r + 1) - 1) = 0 := by
      rw [show (2 : ℤ[X]) = C 2 by norm_num, coeff_C]
      have : 2 ^ (r + 1) - 1 ≠ 0 := by rw [pow_succ]; omega
      simp [this]
    rw [hc2, sub_zero, sq, coeff_mul, hidx]
    have honly :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 ^ r + (2 ^ r - 1)), (cheb r).coeff x.1 * (cheb r).coeff x.2 =
        (cheb r).coeff (2 ^ r) * (cheb r).coeff (2 ^ r - 1) +
        (cheb r).coeff (2 ^ r - 1) * (cheb r).coeff (2 ^ r) := by
      have hne : (2 ^ r, 2 ^ r - 1) ≠ (2 ^ r - 1, 2 ^ r) := by
        intro h; have := congrArg Prod.fst h; omega
      have hsub : ({(2 ^ r, 2 ^ r - 1), (2 ^ r - 1, 2 ^ r)} : Finset (ℕ × ℕ)) ⊆
          Finset.HasAntidiagonal.antidiagonal (2 ^ r + (2 ^ r - 1)) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> (simp only [Finset.HasAntidiagonal.mem_antidiagonal]; try omega)
      rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
      intro p hp hnot
      have hps : p.1 + p.2 = 2 ^ r + (2 ^ r - 1) := by simpa using hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases h1 : 2 ^ r < p.1
      · rw [coeff_eq_zero_of_natDegree_lt (hd.symm ▸ h1), zero_mul]
      · by_cases h2 : 2 ^ r < p.2
        · rw [show (cheb r).coeff p.2 = 0 from coeff_eq_zero_of_natDegree_lt (hd.symm ▸ h2),
            mul_zero]
        · exfalso
          have : p.1 = 2 ^ r ∨ p.1 = 2 ^ r - 1 := by omega
          rcases this with h1e | h1e
          · exact hnot.1 (Prod.ext h1e (by omega))
          · exact hnot.2 (Prod.ext h1e (by omega))
    rw [honly, hlc, ih, pow_succ]; ring

private lemma cheb_coeff_dvd_two (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : k < 2 ^ r) :
    (2 : ℤ) ∣ (cheb r).coeff k := by
  have hmod : ∀ s : ℕ, 1 ≤ s → (cheb s).map (Int.castRingHom (ZMod 2)) = X ^ (2 ^ s) := by
    intro s hs
    induction s with
    | zero => omega
    | succ s ih =>
      have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) by rfl]
        have : (2 : ZMod 2) = 0 := by decide
        rw [this, map_zero]
      rcases s with _ | s
      · rw [cheb, cheb, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_ofNat, h2, sub_zero, sub_zero]
        norm_num
      · rw [cheb, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_ofNat,
          ih (by omega), h2, sub_zero, ← pow_mul]
        rfl
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff k) (hmod r hr)
  simp only [coeff_map, coeff_X_pow, if_neg hk.ne] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc

private lemma cheb_irreducible (r : ℕ) (hr : 1 ≤ r) : Irreducible (cheb r) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hprime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  refine Polynomial.irreducible_of_eisenstein_criterion hprime ?_ ?_ ?_ ?_ ?_
  · change (cheb r).leadingCoeff ∉ P
    rw [(cheb_monic r).leadingCoeff]
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    omega
  · intro k hk
    rw [degree_eq_natDegree (cheb_monic r).ne_zero, cheb_natDegree] at hk
    rw [Ideal.mem_span_singleton]
    exact cheb_coeff_dvd_two r hr k (by exact_mod_cast hk)
  · rw [show (cheb r).degree = ((2 ^ r : ℕ) : WithBot ℕ) by
          rw [degree_eq_natDegree (cheb_monic r).ne_zero, cheb_natDegree]]
    exact_mod_cast (by positivity : 0 < 2 ^ r)
  · rw [cheb_coeff_zero r hr]
    change ¬ (2 : ℤ) ∈ P ^ 2
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    omega
  · exact (cheb_monic r).isPrimitive

private lemma cheb_mem_P (r : ℕ) (hr : 1 ≤ r) : cheb r ∈ P (4 : ℝ) (2 : ℝ) := by
  set d : ℕ := 2 ^ r
  have hd_pos : 0 < d := by positivity
  let pR : ℝ[X] := (cheb r).map (Int.castRingHom ℝ)
  have hpR_monic : pR.Monic := (cheb_monic r).map (Int.castRingHom ℝ)
  have hpR_deg : pR.natDegree = d := by
    rw [(cheb_monic r).natDegree_map (Int.castRingHom ℝ), cheb_natDegree]
  let rt : Fin d → ℝ := fun j => 2 + 2 * Real.cos (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi / (2 * d))
  have hθ_mem : ∀ j : Fin d,
      (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) ∈ Set.Ioo 0 Real.pi := by
    intro j
    have h1 : (0 : ℝ) < (2 * j.val + 1 : ℕ) := by positivity
    have h2 : ((2 * j.val + 1 : ℕ) : ℝ) < 2 * d := by
      have : 2 * j.val + 1 < 2 * d := by omega
      exact_mod_cast this
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
      nlinarith [Real.pi_pos]
  have hrt_range : ∀ j : Fin d, 0 < rt j ∧ rt j < 4 := by
    intro j
    have hθ := hθ_mem j
    have hlt1 : Real.cos (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      simpa using this
    have hgt1 : -1 < Real.cos (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) := by
      have := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
        (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ.2
      simpa using this
    exact ⟨by dsimp [rt]; linarith, by dsimp [rt]; linarith⟩
  have hrt_inj : Function.Injective rt := by
    intro j1 j2 heq
    have hc : Real.cos (((2 * j1.val + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) =
        Real.cos (((2 * j2.val + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) := by
      dsimp [rt] at heq; linarith
    have hθeq := Real.strictAntiOn_cos.injOn
      ⟨(hθ_mem j1).1.le, (hθ_mem j1).2.le⟩
      ⟨(hθ_mem j2).1.le, (hθ_mem j2).2.le⟩ hc
    have hden : (2 * (d : ℝ)) ≠ 0 := by positivity
    have hmul : ((2 * j1.val + 1 : ℕ) : ℝ) * Real.pi = ((2 * j2.val + 1 : ℕ) : ℝ) * Real.pi := by
      exact (div_left_inj' hden).mp hθeq
    have hnat : ((2 * j1.val + 1 : ℕ) : ℝ) = ((2 * j2.val + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ Real.pi_ne_zero hmul
    have hval : 2 * j1.val + 1 = 2 * j2.val + 1 := by exact_mod_cast hnat
    exact Fin.ext (by omega)
  have hrt_root : ∀ j : Fin d, pR.IsRoot (rt j) := by
    intro j
    change pR.eval (rt j) = 0
    rw [show pR = (cheb r).map (Int.castRingHom ℝ) from rfl, cheb_eval_cos]
    have harg : (2 : ℝ) ^ r * (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) =
        (j.val : ℝ) * Real.pi + Real.pi / 2 := by
      have hdR : (d : ℝ) = (2 : ℝ) ^ r := by simp [d]
      rw [← hdR]; push_cast; field_simp
    rw [harg, Real.cos_add_pi_div_two]
    simp [Real.sin_nat_mul_pi]
  let S : Finset ℝ := Finset.univ.image rt
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injective _ hrt_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S.val ≤ pR.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩
    exact (mem_roots hpR_monic.ne_zero).mpr (hrt_root j)
  have hroots_eq : pR.roots = S.val := by
    symm
    refine Multiset.eq_of_le_of_card_le hS_sub ?_
    calc pR.roots.card ≤ pR.natDegree := Polynomial.card_roots' pR
      _ = d := hpR_deg
      _ = S.val.card := hS_card.symm
  have hsplits : pR.Splits := by
    refine Polynomial.splits_iff_card_roots.mpr ?_
    rw [hroots_eq, Finset.card_val, hS_card, hpR_deg]
  have hprod_eq : pR = ∏ x ∈ S, (X - C x) := by
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpR_monic
      (by rw [hroots_eq, Finset.card_val, hS_card, hpR_deg])
    rw [hroots_eq] at this
    exact this.symm
  have hcoeff_prod : ∀ T : Finset ℝ, T.Nonempty →
      (∏ x ∈ T, (X - C x)).coeff (T.card - 1) = - ∑ x ∈ T, x := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact absurd rfl hT.ne_empty
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      have hdegT : (∏ x ∈ T, (X - C x)).natDegree = T.card := by
        simp [Polynomial.natDegree_prod_of_monic T (fun x => X - C x) (fun x _ => monic_X_sub_C x)]
      have hmonT : (∏ x ∈ T, (X - C x)).Monic :=
        Polynomial.monic_prod_of_monic T (fun x => X - C x) (fun x _ => monic_X_sub_C x)
      rcases T.eq_empty_or_nonempty with rfl | hne
      · simp
      · have hpos : 1 ≤ T.card := Finset.card_pos.mpr hne
        have hstep : (T.card - 1) + 1 = T.card := by omega
        rw [show T.card + 1 - 1 = (T.card - 1) + 1 by omega, sub_mul, coeff_sub,
          coeff_X_mul, coeff_C_mul, hstep]
        have hlcT : (∏ x ∈ T, (X - C x)).coeff T.card = 1 := by
          rw [← hdegT]; exact hmonT.leadingCoeff
        rw [ih hne, hlcT]; ring
  have hsum_eq : pR.roots.sum = (2 * d : ℝ) := by
    have hvieta : pR.coeff (d - 1) = - pR.roots.sum := by
      have hS_ne : S.Nonempty := ⟨rt ⟨0, hd_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have h1 : pR.coeff (S.card - 1) = - ∑ x ∈ S, x := by
        rw [hprod_eq]; exact hcoeff_prod S hS_ne
      rw [hS_card] at h1
      rw [hroots_eq]
      have : ∑ x ∈ S, x = S.val.sum := by
        change (S.val.map id).sum = S.val.sum
        rw [Multiset.map_id]
      rwa [this] at h1
    have hc : pR.coeff (d - 1) = -(2 * (d : ℝ)) := by
      simp only [pR, coeff_map, show d = 2 ^ r from rfl, cheb_coeff_second]
      simp [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
    linarith
  refine ⟨cheb_monic r, cheb_irreducible r hr, hsplits, ?_, ?_⟩
  · intro x hx
    rw [hroots_eq] at hx
    simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩
    exact hrt_range j
  · rw [hsum_eq, cheb_natDegree]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rw [show ((2 ^ r : ℕ) : ℝ) = (d : ℝ) from rfl]
    field_simp [hd_ne]

end OMA.Mo471006C2

open OMA.S_mo_471006_c2 OMA.Mo471006C2

theorem OMA.disproof : ¬ type_of% @OMA.S_mo_471006_c2.main := by
  intro h
  have hfin := h 4 2 (by norm_num) (by norm_num)
  have hinf : Set.Infinite (Set.range fun t : ℕ => cheb (t + 1)) := by
    refine Set.infinite_range_of_injective fun a b hab => ?_
    have hdeg := congrArg Polynomial.natDegree hab
    rw [cheb_natDegree, cheb_natDegree] at hdeg
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hdeg
    omega
  refine hinf (hfin.subset ?_)
  rintro _ ⟨t, rfl⟩
  exact cheb_mem_P (t + 1) (by omega)

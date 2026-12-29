import OMAStatements.S_mo_258258_c2

namespace OMA.P_mo_258258_c2

open scoped BigOperators
open Polynomial

/-- The falling factorial polynomial `x (x - 1) ⋯ (x - n + 1)` over `ℤ`. -/
noncomputable def ffPoly : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => ffPoly n * (X - C (n : ℤ))

private lemma ffPoly_monic (n : ℕ) : (ffPoly n).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih => exact ih.mul (monic_X_sub_C _)

private lemma ffPoly_natDegree (n : ℕ) : (ffPoly n).natDegree = n := by
  induction n with
  | zero => simp [ffPoly]
  | succ n ih =>
    rw [ffPoly, natDegree_mul (ffPoly_monic n).ne_zero (monic_X_sub_C _).ne_zero, ih,
      natDegree_X_sub_C]

private lemma ffPoly_eval_nat (m n : ℕ) :
    (ffPoly n).eval (m : ℤ) = (m.descFactorial n : ℤ) := by
  induction n with
  | zero => simp [ffPoly]
  | succ n ih =>
    rw [ffPoly, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ]
    by_cases h : n ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]
      simp

private lemma ffPoly_eval_choose (m n : ℕ) :
    (ffPoly n).eval (m : ℤ) = (n.factorial : ℤ) * (m.choose n : ℤ) := by
  rw [ffPoly_eval_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma ffPoly_eq_sum_stirlingFirst (n : ℕ) :
    ffPoly n = ∑ i ∈ Finset.range (n + 1),
      C ((-1 : ℤ) ^ (n + i) * (n.stirlingFirst i : ℤ)) * X ^ i := by
  induction n with
  | zero => simp [ffPoly]
  | succ n ih =>
    rw [ffPoly, ih, mul_sub, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ i ∈ Finset.range (n + 1),
        C ((-1 : ℤ) ^ (n + i) * (n.stirlingFirst i : ℤ)) * X ^ i * X =
        ∑ i ∈ Finset.range (n + 1),
        C ((-1 : ℤ) ^ (n + 1 + (i + 1)) * (n.stirlingFirst i : ℤ)) * X ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (-1 : ℤ) ^ (n + 1 + (i + 1)) = (-1 : ℤ) ^ (n + i) := by
        rw [show n + 1 + (i + 1) = (n + i) + 2 by omega, pow_add]; norm_num
      rw [hs, mul_assoc, pow_succ]
    have h2 : ∑ i ∈ Finset.range (n + 1),
        C ((-1 : ℤ) ^ (n + i) * (n.stirlingFirst i : ℤ)) * X ^ i * C (n : ℤ) =
        ∑ i ∈ Finset.range (n + 2),
        C ((-1 : ℤ) ^ (n + i) * (n.stirlingFirst i : ℤ) * (n : ℤ)) * X ^ i := by
      conv_rhs => rw [show n + 2 = (n + 1) + 1 by rfl, Finset.sum_range_succ]
      rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul]; ring
    rw [h1, h2]
    conv_rhs => rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 1; rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 2; rw [show n + 2 = (n + 1) + 1 by rfl, Finset.sum_range_succ']
    have h0 : (n.stirlingFirst 0 : ℤ) * (n : ℤ) = 0 := by
      cases n <;> simp
    have hterm0 : C ((-1 : ℤ) ^ (n + 0) * (n.stirlingFirst 0 : ℤ) * (n : ℤ)) * X ^ 0 = 0 := by
      rw [mul_assoc, h0, mul_zero, map_zero, zero_mul]
    rw [hterm0, add_zero, Nat.stirlingFirst_succ_zero]
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
    rw [show (∑ k ∈ Finset.range n,
          C ((-1 : ℤ) ^ (n + 1 + (k + 1 + 1)) * (n.stirlingFirst (k + 1) : ℤ)) * X ^ (k + 1 + 1)) +
          C ((-1 : ℤ) ^ (n + 1 + (0 + 1)) * (n.stirlingFirst 0 : ℤ)) * X ^ (0 + 1) =
        ∑ k ∈ Finset.range (n + 1),
          C ((-1 : ℤ) ^ (n + 1 + (k + 1)) * (n.stirlingFirst k : ℤ)) * X ^ (k + 1) by
          exact (Finset.sum_range_succ' (fun k =>
            C ((-1 : ℤ) ^ (n + 1 + (k + 1)) * (n.stirlingFirst k : ℤ)) * X ^ (k + 1)) n).symm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.stirlingFirst_succ_succ]
    have hs : (-1 : ℤ) ^ (n + (k + 1)) = -((-1 : ℤ) ^ (n + 1 + (k + 1))) := by
      rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 by omega, pow_succ]; ring
    rw [hs]
    push_cast
    rw [show -((-1 : ℤ) ^ (n + 1 + (k + 1))) * (n.stirlingFirst (k + 1) : ℤ) * (n : ℤ) =
        -((-1 : ℤ) ^ (n + 1 + (k + 1)) * ((n : ℤ) * (n.stirlingFirst (k + 1) : ℤ))) by ring]
    rw [map_neg, neg_mul, sub_neg_eq_add, ← add_mul, ← map_add]
    congr 2; ring

private lemma X_pow_eq_sum_stirlingSecond (n : ℕ) :
    (X : ℤ[X]) ^ n = ∑ i ∈ Finset.range (n + 1),
      C (n.stirlingSecond i : ℤ) * ffPoly i := by
  induction n with
  | zero => simp [ffPoly]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hstep : ∀ i : ℕ, ffPoly i * X = ffPoly (i + 1) + C (i : ℤ) * ffPoly i := by
      intro i; rw [ffPoly]; ring
    have h1 : ∑ i ∈ Finset.range (n + 1), C (n.stirlingSecond i : ℤ) * ffPoly i * X =
        (∑ i ∈ Finset.range (n + 1), C (n.stirlingSecond i : ℤ) * ffPoly (i + 1)) +
        ∑ i ∈ Finset.range (n + 1),
          C ((i : ℤ) * (n.stirlingSecond i : ℤ)) * ffPoly i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, hstep, mul_add, map_mul]; ring
    rw [h1]
    have h2 : ∑ i ∈ Finset.range (n + 1),
        C ((i : ℤ) * (n.stirlingSecond i : ℤ)) * ffPoly i =
        ∑ i ∈ Finset.range (n + 2),
        C ((i : ℤ) * (n.stirlingSecond i : ℤ)) * ffPoly i := by
      conv_rhs => rw [show n + 2 = (n + 1) + 1 by rfl, Finset.sum_range_succ]
      rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    rw [h2]
    conv_rhs => rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 2; rw [show n + 2 = (n + 1) + 1 by rfl, Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, map_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    rw [← add_mul, ← map_add]
    congr 2; ring

private lemma eq_zero_of_sum_ffPoly_eq_zero :
    ∀ (r : ℕ) (a : ℕ → ℤ),
      (∑ k ∈ Finset.range (r + 1), C (a k) * ffPoly k) = 0 →
      ∀ k ≤ r, a k = 0
  | 0, a, h, k, hk => by
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this
    have hc := congr_arg (fun p : ℤ[X] => p.coeff 0) h
    simpa [ffPoly] using hc
  | r + 1, a, h, k, hk => by
    have hr : a (r + 1) = 0 := by
      have hc := congr_arg (fun p : ℤ[X] => p.coeff (r + 1)) h
      rw [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_zero] at hc
      have hlow : ∑ i ∈ Finset.range (r + 1), (C (a i) * ffPoly i).coeff (r + 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        apply coeff_eq_zero_of_natDegree_lt
        have hlt : i < r + 1 := Finset.mem_range.mp hi
        exact lt_of_le_of_lt (by simpa [ffPoly_natDegree] using natDegree_C_mul_le (a i) (ffPoly i)) hlt
      rw [hlow, zero_add, coeff_C_mul] at hc
      have hlc : (ffPoly (r + 1)).coeff (r + 1) = 1 := by
        have h := (ffPoly_monic (r + 1)).leadingCoeff
        rwa [Polynomial.leadingCoeff, ffPoly_natDegree] at h
      rw [hlc, mul_one] at hc
      exact hc
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hr
    · have h' : (∑ i ∈ Finset.range (r + 1), C (a i) * ffPoly i) = 0 := by
        rw [Finset.sum_range_succ, hr, map_zero, zero_mul, add_zero] at h
        exact h
      exact eq_zero_of_sum_ffPoly_eq_zero r a h' k (Nat.lt_succ_iff.mp hlt)

private lemma stirling_orth (r k : ℕ) (hk : k ≤ r) :
    ∑ i ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * (i.stirlingSecond k : ℤ) =
    if r = k then 1 else 0 := by
  have hpoly : ∑ m ∈ Finset.range (r + 1),
      C ((∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * (i.stirlingSecond m : ℤ)) -
        if r = m then 1 else 0) * ffPoly m = 0 := by
    have hL : ∑ m ∈ Finset.range (r + 1),
        C (∑ i ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * (i.stirlingSecond m : ℤ)) * ffPoly m =
        ffPoly r := by
      conv_rhs => rw [ffPoly_eq_sum_stirlingFirst r]
      have hswap : ∑ m ∈ Finset.range (r + 1),
          C (∑ i ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * (i.stirlingSecond m : ℤ)) * ffPoly m =
          ∑ i ∈ Finset.range (r + 1),
            C ((-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ)) *
              ∑ m ∈ Finset.range (r + 1), C (i.stirlingSecond m : ℤ) * ffPoly m := by
        simp_rw [map_sum, Finset.sum_mul, map_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
      rw [hswap]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      congr 1
      rw [X_pow_eq_sum_stirlingSecond i]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi_le)) fun m _ hm => ?_
      have hlt : i < m := by
        have := mt Finset.mem_range.mpr hm
        omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
      simp
    have hR : ∑ m ∈ Finset.range (r + 1),
        C (if r = m then (1 : ℤ) else 0) * ffPoly m = ffPoly r := by
      simp [Finset.mem_range.mpr (Nat.lt_succ_self r)]
    have hsub : ∑ m ∈ Finset.range (r + 1),
        C ((∑ i ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * (i.stirlingSecond m : ℤ)) -
          if r = m then 1 else 0) * ffPoly m =
        (∑ m ∈ Finset.range (r + 1),
          C (∑ i ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * (i.stirlingSecond m : ℤ)) * ffPoly m) -
        ∑ m ∈ Finset.range (r + 1), C (if r = m then (1 : ℤ) else 0) * ffPoly m := by
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hL, hR, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sum_ffPoly_eq_zero r _ hpoly k hk)

private lemma stirling_inversion (f g : ℕ → ℤ)
    (hg : ∀ r, g r = ∑ i ∈ Finset.range (r + 1), (r.stirlingSecond i : ℤ) * f i) (r : ℕ) :
    f r = ∑ i ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * g i := by
  symm
  calc ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * g i
      = ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) *
          ∑ k ∈ Finset.range (r + 1), (i.stirlingSecond k : ℤ) * f k := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hg i]
        congr 1
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi_le)) fun k _ hk => ?_
        have hlt : i < k := by
          have := mt Finset.mem_range.mpr hk
          omega
        rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
        simp
    _ = ∑ k ∈ Finset.range (r + 1),
        (∑ i ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * (i.stirlingSecond k : ℤ)) * f k := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range (r + 1), (if r = k then (1 : ℤ) else 0) * f k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [stirling_orth r k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = f r := by
        simp [Finset.mem_range.mpr (Nat.lt_succ_self r)]

/-- Number of surjective functions from `Fin r` to `Fin i`. -/
private noncomputable def surjCount (r i : ℕ) : ℕ :=
  Fintype.card {f : Fin r → Fin i // Function.Surjective f}

private lemma surjCount_eq (r i : ℕ) :
    surjCount r i = i.factorial * r.stirlingSecond i := by
  induction r generalizing i with
  | zero =>
    cases i with
    | zero =>
      simp only [surjCount, Nat.factorial_zero, Nat.stirlingSecond_zero, mul_one]
      have : Unique {f : Fin 0 → Fin 0 // Function.Surjective f} :=
        { default := ⟨Fin.elim0, fun y => Fin.elim0 y⟩
          uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun x => Fin.elim0 x) }
      exact Fintype.card_unique
    | succ i =>
      simp only [surjCount, Nat.stirlingSecond_zero_succ, mul_zero]
      have : IsEmpty {f : Fin 0 → Fin (i + 1) // Function.Surjective f} :=
        ⟨fun ⟨_, hf⟩ => by obtain ⟨x, _⟩ := hf 0; exact Fin.elim0 x⟩
      exact Fintype.card_eq_zero
  | succ r ih =>
    cases i with
    | zero =>
      simp only [surjCount, Nat.stirlingSecond_succ_zero, mul_zero]
      have : IsEmpty {f : Fin (r + 1) → Fin 0 // Function.Surjective f} :=
        ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩
      exact Fintype.card_eq_zero
    | succ i =>
      let S := {f : Fin (r + 1) → Fin (i + 1) // Function.Surjective f}
      let A := Fin (i + 1) × {g : Fin r → Fin (i + 1) // Function.Surjective g}
      let B := Fin (i + 1) × {h : Fin r → Fin i // Function.Surjective h}
      let e : S ≃ A ⊕ B :=
        { toFun := fun ⟨f, hf⟩ =>
            if hsurj : Function.Surjective (f ∘ Fin.castSucc) then
              Sum.inl (f (Fin.last r), ⟨f ∘ Fin.castSucc, hsurj⟩)
            else
              let a := f (Fin.last r)
              have hne : ∀ j : Fin r, f j.castSucc ≠ a := by
                intro j hj
                apply hsurj
                intro y
                obtain ⟨x, hx⟩ := hf y
                refine Fin.lastCases (fun hx' => ⟨j, by simpa [hj] using hx'⟩)
                  (fun t ht => ⟨t, ht⟩) x hx
              let h : Fin r → Fin i := fun j =>
                Classical.choose (Fin.exists_succAbove_eq (hne j))
              have hspec : ∀ j : Fin r, a.succAbove (h j) = f j.castSucc := fun j =>
                Classical.choose_spec (Fin.exists_succAbove_eq (hne j))
              have hhsurj : Function.Surjective h := by
                intro z
                obtain ⟨x, hx⟩ := hf (a.succAbove z)
                refine Fin.lastCases ?_ (fun t => ?_) x hx
                · intro hlast
                  exact absurd hlast.symm (Fin.succAbove_ne a z)
                · intro ht
                  exact ⟨t, Fin.succAbove_right_injective (show a.succAbove (h t) = a.succAbove z by rw [hspec t, ht])⟩
              Sum.inr (a, ⟨h, hhsurj⟩)
          invFun := fun
            | Sum.inl (a, ⟨g, hg⟩) =>
              ⟨Fin.snoc g a, fun y => by
                obtain ⟨j, hj⟩ := hg y
                exact ⟨j.castSucc, by simp [Fin.snoc_castSucc, hj]⟩⟩
            | Sum.inr (a, ⟨h, hh⟩) =>
              ⟨Fin.snoc (fun j => a.succAbove (h j)) a, fun y => by
                by_cases hya : y = a
                · exact ⟨Fin.last r, by simp [hya]⟩
                · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hya
                  obtain ⟨j, hj⟩ := hh z
                  exact ⟨j.castSucc, by simp [Fin.snoc_castSucc, hj, hz]⟩⟩
          left_inv := fun ⟨f, hf⟩ => by
            dsimp only
            split_ifs with hsurj
            · apply Subtype.ext; ext x
              refine Fin.lastCases ?_ (fun j => ?_) x <;> simp
            · apply Subtype.ext; funext x
              refine Fin.lastCases ?_ (fun j => ?_) x
              · simp
              · simp only [Fin.snoc_castSucc]
                exact Classical.choose_spec (Fin.exists_succAbove_eq (by
                  intro hj
                  apply hsurj
                  intro y
                  obtain ⟨t, ht⟩ := hf y
                  refine Fin.lastCases (fun ht' => ⟨j, hj.trans ht'⟩)
                    (fun s hs => ⟨s, hs⟩) t ht))
          right_inv := fun x => by
            cases x with
            | inl p =>
              rcases p with ⟨a, ⟨g, hg⟩⟩
              have hcomp : (Fin.snoc g a ∘ Fin.castSucc) = g := by funext j; simp
              simp only [hcomp, hg, ↓reduceDIte, Fin.snoc_last]
            | inr p =>
              rcases p with ⟨a, ⟨h, hh⟩⟩
              have hcomp : (Fin.snoc (fun j => a.succAbove (h j)) a ∘ Fin.castSucc) =
                  fun j => a.succAbove (h j) := by funext j; simp
              have hnsurj : ¬ Function.Surjective (Fin.snoc (fun j => a.succAbove (h j)) a ∘ Fin.castSucc) := by
                rw [hcomp]
                intro hs
                obtain ⟨j, hj⟩ := hs a
                exact Fin.succAbove_ne a (h j) hj
              simp only [hnsurj, ↓reduceDIte, Fin.snoc_last]
              refine congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_))
              funext j
              apply Fin.succAbove_right_injective (p := a)
              change a.succAbove (Classical.choose _) = a.succAbove (h j)
              have hspec := Classical.choose_spec (Fin.exists_succAbove_eq (y := a)
                (x := (Fin.snoc (fun j => a.succAbove (h j)) a : Fin (r + 1) → Fin (i + 1)) j.castSucc)
                (by simp [Fin.snoc_castSucc]))
              exact hspec.trans (Fin.snoc_castSucc _ _ _) }
      change Fintype.card S = _
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin]
      change (i + 1) * surjCount r (i + 1) + (i + 1) * surjCount r i = _
      rw [ih (i + 1), ih i, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

private lemma card_colInj (r c : ℕ) :
    Fintype.card {M : Matrix (Fin r) (Fin c) (Fin 2) // Function.Injective M.col} =
      c.factorial * (2 ^ r).choose c := by
  let e : {M : Matrix (Fin r) (Fin c) (Fin 2) // Function.Injective M.col} ≃
      (Fin c ↪ (Fin r → Fin 2)) :=
    { toFun := fun ⟨M, hM⟩ => ⟨M.col, hM⟩
      invFun := fun f => ⟨fun i j => f j i, fun a b h => f.injective h⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose, Fintype.card_fin]

private lemma card_colInj_eq_sum (r c : ℕ) :
    Fintype.card {M : Matrix (Fin r) (Fin c) (Fin 2) // Function.Injective M.col} =
      ∑ i ∈ Finset.range (r + 1), r.stirlingSecond i * OMA.S_mo_258258_c2.count i c := by
  classical
  let P (i : ℕ) :=
    {M : Matrix (Fin r) (Fin c) (Fin 2) //
      Function.Injective M.col ∧ (Finset.image M.row Finset.univ).card = i}
  have hpart :
      Fintype.card {M : Matrix (Fin r) (Fin c) (Fin 2) // Function.Injective M.col} =
        ∑ i ∈ Finset.range (r + 1), Fintype.card (P i) := by
    let e : {M : Matrix (Fin r) (Fin c) (Fin 2) // Function.Injective M.col} ≃
        Σ i : Fin (r + 1), P i.1 :=
      { toFun := fun ⟨M, hM⟩ =>
          ⟨⟨(Finset.image M.row Finset.univ).card,
            Nat.lt_succ_of_le (le_trans Finset.card_image_le (by simp))⟩, ⟨M, hM, rfl⟩⟩
        invFun := fun ⟨_, ⟨M, hM, _⟩⟩ => ⟨M, hM⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨k, hk⟩, ⟨M, hM, hcard⟩⟩ => by
          dsimp only at hcard
          exact Sigma.ext (Fin.ext hcard) (by
            have hk' : k = (Finset.image M.row Finset.univ).card := hcard.symm
            subst hk'; rfl) }
    rw [Fintype.card_congr e, Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun i => Fintype.card (P i))]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcount : OMA.S_mo_258258_c2.count i c =
      Fintype.card {N : Matrix (Fin i) (Fin c) (Fin 2) //
        Function.Injective N.row ∧ Function.Injective N.col} := by
    simp [OMA.S_mo_258258_c2.count, Nat.card_eq_fintype_card]
  rw [hcount]
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos i)
  let LHS := Σ p : P i, (Fin i ≃ ↥(Finset.image p.1.row Finset.univ))
  let RHS := {f : Fin r → Fin i // Function.Surjective f} ×
    {N : Matrix (Fin i) (Fin c) (Fin 2) //
      Function.Injective N.row ∧ Function.Injective N.col}
  let bij : LHS ≃ RHS :=
    { toFun := fun ⟨⟨M, hMcol, _⟩, e⟩ =>
        let N : Matrix (Fin i) (Fin c) (Fin 2) := fun x b => (e x).1 b
        let f : Fin r → Fin i := fun a =>
          e.symm ⟨M.row a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
        have hNrow : Function.Injective N.row := fun x y h =>
          e.injective (Subtype.ext h)
        have hNcol : Function.Injective N.col := fun b₁ b₂ h =>
          hMcol <| funext fun a => by
            have := congr_fun h (f a)
            have he : (e (f a)).1 = M.row a := congr_arg Subtype.val (e.apply_symm_apply _)
            change (e (f a)).1 b₁ = (e (f a)).1 b₂ at this
            rw [he] at this
            exact this
        have hf : Function.Surjective f := fun x => by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (e x).2
          exact ⟨a, by simp [f, show (⟨M.row a, _⟩ : ↥(Finset.image M.row Finset.univ)) = e x from
            Subtype.ext ha]⟩
        (⟨f, hf⟩, ⟨N, hNrow, hNcol⟩)
      invFun := fun (⟨f, hf⟩, ⟨N, hNrow, hNcol⟩) =>
        let M : Matrix (Fin r) (Fin c) (Fin 2) := fun a b => N (f a) b
        have hMcol : Function.Injective M.col := fun b₁ b₂ h =>
          hNcol <| funext fun x => by
            obtain ⟨a, rfl⟩ := hf x
            exact congr_fun h a
        have himg : Finset.image M.row Finset.univ = Finset.image N.row Finset.univ := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩; exact ⟨f a, rfl⟩
          · rintro ⟨x, rfl⟩; obtain ⟨a, rfl⟩ := hf x; exact ⟨a, rfl⟩
        have hcard : (Finset.image M.row Finset.univ).card = i := by
          rw [himg, Finset.card_image_of_injective _ hNrow, Finset.card_fin]
        let e : Fin i ≃ ↥(Finset.image M.row Finset.univ) :=
          { toFun := fun x => ⟨N.row x, himg.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
            invFun := fun ⟨v, hv⟩ => Classical.choose (Finset.mem_image.mp (himg ▸ hv))
            left_inv := fun x => hNrow (Classical.choose_spec (Finset.mem_image.mp
              (himg ▸ (himg.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))))).2
            right_inv := fun ⟨v, hv⟩ => Subtype.ext (Classical.choose_spec
              (Finset.mem_image.mp (himg ▸ hv))).2 }
        ⟨⟨M, hMcol, hcard⟩, e⟩
      left_inv := fun ⟨⟨M, hMcol, hcard⟩, e⟩ => by
        dsimp only
        have hM : (fun a b => (e (e.symm ⟨M.row a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)).1 b) = M := by
          funext a b
          exact congr_fun (congr_arg Subtype.val
            (e.apply_symm_apply ⟨M.row a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)) b
        have hheq : ∀ (p q : P i) (h : p.1 = q.1)
            (e1 : Fin i ≃ ↥(Finset.image p.1.row Finset.univ))
            (e2 : Fin i ≃ ↥(Finset.image q.1.row Finset.univ)),
            (∀ x, (e1 x).1 = (e2 x).1) → (⟨p, e1⟩ : LHS) = ⟨q, e2⟩ := by
          rintro ⟨p, hp⟩ ⟨q, hq⟩ h e1 e2 he
          dsimp only at h
          subst h
          exact congrArg (fun e' => (⟨⟨p, hp⟩, e'⟩ : LHS))
            (Equiv.ext fun x => Subtype.ext (he x))
        exact hheq _ _ hM _ _ fun _ => rfl
      right_inv := fun (⟨f, hf⟩, ⟨N, hNrow, hNcol⟩) => by
        dsimp only
        apply Prod.ext
        · apply Subtype.ext; funext a
          apply hNrow
          exact (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem N.row (Finset.mem_univ (f a))))).2
        · apply Subtype.ext; rfl }
  have hLHS : Fintype.card LHS = i.factorial * Fintype.card (P i) := by
    rw [Fintype.card_sigma]
    have hfib : ∀ p : P i, Fintype.card (Fin i ≃ ↥(Finset.image p.1.row Finset.univ)) = i.factorial := by
      intro p
      have e0 : ↥(Finset.image p.1.row Finset.univ) ≃ Fin i :=
        Finset.equivFinOfCardEq p.2.2
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin i)) e0), Fintype.card_perm,
        Fintype.card_fin]
    have hsum : ∑ p : P i, Fintype.card (Fin i ≃ ↥(Finset.image p.1.row Finset.univ)) =
        ∑ _p : P i, i.factorial := Finset.sum_congr rfl fun p _ => hfib p
    change ∑ p : P i, Fintype.card (Fin i ≃ ↥(Finset.image p.1.row Finset.univ)) = _
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hRHS : Fintype.card RHS = i.factorial * (r.stirlingSecond i *
      Fintype.card {N : Matrix (Fin i) (Fin c) (Fin 2) //
        Function.Injective N.row ∧ Function.Injective N.col}) := by
    rw [Fintype.card_prod]
    change surjCount r i * _ = _
    rw [surjCount_eq, mul_assoc]
  rw [← hLHS, ← hRHS]
  exact Fintype.card_congr bij

private lemma main_proof : ∀ r c : ℕ,
    (OMA.S_mo_258258_c2.count r c : ℤ) = (c.factorial : ℤ) * ∑ i ∈ Finset.range (r + 1),
        (-1) ^ (r + i) * (r.stirlingFirst i : ℤ) * ((2 ^ i).choose c : ℤ) ∧
    (OMA.S_mo_258258_c2.count r c : ℤ) = ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (c + 1),
        ((-1) ^ (r + i) * (r.stirlingFirst i : ℤ)) *
          ((-1) ^ (c + j) * (c.stirlingFirst j : ℤ)) * 2 ^ (i * j) := by
  intro r c
  have h1 : (OMA.S_mo_258258_c2.count r c : ℤ) =
      (c.factorial : ℤ) * ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * ((2 ^ i).choose c : ℤ) := by
    have hinv := stirling_inversion
      (fun i => (OMA.S_mo_258258_c2.count i c : ℤ))
      (fun n => (c.factorial : ℤ) * ((2 ^ n).choose c : ℤ))
      (fun n => by
        have hnat : c.factorial * (2 ^ n).choose c =
            ∑ i ∈ Finset.range (n + 1), n.stirlingSecond i * OMA.S_mo_258258_c2.count i c := by
          rw [← card_colInj n c, card_colInj_eq_sum n c]
        exact_mod_cast hnat)
      r
    rw [hinv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨h1, ?_⟩
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hff : (c.factorial : ℤ) * ((2 ^ i).choose c : ℤ) =
      ∑ j ∈ Finset.range (c + 1),
        (-1 : ℤ) ^ (c + j) * (c.stirlingFirst j : ℤ) * (2 : ℤ) ^ (i * j) := by
    have he := ffPoly_eval_choose (2 ^ i) c
    rw [ffPoly_eq_sum_stirlingFirst c, eval_finsetSum] at he
    rw [← he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  calc (c.factorial : ℤ) * ((-1) ^ (r + i) * (r.stirlingFirst i : ℤ) * ((2 ^ i).choose c : ℤ))
      = ((-1) ^ (r + i) * (r.stirlingFirst i : ℤ)) * ((c.factorial : ℤ) * ((2 ^ i).choose c : ℤ)) := by ring
    _ = ((-1) ^ (r + i) * (r.stirlingFirst i : ℤ)) *
        ∑ j ∈ Finset.range (c + 1),
          (-1 : ℤ) ^ (c + j) * (c.stirlingFirst j : ℤ) * (2 : ℤ) ^ (i * j) := by rw [hff]
    _ = ∑ j ∈ Finset.range (c + 1),
        (-1) ^ (r + i) * (r.stirlingFirst i : ℤ) *
          ((-1) ^ (c + j) * (c.stirlingFirst j : ℤ)) * 2 ^ (i * j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

end OMA.P_mo_258258_c2

theorem OMA.solution : type_of% @OMA.S_mo_258258_c2.main :=
  OMA.P_mo_258258_c2.main_proof

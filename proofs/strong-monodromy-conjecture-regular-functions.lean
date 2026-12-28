import OMAStatements.S_strong_monodromy_conjecture_regular_functions

-- Problem: Strong monodromy conjecture for monomial regular functions
-- Source: https://lefttosolve.com/p/strong-monodromy-conjecture-regular-functions
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Polynomial OMA.S_strong_monodromy_conjecture_regular_functions

namespace OMA.StrongMonodromy

private noncomputable def countFinsupp {d : ℕ} (w : List (Fin d)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => w.count i)

@[simp]
private lemma countFinsupp_apply {d : ℕ} (w : List (Fin d)) (i : Fin d) :
    countFinsupp w i = w.count i := rfl

private lemma countFinsupp_nil {d : ℕ} : countFinsupp ([] : List (Fin d)) = 0 := by
  ext i; simp

private lemma countFinsupp_cons {d : ℕ} (i : Fin d) (w : List (Fin d)) :
    countFinsupp (i :: w) = Finsupp.single i 1 + countFinsupp w := by
  ext j
  simp only [countFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply, List.count_cons]
  by_cases h : i = j
  · subst h; simp [add_comm]
  · simp [h]

private lemma descFactorial_cast_eq_prod (a k : ℕ) :
    (a.descFactorial k : ℂ) = ∏ j ∈ Finset.range k, ((a : ℂ) - (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases h : k ≤ a
    · rw [mul_comm]; congr 1; simp [Nat.cast_sub h]
    · have hlt : a < k := lt_of_not_ge h
      have h0 : a.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      rw [← ih, h0, Nat.cast_zero, mul_zero, zero_mul]

private lemma pderiv_monomial_one {d : ℕ} (i : Fin d) (α : Fin d →₀ ℕ) :
    MvPowerSeries.pderiv ℂ i (MvPowerSeries.monomial α (1 : ℂ)) =
      (α i : ℂ) • MvPowerSeries.monomial (α - Finsupp.single i 1) (1 : ℂ) := by
  ext β
  rw [MvPowerSeries.coeff_pderiv, map_smul, smul_eq_mul, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial]
  by_cases h0 : α i = 0
  · simp only [h0, Nat.cast_zero, zero_mul, mul_eq_zero, ite_eq_right_iff, one_ne_zero]
    left
    intro heq
    have := congrArg (fun f => f i) heq
    simp [h0] at this
  · have hpos : 0 < α i := Nat.pos_of_ne_zero h0
    have hiff : β + Finsupp.single i 1 = α ↔ β = α - Finsupp.single i 1 := by
      constructor
      · intro h; ext j
        have := congrArg (fun f => f j) h
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
        omega
      · intro h; ext j
        have := congrArg (fun f => f j) h
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
        by_cases hj : i = j
        · subst hj; simp at this ⊢; omega
        · simp [hj] at this ⊢; exact this
    by_cases hb : β = α - Finsupp.single i 1
    · rw [if_pos (hiff.mpr hb), if_pos hb]
      have hbi : β i + 1 = α i := by
        have := congrArg (fun f => f i) (hiff.mpr hb)
        simp at this; exact this
      simp only [mul_one, one_mul]
      rw [← hbi]; push_cast; ring
    · rw [if_neg (mt hiff.mp hb), if_neg hb, mul_zero, zero_mul]

private lemma partials_monomial_one {d : ℕ} (w : List (Fin d)) (α : Fin d →₀ ℕ) :
    partials w (MvPowerSeries.monomial α (1 : ℂ)) =
      (∏ i : Fin d, ((α i).descFactorial (w.count i) : ℂ)) •
        MvPowerSeries.monomial (α - countFinsupp w) (1 : ℂ) := by
  induction w with
  | nil => simp [partials, countFinsupp_nil]
  | cons i w ih =>
    have hsub : α - countFinsupp w - Finsupp.single i 1 = α - (Finsupp.single i 1 + countFinsupp w) := by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    have hsmul : ∀ (c : ℂ) (g : MvPowerSeries (Fin d) ℂ),
        MvPowerSeries.pderiv ℂ i (c • g) = c • MvPowerSeries.pderiv ℂ i g := by
      intro c g
      rw [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
        smul_eq_mul, ← Algebra.smul_def]
    rw [partials, ih, hsmul, pderiv_monomial_one, smul_smul, hsub, countFinsupp_cons]
    congr 1
    have hprod :
        ∏ j : Fin d, ((α j).descFactorial ((i :: w).count j) : ℂ) =
        ((α i - w.count i : ℕ) : ℂ) * ∏ j : Fin d, ((α j).descFactorial (w.count j) : ℂ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => ((α j).descFactorial (w.count j) : ℂ))
            (Finset.mem_univ i)]
      have hrest :
          ∏ j ∈ Finset.univ.erase i, ((α j).descFactorial ((i :: w).count j) : ℂ) =
          ∏ j ∈ Finset.univ.erase i, ((α j).descFactorial (w.count j) : ℂ) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hne]
      rw [hrest, List.count_cons_self, Nat.descFactorial_succ, Nat.cast_mul]
      ring
    rw [hprod]
    simp only [Finsupp.tsub_apply, countFinsupp_apply]
    ring

private lemma mv_monomial_pow {d : ℕ} (m : Fin d →₀ ℕ) (k : ℕ) :
    (MvPowerSeries.monomial m (1 : ℂ)) ^ k = MvPowerSeries.monomial (k • m) (1 : ℂ) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, one_mul, add_smul, one_smul]

private lemma eval_descPoly {d : ℕ} (m ν : Fin d →₀ ℕ) (k : ℕ) :
    (∏ i : Fin d, ∏ j ∈ Finset.range (ν i),
      ((m i : ℂ[X]) * (X + 1) - (j : ℂ[X]))).eval (k : ℂ) =
    ∏ i : Fin d, (((k + 1) * m i).descFactorial (ν i) : ℂ) := by
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_prod]
  rw [descFactorial_cast_eq_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [eval_sub, eval_mul, eval_natCast, eval_add, eval_X, eval_one]
  push_cast; ring

private lemma coeff_mul_monomial_exact {d : ℕ} (a : MvPowerSeries (Fin d) ℂ) (α β : Fin d →₀ ℕ) :
    MvPowerSeries.coeff β (a * MvPowerSeries.monomial α (1 : ℂ)) =
      if α ≤ β then MvPowerSeries.coeff (β - α) a else 0 := by
  rw [mul_comm, MvPowerSeries.coeff_monomial_mul]
  split_ifs <;> simp

end OMA.StrongMonodromy

open OMA.StrongMonodromy

theorem OMA.solution : type_of% @OMA.S_strong_monodromy_conjecture_regular_functions.main := by
  intro n m hm
  set b₀ : ℂ[X] := ∏ i : Fin (n + 1), ∏ j ∈ Finset.range (m i),
    ((m i : ℂ[X]) * (X + 1) - (j : ℂ[X]))
  set b : ℂ[X] := normalize b₀
  have hfac_ne : ∀ i : Fin (n + 1), ∀ j : ℕ,
      ((m i : ℂ[X]) * (X + 1) - (j : ℂ[X])) ≠ 0 := by
    intro i j hz
    have hc := congrArg (fun p : ℂ[X] => p.coeff 1) hz
    rw [mul_add, mul_one] at hc
    simp only [coeff_sub, coeff_natCast_mul, coeff_add, coeff_X_one, coeff_zero,
      coeff_natCast_ite] at hc
    have hmi : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    exact hmi (by simpa using hc)
  have hb₀_ne : b₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => hfac_ne i j
  have hmonic : b.Monic := Polynomial.monic_normalize hb₀_ne
  have hbern : ∀ q : ℂ[X], BernsteinEq m q ↔ b ∣ q := by
    intro q
    constructor
    · rintro ⟨r, c, a, w, heq⟩
      let ν : Fin r → (Fin (n + 1) →₀ ℕ) := fun j => countFinsupp (w j)
      let P : Fin r → ℂ[X] := fun j =>
        ∏ i : Fin (n + 1), ∏ t ∈ Finset.range (ν j i),
          ((m i : ℂ[X]) * (X + 1) - (t : ℂ[X]))
      let good : Finset (Fin r) := Finset.univ.filter fun j => ∀ i, m i ≤ ν j i
      let R : ℂ[X] := ∑ j ∈ good,
        C (MvPowerSeries.coeff (ν j - m) (a j)) * c j * P j
      have hb₀_dvd_R : b₀ ∣ R := by
        refine Finset.dvd_sum fun j hj => ?_
        have hle : ∀ i, m i ≤ ν j i := (Finset.mem_filter.mp hj).2
        have hdvd : b₀ ∣ P j :=
          Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono (hle i))
        exact dvd_mul_of_dvd_right hdvd _
      set K : ℕ := ∑ j : Fin r, ∑ i : Fin (n + 1), ν j i
      have heval_eq : ∀ k : ℕ, K ≤ k → q.eval (k : ℂ) = R.eval (k : ℂ) := by
        intro k hk
        have hcoeff := congrArg (MvPowerSeries.coeff (k • m)) (heq k)
        simp only [mv_monomial_pow, map_smul, smul_eq_mul, MvPowerSeries.coeff_monomial,
          if_true, mul_one, map_sum] at hcoeff
        rw [hcoeff, eval_finsetSum]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ good)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hle : ∀ i, m i ≤ ν j i := (Finset.mem_filter.mp hj).2
          have hν_le_km : ∀ i, ν j i ≤ (k + 1) * m i := by
            intro i
            have h1 : ν j i ≤ K :=
              (Finset.single_le_sum (f := fun i' => ν j i') (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ i)).trans
                (Finset.single_le_sum (f := fun j' => ∑ i', ν j' i') (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ j))
            have h2 : 1 ≤ m i := hm i
            nlinarith
          have hα_le : (k + 1) • m - ν j ≤ k • m := by
            intro i
            simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, add_mul, one_mul]
            have := hle i
            have := hν_le_km i
            omega
          have hdiff : k • m - ((k + 1) • m - ν j) = ν j - m := by
            ext i
            simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
            have h1 := hle i
            have h2 := hν_le_km i
            have h3 : (k + 1) * m i = k * m i + m i := by ring
            omega
          rw [partials_monomial_one]
          change _ = _ * (MvPowerSeries.coeff (k • m))
            (a j * ((∏ i, (((k + 1) * m i).descFactorial (ν j i) : ℂ)) •
              MvPowerSeries.monomial ((k + 1) • m - ν j) 1))
          rw [mul_smul_comm, map_smul, smul_eq_mul, coeff_mul_monomial_exact, if_pos hα_le, hdiff,
            eval_mul, eval_mul, eval_C, show (P j).eval (k : ℂ) = _ from eval_descPoly m (ν j) k]
          ring
        · intro j _ hjnot
          simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hjnot
          obtain ⟨i, hi⟩ := hjnot
          have hnotle : ¬ (k + 1) • m - ν j ≤ k • m := by
            intro hall
            have h1 := hall i
            simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, add_mul, one_mul] at h1
            omega
          rw [partials_monomial_one]
          change _ * (MvPowerSeries.coeff (k • m))
            (a j * ((∏ i, (((k + 1) * m i).descFactorial (ν j i) : ℂ)) •
              MvPowerSeries.monomial ((k + 1) • m - ν j) 1)) = 0
          rw [mul_smul_comm, map_smul, smul_eq_mul, coeff_mul_monomial_exact, if_neg hnotle,
            mul_zero, mul_zero]
      have hqR : q = R := by
        have hzero : q - R = 0 := by
          by_contra hne
          have hinf : Set.Infinite {z : ℂ | (q - R).IsRoot z} := by
            have hinj : Function.Injective (fun t : ℕ => ((K + t : ℕ) : ℂ)) := by
              intro a b hab
              have hnat : K + a = K + b := Nat.cast_injective hab
              omega
            refine (Set.infinite_range_of_injective hinj).mono ?_
            rintro _ ⟨t, rfl⟩
            change (q - R).eval ((K + t : ℕ) : ℂ) = 0
            rw [eval_sub, sub_eq_zero]
            exact heval_eq (K + t) (Nat.le_add_right K t)
          exact hinf (Polynomial.finite_setOfPred_isRoot hne)
        exact sub_eq_zero.mp hzero
      rw [hqR]
      exact (associated_normalize b₀).dvd_iff_dvd_left.mp hb₀_dvd_R
    · intro hdvd
      have hdvd0 : b₀ ∣ q := (associated_normalize b₀).dvd_iff_dvd_left.mpr hdvd
      obtain ⟨u, rfl⟩ := hdvd0
      let w0 : List (Fin (n + 1)) :=
        (List.finRange (n + 1)).flatMap fun i => List.replicate (m i) i
      have hcount : ∀ i : Fin (n + 1), w0.count i = m i := by
        intro i
        simp only [w0, List.count_flatMap]
        have hmap :
            ((List.finRange (n + 1)).map (List.count i ∘ fun j => List.replicate (m j) j)).sum =
            ∑ j : Fin (n + 1), (List.replicate (m j) j).count i := by
          rw [← Fin.sum_univ_def]
          rfl
        rw [hmap, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [List.count_replicate, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hcount_eq : countFinsupp w0 = m := by
        ext i; simp [hcount i]
      refine ⟨1, fun _ => u, fun _ => 1, fun _ => w0, fun k => ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, mv_monomial_pow,
        partials_monomial_one, hcount_eq]
      have hsub : (k + 1) • m - m = k • m := by
        ext i; simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, add_mul, one_mul]; omega
      rw [hsub]
      have hev : b₀.eval (k : ℂ) = ∏ i : Fin (n + 1), (((k + 1) * m i).descFactorial (m i) : ℂ) := by
        simpa [b₀] using eval_descPoly m m k
      have hdesc : ∀ i : Fin (n + 1), w0.count i = m i := hcount
      simp_rw [hdesc]
      rw [eval_mul, mul_comm (b₀.eval _), mul_smul, hev]
      simp [smul_smul]
  set D : ℂ[X] := ∏ i : Fin (n + 1), ((m i : ℂ[X]) * X + 1)
  have hD_ne : D ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ hz => ?_
    have hc := congrArg (fun p : ℂ[X] => p.coeff 1) hz
    simp only [coeff_add, coeff_natCast_mul, coeff_X_one, coeff_one, coeff_zero] at hc
    exact (Nat.cast_ne_zero.mpr (hm i).ne' : (m i : ℂ) ≠ 0) (by simpa using hc)
  have hdenom_dvd_D : (topZeta m).denom ∣ D := by
    have hD_alg_ne : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hD_ne
    have hmul : algebraMap ℂ[X] (RatFunc ℂ) ((topZeta m).num * D) =
        algebraMap ℂ[X] (RatFunc ℂ) (topZeta m).denom := by
      have htz : topZeta m = 1 / algebraMap ℂ[X] (RatFunc ℂ) D := rfl
      have hnd := RatFunc.num_div_denom (topZeta m)
      have hden_ne : algebraMap ℂ[X] (RatFunc ℂ) (topZeta m).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero _)
      rw [map_mul, ← htz] at *
      have heq : algebraMap ℂ[X] (RatFunc ℂ) (topZeta m).num /
            algebraMap ℂ[X] (RatFunc ℂ) (topZeta m).denom =
          1 / algebraMap ℂ[X] (RatFunc ℂ) D := by
        rw [hnd]; simp only [topZeta, D]
      field_simp [hden_ne, hD_alg_ne] at heq
      simpa [mul_comm] using heq
    have hpoly : (topZeta m).num * D = (topZeta m).denom :=
      IsFractionRing.injective ℂ[X] (RatFunc ℂ) hmul
    have hdvd_mul : (topZeta m).denom ∣ (topZeta m).num * D := ⟨1, by rw [hpoly, mul_one]⟩
    exact (RatFunc.isCoprime_num_denom (topZeta m)).symm.dvd_of_dvd_mul_left hdvd_mul
  have hD_dvd_b0 : D ∣ b₀ := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    have hmem : m i - 1 ∈ Finset.range (m i) := Finset.mem_range.mpr (by have := hm i; omega)
    have hfac : (m i : ℂ[X]) * (X + 1) - ((m i - 1 : ℕ) : ℂ[X]) = (m i : ℂ[X]) * X + 1 := by
      have hmi : (m i : ℂ[X]) = ((m i - 1 : ℕ) : ℂ[X]) + 1 := by
        have : m i = (m i - 1) + 1 := by have := hm i; omega
        exact_mod_cast this
      calc (m i : ℂ[X]) * (X + 1) - ((m i - 1 : ℕ) : ℂ[X])
          = (m i : ℂ[X]) * X + ((m i : ℂ[X]) - ((m i - 1 : ℕ) : ℂ[X])) := by ring
        _ = (m i : ℂ[X]) * X + 1 := by rw [hmi]; ring
    rw [← hfac]
    exact Finset.dvd_prod_of_mem _ hmem
  have hdenom_dvd_b : (topZeta m).denom ∣ b :=
    hdenom_dvd_D.trans (hD_dvd_b0.trans (associated_normalize b₀).dvd)
  refine ⟨hmonic, hbern, hdenom_dvd_b, fun s hs => ?_⟩
  exact Polynomial.IsRoot.dvd hs hdenom_dvd_b

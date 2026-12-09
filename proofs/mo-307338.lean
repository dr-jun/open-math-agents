import OMAStatements.S_mo_307338

open Finset OMA.S_mo_307338

private theorem sum_lower {D : ℕ} (hD : 0 < D) (u : Fin D → ℝ)
    (hu : ∀ i, 0 < u i) (prod : ∏ i, u i = 1) :
    (D : ℝ) ≤ ∑ i, u i := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have h := Real.geom_mean_le_arith_mean (univ : Finset (Fin D)) (fun _ => 1) u
    (by simp) (by simpa using hD') (fun i _ => (hu i).le)
  simpa [prod, le_div_iff₀ hD'] using h

private theorem normalize_area {D : ℕ} (a : Fin D → ℝ) (ha : ∀ i, 0 < a i)
    (r : ℝ) (hr : 0 < r) (hv : ∏ i, a i = r ^ D) :
    areaSq a = (r ^ D / r)^2 * ∑ i, (r / a i)^2 := by
  unfold areaSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := Finset.prod_erase_mul (Finset.univ : Finset (Fin D)) a (Finset.mem_univ i)
  rw [hv] at hi
  have heq : (∏ j ∈ Finset.univ.erase i, a j) = r ^ D / a i :=
    (eq_div_iff (ha i).ne').mpr hi
  rw [heq]
  field_simp

private theorem optimal {D : ℕ} (hD : 0 < D) (a : Fin D → ℝ) (ha : ∀ i, 0 < a i)
    (r : ℝ) (hr : 0 < r) (hv : ∏ i, a i = r ^ D) :
    areaSq (fun _ : Fin D => r) ≤ areaSq a ∧
    (areaSq (fun _ : Fin D => r) = areaSq a ↔ ∀ i, a i = r) := by
  let u (i : Fin D) := r / a i
  have hu i : 0 < u i := div_pos hr (ha i)
  have hprod : ∏ i, u i = 1 := by simp [u, Finset.prod_div_distrib, hv, hr.ne']
  have mean := sum_lower hD u hu hprod
  have delta : ∑ i, (u i - 1)^2 = (∑ i, (u i)^2) - 2 * (∑ i, u i) + D := by
    simp_rw [sub_sq]; simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have nonneg : 0 ≤ ∑ i, (u i - 1)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have low : (D : ℝ) ≤ ∑ i, (u i)^2 := by linarith
  have kpos : 0 < (r ^ D / r)^2 := by positivity
  have baseArea := normalize_area (D := D) (fun _ => r) (fun _ => hr) r hr (by simp)
  simp [hr.ne'] at baseArea
  rw [baseArea, normalize_area a ha r hr hv]
  change _ ≤ _ * (∑ i, (u i)^2) ∧ (_ = _ * (∑ i, (u i)^2) ↔ _)
  constructor
  · exact mul_le_mul_of_nonneg_left low kpos.le
  constructor
  · intro eq i
    have sumEq := mul_left_cancel₀ kpos.ne' eq
    have zero : ∑ j, (u j - 1)^2 = 0 := by linarith
    have single := Finset.single_le_sum (f := fun j => (u j - 1)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have ui : u i = 1 := by nlinarith [sq_nonneg (u i - 1)]
    have := (div_eq_iff (ha i).ne').mp ui
    linarith
  · intro eq
    simp [u, eq, hr.ne']

theorem OMA.solution : type_of% @OMA.S_mo_307338.main := by
  intro n a ha r hr _ hv
  have top (x : Fin (n+2) → ℝ) : clipped n a 1 x ↔ base n x := by
    refine ⟨fun h => h.1, fun h => ⟨h, by norm_num, by norm_num, ?_⟩⟩
    have hsum : 0 ≤ ∑ i, x i / a i.castSucc :=
      Finset.sum_nonneg fun i _ => div_nonneg (h.1 i).1 (ha _).1.le
    have hlast : 1 ≤ 1 / a (Fin.last (n+2)) := by
      apply (le_div_iff₀ (ha _).1).mpr
      simpa using (ha (Fin.last (n+2))).2.le
    linarith
  refine ⟨fun x => by simp [clipped], top, ?_, (top _).mpr ?_,
    optimal (by omega) a (fun i => (ha i).1) r hr hv⟩
  · simp [clipped]
  · simp [base]; norm_num

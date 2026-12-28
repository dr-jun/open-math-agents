import OMAStatements.S_mo_403875

-- Problem: Regular diagonal cut fiber of SU(m+1) commuting pairs is an m-torus
-- Source: https://lefttosolve.com/p/mo-403875
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Matrix
open OMA.S_mo_403875

namespace OMA.Mo403875

private lemma eq_diagonal_of_commute_diag {n : ℕ} {d : Fin n → ℂ} (hd : Function.Injective d)
    {M : Matrix (Fin n) (Fin n) ℂ} (hcomm : Commute (diagonal d) M) :
    M = diagonal (fun i => M i i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp only [diagonal_apply_ne _ h]
    have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hcomm
    simp only [mul_diagonal, diagonal_mul] at hij
    have : (d i - d j) * M i j = 0 := by linear_combination hij
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (fun heq => h (hd heq)))

private lemma diag_mem_SU_iff {n : ℕ} (c : Fin n → ℂ) :
    diagonal c ∈ specialUnitaryGroup (Fin n) ℂ ↔
      (∀ i, ‖c i‖ = 1) ∧ ∏ i, c i = 1 := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · rintro ⟨hunit, hdet⟩
    rw [det_diagonal] at hdet
    refine ⟨fun i => ?_, hdet⟩
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hunit
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, one_apply_eq, Pi.star_apply] at h
    have hsq : (‖c i‖ : ℂ) ^ 2 = 1 := by
      rw [← Complex.conj_mul']
      simpa [mul_comm] using h
    have hsqR : ‖c i‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg (c i)]
  · rintro ⟨hnorm, hdet⟩
    refine ⟨?_, by rwa [det_diagonal]⟩
    ext i j
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, one_apply_eq, Pi.star_apply]
      have hsq : (‖c i‖ : ℂ) ^ 2 = 1 := by rw [hnorm i]; norm_num
      rw [← Complex.conj_mul'] at hsq
      simpa [mul_comm] using hsq
    · simp [diagonal_apply_ne _ h, one_apply_ne h]

private abbrev Torus (m : ℕ) := Fin m → Circle

private noncomputable def extendLast {m : ℕ} (u : Torus m) : Fin (m + 1) → ℂ :=
  Fin.snoc (fun i => (u i : ℂ)) (∏ i : Fin m, (u i : ℂ))⁻¹

private lemma extendLast_continuous {m : ℕ} : Continuous (@extendLast m) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [extendLast, Fin.snoc_last]
    refine Continuous.inv₀ (continuous_finsetProd _ fun j _ =>
      continuous_subtype_val.comp (continuous_apply j)) fun u => ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ => Circle.coe_ne_zero (u j)
  · intro j
    simp only [extendLast, Fin.snoc_castSucc]
    exact continuous_subtype_val.comp (continuous_apply j)

private lemma extendLast_mem_SU {m : ℕ} (u : Torus m) :
    diagonal (extendLast u) ∈ specialUnitaryGroup (Fin (m + 1)) ℂ := by
  rw [diag_mem_SU_iff]
  constructor
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [extendLast, Fin.snoc_last, norm_inv, norm_prod]
      have h1 : ∏ j : Fin m, ‖(u j : ℂ)‖ = 1 :=
        Finset.prod_eq_one fun j _ => Circle.norm_coe (u j)
      simp [h1]
    · intro j
      simp [extendLast, Fin.snoc_castSucc, Circle.norm_coe]
  · rw [Fin.prod_univ_castSucc]
    simp only [extendLast, Fin.snoc_castSucc, Fin.snoc_last]
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => Circle.coe_ne_zero (u j))

private noncomputable def toFiber {m : ℕ} (d : Fin (m + 1) → ℂ)
    (hdSU : diagonal d ∈ specialUnitaryGroup (Fin (m + 1)) ℂ)
    (u : Torus m) : ↥(cutFiber d) :=
  ⟨Quot.mk simultaneous ⟨(diagonal d, diagonal (extendLast u)),
    hdSU, extendLast_mem_SU u,
    by simp [Commute, SemiconjBy, diagonal_mul_diagonal, mul_comm],
    trace_diagonal d⟩,
   ⟨_, rfl, rfl⟩⟩

private lemma toFiber_continuous {m : ℕ} (d : Fin (m + 1) → ℂ)
    (hdSU : diagonal d ∈ specialUnitaryGroup (Fin (m + 1)) ℂ) :
    Continuous (toFiber d hdSU) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
  refine continuous_const.prodMk ?_
  refine continuous_matrix fun i j => ?_
  by_cases h : i = j
  · subst h
    simp only [diagonal_apply_eq]
    exact (continuous_apply i).comp extendLast_continuous
  · simpa [diagonal_apply_ne _ h] using continuous_const

private lemma simultaneous_diag_eq {n : ℕ} {t : ℂ} {d : Fin n → ℂ} (hd : Function.Injective d)
    {a b : TraceLevel n t} (hsim : Relation.EqvGen simultaneous a b) :
    (a.val.1 = diagonal d ∧ b.val.1 = diagonal d) → a.val.2 = b.val.2 := by
  have htrans : ∀ x y : TraceLevel n t, Relation.EqvGen simultaneous x y →
      ∃ U ∈ specialUnitaryGroup (Fin n) ℂ, U * x.val.1 = y.val.1 * U ∧ U * x.val.2 = y.val.2 * U := by
    intro x y h
    induction h with
    | rel u v huv => exact huv
    | refl u => exact ⟨1, one_mem _, by simp, by simp⟩
    | symm u v _ ih =>
      obtain ⟨U, hU, h1, h2⟩ := ih
      have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp hU).1
      have hU2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hU).1
      have hUstar : Uᴴ ∈ specialUnitaryGroup (Fin n) ℂ := by
        rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
        refine ⟨by simp [star_eq_conjTranspose, conjTranspose_conjTranspose, hU1], ?_⟩
        rw [det_conjTranspose, (mem_specialUnitaryGroup_iff.mp hU).2, star_one]
      refine ⟨Uᴴ, hUstar, ?_, ?_⟩
      · calc Uᴴ * v.val.1 = Uᴴ * (v.val.1 * (U * Uᴴ)) := by rw [hU2, mul_one]
          _ = Uᴴ * ((v.val.1 * U) * Uᴴ) := by rw [mul_assoc]
          _ = Uᴴ * ((U * u.val.1) * Uᴴ) := by rw [← h1]
          _ = (Uᴴ * U) * u.val.1 * Uᴴ := by simp [mul_assoc]
          _ = u.val.1 * Uᴴ := by rw [hU1, one_mul]
      · calc Uᴴ * v.val.2 = Uᴴ * (v.val.2 * (U * Uᴴ)) := by rw [hU2, mul_one]
          _ = Uᴴ * ((v.val.2 * U) * Uᴴ) := by rw [mul_assoc]
          _ = Uᴴ * ((U * u.val.2) * Uᴴ) := by rw [← h2]
          _ = (Uᴴ * U) * u.val.2 * Uᴴ := by simp [mul_assoc]
          _ = u.val.2 * Uᴴ := by rw [hU1, one_mul]
    | trans u v w _ _ ih1 ih2 =>
      obtain ⟨U, hU, h1, h2⟩ := ih1
      obtain ⟨V, hV, g1, g2⟩ := ih2
      refine ⟨V * U, mul_mem hV hU, ?_, ?_⟩
      · calc V * U * u.val.1 = V * (U * u.val.1) := by rw [mul_assoc]
          _ = V * (v.val.1 * U) := by rw [h1]
          _ = (V * v.val.1) * U := by rw [mul_assoc]
          _ = (w.val.1 * V) * U := by rw [g1]
          _ = w.val.1 * (V * U) := by rw [mul_assoc]
      · calc V * U * u.val.2 = V * (U * u.val.2) := by rw [mul_assoc]
          _ = V * (v.val.2 * U) := by rw [h2]
          _ = (V * v.val.2) * U := by rw [mul_assoc]
          _ = (w.val.2 * V) * U := by rw [g2]
          _ = w.val.2 * (V * U) := by rw [mul_assoc]
  rintro ⟨ha1, hb1⟩
  obtain ⟨U, hU, h1, h2⟩ := htrans a b hsim
  rw [ha1, hb1] at h1
  have hU_diag : U = diagonal (fun i => U i i) := eq_diagonal_of_commute_diag hd h1.symm
  have ha2_diag : a.val.2 = diagonal (fun i => a.val.2 i i) :=
    eq_diagonal_of_commute_diag hd (by simpa [ha1] using a.prop.2.2.1)
  have hb2_diag : b.val.2 = diagonal (fun i => b.val.2 i i) :=
    eq_diagonal_of_commute_diag hd (by simpa [hb1] using b.prop.2.2.1)
  rw [ha2_diag, hb2_diag]
  have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp hU).1)
  have hUnorm : ∀ i, U i i ≠ 0 := by
    intro i hi
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hUinv
    rw [hU_diag] at this
    simp [diagonal_conjTranspose, hi] at this
  ext i j
  by_cases hij : i = j
  · subst hij
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) h2
    rw [hU_diag, ha2_diag, hb2_diag] at this
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at this
    exact mul_left_cancel₀ (hUnorm i) (by simpa [mul_comm] using this)
  · simp [diagonal_apply_ne _ hij]

private lemma toFiber_bijective {m : ℕ} (d : Fin (m + 1) → ℂ)
    (hd : Function.Injective d) (hdSU : diagonal d ∈ specialUnitaryGroup (Fin (m + 1)) ℂ) :
    Function.Bijective (toFiber d hdSU) := by
  constructor
  · intro u₁ u₂ heq
    have hq := congrArg Subtype.val heq
    have hsim := Quot.eq.mp hq
    have hmat := simultaneous_diag_eq hd hsim ⟨rfl, rfl⟩
    funext i
    apply Subtype.ext
    have := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ =>
      M (Fin.castSucc i) (Fin.castSucc i)) hmat
    simpa [extendLast, Fin.snoc_castSucc] using this
  · intro x
    obtain ⟨p, hp1, hpx⟩ := x.prop
    have hcomm : Commute (diagonal d) p.val.2 := by simpa [hp1] using p.prop.2.2.1
    have hdiag := eq_diagonal_of_commute_diag hd hcomm
    have hSU : diagonal (fun j => p.val.2 j j) ∈ specialUnitaryGroup (Fin (m + 1)) ℂ := by
      rw [← hdiag]; exact p.prop.2.1
    obtain ⟨hnorm, hprod⟩ := (diag_mem_SU_iff _).mp hSU
    let u : Torus m := fun i =>
      ⟨p.val.2 (Fin.castSucc i) (Fin.castSucc i), mem_sphere_zero_iff_norm.mpr (hnorm _)⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    rw [← hpx]
    dsimp [toFiber]
    congr 1
    apply Subtype.ext
    apply Prod.ext hp1.symm
    rw [hdiag]
    apply congrArg diagonal
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [extendLast, Fin.snoc_last, u]
      rw [Fin.prod_univ_castSucc] at hprod
      exact (eq_inv_of_mul_eq_one_right hprod).symm
    · intro i; simp [extendLast, Fin.snoc_castSucc, u]

private noncomputable def lagrangeProj {m : ℕ} (d : Fin (m + 1) → ℂ)
    (i : Fin (m + 1)) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  ((Finset.univ.erase i).toList.map
    (fun j => (d i - d j)⁻¹ • (A - d j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)))).prod

private lemma lagrangeProj_continuous {m : ℕ} (d : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    Continuous (lagrangeProj d i) := by
  unfold lagrangeProj
  have hlist : ∀ l : List (Fin (m + 1)),
      Continuous (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ =>
        (l.map fun j => (d i - d j)⁻¹ • (A - d j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))).prod) := by
    intro l
    induction l with
    | nil => simpa using continuous_const
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfac : Continuous (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ =>
          (d i - d j)⁻¹ • (A - d j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))) :=
        (continuous_id.sub continuous_const).const_smul (d i - d j)⁻¹
      exact hfac.mul ih
  exact hlist _

private lemma lagrangeProj_intertwine {m : ℕ} (d : Fin (m + 1) → ℂ) (i : Fin (m + 1))
    {U A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (h : U * A = A' * U) :
    U * lagrangeProj d i A = lagrangeProj d i A' * U := by
  unfold lagrangeProj
  have hlist : ∀ l : List (Fin (m + 1)),
      U * (l.map fun j => (d i - d j)⁻¹ • (A - d j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))).prod =
      (l.map fun j => (d i - d j)⁻¹ • (A' - d j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))).prod * U := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      have hf : U * ((d i - d j)⁻¹ • (A - d j • 1)) =
          ((d i - d j)⁻¹ • (A' - d j • 1)) * U := by
        simp [mul_sub, sub_mul, h]
      calc U * ((d i - d j)⁻¹ • (A - d j • 1) * _)
          = (U * ((d i - d j)⁻¹ • (A - d j • 1))) * _ := (mul_assoc _ _ _).symm
        _ = ((d i - d j)⁻¹ • (A' - d j • 1) * U) * _ := by rw [hf]
        _ = (d i - d j)⁻¹ • (A' - d j • 1) * (U * _) := mul_assoc _ _ _
        _ = (d i - d j)⁻¹ • (A' - d j • 1) * (_ * U) := by rw [ih]
        _ = _ := (mul_assoc _ _ _).symm
  exact hlist _

private lemma lagrangeProj_diagonal {m : ℕ} {d : Fin (m + 1) → ℂ} (hd : Function.Injective d)
    (i : Fin (m + 1)) :
    lagrangeProj d i (diagonal d) = diagonal (fun k => if k = i then (1 : ℂ) else 0) := by
  unfold lagrangeProj
  have hlist : ∀ l : List (Fin (m + 1)),
      (l.map fun j => (d i - d j)⁻¹ • (diagonal d - d j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))).prod =
      diagonal (fun k => (l.map fun j => (d i - d j)⁻¹ * (d k - d j)).prod) := by
    intro l
    induction l with
    | nil => simp [diagonal_one]
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hfac : (d i - d j)⁻¹ • (diagonal d - d j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) =
          diagonal (fun k => (d i - d j)⁻¹ * (d k - d j)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [diagonal_apply_eq]
        · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
      rw [hfac, diagonal_mul_diagonal]
  rw [hlist]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hji : j ≠ k := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun h => hji (hd h.symm)))
  · rw [if_neg hki]
    refine List.prod_eq_zero (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩), ?_⟩)
    simp

private noncomputable def fiberHomeomorph {m : ℕ} (d : Fin (m + 1) → ℂ)
    (hd : Function.Injective d) (hdSU : diagonal d ∈ specialUnitaryGroup (Fin (m + 1)) ℂ) :
    ↥(cutFiber d) ≃ₜ Torus m := by
  let e : Torus m ≃ ↥(cutFiber d) := Equiv.ofBijective (toFiber d hdSU) (toFiber_bijective d hd hdSU)
  let raw : TraceLevel (m + 1) (∑ i, d i) → (Fin m → ℂ) :=
    fun p i => (lagrangeProj d (Fin.castSucc i) p.val.1 * p.val.2).trace
  have hraw_cont : Continuous raw :=
    continuous_pi fun i =>
      Continuous.matrix_trace
        (((lagrangeProj_continuous d (Fin.castSucc i)).comp (continuous_fst.comp continuous_subtype_val)).mul
          (continuous_snd.comp continuous_subtype_val))
  have hraw_inv : ∀ p q : TraceLevel (m + 1) (∑ i, d i), simultaneous p q → raw p = raw q := by
    rintro p q ⟨U, hU, hU1, hU2⟩
    funext i
    dsimp [raw]
    have hU1' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hU).1
    have hU2' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp hU).1
    calc (lagrangeProj d (Fin.castSucc i) p.val.1 * p.val.2).trace
        = (lagrangeProj d (Fin.castSucc i) p.val.1 * p.val.2 * (Uᴴ * U)).trace := by rw [hU2', mul_one]
      _ = ((lagrangeProj d (Fin.castSucc i) p.val.1 * p.val.2 * Uᴴ) * U).trace := by simp [mul_assoc]
      _ = (U * (lagrangeProj d (Fin.castSucc i) p.val.1 * p.val.2 * Uᴴ)).trace := trace_mul_comm _ _
      _ = ((U * lagrangeProj d (Fin.castSucc i) p.val.1) * (p.val.2 * Uᴴ)).trace := by simp [mul_assoc]
      _ = (lagrangeProj d (Fin.castSucc i) q.val.1 * (U * p.val.2 * Uᴴ)).trace := by
          rw [lagrangeProj_intertwine d (Fin.castSucc i) hU1]; simp [mul_assoc]
      _ = (lagrangeProj d (Fin.castSucc i) q.val.1 * q.val.2).trace := by
          rw [hU2, mul_assoc q.val.2 U Uᴴ, hU1', mul_one]
  let Φ : Quot (simultaneous (n := m + 1) (t := ∑ i, d i)) → (Fin m → ℂ) := Quot.lift raw hraw_inv
  have hΦ_cont : Continuous Φ := continuous_quot_lift hraw_inv hraw_cont
  have hinv_eq : ∀ (x : ↥(cutFiber d)) (i : Fin m), ((e.symm x i : Circle) : ℂ) = Φ x.val i := by
    intro x i
    obtain ⟨u, hu⟩ : ∃ u, e u = x := ⟨e.symm x, e.apply_symm_apply x⟩
    have : e.symm x = u := by rw [← hu, e.symm_apply_apply]
    rw [this, ← hu]
    dsimp [e, toFiber, Φ, raw]
    rw [lagrangeProj_diagonal hd (Fin.castSucc i), diagonal_mul_diagonal, trace_diagonal]
    simp [extendLast, Fin.snoc_castSucc]
  have hinv_cont : Continuous e.symm := by
    refine continuous_pi fun i => ?_
    have hcont_c : Continuous (fun x : ↥(cutFiber d) => ((e.symm x i : Circle) : ℂ)) := by
      have heq : (fun x : ↥(cutFiber d) => ((e.symm x i : Circle) : ℂ)) =
          fun x => Φ x.val i := funext fun x => hinv_eq x i
      rw [heq]
      exact (continuous_apply i).comp (hΦ_cont.comp continuous_subtype_val)
    exact Continuous.subtype_mk hcont_c _
  exact ⟨e.symm, hinv_cont, toFiber_continuous d hdSU⟩

private lemma no_circle_injection_torus {m : ℕ} (hm : 2 ≤ m)
    (f : Torus m → Circle) (hf : Continuous f) (hinj : Function.Injective f) : False := by
  let emb : Circle → Torus m := fun z i => if i.val = 1 then z else if i.val = 0 then -1 else 1
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun i => ?_
    dsimp only [emb]
    split_ifs
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have h := congrFun hab ⟨1, by omega⟩
    simpa [emb] using h
  let p0 : Torus m := fun _ => 1
  have hmiss : ∀ z : Circle, emb z ≠ p0 := by
    intro z hz
    have h0 := congrFun hz ⟨0, by omega⟩
    have h0' : (-1 : ℂ) = 1 := by
      have := congrArg (fun c : Circle => (c : ℂ)) h0
      simpa [emb, p0] using this
    norm_num at h0'
  -- Map emb z ↦ (f (emb z) * (f p0)⁻¹) ∈ Circle \ {1}, then stereographic projection to ℝ!
  let rot : Circle → ℂ := fun z => ((f (emb z) * (f p0)⁻¹ : Circle) : ℂ)
  have hrot_ne : ∀ z : Circle, rot z ≠ 1 := by
    intro z hz
    have h1 : f (emb z) * (f p0)⁻¹ = 1 := Subtype.ext hz
    have h2 : f (emb z) = f p0 := mul_inv_eq_one.mp h1
    exact hmiss z (hinj h2)
  have hrot_re_ne : ∀ z : Circle, (rot z).re ≠ 1 := by
    intro z hre
    have hnorm : (rot z).re ^ 2 + (rot z).im ^ 2 = 1 := by
      have h := Circle.norm_coe (f (emb z) * (f p0)⁻¹)
      have hsq : ‖rot z‖ ^ 2 = 1 := by rw [show ‖rot z‖ = 1 from h]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith
    have him : (rot z).im = 0 := by nlinarith
    exact hrot_ne z (Complex.ext hre him)
  let ψ : Circle → ℝ := fun z => (rot z).im / (1 - (rot z).re)
  have hrot_cont : Continuous rot :=
    continuous_subtype_val.comp ((hf.comp hemb_cont).mul continuous_const)
  have hψ_cont : Continuous ψ :=
    (Complex.continuous_im.comp hrot_cont).div
      (continuous_const.sub (Complex.continuous_re.comp hrot_cont))
      (fun z => sub_ne_zero.mpr (hrot_re_ne z).symm)
  have hψ_inj : Function.Injective ψ := by
    intro z₁ z₂ heq
    have hn1 : (rot z₁).re ^ 2 + (rot z₁).im ^ 2 = 1 := by
      have hsq : ‖rot z₁‖ ^ 2 = 1 := by rw [show ‖rot z₁‖ = 1 from Circle.norm_coe _]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
    have hn2 : (rot z₂).re ^ 2 + (rot z₂).im ^ 2 = 1 := by
      have hsq : ‖rot z₂‖ ^ 2 = 1 := by rw [show ‖rot z₂‖ = 1 from Circle.norm_coe _]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
    have hd1 : 1 - (rot z₁).re ≠ 0 := sub_ne_zero.mpr (hrot_re_ne z₁).symm
    have hd2 : 1 - (rot z₂).re ≠ 0 := sub_ne_zero.mpr (hrot_re_ne z₂).symm
    set t := ψ z₁
    have ht1 : (rot z₁).im = t * (1 - (rot z₁).re) := by
      dsimp [t, ψ]; field_simp [hd1]
    have ht2 : (rot z₂).im = t * (1 - (rot z₂).re) := by
      rw [heq]; dsimp [ψ]; field_simp [hd2]
    have hre1 : (rot z₁).re = (t ^ 2 - 1) / (t ^ 2 + 1) := by
      have hpos : (t ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      have hsub : (1 - (rot z₁).re) * ((t ^ 2 + 1) * (1 - (rot z₁).re) - 2) = 0 := by
        rw [ht1] at hn1; linear_combination hn1
      have hfac := (mul_eq_zero.mp hsub).resolve_left hd1
      field_simp [hpos]; linarith
    have hre2 : (rot z₂).re = (t ^ 2 - 1) / (t ^ 2 + 1) := by
      have hpos : (t ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      have hsub : (1 - (rot z₂).re) * ((t ^ 2 + 1) * (1 - (rot z₂).re) - 2) = 0 := by
        rw [ht2] at hn2; linear_combination hn2
      have hfac := (mul_eq_zero.mp hsub).resolve_left hd2
      field_simp [hpos]; linarith
    have hreq : rot z₁ = rot z₂ := Complex.ext (hre1.trans hre2.symm) (by rw [ht1, ht2, hre1, hre2])
    have hceq : f (emb z₁) * (f p0)⁻¹ = f (emb z₂) * (f p0)⁻¹ := Subtype.ext hreq
    exact hemb_inj (hinj (mul_right_cancel hceq))
  -- Two arcs in Circle from 1 to -1, disjoint on (0, 1), both hit mid = (ψ 1 + ψ (-1)) / 2!
  let γ₁ : ℝ → Circle := fun t => Circle.exp (Real.pi * t)
  let γ₂ : ℝ → Circle := fun t => Circle.exp (-Real.pi * t)
  have hγ₁_cont : Continuous (fun t => ψ (γ₁ t)) :=
    hψ_cont.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hγ₂_cont : Continuous (fun t => ψ (γ₂ t)) :=
    hψ_cont.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hγ₁_0 : γ₁ 0 = 1 := by simp [γ₁]
  have hγ₂_0 : γ₂ 0 = 1 := by simp [γ₂]
  have hγ₁_1 : γ₁ 1 = -1 := by
    apply Subtype.ext; simp [γ₁, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hγ₂_1 : γ₂ 1 = -1 := by
    apply Subtype.ext; simp [γ₂, Circle.coe_exp, neg_mul, Complex.exp_pi_mul_I]
  have hne : ψ 1 ≠ ψ (-1) := fun h => by
    have h1 := congrArg (fun c : Circle => (c : ℂ)) (hψ_inj h)
    norm_num at h1
  let mid := (ψ 1 + ψ (-1)) / 2
  have hmid_def : mid = (ψ 1 + ψ (-1)) / 2 := rfl
  have hmid₁ : ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ψ (γ₁ t₁) = mid := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact intermediate_value_Icc zero_le_one hγ₁_cont.continuousOn
        ⟨by rw [hγ₁_0]; linarith, by rw [hγ₁_1]; linarith⟩
    · exact intermediate_value_Icc' zero_le_one hγ₁_cont.continuousOn
        ⟨by rw [hγ₁_1]; linarith, by rw [hγ₁_0]; linarith⟩
  have hmid₂ : ∃ t₂ ∈ Set.Icc (0 : ℝ) 1, ψ (γ₂ t₂) = mid := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact intermediate_value_Icc zero_le_one hγ₂_cont.continuousOn
        ⟨by rw [hγ₂_0]; linarith, by rw [hγ₂_1]; linarith⟩
    · exact intermediate_value_Icc' zero_le_one hγ₂_cont.continuousOn
        ⟨by rw [hγ₂_1]; linarith, by rw [hγ₂_0]; linarith⟩
  obtain ⟨t₁, ht₁, heq₁⟩ := hmid₁
  obtain ⟨t₂, ht₂, heq₂⟩ := hmid₂
  have hmid_ne_0 : mid ≠ ψ 1 := by dsimp [mid]; intro h; apply hne; linarith
  have hmid_ne_1 : mid ≠ ψ (-1) := by dsimp [mid]; intro h; apply hne; linarith
  have ht₁_open : 0 < t₁ ∧ t₁ < 1 := by
    refine ⟨lt_of_le_of_ne ht₁.1 fun h => hmid_ne_0 (by rw [← heq₁, ← h, hγ₁_0]),
            lt_of_le_of_ne ht₁.2 fun h => hmid_ne_1 (by rw [← heq₁, h, hγ₁_1])⟩
  have ht₂_open : 0 < t₂ ∧ t₂ < 1 := by
    refine ⟨lt_of_le_of_ne ht₂.1 fun h => hmid_ne_0 (by rw [← heq₂, ← h, hγ₂_0]),
            lt_of_le_of_ne ht₂.2 fun h => hmid_ne_1 (by rw [← heq₂, h, hγ₂_1])⟩
  have hγeq : γ₁ t₁ = γ₂ t₂ := hψ_inj (heq₁.trans heq₂.symm)
  have him := congrArg (fun c : Circle => (c : ℂ).im) hγeq
  simp only [γ₁, γ₂, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, neg_mul, Real.sin_neg] at him
  have hs1 : 0 < Real.sin (Real.pi * t₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (Real.pi * t₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

end OMA.Mo403875

open OMA.S_mo_403875 OMA.Mo403875

theorem OMA.solution : type_of% @OMA.S_mo_403875.main := by
  intro m d hd hdSU
  let H := fiberHomeomorph d hd hdSU
  refine ⟨⟨H⟩, fun hm f hf hinj => ?_⟩
  exact no_circle_injection_torus hm (f ∘ H.symm) (hf.comp H.symm.continuous)
    (hinj.comp H.symm.injective)

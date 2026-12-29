import OMAStatements.S_mo_327692

namespace OMA.P_mo_327692

open OMA.S_mo_327692 PowerSeries

private def cElem (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  (Finset.univ.filter fun w : Fin N → Fin 2 => (List.ofFn fun i => gen (w i)).prod = g).card

private lemma gen_mul_gen (i j : Fin 2) :
    gen i * gen j =
      if i = j then DihedralGroup.r 0
      else if i = 0 then DihedralGroup.r 1 else DihedralGroup.r 2 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma ofFn_two_cons {α : Type*} {n : ℕ} (f : Fin (n + 2) → α) :
    List.ofFn f = f 0 :: f 1 :: List.ofFn (fun i : Fin n => f i.succ.succ) := by
  rw [List.ofFn_succ, List.ofFn_succ]; rfl

private lemma cElem_odd (k : ℕ) :
    cElem (2 * k + 1) (DihedralGroup.r 0) = 0 := by
  have hparity : ∀ (n : ℕ) (w : Fin n → Fin 2),
      ∃ t : ZMod 3, (List.ofFn fun i => gen (w i)).prod =
        if Even n then DihedralGroup.r t else DihedralGroup.sr t := by
    intro n
    induction n with
    | zero => intro w; exact ⟨0, by simp⟩
    | succ m ih =>
      intro w
      obtain ⟨t, ht⟩ := ih (fun i => w i.succ)
      rw [List.ofFn_succ, List.prod_cons, ht]
      by_cases hm : Even m
      · have ho : ¬ Even (m + 1) := by intro h; exact (Nat.even_add_one.mp h) hm
        simp only [hm, ho, ite_true, ite_false]
        exact ⟨((w 0 : ℕ) : ZMod 3) + t, by simp [gen]⟩
      · have he : Even (m + 1) := Nat.even_add_one.mpr hm
        simp only [hm, he, ite_true, ite_false]
        exact ⟨t - ((w 0 : ℕ) : ZMod 3), by simp [gen]⟩
  rw [cElem, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _
  obtain ⟨t, ht⟩ := hparity (2 * k + 1) w
  have hno : ¬ Even (2 * k + 1) := by intro h; obtain ⟨m, hm⟩ := h; omega
  simp only [hno, ite_false] at ht
  rw [ht]; intro he; cases he

private lemma even_parity : ∀ (m : ℕ) (u : Fin (2 * m) → Fin 2),
    ∃ t : ZMod 3, (List.ofFn fun i => gen (u i)).prod = DihedralGroup.r t := by
  intro m
  induction m with
  | zero => intro u; exact ⟨0, by simp⟩
  | succ r ih =>
    intro u
    let u' : Fin (2 * r) → Fin 2 := fun i => u i.succ.succ
    obtain ⟨t, ht⟩ := ih u'
    have hsp : (List.ofFn fun i => gen (u i)).prod =
        gen (u 0) * gen (u 1) * (List.ofFn fun i => gen (u' i)).prod := by
      have := ofFn_two_cons (n := 2 * r) (fun i : Fin (2 * (r + 1)) => gen (u i))
      rw [this, List.prod_cons, List.prod_cons, ← mul_assoc]
    rw [hsp, ht, gen_mul_gen]
    split_ifs
    · exact ⟨0 + t, rfl⟩
    · exact ⟨1 + t, rfl⟩
    · exact ⟨2 + t, rfl⟩

private lemma cElem_zero : cElem 0 (DihedralGroup.r 0) = 1 := by
  rw [cElem]; simp

private lemma cElem_sum (k : ℕ) :
    cElem (2 * k) (DihedralGroup.r 0) + cElem (2 * k) (DihedralGroup.r 1) +
      cElem (2 * k) (DihedralGroup.r 2) = 4 ^ k := by
  have htot : (Finset.univ : Finset (Fin (2 * k) → Fin 2)).card = 4 ^ k := by
    simp [Fintype.card_fin]
    rw [pow_mul]; norm_num
  rw [← htot]
  let F0 := Finset.univ.filter fun w : Fin (2 * k) → Fin 2 => (List.ofFn fun i => gen (w i)).prod = DihedralGroup.r 0
  let F1 := Finset.univ.filter fun w : Fin (2 * k) → Fin 2 => (List.ofFn fun i => gen (w i)).prod = DihedralGroup.r 1
  let F2 := Finset.univ.filter fun w : Fin (2 * k) → Fin 2 => (List.ofFn fun i => gen (w i)).prod = DihedralGroup.r 2
  have hU : F0 ∪ F1 ∪ F2 = Finset.univ := by
    ext w; simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨t, ht⟩ := even_parity k w
    fin_cases t
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
  have d01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun w h0 h1 =>
    absurd (DihedralGroup.r.inj ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)) (by decide)
  have d02 : Disjoint F0 F2 := Finset.disjoint_left.mpr fun w h0 h2 =>
    absurd (DihedralGroup.r.inj ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h2).2)) (by decide)
  have d12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun w h1 h2 =>
    absurd (DihedralGroup.r.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)) (by decide)
  change F0.card + F1.card + F2.card = _
  rw [← Finset.card_union_of_disjoint d01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02, d12⟩), hU]

private lemma cElem_step (r : ℕ) :
    cElem (2 * (r + 1)) (DihedralGroup.r 0) =
      2 * cElem (2 * r) (DihedralGroup.r 0) + cElem (2 * r) (DihedralGroup.r 1) +
        cElem (2 * r) (DihedralGroup.r 2) := by
  let S := (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion fun ab =>
    (Finset.univ.filter fun u : Fin (2 * r) → Fin 2 =>
      gen ab.1 * gen ab.2 * (List.ofFn fun i => gen (u i)).prod = DihedralGroup.r 0).image
      (fun u => (Fin.cons ab.1 (Fin.cons ab.2 u) : Fin (2 * (r + 1)) → Fin 2))
  have hG : (Finset.univ.filter fun w : Fin (2 * (r + 1)) → Fin 2 =>
      (List.ofFn fun i => gen (w i)).prod = DihedralGroup.r 0) = S := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hw
      refine ⟨(w 0, w 1), fun i => w i.succ.succ, ?_, ?_⟩
      · have hsp : (List.ofFn fun i => gen (w i)).prod =
            gen (w 0) * gen (w 1) * (List.ofFn fun i => gen (w i.succ.succ)).prod := by
          have := ofFn_two_cons (n := 2 * r) (fun i : Fin (2 * (r + 1)) => gen (w i))
          rw [this, List.prod_cons, List.prod_cons]
          exact (mul_assoc (gen (w 0)) (gen (w 1)) _).symm
        exact hsp.symm.trans hw
      · funext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp
    · rintro ⟨⟨a, b⟩, u, hu, rfl⟩
      have hsp : (List.ofFn fun i : Fin (2 * (r + 1)) =>
            gen ((Fin.cons a (Fin.cons b u) : Fin (2 * (r + 1)) → Fin 2) i)).prod =
          gen a * gen b * (List.ofFn fun i => gen (u i)).prod := by
        have := ofFn_two_cons (n := 2 * r)
          (fun i : Fin (2 * (r + 1)) =>
            gen ((Fin.cons a (Fin.cons b u) : Fin (2 * (r + 1)) → Fin 2) i))
        rw [this]
        simp [List.prod_cons, mul_assoc]
      exact hsp.trans hu
  have hinj_ab : ∀ (a b : Fin 2), Function.Injective
      (fun u : Fin (2 * r) → Fin 2 => (Fin.cons a (Fin.cons b u) : Fin (2 * (r + 1)) → Fin 2)) := by
    intro a b u1 u2 heq
    funext i
    have := congrFun heq i.succ.succ
    simpa using this
  change (Finset.univ.filter fun w : Fin (2 * (r + 1)) → Fin 2 =>
      (List.ofFn fun i => gen (w i)).prod = DihedralGroup.r 0).card = _
  rw [hG, Finset.card_biUnion]
  · have hci : ∀ ab ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        ((Finset.univ.filter fun u : Fin (2 * r) → Fin 2 =>
          gen ab.1 * gen ab.2 * (List.ofFn fun i => gen (u i)).prod = DihedralGroup.r 0).image
          (fun u => (Fin.cons ab.1 (Fin.cons ab.2 u) : Fin (2 * (r + 1)) → Fin 2))).card =
        (Finset.univ.filter fun u : Fin (2 * r) → Fin 2 =>
          gen ab.1 * gen ab.2 * (List.ofFn fun i => gen (u i)).prod = DihedralGroup.r 0).card :=
      fun ab _ => Finset.card_image_of_injective _ (hinj_ab ab.1 ab.2)
    rw [Finset.sum_congr rfl hci, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, gen_mul_gen, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    have h00 : (Finset.univ.filter fun u : Fin (2 * r) → Fin 2 =>
        DihedralGroup.r 0 * (List.ofFn fun i => gen (u i)).prod = DihedralGroup.r 0).card =
        cElem (2 * r) (DihedralGroup.r 0) := by
      congr 1; ext u; simp [show DihedralGroup.r (0 : ZMod 3) = 1 from rfl]
    have h01 : (Finset.univ.filter fun u : Fin (2 * r) → Fin 2 =>
        DihedralGroup.r 1 * (List.ofFn fun i => gen (u i)).prod = DihedralGroup.r 0).card =
        cElem (2 * r) (DihedralGroup.r 2) := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; have := congrArg (DihedralGroup.r (2 : ZMod 3) * ·) h
        simpa [← mul_assoc, show DihedralGroup.r (2 : ZMod 3) * DihedralGroup.r 1 = 1 by decide,
          show DihedralGroup.r (2 : ZMod 3) * DihedralGroup.r 0 = DihedralGroup.r 2 by decide] using this
      · intro h; rw [h]; decide
    have h10 : (Finset.univ.filter fun u : Fin (2 * r) → Fin 2 =>
        DihedralGroup.r 2 * (List.ofFn fun i => gen (u i)).prod = DihedralGroup.r 0).card =
        cElem (2 * r) (DihedralGroup.r 1) := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; have := congrArg (DihedralGroup.r (1 : ZMod 3) * ·) h
        simpa [← mul_assoc, show DihedralGroup.r (1 : ZMod 3) * DihedralGroup.r 2 = 1 by decide,
          show DihedralGroup.r (1 : ZMod 3) * DihedralGroup.r 0 = DihedralGroup.r 1 by decide] using this
      · intro h; rw [h]; decide
    rw [h00, h01, h10]; ring
  · intro ab1 _ ab2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u2, _, heq⟩ := Finset.mem_image.mp h2
    have e0 : ab2.1 = ab1.1 := by simpa using congrFun heq 0
    have e1 : ab2.2 = ab1.2 := by simpa using congrFun heq 1
    exact hne (Prod.ext e0.symm e1.symm)

private lemma cElem_even_eq (k : ℕ) :
    (cElem (2 * k) (DihedralGroup.r 0) : ℚ) = (2 + (4 : ℚ) ^ k) / 3 := by
  have hrec : ∀ k : ℕ, 3 * cElem (2 * k) (DihedralGroup.r 0) = 2 + 4 ^ k := by
    intro k
    induction k with
    | zero => change 3 * cElem 0 (DihedralGroup.r 0) = 3; rw [cElem_zero]
    | succ r ih =>
      have hs := cElem_sum r
      have ht := cElem_step r
      have hp : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
      omega
  have hq : (3 : ℚ) * (cElem (2 * k) (DihedralGroup.r 0) : ℚ) = 2 + (4 : ℚ) ^ k := by
    exact_mod_cast hrec k
  linarith

private lemma proof :
    (PowerSeries.mk fun N : ℕ =>
        (((Finset.univ.filter fun w : Fin N → Fin 2 =>
          (List.ofFn fun i => gen (w i)).prod = 1).card : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) *
        (2 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ +
          (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun N => (cElem N (DihedralGroup.r 0) : ℚ)
  let Q1 : PowerSeries ℚ := 1 - (PowerSeries.X : PowerSeries ℚ) ^ 2
  let Q2 : PowerSeries ℚ := 1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2
  have hmul1 : Q1 * Q1⁻¹ = 1 := PowerSeries.mul_inv_cancel Q1 (by simp [Q1])
  have hmul2 : Q2 * Q2⁻¹ = 1 := PowerSeries.mul_inv_cancel Q2 (by simp [Q2])
  have hkey : L * (Q1 * Q2) = PowerSeries.C (1 / 3 : ℚ) * (2 * Q1⁻¹ + Q2⁻¹) * (Q1 * Q2) := by
    have hRHS : PowerSeries.C (1 / 3 : ℚ) * (2 * Q1⁻¹ + Q2⁻¹) * (Q1 * Q2) =
        1 - 3 * (PowerSeries.X : PowerSeries ℚ) ^ 2 := by
      have ha : PowerSeries.C (1 / 3 : ℚ) * (2 * Q1⁻¹ + Q2⁻¹) * (Q1 * Q2) =
          PowerSeries.C (1 / 3 : ℚ) * (2 * (Q1 * Q1⁻¹) * Q2 + (Q2 * Q2⁻¹) * Q1) := by ring
      rw [ha, hmul1, hmul2]
      ext n
      simp only [Q1, Q2, mul_one, coeff_C_mul, map_add, map_sub, coeff_one, coeff_X_pow]
      have hc2 : PowerSeries.coeff n (2 * (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)) =
          2 * ((if n = 0 then (1 : ℚ) else 0) - 4 * if n = 2 then 1 else 0) := by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
            map_sub, coeff_one, show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl,
            PowerSeries.coeff_C_mul, coeff_X_pow]
      have hc3 : PowerSeries.coeff n (3 * (PowerSeries.X : PowerSeries ℚ) ^ 2) =
          3 * if n = 2 then (1 : ℚ) else 0 := by
        rw [show (3 : PowerSeries ℚ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul, coeff_X_pow]
      rw [hc2, hc3]
      by_cases h0 : n = 0
      · subst h0; norm_num
      · by_cases h2 : n = 2
        · subst h2; norm_num
        · simp [h0, h2]
    rw [hRHS]
    ext N
    have hQ12 : Q1 * Q2 = 1 - 5 * (PowerSeries.X : PowerSeries ℚ) ^ 2 + 4 * (PowerSeries.X : PowerSeries ℚ) ^ 4 := by
      simp only [Q1, Q2]; ring
    rw [hQ12, mul_add, mul_sub, mul_one]
    simp only [map_add, map_sub, coeff_one, coeff_mk, coeff_X_pow]
    have hcX : ∀ (d : ℕ), PowerSeries.coeff N (L * (PowerSeries.X : PowerSeries ℚ) ^ d) =
        if d ≤ N then (cElem (N - d) (DihedralGroup.r 0) : ℚ) else 0 := fun d => by
      rw [PowerSeries.coeff_mul_X_pow']; simp [L]
    have hc5 : PowerSeries.coeff N (L * (5 * (PowerSeries.X : PowerSeries ℚ) ^ 2)) =
        5 * if 2 ≤ N then (cElem (N - 2) (DihedralGroup.r 0) : ℚ) else 0 := by
      have hrew : L * (5 * (PowerSeries.X : PowerSeries ℚ) ^ 2) =
          PowerSeries.C 5 * (L * PowerSeries.X ^ 2) := by
        rw [show (5 : PowerSeries ℚ) = PowerSeries.C 5 from rfl]; ring
      rw [hrew, PowerSeries.coeff_C_mul, hcX 2]
    have hc4 : PowerSeries.coeff N (L * (4 * (PowerSeries.X : PowerSeries ℚ) ^ 4)) =
        4 * if 4 ≤ N then (cElem (N - 4) (DihedralGroup.r 0) : ℚ) else 0 := by
      have hrew : L * (4 * (PowerSeries.X : PowerSeries ℚ) ^ 4) =
          PowerSeries.C 4 * (L * PowerSeries.X ^ 4) := by
        rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl]; ring
      rw [hrew, PowerSeries.coeff_C_mul, hcX 4]
    have hc3 : PowerSeries.coeff N (3 * (PowerSeries.X : PowerSeries ℚ) ^ 2) =
        3 * if N = 2 then (1 : ℚ) else 0 := by
      rw [show (3 : PowerSeries ℚ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul, coeff_X_pow]
    rw [hc5, hc4, hc3]
    have hcoeffL : ∀ k : ℕ, PowerSeries.coeff k L = (cElem k (DihedralGroup.r 0) : ℚ) := fun k => by
      simp [L]
    have hr0 : (1 : DihedralGroup 3) = DihedralGroup.r 0 := rfl
    have hev := cElem_even_eq
    have hodd : ∀ k : ℕ, (cElem (2 * k + 1) (DihedralGroup.r 0) : ℚ) = 0 := fun k => by
      exact_mod_cast cElem_odd k
    cases N with
    | zero =>
      change PowerSeries.coeff 0 L - _ + _ = _
      rw [hcoeffL 0, show cElem 0 (DihedralGroup.r 0) = 1 from cElem_zero]
      norm_num
    | succ n => cases n with
      | zero =>
        rw [hcoeffL 1, show cElem 1 (DihedralGroup.r 0) = 0 from cElem_odd 0]
        norm_num
      | succ n => cases n with
        | zero =>
          have h2 : (cElem 2 (DihedralGroup.r 0) : ℚ) = 2 := by have := hev 1; norm_num at this; exact this
          rw [hcoeffL 2, h2, show cElem 0 (DihedralGroup.r 0) = 1 from cElem_zero]
          norm_num
        | succ n => cases n with
          | zero =>
            rw [hcoeffL 3, show cElem 3 (DihedralGroup.r 0) = 0 from cElem_odd 1,
                show cElem 1 (DihedralGroup.r 0) = 0 from cElem_odd 0]
            norm_num
          | succ m =>
            rw [hcoeffL (m + 4)]
            simp only [show 2 ≤ m + 4 by omega, show 4 ≤ m + 4 by omega, ite_true,
              show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega,
              show ¬ (m + 4 = 0) by omega, show ¬ (m + 4 = 2) by omega, ite_false]
            rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [show k + k + 4 = 2 * (k + 2) by omega,
                  show k + k + 2 = 2 * (k + 1) by omega,
                  show k + k = 2 * k by omega, hev (k + 2), hev (k + 1), hev k]
              ring
            · rw [show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega,
                  show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
                  hodd (k + 2), hodd (k + 1), hodd k]
              ring
  have hmul_inv := congrArg (· * (Q1⁻¹ * Q2⁻¹)) hkey
  have h1 : Q1 * Q2 * (Q1⁻¹ * Q2⁻¹) = 1 := by
    calc Q1 * Q2 * (Q1⁻¹ * Q2⁻¹) = (Q1 * Q1⁻¹) * (Q2 * Q2⁻¹) := by ring
      _ = 1 := by rw [hmul1, hmul2, one_mul]
  have hgoal := hmul_inv
  rw [mul_assoc L, h1, mul_one, mul_assoc (PowerSeries.C (1 / 3 : ℚ) * (2 * Q1⁻¹ + Q2⁻¹)), h1, mul_one] at hgoal
  simpa only [L, cElem, Q1, Q2, show (1 : DihedralGroup 3) = DihedralGroup.r 0 from rfl] using hgoal

end OMA.P_mo_327692

theorem OMA.solution : type_of% @OMA.S_mo_327692.main :=
  OMA.P_mo_327692.proof

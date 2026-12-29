import OMAStatements.S_mo_57310_c2

namespace OMA.P_mo_57310_c2

open OMA.S_mo_57310_c2

private lemma zmod4_eq (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private def iPow : ZMod 4 → GaussianInt
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | 3 => ⟨0, -1⟩

private lemma iPow_zero : iPow 0 = 1 := rfl
private lemma iPow_one : iPow 1 = ⟨0, 1⟩ := rfl
private lemma iPow_two : iPow 2 = -1 := rfl
private lemma iPow_three : iPow 3 = ⟨0, -1⟩ := rfl

private lemma iPow_add (k₁ k₂ : ZMod 4) : iPow (k₁ + k₂) = iPow k₁ * iPow k₂ := by
  rcases zmod4_eq k₁ with rfl | rfl | rfl | rfl <;>
    rcases zmod4_eq k₂ with rfl | rfl | rfl | rfl <;>
    ext <;> decide

private lemma iPow_mul_neg (k : ZMod 4) : iPow k * iPow (-k) = 1 := by
  rw [← iPow_add, add_neg_cancel, iPow_zero]

private structure H where
  z : GaussianInt
  k : ZMod 4

private lemma H_ext {p q : H} (hz : p.z = q.z) (hk : p.k = q.k) : p = q := by
  cases p; cases q; congr

private instance : Group H where
  mul p q := ⟨p.z + iPow p.k * q.z, p.k + q.k⟩
  one := ⟨0, 0⟩
  inv p := ⟨-(iPow (-p.k) * p.z), -p.k⟩
  mul_assoc p q r := H_ext
    (by change (p.z + iPow p.k * q.z) + iPow (p.k + q.k) * r.z =
          p.z + iPow p.k * (q.z + iPow q.k * r.z)
        rw [iPow_add]; ring)
    (add_assoc _ _ _)
  one_mul p := H_ext
    (by change 0 + iPow 0 * p.z = p.z; rw [iPow_zero]; ring)
    (zero_add _)
  mul_one p := H_ext
    (by change p.z + iPow p.k * 0 = p.z; ring)
    (add_zero _)
  inv_mul_cancel p := H_ext
    (by change -(iPow (-p.k) * p.z) + iPow (-p.k) * p.z = 0; ring)
    (neg_add_cancel _)

private lemma H_mul_z (p q : H) : (p * q).z = p.z + iPow p.k * q.z := rfl
private lemma H_mul_k (p q : H) : (p * q).k = p.k + q.k := rfl
private lemma H_one_z : (1 : H).z = 0 := rfl
private lemma H_one_k : (1 : H).k = 0 := rfl
private lemma H_inv_z (p : H) : (p⁻¹).z = -(iPow (-p.k) * p.z) := rfl
private lemma H_inv_k (p : H) : (p⁻¹).k = -p.k := rfl

private lemma H_eq_iff (p q : H) : p = q ↔ p.z.re = q.z.re ∧ p.z.im = q.z.im ∧ p.k = q.k := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hr, hi, hk⟩
    exact H_ext (by cases hz1 : p.z; cases hz2 : q.z; rw [hz1, hz2] at hr hi; dsimp at hr hi; congr) hk

private lemma g_re_mul (z w : GaussianInt) : (z * w).re = z.re * w.re - z.im * w.im := by
  change z.re * w.re + (-1) * z.im * w.im = z.re * w.re - z.im * w.im; ring
private lemma g_im_mul (z w : GaussianInt) : (z * w).im = z.re * w.im + z.im * w.re := by
  change z.re * w.im + z.im * w.re = z.re * w.im + z.im * w.re; rfl
private lemma g_re_add (z w : GaussianInt) : (z + w).re = z.re + w.re := rfl
private lemma g_im_add (z w : GaussianInt) : (z + w).im = z.im + w.im := rfl
private lemma g_re_sub (z w : GaussianInt) : (z - w).re = z.re - w.re := rfl
private lemma g_im_sub (z w : GaussianInt) : (z - w).im = z.im - w.im := rfl
private lemma g_re_neg (z : GaussianInt) : (-z).re = -z.re := rfl
private lemma g_im_neg (z : GaussianInt) : (-z).im = -z.im := rfl
private lemma g_ext {z w : GaussianInt} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; dsimp at hr hi; congr

private lemma H_mul_k0 (z₁ z₂ : GaussianInt) : (⟨z₁, 0⟩ : H) * ⟨z₂, 0⟩ = ⟨z₁ + z₂, 0⟩ :=
  H_ext (by change z₁ + iPow 0 * z₂ = z₁ + z₂; rw [iPow_zero, one_mul]) rfl

private lemma H_pow_zero_k (z : GaussianInt) (n : ℕ) : (⟨z, 0⟩ : H) ^ n = ⟨(n : GaussianInt) * z, 0⟩ := by
  induction n with
  | zero => exact H_ext (by simp [H_one_z]) rfl
  | succ n ih =>
    rw [pow_succ, ih, H_mul_k0]
    exact H_ext (by push_cast; ring) rfl

private lemma H_zpow_zero_k (z : GaussianInt) (n : ℤ) : (⟨z, 0⟩ : H) ^ n = ⟨(n : GaussianInt) * z, 0⟩ := by
  cases n with
  | ofNat m => simpa using H_pow_zero_k z m
  | negSucc m =>
    rw [zpow_negSucc, H_pow_zero_k]
    refine H_ext ?_ (show -(0 : ZMod 4) = 0 from rfl)
    change -(iPow (-(0 : ZMod 4)) * (((m + 1 : ℕ) : GaussianInt) * z)) =
      ((Int.negSucc m : ℤ) : GaussianInt) * z
    have h0 : -(0 : ZMod 4) = 0 := rfl
    rw [h0, iPow_zero]; push_cast; ring

private lemma H_conj_trans (z w : GaussianInt) (k : ZMod 4) :
    (⟨z, 0⟩ : H) * ⟨w, k⟩ * (⟨z, 0⟩ : H)⁻¹ = ⟨w + (1 - iPow k) * z, k⟩ :=
  H_ext
    (by change (z + iPow 0 * w) + iPow (0 + k) * -(iPow (-(0 : ZMod 4)) * z) =
          w + (1 - iPow k) * z
        have h0 : -(0 : ZMod 4) = 0 := rfl
        rw [zero_add, h0, iPow_zero]; ring)
    (by change (0 + k) + -(0 : ZMod 4) = k; simp)

private lemma H_conj_b (p : H) :
    (⟨0, 1⟩ : H) * p * (⟨0, 1⟩ : H)⁻¹ = ⟨iPow 1 * p.z, p.k⟩ :=
  H_ext
    (by change (0 + iPow 1 * p.z) + iPow (1 + p.k) * -(iPow (-1) * 0) = iPow 1 * p.z; ring)
    (by change (1 + p.k) + -1 = p.k; ring)

private lemma H_conj_gen (g p : H) :
    g * p * g⁻¹ = ⟨iPow g.k * p.z + (1 - iPow p.k) * g.z, p.k⟩ :=
  H_ext
    (by change (g.z + iPow g.k * p.z) + iPow (g.k + p.k) * -(iPow (-g.k) * g.z) =
          iPow g.k * p.z + (1 - iPow p.k) * g.z
        rw [iPow_add]
        have hmul : iPow g.k * iPow p.k * iPow (-g.k) = iPow p.k := by
          calc iPow g.k * iPow p.k * iPow (-g.k)
              = iPow p.k * (iPow g.k * iPow (-g.k)) := by ring
            _ = iPow p.k := by rw [iPow_mul_neg, mul_one]
        calc (g.z + iPow g.k * p.z) + iPow g.k * iPow p.k * -(iPow (-g.k) * g.z)
            = g.z + iPow g.k * p.z - (iPow g.k * iPow p.k * iPow (-g.k)) * g.z := by ring
          _ = g.z + iPow g.k * p.z - iPow p.k * g.z := by rw [hmul]
          _ = iPow g.k * p.z + (1 - iPow p.k) * g.z := by ring)
    (by change (g.k + p.k) + -g.k = p.k; ring)

private lemma H_b_pow (n : ℕ) : (⟨0, 1⟩ : H) ^ n = ⟨0, (n : ZMod 4)⟩ := by
  induction n with
  | zero => exact H_ext rfl rfl
  | succ n ih =>
    rw [pow_succ, ih]
    exact H_ext (by change 0 + iPow (n : ZMod 4) * 0 = 0; ring)
      (by change (n : ZMod 4) + 1 = ((n + 1 : ℕ) : ZMod 4); push_cast; rfl)

private lemma H_b_val (k : ZMod 4) : (⟨0, 1⟩ : H) ^ k.val = ⟨0, k⟩ := by
  simpa using H_b_pow k.val

private lemma H_split (p : H) : p = ⟨p.z, 0⟩ * ⟨0, p.k⟩ :=
  H_ext (by change p.z = p.z + iPow 0 * 0; ring) (by change p.k = 0 + p.k; ring)

private def aH : H := ⟨1, 2⟩
private def bH : H := ⟨0, 1⟩

private def toH : TriangleGroup 2 4 4 →* H :=
  PresentedGroup.toGroup (f := ![aH, bH]) (by
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simp only [map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero, aH]
      rw [H_eq_iff]; decide
    · simp only [map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_one, bH]
      rw [H_eq_iff]; decide
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one, aH, bH]
      rw [H_eq_iff]; decide)

private lemma toH_a : toH a = aH := by simp [toH, a, PresentedGroup.toGroup.of]
private lemma toH_b : toH b = bH := by simp [toH, b, PresentedGroup.toGroup.of]

private lemma a_sq : (a : TriangleGroup 2 4 4) ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem
    (rels := ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4,
      (FreeGroup.of 0 * FreeGroup.of 1) ^ 4} : Set (FreeGroup (Fin 2))))
    (x := FreeGroup.of 0 ^ 2) (by simp)
  simpa [a, PresentedGroup.of] using h

private lemma b_pow4 : (b : TriangleGroup 2 4 4) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem
    (rels := ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4,
      (FreeGroup.of 0 * FreeGroup.of 1) ^ 4} : Set (FreeGroup (Fin 2))))
    (x := FreeGroup.of 1 ^ 4) (by simp)
  simpa [b, PresentedGroup.of] using h

private lemma ab_pow4 : ((a : TriangleGroup 2 4 4) * b) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem
    (rels := ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4,
      (FreeGroup.of 0 * FreeGroup.of 1) ^ 4} : Set (FreeGroup (Fin 2))))
    (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 4) (by simp)
  simpa [a, b, PresentedGroup.of] using h

private lemma a_inv : (a : TriangleGroup 2 4 4)⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using a_sq)

private lemma b_inv : (b : TriangleGroup 2 4 4)⁻¹ = b ^ 3 :=
  inv_eq_of_mul_eq_one_right (by
    have h : b * b ^ 3 = b ^ 4 := by group
    rw [h, b_pow4])

private lemma b2_inv : ((b : TriangleGroup 2 4 4) ^ 2)⁻¹ = b ^ 2 :=
  inv_eq_of_mul_eq_one_right (by
    have h : b ^ 2 * b ^ 2 = b ^ 4 := by group
    rw [h, b_pow4])

private def xG : TriangleGroup 2 4 4 := a * b ^ 2
private def yG : TriangleGroup 2 4 4 := b * a * b

private lemma conj_b_xG : b * xG * b⁻¹ = yG := by simp only [xG, yG]; group

private lemma conj_b_yG : b * yG * b⁻¹ = xG⁻¹ := by
  calc b * yG * b⁻¹ = b ^ 2 * a := by simp only [yG, sq]; group
    _ = (b ^ 2)⁻¹ * a⁻¹ := by rw [b2_inv, a_inv]
    _ = xG⁻¹ := by simp only [xG, mul_inv_rev]

private lemma comm_xG_yG : Commute xG yG := by
  have h1 : (a * b) ^ 2 = ((a * b) ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      have h : (a * b) ^ 2 * (a * b) ^ 2 = (a * b) ^ 4 := by group
      rw [h, ab_pow4])
  have h2 : a * b * a * b = b ^ 3 * a * b ^ 3 * a := by
    have hinv : ((a * b) ^ 2)⁻¹ = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ := by simp only [sq]; group
    rw [hinv, b_inv, a_inv] at h1
    simpa [sq, mul_assoc] using h1
  show xG * yG = yG * xG
  calc xG * yG = b * (b ^ 3 * a * b ^ 3 * a) * b := by
        simp only [xG, yG]
        have hb3 : b * b ^ 3 = 1 := by simpa [← pow_succ'] using b_pow4
        calc a * b ^ 2 * (b * a * b) = 1 * a * b ^ 3 * a * b := by group
          _ = (b * b ^ 3) * a * b ^ 3 * a * b := by rw [hb3]
          _ = b * (b ^ 3 * a * b ^ 3 * a) * b := by group
    _ = b * (a * b * a * b) * b := by rw [← h2]
    _ = yG * xG := by simp only [xG, yG, sq]; group

private lemma conj_b_t (z : GaussianInt) :
    b * (xG ^ z.re * yG ^ z.im) * b⁻¹ =
      xG ^ (iPow 1 * z).re * yG ^ (iPow 1 * z).im := by
  have h : b * (xG ^ z.re * yG ^ z.im) * b⁻¹ =
      (b * xG * b⁻¹) ^ z.re * (b * yG * b⁻¹) ^ z.im := by
    have hx : b * xG ^ z.re * b⁻¹ = (b * xG * b⁻¹) ^ z.re :=
      (MulAut.conj b).toMonoidHom.map_zpow xG z.re
    have hy : b * yG ^ z.im * b⁻¹ = (b * yG * b⁻¹) ^ z.im :=
      (MulAut.conj b).toMonoidHom.map_zpow yG z.im
    calc b * (xG ^ z.re * yG ^ z.im) * b⁻¹
        = (b * xG ^ z.re * b⁻¹) * (b * yG ^ z.im * b⁻¹) := by group
      _ = (b * xG * b⁻¹) ^ z.re * (b * yG * b⁻¹) ^ z.im := by rw [hx, hy]
  rw [h, conj_b_xG, conj_b_yG, inv_zpow, ← zpow_neg]
  have hre : (iPow 1 * z).re = -z.im := by rw [iPow_one, g_re_mul]; dsimp; ring
  have him : (iPow 1 * z).im = z.re := by rw [iPow_one, g_im_mul]; dsimp; ring
  rw [hre, him]
  exact ((comm_xG_yG.zpow_left (-z.im)).zpow_right z.re).eq.symm

private lemma conj_bpow_t (k : ZMod 4) (z : GaussianInt) :
    b ^ k.val * (xG ^ z.re * yG ^ z.im) * (b ^ k.val)⁻¹ =
      xG ^ (iPow k * z).re * yG ^ (iPow k * z).im := by
  have step : ∀ n : ℕ, b ^ n * (xG ^ z.re * yG ^ z.im) * (b ^ n)⁻¹ =
      xG ^ (iPow (n : ZMod 4) * z).re * yG ^ (iPow (n : ZMod 4) * z).im := by
    intro n
    induction n with
    | zero => simp [iPow_zero]
    | succ n ih =>
      calc b ^ (n + 1) * (xG ^ z.re * yG ^ z.im) * (b ^ (n + 1))⁻¹
          = b * (b ^ n * (xG ^ z.re * yG ^ z.im) * (b ^ n)⁻¹) * b⁻¹ := by group
        _ = b * (xG ^ (iPow (n : ZMod 4) * z).re * yG ^ (iPow (n : ZMod 4) * z).im) * b⁻¹ := by rw [ih]
        _ = xG ^ (iPow 1 * (iPow (n : ZMod 4) * z)).re * yG ^ (iPow 1 * (iPow (n : ZMod 4) * z)).im :=
            conj_b_t _
        _ = xG ^ (iPow ((n + 1 : ℕ) : ZMod 4) * z).re * yG ^ (iPow ((n + 1 : ℕ) : ZMod 4) * z).im := by
            have : iPow 1 * iPow (n : ZMod 4) = iPow ((n + 1 : ℕ) : ZMod 4) := by
              rw [← iPow_add]; congr 1; push_cast; ring
            rw [← mul_assoc, this]
  simpa using step k.val

private lemma b_zmod_add (k₁ k₂ : ZMod 4) :
    (b : TriangleGroup 2 4 4) ^ k₁.val * b ^ k₂.val = b ^ (k₁ + k₂).val := by
  rw [← pow_add]
  have hdiv : k₁.val + k₂.val = (k₁ + k₂).val + 4 * ((k₁.val + k₂.val) / 4) := by
    rw [ZMod.val_add]; exact (Nat.mod_add_div _ 4).symm
  rw [hdiv, pow_add, pow_mul, b_pow4, one_pow, mul_one]

private def fromH : H →* TriangleGroup 2 4 4 where
  toFun p := xG ^ p.z.re * yG ^ p.z.im * b ^ p.k.val
  map_one' := by simp [H_one_z, H_one_k]
  map_mul' p q := by
    change xG ^ (p.z + iPow p.k * q.z).re * yG ^ (p.z + iPow p.k * q.z).im * b ^ (p.k + q.k).val =
      (xG ^ p.z.re * yG ^ p.z.im * b ^ p.k.val) * (xG ^ q.z.re * yG ^ q.z.im * b ^ q.k.val)
    have hconj : b ^ p.k.val * (xG ^ q.z.re * yG ^ q.z.im) =
        xG ^ (iPow p.k * q.z).re * yG ^ (iPow p.k * q.z).im * b ^ p.k.val := by
      have := conj_bpow_t p.k q.z
      calc b ^ p.k.val * (xG ^ q.z.re * yG ^ q.z.im)
          = (b ^ p.k.val * (xG ^ q.z.re * yG ^ q.z.im) * (b ^ p.k.val)⁻¹) * b ^ p.k.val := by group
        _ = xG ^ (iPow p.k * q.z).re * yG ^ (iPow p.k * q.z).im * b ^ p.k.val := by rw [this]
    calc xG ^ (p.z + iPow p.k * q.z).re * yG ^ (p.z + iPow p.k * q.z).im * b ^ (p.k + q.k).val
        = xG ^ (p.z.re + (iPow p.k * q.z).re) * yG ^ (p.z.im + (iPow p.k * q.z).im) *
            (b ^ p.k.val * b ^ q.k.val) := by rw [b_zmod_add]; rfl
      _ = (xG ^ p.z.re * xG ^ (iPow p.k * q.z).re) * (yG ^ p.z.im * yG ^ (iPow p.k * q.z).im) *
            (b ^ p.k.val * b ^ q.k.val) := by rw [zpow_add, zpow_add]
      _ = xG ^ p.z.re * (yG ^ p.z.im * xG ^ (iPow p.k * q.z).re) * yG ^ (iPow p.k * q.z).im *
            (b ^ p.k.val * b ^ q.k.val) := by
          have hc : Commute (xG ^ (iPow p.k * q.z).re) (yG ^ p.z.im) :=
            (comm_xG_yG.zpow_left _).zpow_right _
          rw [mul_assoc (xG ^ p.z.re), ← mul_assoc (xG ^ (iPow p.k * q.z).re), hc.eq]
          group
      _ = xG ^ p.z.re * yG ^ p.z.im *
            (xG ^ (iPow p.k * q.z).re * yG ^ (iPow p.k * q.z).im * b ^ p.k.val) * b ^ q.k.val := by
          group
      _ = xG ^ p.z.re * yG ^ p.z.im * (b ^ p.k.val * (xG ^ q.z.re * yG ^ q.z.im)) * b ^ q.k.val := by
          rw [← hconj]
      _ = (xG ^ p.z.re * yG ^ p.z.im * b ^ p.k.val) * (xG ^ q.z.re * yG ^ q.z.im * b ^ q.k.val) := by
          group

private lemma toH_xG : toH xG = ⟨1, 0⟩ := by
  simp only [xG, map_mul, map_pow, toH_a, toH_b, aH, bH]; rw [H_eq_iff]; decide

private lemma toH_yG : toH yG = ⟨⟨0, 1⟩, 0⟩ := by
  simp only [yG, map_mul, toH_a, toH_b, aH, bH]; rw [H_eq_iff]; decide

private def e : TriangleGroup 2 4 4 ≃* H where
  toFun := toH
  invFun := fromH
  left_inv g := by
    have hcomp : fromH.comp toH = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro i
      fin_cases i
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        change fromH (toH a) = a
        rw [toH_a]
        change xG ^ (1 : ℤ) * yG ^ (0 : ℤ) * b ^ (2 : ZMod 4).val = a
        have hv : (2 : ZMod 4).val = 2 := rfl
        rw [hv, zpow_one, zpow_zero, mul_one]; simp only [xG]
        calc a * b ^ 2 * b ^ 2 = a * b ^ 4 := by group
          _ = a := by rw [b_pow4, mul_one]
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        change fromH (toH b) = b
        rw [toH_b]
        change xG ^ (0 : ℤ) * yG ^ (0 : ℤ) * b ^ (1 : ZMod 4).val = b
        have hv : (1 : ZMod 4).val = 1 := rfl
        rw [hv, zpow_zero, one_mul, zpow_zero, one_mul, pow_one]
    exact DFunLike.congr_fun hcomp g
  right_inv p := by
    change toH (xG ^ p.z.re * yG ^ p.z.im * b ^ p.k.val) = p
    rw [map_mul, map_mul, map_zpow, map_zpow, map_pow, toH_xG, toH_yG, toH_b,
      H_zpow_zero_k, H_zpow_zero_k, H_mul_k0]
    change (⟨(p.z.re : GaussianInt) * 1 + (p.z.im : GaussianInt) * ⟨0, 1⟩, 0⟩ : H) * (⟨0, 1⟩ : H) ^ p.k.val = p
    rw [H_b_val]
    refine H_ext ?_ (zero_add _)
    change ((p.z.re : GaussianInt) * 1 + (p.z.im : GaussianInt) * ⟨0, 1⟩) + iPow 0 * 0 = p.z
    rw [iPow_zero]; ext <;> simp
  map_mul' := toH.map_mul'

private lemma e_a : e a = ⟨1, 2⟩ := toH_a
private lemma e_b : e b = ⟨0, 1⟩ := toH_b
private lemma e_b2 : e (b ^ 2) = ⟨0, 2⟩ := by rw [map_pow, e_b, H_eq_iff]; decide
private lemma e_ab : e (a * b) = ⟨1, 3⟩ := by rw [map_mul, e_a, e_b, H_eq_iff]; decide
private lemma e_ab2 : e ((a * b) ^ 2) = ⟨⟨1, -1⟩, 2⟩ := by
  rw [map_pow, e_ab, H_eq_iff]; decide
private lemma e_comm : e (a * b * a⁻¹ * b⁻¹) = ⟨⟨1, -1⟩, 0⟩ := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, e_a, e_b, H_eq_iff]; decide

private lemma e_xG_yG (z : GaussianInt) : e ((a * b ^ 2) ^ z.re * (b * a * b) ^ z.im) = ⟨z, 0⟩ := by
  change toH (xG ^ z.re * yG ^ z.im) = ⟨z, 0⟩
  rw [map_mul, map_zpow, map_zpow, toH_xG, toH_yG, H_zpow_zero_k, H_zpow_zero_k, H_mul_k0]
  exact H_ext (by ext <;> simp) rfl

private lemma span_two_mem (z : GaussianInt) :
    z ∈ Ideal.span ({(2 : GaussianInt)} : Set GaussianInt) ↔ (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.re, by rw [g_re_mul]; change (2 : ℤ) * w.re - 0 * w.im = 2 * w.re; ring⟩,
           ⟨w.im, by rw [g_im_mul]; change (2 : ℤ) * w.im + 0 * w.re = 2 * w.im; ring⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨⟨r, s⟩, g_ext
      (by rw [g_re_mul]; change z.re = (2 : ℤ) * r - 0 * s; omega)
      (by rw [g_im_mul]; change z.im = (2 : ℤ) * s + 0 * r; omega)⟩

private lemma span_one_add_i_mem (z : GaussianInt) :
    z ∈ Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) ↔ (2 : ℤ) ∣ z.re + z.im := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.re, by rw [g_re_mul, g_im_mul]; dsimp; ring⟩
  · rintro ⟨r, hr⟩
    exact ⟨⟨r, r - z.re⟩, g_ext
      (by rw [g_re_mul]; dsimp; ring)
      (by rw [g_im_mul]; dsimp; omega)⟩

private lemma two_dvd_iPow_add (k : ZMod 4) (z : GaussianInt) :
    (2 : ℤ) ∣ (iPow k * z).re + (iPow k * z).im ↔ (2 : ℤ) ∣ z.re + z.im := by
  rcases zmod4_eq k with rfl | rfl | rfl | rfl
  · rw [iPow_zero, one_mul]
  · rw [iPow_one, g_re_mul, g_im_mul]; dsimp; omega
  · rw [iPow_two, neg_one_mul, g_re_neg, g_im_neg]; omega
  · rw [iPow_three, g_re_mul, g_im_mul]; dsimp; omega

private lemma two_dvd_iPow_both (k : ZMod 4) (z : GaussianInt) :
    ((2 : ℤ) ∣ (iPow k * z).re ∧ (2 : ℤ) ∣ (iPow k * z).im) ↔
      ((2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im) := by
  rcases zmod4_eq k with rfl | rfl | rfl | rfl
  · rw [iPow_zero, one_mul]
  · rw [iPow_one, g_re_mul, g_im_mul]; dsimp; omega
  · rw [iPow_two, neg_one_mul, g_re_neg, g_im_neg]; omega
  · rw [iPow_three, g_re_mul, g_im_mul]; dsimp; omega

private lemma two_dvd_iPow_sub_sum (k : ZMod 4) (z : GaussianInt) :
    (2 : ℤ) ∣ (iPow k * z).re + (iPow k * z).im - (z.re + z.im) := by
  rcases zmod4_eq k with rfl | rfl | rfl | rfl
  · rw [iPow_zero, one_mul]; omega
  · rw [iPow_one, g_re_mul, g_im_mul]; dsimp; omega
  · rw [iPow_two, neg_one_mul, g_re_neg, g_im_neg]; omega
  · rw [iPow_three, g_re_mul, g_im_mul]; dsimp; omega

private lemma two_dvd_conj_diff (k : ZMod 4) (z : GaussianInt) :
    (2 : ℤ) ∣ ((1 - iPow k) * z).re + ((1 - iPow k) * z).im := by
  rcases zmod4_eq k with rfl | rfl | rfl | rfl
  · rw [iPow_zero, sub_self, zero_mul]; exact ⟨0, rfl⟩
  · rw [iPow_one, g_re_mul, g_im_mul, g_re_sub, g_im_sub]; dsimp; omega
  · rw [iPow_two, g_re_mul, g_im_mul, g_re_sub, g_im_sub]; dsimp; omega
  · rw [iPow_three, g_re_mul, g_im_mul, g_re_sub, g_im_sub]; dsimp; omega

private lemma two_dvd_conj_both (k : ZMod 4) (hk : k = 0 ∨ k = 2) (z : GaussianInt) :
    (2 : ℤ) ∣ ((1 - iPow k) * z).re ∧ (2 : ℤ) ∣ ((1 - iPow k) * z).im := by
  rcases hk with rfl | rfl
  · rw [iPow_zero, sub_self, zero_mul]; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · rw [iPow_two]
    exact ⟨⟨z.re, by rw [g_re_mul, g_re_sub, g_im_sub]; change (1 - (-1)) * z.re - (0 - 0) * z.im = 2 * z.re; ring⟩,
           ⟨z.im, by rw [g_im_mul, g_re_sub, g_im_sub]; change (1 - (-1)) * z.im + (0 - 0) * z.re = 2 * z.im; ring⟩⟩

private def idealOf (N : Subgroup H) [N.Normal] : Ideal GaussianInt where
  carrier := {z | (⟨z, 0⟩ : H) ∈ N}
  zero_mem' := N.one_mem
  add_mem' {z₁ z₂} h₁ h₂ := by
    change (⟨z₁ + z₂, 0⟩ : H) ∈ N
    rw [← H_mul_k0]; exact N.mul_mem h₁ h₂
  smul_mem' c {z} hz := by
    change (⟨c * z, 0⟩ : H) ∈ N
    have hiz : (⟨iPow 1 * z, 0⟩ : H) ∈ N := by
      have hc := ‹N.Normal›.conj_mem (⟨z, 0⟩ : H) hz ⟨0, 1⟩
      rwa [H_conj_b] at hc
    have h1 : (⟨(c.re : GaussianInt) * z, 0⟩ : H) ∈ N := by
      rw [← H_zpow_zero_k]; exact N.zpow_mem hz c.re
    have h2 : (⟨(c.im : GaussianInt) * (iPow 1 * z), 0⟩ : H) ∈ N := by
      rw [← H_zpow_zero_k]; exact N.zpow_mem hiz c.im
    have hsum : c * z = (c.re : GaussianInt) * z + (c.im : GaussianInt) * (iPow 1 * z) := by
      rw [iPow_one]; ext <;> simp
    rw [hsum, ← H_mul_k0]; exact N.mul_mem h1 h2

private def M : Ideal GaussianInt ⊕ Fin 8 → Subgroup H
  | .inl I =>
    { carrier := {p | p.k = 0 ∧ p.z ∈ I}
      one_mem' := ⟨rfl, I.zero_mem⟩
      mul_mem' := by
        rintro p q ⟨hp, hpz⟩ ⟨hq, hqz⟩
        refine ⟨by rw [H_mul_k, hp, hq, add_zero], ?_⟩
        rw [H_mul_z, hp, iPow_zero, one_mul]; exact I.add_mem hpz hqz
      inv_mem' := by
        rintro p ⟨hp, hpz⟩
        refine ⟨by rw [H_inv_k, hp]; rfl, ?_⟩
        rw [H_inv_z, hp]
        have h0 : -(0 : ZMod 4) = 0 := rfl
        rw [h0, iPow_zero, one_mul]; exact I.neg_mem hpz }
  | .inr 0 =>
    { carrier := {p | (p.k = 0 ∨ p.k = 2) ∧ (2 : ℤ) ∣ p.z.re ∧ (2 : ℤ) ∣ p.z.im}
      one_mem' := ⟨Or.inl rfl, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      mul_mem' := by
        rintro p q ⟨hp, hpr, hpi⟩ ⟨hq, hqr, hqi⟩
        refine ⟨by rw [H_mul_k]; rcases hp with hp | hp <;> rcases hq with hq | hq <;>
          rw [hp, hq] <;> decide, ?_⟩
        have hq' := (two_dvd_iPow_both p.k q.z).mpr ⟨hqr, hqi⟩
        rw [H_mul_z]
        exact ⟨dvd_add hpr hq'.1, dvd_add hpi hq'.2⟩
      inv_mem' := by
        rintro p ⟨hp, hpr, hpi⟩
        refine ⟨by rw [H_inv_k]; rcases hp with hp | hp <;> rw [hp] <;> decide, ?_⟩
        have hp' := (two_dvd_iPow_both (-p.k) p.z).mpr ⟨hpr, hpi⟩
        rw [H_inv_z]
        exact ⟨dvd_neg.mpr hp'.1, dvd_neg.mpr hp'.2⟩ }
  | .inr 1 =>
    { carrier := {p | (p.k = 0 ∧ (2 : ℤ) ∣ p.z.re ∧ (2 : ℤ) ∣ p.z.im) ∨
                      (p.k = 2 ∧ (2 : ℤ) ∣ p.z.re - 1 ∧ (2 : ℤ) ∣ p.z.im - 1)}
      one_mem' := Or.inl ⟨rfl, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      mul_mem' := by
        rintro p q (⟨hp, hpr, hpi⟩ | ⟨hp, hpr, hpi⟩) (⟨hq, hqr, hqi⟩ | ⟨hq, hqr, hqi⟩)
        · left; refine ⟨by rw [H_mul_k, hp, hq, add_zero], ?_⟩
          rw [H_mul_z, hp, iPow_zero, one_mul]
          exact ⟨dvd_add hpr hqr, dvd_add hpi hqi⟩
        · right; refine ⟨by rw [H_mul_k, hp, hq, zero_add], ?_⟩
          rw [H_mul_z, hp, iPow_zero, one_mul]
          change (2 : ℤ) ∣ (p.z.re + q.z.re) - 1 ∧ (2 : ℤ) ∣ (p.z.im + q.z.im) - 1
          omega
        · right; refine ⟨by rw [H_mul_k, hp, hq, add_zero], ?_⟩
          rw [H_mul_z, hp, iPow_two, neg_one_mul]
          change (2 : ℤ) ∣ (p.z.re + -q.z.re) - 1 ∧ (2 : ℤ) ∣ (p.z.im + -q.z.im) - 1
          omega
        · left; refine ⟨by rw [H_mul_k, hp, hq]; decide, ?_⟩
          rw [H_mul_z, hp, iPow_two, neg_one_mul]
          change (2 : ℤ) ∣ p.z.re + -q.z.re ∧ (2 : ℤ) ∣ p.z.im + -q.z.im
          omega
      inv_mem' := by
        rintro p (⟨hp, hpr, hpi⟩ | ⟨hp, hpr, hpi⟩)
        · left; refine ⟨by rw [H_inv_k, hp]; rfl, ?_⟩
          rw [H_inv_z, hp]
          have h0 : -(0 : ZMod 4) = 0 := rfl
          rw [h0, iPow_zero, one_mul]
          exact ⟨dvd_neg.mpr hpr, dvd_neg.mpr hpi⟩
        · right; refine ⟨by rw [H_inv_k, hp]; decide, ?_⟩
          rw [H_inv_z, hp]
          have h2 : -(2 : ZMod 4) = 2 := by decide
          rw [h2, iPow_two, neg_one_mul, neg_neg]
          exact ⟨hpr, hpi⟩ }
  | .inr 2 =>
    { carrier := {p | (p.k = 0 ∧ (2 : ℤ) ∣ p.z.re + p.z.im) ∨
                      (p.k = 2 ∧ (2 : ℤ) ∣ p.z.re + p.z.im + 1)}
      one_mem' := Or.inl ⟨rfl, ⟨0, rfl⟩⟩
      mul_mem' := by
        rintro p q (⟨hp, hps⟩ | ⟨hp, hps⟩) (⟨hq, hqs⟩ | ⟨hq, hqs⟩)
        · left; refine ⟨by rw [H_mul_k, hp, hq, add_zero], ?_⟩
          rw [H_mul_z, hp, iPow_zero, one_mul]
          change (2 : ℤ) ∣ (p.z.re + q.z.re) + (p.z.im + q.z.im); omega
        · right; refine ⟨by rw [H_mul_k, hp, hq, zero_add], ?_⟩
          rw [H_mul_z, hp, iPow_zero, one_mul]
          change (2 : ℤ) ∣ (p.z.re + q.z.re) + (p.z.im + q.z.im) + 1; omega
        · right; refine ⟨by rw [H_mul_k, hp, hq, add_zero], ?_⟩
          rw [H_mul_z, hp, iPow_two, neg_one_mul]
          change (2 : ℤ) ∣ (p.z.re + -q.z.re) + (p.z.im + -q.z.im) + 1; omega
        · left; refine ⟨by rw [H_mul_k, hp, hq]; decide, ?_⟩
          rw [H_mul_z, hp, iPow_two, neg_one_mul]
          change (2 : ℤ) ∣ (p.z.re + -q.z.re) + (p.z.im + -q.z.im); omega
      inv_mem' := by
        rintro p (⟨hp, hps⟩ | ⟨hp, hps⟩)
        · left; refine ⟨by rw [H_inv_k, hp]; rfl, ?_⟩
          rw [H_inv_z, hp]
          have h0 : -(0 : ZMod 4) = 0 := rfl
          rw [h0, iPow_zero, one_mul]
          change (2 : ℤ) ∣ (-p.z.re) + (-p.z.im); omega
        · right; refine ⟨by rw [H_inv_k, hp]; decide, ?_⟩
          rw [H_inv_z, hp]
          have h2 : -(2 : ZMod 4) = 2 := by decide
          rw [h2, iPow_two, neg_one_mul, neg_neg]
          exact hps }
  | .inr 3 =>
    { carrier := {p | (p.k = 0 ∨ p.k = 2) ∧ (2 : ℤ) ∣ p.z.re + p.z.im}
      one_mem' := ⟨Or.inl rfl, ⟨0, rfl⟩⟩
      mul_mem' := by
        rintro p q ⟨hp, hps⟩ ⟨hq, hqs⟩
        refine ⟨by rw [H_mul_k]; rcases hp with hp | hp <;> rcases hq with hq | hq <;>
          rw [hp, hq] <;> decide, ?_⟩
        have hq' := (two_dvd_iPow_add p.k q.z).mpr hqs
        rw [H_mul_z]
        change (2 : ℤ) ∣ (p.z.re + (iPow p.k * q.z).re) + (p.z.im + (iPow p.k * q.z).im)
        omega
      inv_mem' := by
        rintro p ⟨hp, hps⟩
        refine ⟨by rw [H_inv_k]; rcases hp with hp | hp <;> rw [hp] <;> decide, ?_⟩
        have hp' := (two_dvd_iPow_add (-p.k) p.z).mpr hps
        rw [H_inv_z]
        change (2 : ℤ) ∣ (-(iPow (-p.k) * p.z).re) + (-(iPow (-p.k) * p.z).im)
        omega }
  | .inr 4 =>
    { carrier := {p | p.k = 0 ∨ p.k = 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro p q hp hq
        change (p * q).k = 0 ∨ (p * q).k = 2
        rw [H_mul_k]; rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] <;> decide
      inv_mem' := by
        rintro p hp
        change (p⁻¹).k = 0 ∨ (p⁻¹).k = 2
        rw [H_inv_k]; rcases hp with hp | hp <;> rw [hp] <;> decide }
  | .inr 5 =>
    { carrier := {p | (2 : ℤ) ∣ p.z.re + p.z.im}
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by
        rintro p q hps hqs
        have hq' := (two_dvd_iPow_add p.k q.z).mpr hqs
        change (2 : ℤ) ∣ (p * q).z.re + (p * q).z.im
        rw [H_mul_z]
        change (2 : ℤ) ∣ (p.z.re + (iPow p.k * q.z).re) + (p.z.im + (iPow p.k * q.z).im)
        change (2 : ℤ) ∣ p.z.re + p.z.im at hps
        omega
      inv_mem' := by
        rintro p hps
        have hp' := (two_dvd_iPow_add (-p.k) p.z).mpr hps
        change (2 : ℤ) ∣ (p⁻¹).z.re + (p⁻¹).z.im
        rw [H_inv_z]
        change (2 : ℤ) ∣ (-(iPow (-p.k) * p.z).re) + (-(iPow (-p.k) * p.z).im)
        omega }
  | .inr 6 =>
    { carrier := {p | (2 : ℤ) ∣ p.z.re + p.z.im + (p.k.val : ℤ)}
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by
        rintro p q hps hqs
        have hq_par := two_dvd_iPow_sub_sum p.k q.z
        have hk_par : (2 : ℤ) ∣ ((p.k + q.k).val : ℤ) - (p.k.val : ℤ) - (q.k.val : ℤ) := by
          rcases zmod4_eq p.k with hp | hp | hp | hp <;> rcases zmod4_eq q.k with hq | hq | hq | hq <;>
            rw [hp, hq] <;> decide
        change (2 : ℤ) ∣ (p.z.re + (iPow p.k * q.z).re) + (p.z.im + (iPow p.k * q.z).im) +
          ((p.k + q.k).val : ℤ)
        change (2 : ℤ) ∣ p.z.re + p.z.im + (p.k.val : ℤ) at hps
        change (2 : ℤ) ∣ q.z.re + q.z.im + (q.k.val : ℤ) at hqs
        omega
      inv_mem' := by
        rintro p hps
        have hp_par := two_dvd_iPow_sub_sum (-p.k) p.z
        have hk_par : (2 : ℤ) ∣ ((-p.k).val : ℤ) - (p.k.val : ℤ) := by
          rcases zmod4_eq p.k with hp | hp | hp | hp <;> rw [hp] <;> decide
        change (2 : ℤ) ∣ -(iPow (-p.k) * p.z).re + -(iPow (-p.k) * p.z).im + ((-p.k).val : ℤ)
        change (2 : ℤ) ∣ p.z.re + p.z.im + (p.k.val : ℤ) at hps
        omega }
  | .inr 7 => ⊤

private lemma M_normal (k : Ideal GaussianInt ⊕ Fin 8) : (M k).Normal where
  conj_mem p hp g := by
    rw [H_conj_gen]
    match k with
    | .inl I =>
      rcases hp with ⟨hpk, hpz⟩
      refine ⟨hpk, ?_⟩
      rw [hpk, iPow_zero, sub_self, zero_mul, add_zero]
      exact I.mul_mem_left _ hpz
    | .inr 0 =>
      rcases hp with ⟨hpk, hpr, hpi⟩
      refine ⟨hpk, ?_⟩
      have h1 := (two_dvd_iPow_both g.k p.z).mpr ⟨hpr, hpi⟩
      have h2 := two_dvd_conj_both p.k hpk g.z
      exact ⟨dvd_add h1.1 h2.1, dvd_add h1.2 h2.2⟩
    | .inr 1 =>
      rcases hp with ⟨hpk, hpr, hpi⟩ | ⟨hpk, hpr, hpi⟩
      · left; refine ⟨hpk, ?_⟩
        rw [hpk, iPow_zero, sub_self, zero_mul, add_zero]
        exact (two_dvd_iPow_both g.k p.z).mpr ⟨hpr, hpi⟩
      · right; refine ⟨hpk, ?_⟩
        have h1 := (two_dvd_iPow_both g.k (p.z - ⟨1, 1⟩)).mpr
          ⟨by rw [g_re_sub]; exact hpr, by rw [g_im_sub]; exact hpi⟩
        have h2 := two_dvd_conj_both p.k (Or.inr hpk) g.z
        have h3 : (2 : ℤ) ∣ (iPow g.k * ⟨1, 1⟩).re - 1 ∧ (2 : ℤ) ∣ (iPow g.k * ⟨1, 1⟩).im - 1 := by
          rcases zmod4_eq g.k with hg | hg | hg | hg <;> rw [hg] <;> decide
        have heq : iPow g.k * p.z = iPow g.k * (p.z - ⟨1, 1⟩) + iPow g.k * ⟨1, 1⟩ := by ring
        rw [heq]
        change (2 : ℤ) ∣ ((iPow g.k * (p.z - ⟨1, 1⟩)).re + (iPow g.k * ⟨1, 1⟩).re +
            ((1 - iPow p.k) * g.z).re) - 1 ∧
          (2 : ℤ) ∣ ((iPow g.k * (p.z - ⟨1, 1⟩)).im + (iPow g.k * ⟨1, 1⟩).im +
            ((1 - iPow p.k) * g.z).im) - 1
        omega
    | .inr 2 =>
      rcases hp with ⟨hpk, hps⟩ | ⟨hpk, hps⟩
      · left; refine ⟨hpk, ?_⟩
        rw [hpk, iPow_zero, sub_self, zero_mul, add_zero]
        exact (two_dvd_iPow_add g.k p.z).mpr hps
      · right; refine ⟨hpk, ?_⟩
        have h1 := two_dvd_iPow_sub_sum g.k p.z
        have h2 := two_dvd_conj_diff p.k g.z
        change (2 : ℤ) ∣ ((iPow g.k * p.z).re + ((1 - iPow p.k) * g.z).re) +
          ((iPow g.k * p.z).im + ((1 - iPow p.k) * g.z).im) + 1
        omega
    | .inr 3 =>
      rcases hp with ⟨hpk, hps⟩
      refine ⟨hpk, ?_⟩
      have h1 := (two_dvd_iPow_add g.k p.z).mpr hps
      have h2 := two_dvd_conj_diff p.k g.z
      change (2 : ℤ) ∣ ((iPow g.k * p.z).re + ((1 - iPow p.k) * g.z).re) +
        ((iPow g.k * p.z).im + ((1 - iPow p.k) * g.z).im)
      omega
    | .inr 4 => exact hp
    | .inr 5 =>
      have h1 := (two_dvd_iPow_add g.k p.z).mpr hp
      have h2 := two_dvd_conj_diff p.k g.z
      change (2 : ℤ) ∣ ((iPow g.k * p.z).re + ((1 - iPow p.k) * g.z).re) +
        ((iPow g.k * p.z).im + ((1 - iPow p.k) * g.z).im)
      omega
    | .inr 6 =>
      have h1 := two_dvd_iPow_sub_sum g.k p.z
      have h2 := two_dvd_conj_diff p.k g.z
      change (2 : ℤ) ∣ ((iPow g.k * p.z).re + ((1 - iPow p.k) * g.z).re) +
        ((iPow g.k * p.z).im + ((1 - iPow p.k) * g.z).im) + (p.k.val : ℤ)
      change (2 : ℤ) ∣ p.z.re + p.z.im + (p.k.val : ℤ) at hp
      omega
    | .inr 7 => trivial

private lemma two_mem_of_k2 (N : Subgroup H) [N.Normal] (w : GaussianInt) (hw : (⟨w, 2⟩ : H) ∈ N) :
    (⟨2, 0⟩ : H) ∈ N := by
  have hc := ‹N.Normal›.conj_mem (⟨w, 2⟩ : H) hw ⟨1, 0⟩
  rw [H_conj_trans] at hc
  have hm := N.mul_mem hc (N.inv_mem hw)
  convert hm using 1
  refine H_ext ?_ (by rw [H_mul_k, H_inv_k]; change (0 : ZMod 4) = 2 + -2; decide)
  rw [H_mul_z, H_inv_z]
  have h2 : -(2 : ZMod 4) = 2 := by decide
  rw [h2, iPow_two]
  change (2 : GaussianInt) = (w + (1 - (-1)) * 1) + (-1) * -((-1) * w)
  ring

private lemma one_add_i_mem_of_k1 (N : Subgroup H) [N.Normal] (w : GaussianInt) (hw : (⟨w, 1⟩ : H) ∈ N) :
    (⟨⟨1, 1⟩, 0⟩ : H) ∈ N := by
  have hc := ‹N.Normal›.conj_mem (⟨w, 1⟩ : H) hw ⟨1, 0⟩
  rw [H_conj_trans] at hc
  have hm := N.mul_mem hc (N.inv_mem hw)
  have hmem : (⟨⟨1, -1⟩, 0⟩ : H) ∈ N := by
    convert hm using 1
    refine H_ext ?_ (by rw [H_mul_k, H_inv_k]; change (0 : ZMod 4) = 1 + -1; decide)
    rw [H_mul_z, H_inv_z]
    have h1 : -(1 : ZMod 4) = 3 := by decide
    rw [h1, iPow_one, iPow_three]
    symm
    refine g_ext ?_ ?_
    · rw [g_re_add, g_re_add, g_re_mul, g_re_mul, g_re_neg, g_re_mul]; dsimp; ring
    · rw [g_im_add, g_im_add, g_im_mul, g_im_mul, g_im_neg, g_im_mul]; dsimp; ring
  have h := (idealOf N).mul_mem_left ⟨0, 1⟩ hmem
  change (⟨⟨0, 1⟩ * ⟨1, -1⟩, 0⟩ : H) ∈ N at h
  have heq : (⟨0, 1⟩ : GaussianInt) * ⟨1, -1⟩ = ⟨1, 1⟩ :=
    g_ext (by rw [g_re_mul]; decide) (by rw [g_im_mul]; decide)
  rwa [heq] at h

private lemma relH_subset_M (k : Ideal GaussianInt ⊕ Fin 8) :
    (e '' relators k) ⊆ (M k : Set H) := by
  rintro _ ⟨g, hg, rfl⟩
  match k with
  | .inl I =>
    rcases hg with ⟨z, hz, rfl⟩
    rw [e_xG_yG]; exact ⟨rfl, hz⟩
  | .inr 0 =>
    change g ∈ ({b ^ 2} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
    rw [e_b2]; exact ⟨Or.inr rfl, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | .inr 1 =>
    change g ∈ ({(a * b) ^ 2} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
    rw [e_ab2]; exact Or.inr ⟨rfl, ⟨0, by decide⟩, ⟨-1, by decide⟩⟩
  | .inr 2 =>
    change g ∈ ({a} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
    rw [e_a]; exact Or.inr ⟨rfl, ⟨1, by decide⟩⟩
  | .inr 3 =>
    change g ∈ ({b ^ 2, a * b * a⁻¹ * b⁻¹} : Set _) at hg
    rcases hg with rfl | rfl
    · rw [e_b2]; exact ⟨Or.inr rfl, ⟨0, rfl⟩⟩
    · rw [e_comm]; exact ⟨Or.inl rfl, ⟨0, by decide⟩⟩
  | .inr 4 =>
    change g ∈ ({a, b ^ 2} : Set _) at hg
    rcases hg with rfl | rfl
    · rw [e_a]; exact Or.inr rfl
    · rw [e_b2]; exact Or.inr rfl
  | .inr 5 =>
    change g ∈ ({b} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
    rw [e_b]; exact ⟨0, rfl⟩
  | .inr 6 =>
    change g ∈ ({a * b} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
    rw [e_ab]; exact ⟨2, by decide⟩
  | .inr 7 => trivial

private lemma M_le_normalClosure (k : Ideal GaussianInt ⊕ Fin 8) :
    M k ≤ Subgroup.normalClosure (e '' relators k) := by
  set N := Subgroup.normalClosure (e '' relators k)
  have : N.Normal := Subgroup.normalClosure_normal
  have hsub : ∀ g ∈ relators k, e g ∈ N := fun g hg =>
    Subgroup.subset_normalClosure ⟨g, hg, rfl⟩
  match k with
  | .inl I =>
    intro p ⟨hpk, hpz⟩
    cases p with | mk z k =>
    change k = 0 at hpk; subst hpk
    rw [← e_xG_yG z]; exact hsub _ ⟨z, hpz, rfl⟩
  | .inr 0 =>
    have hb2 : (⟨0, 2⟩ : H) ∈ N := by
      have := hsub (b ^ 2) (by simp [relators, extraRelators]); rwa [e_b2] at this
    have h2 : (2 : GaussianInt) ∈ idealOf N := two_mem_of_k2 N 0 hb2
    intro p ⟨hpk, hpr, hpi⟩
    have hz : (⟨p.z, 0⟩ : H) ∈ N :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2) ((span_two_mem p.z).mpr ⟨hpr, hpi⟩)
    rcases hpk with h0 | h2k
    · rw [H_split p, h0]; exact N.mul_mem hz N.one_mem
    · rw [H_split p, h2k]; exact N.mul_mem hz hb2
  | .inr 1 =>
    have hab2 : (⟨⟨1, -1⟩, 2⟩ : H) ∈ N := by
      have := hsub ((a * b) ^ 2) (by simp [relators, extraRelators]); rwa [e_ab2] at this
    have h2 : (2 : GaussianInt) ∈ idealOf N := two_mem_of_k2 N ⟨1, -1⟩ hab2
    have hI : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2) ((span_two_mem z).mpr hz)
    intro p hp
    rcases hp with ⟨h0, hpr, hpi⟩ | ⟨h2k, hpr, hpi⟩
    · rw [H_split p, h0]; exact N.mul_mem (hI p.z ⟨hpr, hpi⟩) N.one_mem
    · have hdiff : (⟨p.z - ⟨1, -1⟩, 0⟩ : H) ∈ N := hI _
        ⟨by change (2 : ℤ) ∣ p.z.re - 1; omega,
         by change (2 : ℤ) ∣ p.z.im - (-1); omega⟩
      have heq : p = ⟨p.z - ⟨1, -1⟩, 0⟩ * ⟨⟨1, -1⟩, 2⟩ :=
        H_ext (by change p.z = (p.z - ⟨1, -1⟩) + iPow 0 * ⟨1, -1⟩; rw [iPow_zero]; ring)
              (by change p.k = 0 + 2; rw [h2k, zero_add])
      rw [heq]; exact N.mul_mem hdiff hab2
  | .inr 2 =>
    have haH : (⟨1, 2⟩ : H) ∈ N := by
      have := hsub a (by simp [relators, extraRelators]); rwa [e_a] at this
    have h1i : (⟨1, 1⟩ : GaussianInt) ∈ idealOf N := by
      have hc := ‹N.Normal›.conj_mem (⟨1, 2⟩ : H) haH ⟨0, 1⟩
      have hm := N.mul_mem haH hc
      have h1mi : (⟨⟨1, -1⟩, 0⟩ : H) ∈ N := by
        convert hm using 1; rw [H_conj_b, H_eq_iff]; decide
      have := (idealOf N).mul_mem_left ⟨0, 1⟩ h1mi
      convert this using 1; exact g_ext (by rw [g_re_mul]; decide) (by rw [g_im_mul]; decide)
    have hI : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re + z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1i) ((span_one_add_i_mem z).mpr hz)
    intro p hp
    rcases hp with ⟨h0, hps⟩ | ⟨h2k, hps⟩
    · rw [H_split p, h0]; exact N.mul_mem (hI p.z hps) N.one_mem
    · have hdiff : (⟨p.z - 1, 0⟩ : H) ∈ N := hI _
        (by change (2 : ℤ) ∣ (p.z.re - 1) + (p.z.im - 0); omega)
      have heq : p = ⟨p.z - 1, 0⟩ * ⟨1, 2⟩ :=
        H_ext (by change p.z = (p.z - 1) + iPow 0 * 1; rw [iPow_zero]; ring)
              (by change p.k = 0 + 2; rw [h2k, zero_add])
      rw [heq]; exact N.mul_mem hdiff haH
  | .inr 3 =>
    have hb2 : (⟨0, 2⟩ : H) ∈ N := by
      have := hsub (b ^ 2) (by simp [relators, extraRelators]); rwa [e_b2] at this
    have hcomm : (⟨⟨1, -1⟩, 0⟩ : H) ∈ N := by
      have := hsub (a * b * a⁻¹ * b⁻¹) (by simp [relators, extraRelators]); rwa [e_comm] at this
    have h1i : (⟨1, 1⟩ : GaussianInt) ∈ idealOf N := by
      have := (idealOf N).mul_mem_left ⟨0, 1⟩ hcomm
      convert this using 1; exact g_ext (by rw [g_re_mul]; decide) (by rw [g_im_mul]; decide)
    have hI : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re + z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1i) ((span_one_add_i_mem z).mpr hz)
    intro p ⟨hpk, hps⟩
    rcases hpk with h0 | h2k
    · rw [H_split p, h0]; exact N.mul_mem (hI p.z hps) N.one_mem
    · rw [H_split p, h2k]; exact N.mul_mem (hI p.z hps) hb2
  | .inr 4 =>
    have haH : (⟨1, 2⟩ : H) ∈ N := by
      have := hsub a (by simp [relators, extraRelators]); rwa [e_a] at this
    have hb2 : (⟨0, 2⟩ : H) ∈ N := by
      have := hsub (b ^ 2) (by simp [relators, extraRelators]); rwa [e_b2] at this
    have h1 : (1 : GaussianInt) ∈ idealOf N := by
      have hm := N.mul_mem haH hb2
      change (⟨1, 0⟩ : H) ∈ N
      convert hm using 1; rw [H_eq_iff]; decide
    have hI : ∀ z : GaussianInt, (⟨z, 0⟩ : H) ∈ N := fun z => by
      have hm : z * (1 : GaussianInt) ∈ idealOf N := (idealOf N).mul_mem_left z h1
      rwa [mul_one] at hm
    intro p hpk
    rcases hpk with h0 | h2k
    · rw [H_split p, h0]; exact N.mul_mem (hI p.z) N.one_mem
    · rw [H_split p, h2k]; exact N.mul_mem (hI p.z) hb2
  | .inr 5 =>
    have hbH : (⟨0, 1⟩ : H) ∈ N := by
      have := hsub b (by simp [relators, extraRelators]); rwa [e_b] at this
    have h1i : (⟨1, 1⟩ : GaussianInt) ∈ idealOf N := one_add_i_mem_of_k1 N 0 hbH
    have hI : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re + z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1i) ((span_one_add_i_mem z).mpr hz)
    intro p hps
    rw [H_split p]
    exact N.mul_mem (hI p.z hps) (by rw [← H_b_val p.k]; exact N.pow_mem hbH p.k.val)
  | .inr 6 =>
    have habH : (⟨1, 3⟩ : H) ∈ N := by
      have := hsub (a * b) (by simp [relators, extraRelators]); rwa [e_ab] at this
    have hk1 : (⟨⟨0, -1⟩, 1⟩ : H) ∈ N := by
      have hm := N.inv_mem habH
      convert hm using 1; rw [H_eq_iff]; decide
    have h1i : (⟨1, 1⟩ : GaussianInt) ∈ idealOf N := one_add_i_mem_of_k1 N ⟨0, -1⟩ hk1
    have hI : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re + z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1i) ((span_one_add_i_mem z).mpr hz)
    have h101 : (⟨⟨1, 0⟩, 1⟩ : H) ∈ N := by
      have heq : (⟨⟨1, 0⟩, 1⟩ : H) = ⟨⟨1, 1⟩, 0⟩ * ⟨⟨0, -1⟩, 1⟩ := by rw [H_eq_iff]; decide
      rw [heq]; exact N.mul_mem (hI ⟨1, 1⟩ ⟨1, by decide⟩) hk1
    have hpow : ∀ k : ZMod 4, (⟨⟨(k.val : ℤ), 0⟩, k⟩ : H) ∈ N := by
      intro k
      rcases zmod4_eq k with rfl | rfl | rfl | rfl
      · exact N.one_mem
      · exact h101
      · have heq : (⟨⟨((2 : ZMod 4).val : ℤ), 0⟩, 2⟩ : H) =
            ⟨⟨1, -1⟩, 0⟩ * (⟨⟨1, 0⟩, 1⟩ * ⟨⟨1, 0⟩, 1⟩) := by rw [H_eq_iff]; decide
        rw [heq]; exact N.mul_mem (hI ⟨1, -1⟩ ⟨0, by decide⟩) (N.mul_mem h101 h101)
      · have heq : (⟨⟨((3 : ZMod 4).val : ℤ), 0⟩, 3⟩ : H) =
            ⟨⟨2, 0⟩, 0⟩ * ⟨1, 3⟩ := by rw [H_eq_iff]; decide
        rw [heq]; exact N.mul_mem (hI ⟨2, 0⟩ ⟨1, by decide⟩) habH
    intro p hps
    have heq : p = ⟨p.z - ⟨(p.k.val : ℤ), 0⟩, 0⟩ * ⟨⟨(p.k.val : ℤ), 0⟩, p.k⟩ :=
      H_ext (by change p.z = (p.z - ⟨(p.k.val : ℤ), 0⟩) + iPow 0 * ⟨(p.k.val : ℤ), 0⟩
                rw [iPow_zero]; ring)
            (by change p.k = 0 + p.k; ring)
    rw [heq]
    refine N.mul_mem (hI _ ?_) (hpow p.k)
    change (2 : ℤ) ∣ (p.z.re - (p.k.val : ℤ)) + (p.z.im - 0)
    change (2 : ℤ) ∣ p.z.re + p.z.im + (p.k.val : ℤ) at hps
    omega
  | .inr 7 =>
    have haH : (⟨1, 2⟩ : H) ∈ N := by
      have := hsub a (by simp [relators, extraRelators]); rwa [e_a] at this
    have hbH : (⟨0, 1⟩ : H) ∈ N := by
      have := hsub b (by simp [relators, extraRelators]); rwa [e_b] at this
    have h1 : (1 : GaussianInt) ∈ idealOf N := by
      have hm := N.mul_mem haH (N.pow_mem hbH 2)
      change (⟨1, 0⟩ : H) ∈ N
      convert hm using 1; rw [H_eq_iff]; decide
    intro p _
    rw [H_split p]
    exact N.mul_mem (by have hm : p.z * 1 ∈ idealOf N := (idealOf N).mul_mem_left p.z h1; rwa [mul_one] at hm)
      (by rw [← H_b_val p.k]; exact N.pow_mem hbH p.k.val)

private lemma normalClosure_eq_M (k : Ideal GaussianInt ⊕ Fin 8) :
    Subgroup.normalClosure (e '' relators k) = M k := by
  apply le_antisymm
  · have := M_normal k
    exact Subgroup.normalClosure_le_normal (relH_subset_M k)
  · exact M_le_normalClosure k

private lemma M_injective : Function.Injective M := by
  have no_k2_in_inl : ∀ (I : Ideal GaussianInt) (j : Fin 8), M (.inl I) ≠ M (.inr j) := by
    intro I j h
    have h2 : ∀ j : Fin 8, ∃ p ∈ M (.inr j), p.k = 2 := by
      intro j; fin_cases j
      · exact ⟨⟨0, 2⟩, ⟨Or.inr rfl, ⟨0, rfl⟩, ⟨0, rfl⟩⟩, rfl⟩
      · exact ⟨⟨⟨1, 1⟩, 2⟩, Or.inr ⟨rfl, ⟨0, by decide⟩, ⟨0, by decide⟩⟩, rfl⟩
      · exact ⟨⟨1, 2⟩, Or.inr ⟨rfl, ⟨1, by decide⟩⟩, rfl⟩
      · exact ⟨⟨0, 2⟩, ⟨Or.inr rfl, ⟨0, rfl⟩⟩, rfl⟩
      · exact ⟨⟨0, 2⟩, Or.inr rfl, rfl⟩
      · exact ⟨⟨0, 2⟩, ⟨0, rfl⟩, rfl⟩
      · exact ⟨⟨0, 2⟩, ⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨0, 2⟩, trivial, rfl⟩
    obtain ⟨p, hp, hpk⟩ := h2 j
    rw [← h] at hp
    have : p.k = 0 := hp.1
    rw [hpk] at this
    exact absurd this (by decide)
  intro k₁ k₂ h
  match k₁, k₂ with
  | .inl I₁, .inl I₂ =>
    congr 1; ext z
    have := SetLike.ext_iff.mp h ⟨z, 0⟩
    simpa [M] using this
  | .inl I, .inr j => exact absurd h (no_k2_in_inl I j)
  | .inr j, .inl I => exact absurd h.symm (no_k2_in_inl I j)
  | .inr j₁, .inr j₂ =>
    congr 1
    have h01 : (⟨0, 1⟩ : H) ∈ M (.inr j₁) ↔ (⟨0, 1⟩ : H) ∈ M (.inr j₂) := by rw [h]
    have h13 : (⟨1, 3⟩ : H) ∈ M (.inr j₁) ↔ (⟨1, 3⟩ : H) ∈ M (.inr j₂) := by rw [h]
    have h02 : (⟨0, 2⟩ : H) ∈ M (.inr j₁) ↔ (⟨0, 2⟩ : H) ∈ M (.inr j₂) := by rw [h]
    have h10 : (⟨1, 0⟩ : H) ∈ M (.inr j₁) ↔ (⟨1, 0⟩ : H) ∈ M (.inr j₂) := by rw [h]
    have h11 : (⟨⟨1, 1⟩, 0⟩ : H) ∈ M (.inr j₁) ↔ (⟨⟨1, 1⟩, 0⟩ : H) ∈ M (.inr j₂) := by rw [h]
    let sig : Fin 8 → Bool × Bool × Bool × Bool × Bool :=
      ![(false, false, true, false, false),
        (false, false, false, false, false),
        (false, false, false, false, true),
        (false, false, true, false, true),
        (false, false, true, true, true),
        (true, false, true, false, true),
        (false, true, true, false, true),
        (true, true, true, true, true)]
    have hsig : ∀ j : Fin 8,
        ((⟨0, 1⟩ : H) ∈ M (.inr j) ↔ (sig j).1 = true) ∧
        ((⟨1, 3⟩ : H) ∈ M (.inr j) ↔ (sig j).2.1 = true) ∧
        ((⟨0, 2⟩ : H) ∈ M (.inr j) ↔ (sig j).2.2.1 = true) ∧
        ((⟨1, 0⟩ : H) ∈ M (.inr j) ↔ (sig j).2.2.2.1 = true) ∧
        ((⟨⟨1, 1⟩, 0⟩ : H) ∈ M (.inr j) ↔ (sig j).2.2.2.2 = true) := by
      intro j; fin_cases j <;> simp [M, sig] <;> decide
    have s1 := hsig j₁
    have s2 := hsig j₂
    have heq : sig j₁ = sig j₂ := by
      have c1 : (sig j₁).1 = (sig j₂).1 := Bool.eq_iff_iff.mpr (s1.1.symm.trans (h01.trans s2.1))
      have c2 : (sig j₁).2.1 = (sig j₂).2.1 := Bool.eq_iff_iff.mpr (s1.2.1.symm.trans (h13.trans s2.2.1))
      have c3 : (sig j₁).2.2.1 = (sig j₂).2.2.1 := Bool.eq_iff_iff.mpr (s1.2.2.1.symm.trans (h02.trans s2.2.2.1))
      have c4 : (sig j₁).2.2.2.1 = (sig j₂).2.2.2.1 := Bool.eq_iff_iff.mpr (s1.2.2.2.1.symm.trans (h10.trans s2.2.2.2.1))
      have c5 : (sig j₁).2.2.2.2 = (sig j₂).2.2.2.2 := Bool.eq_iff_iff.mpr (s1.2.2.2.2.symm.trans (h11.trans s2.2.2.2.2))
      exact Prod.ext c1 (Prod.ext c2 (Prod.ext c3 (Prod.ext c4 c5)))
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd heq (by decide)

private lemma exists_M_eq (N : Subgroup H) [N.Normal] : ∃ k, N = M k := by
  by_cases h1 : ∃ w : GaussianInt, (⟨w, 1⟩ : H) ∈ N
  · obtain ⟨w, hw⟩ := h1
    have h1i : (⟨1, 1⟩ : GaussianInt) ∈ idealOf N := one_add_i_mem_of_k1 N w hw
    have hI : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re + z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1i) ((span_one_add_i_mem z).mpr hz)
    by_cases h10 : (⟨1, 0⟩ : H) ∈ N
    · refine ⟨.inr 7, ?_⟩
      ext p; simp only [M, Subgroup.mem_top, iff_true]
      have hIall : ∀ z : GaussianInt, (⟨z, 0⟩ : H) ∈ N := fun z => by
        have hm : z * (1 : GaussianInt) ∈ idealOf N := (idealOf N).mul_mem_left z h10
        rwa [mul_one] at hm
      have hb : (⟨0, 1⟩ : H) ∈ N := by
        have : (⟨0, 1⟩ : H) = ⟨-w, 0⟩ * ⟨w, 1⟩ :=
          H_ext (by change 0 = -w + iPow 0 * w; rw [iPow_zero]; ring) (zero_add _).symm
        rw [this]; exact N.mul_mem (hIall (-w)) hw
      rw [H_split p]
      exact N.mul_mem (hIall p.z) (by rw [← H_b_val p.k]; exact N.pow_mem hb p.k.val)
    · by_cases hb : (⟨0, 1⟩ : H) ∈ N
      · refine ⟨.inr 5, ?_⟩
        apply le_antisymm
        · intro p hp
          change (2 : ℤ) ∣ p.z.re + p.z.im
          by_contra hodd
          have hbk : (⟨0, p.k⟩ : H) ∈ N := by rw [← H_b_val p.k]; exact N.pow_mem hb p.k.val
          have hz : (⟨p.z, 0⟩ : H) ∈ N := by
            have : (⟨p.z, 0⟩ : H) = p * (⟨0, p.k⟩ : H)⁻¹ :=
              H_ext (by change p.z = p.z + iPow p.k * -(iPow (-p.k) * 0); ring)
                    (by change 0 = p.k + -p.k; ring)
            rw [this]; exact N.mul_mem hp (N.inv_mem hbk)
          have hdiff : (⟨1 - p.z, 0⟩ : H) ∈ N := hI _
            (by change (2 : ℤ) ∣ (1 - p.z.re) + (0 - p.z.im); omega)
          have : (⟨1, 0⟩ : H) = ⟨1 - p.z, 0⟩ * ⟨p.z, 0⟩ := by
            rw [H_mul_k0]; exact H_ext (by ring) rfl
          exact h10 (this ▸ N.mul_mem hdiff hz)
        · intro p hps
          rw [H_split p]
          exact N.mul_mem (hI p.z hps) (by rw [← H_b_val p.k]; exact N.pow_mem hb p.k.val)
      · refine ⟨.inr 6, ?_⟩
        have hw_odd : ¬ (2 : ℤ) ∣ w.re + w.im := by
          intro hev
          have : (⟨0, 1⟩ : H) = ⟨-w, 0⟩ * ⟨w, 1⟩ :=
            H_ext (by change 0 = -w + iPow 0 * w; rw [iPow_zero]; ring) (zero_add _).symm
          exact hb (this ▸ N.mul_mem (hI (-w) (by change (2 : ℤ) ∣ -w.re + -w.im; omega)) hw)
        have h101 : (⟨⟨1, 0⟩, 1⟩ : H) ∈ N := by
          have : (⟨⟨1, 0⟩, 1⟩ : H) = ⟨1 - w, 0⟩ * ⟨w, 1⟩ :=
            H_ext (by change 1 = (1 - w) + iPow 0 * w; rw [iPow_zero]; ring) (zero_add _).symm
          rw [this]
          exact N.mul_mem (hI (1 - w) (by change (2 : ℤ) ∣ (1 - w.re) + (0 - w.im); omega)) hw
        have hpow : ∀ k : ZMod 4, (⟨⟨(k.val : ℤ), 0⟩, k⟩ : H) ∈ N := by
          intro k
          rcases zmod4_eq k with rfl | rfl | rfl | rfl
          · exact N.one_mem
          · exact h101
          · have heq : (⟨⟨((2 : ZMod 4).val : ℤ), 0⟩, 2⟩ : H) =
                ⟨⟨1, -1⟩, 0⟩ * (⟨⟨1, 0⟩, 1⟩ * ⟨⟨1, 0⟩, 1⟩) := by rw [H_eq_iff]; decide
            rw [heq]; exact N.mul_mem (hI ⟨1, -1⟩ ⟨0, by decide⟩) (N.mul_mem h101 h101)
          · have heq : (⟨⟨((3 : ZMod 4).val : ℤ), 0⟩, 3⟩ : H) =
                ⟨⟨3, -1⟩, 0⟩ * (⟨⟨1, 0⟩, 1⟩ * (⟨⟨1, 0⟩, 1⟩ * ⟨⟨1, 0⟩, 1⟩)) := by rw [H_eq_iff]; decide
            rw [heq]; exact N.mul_mem (hI ⟨3, -1⟩ ⟨1, by decide⟩) (N.mul_mem h101 (N.mul_mem h101 h101))
        apply le_antisymm
        · intro p hp
          change (2 : ℤ) ∣ p.z.re + p.z.im + (p.k.val : ℤ)
          by_contra hodd
          have hz : (⟨p.z - ⟨(p.k.val : ℤ), 0⟩, 0⟩ : H) ∈ N := by
            have heq : (⟨p.z - ⟨(p.k.val : ℤ), 0⟩, 0⟩ : H) = p * (⟨⟨(p.k.val : ℤ), 0⟩, p.k⟩ : H)⁻¹ :=
              H_ext (by rw [H_mul_z, H_inv_z]
                        calc p.z - ⟨(p.k.val : ℤ), 0⟩
                            = p.z - (iPow p.k * iPow (-p.k)) * ⟨(p.k.val : ℤ), 0⟩ := by
                              rw [iPow_mul_neg, one_mul]
                          _ = p.z + iPow p.k * -(iPow (-p.k) * ⟨(p.k.val : ℤ), 0⟩) := by ring)
                    (by rw [H_mul_k, H_inv_k, add_neg_cancel])
            rw [heq]; exact N.mul_mem hp (N.inv_mem (hpow p.k))
          have hdiff : (⟨1 - (p.z - ⟨(p.k.val : ℤ), 0⟩), 0⟩ : H) ∈ N := hI _
            (by change (2 : ℤ) ∣ (1 - (p.z.re - (p.k.val : ℤ))) + (0 - (p.z.im - 0)); omega)
          have : (⟨1, 0⟩ : H) = ⟨1 - (p.z - ⟨(p.k.val : ℤ), 0⟩), 0⟩ *
              ⟨p.z - ⟨(p.k.val : ℤ), 0⟩, 0⟩ := by rw [H_mul_k0]; exact H_ext (by ring) rfl
          exact h10 (this ▸ N.mul_mem hdiff hz)
        · rw [← normalClosure_eq_M (.inr 6)]
          refine Subgroup.normalClosure_le_normal ?_
          rintro _ ⟨g, hg, rfl⟩
          change g ∈ ({a * b} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
          rw [e_ab]
          have : (⟨1, 3⟩ : H) = ⟨⟨1, -1⟩, 0⟩ * (⟨⟨1, 0⟩, 1⟩ : H)⁻¹ := by rw [H_eq_iff]; decide
          rw [this]; exact N.mul_mem (hI ⟨1, -1⟩ ⟨0, by decide⟩) (N.inv_mem h101)
  · by_cases h2 : ∃ w : GaussianInt, (⟨w, 2⟩ : H) ∈ N
    · obtain ⟨w, hw⟩ := h2
      have hno13 : ∀ p ∈ N, p.k = 0 ∨ p.k = 2 := by
        intro p hp
        rcases zmod4_eq p.k with hk | hk | hk | hk
        · left; exact hk
        · exact absurd ⟨p.z, by cases p; simp at hk; subst hk; exact hp⟩ h1
        · right; exact hk
        · refine absurd ⟨(p⁻¹).z, ?_⟩ h1
          have hinvk : (p⁻¹).k = 1 := by rw [H_inv_k, hk]; decide
          have hp' := N.inv_mem hp
          cases hp_eq : p⁻¹ with | mk z' k' =>
            rw [hp_eq] at hp' hinvk; dsimp at hinvk; subst hinvk; exact hp'
      have h2m : (2 : GaussianInt) ∈ idealOf N := two_mem_of_k2 N w hw
      have hI2 : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2m) ((span_two_mem z).mpr hz)
      by_cases h10 : (⟨1, 0⟩ : H) ∈ N
      · refine ⟨.inr 4, ?_⟩
        apply le_antisymm
        · exact fun p hp => hno13 p hp
        · rw [← normalClosure_eq_M (.inr 4)]
          refine Subgroup.normalClosure_le_normal ?_
          rintro _ ⟨g, hg, rfl⟩
          change g ∈ ({a, b ^ 2} : Set _) at hg
          have hIall : ∀ z : GaussianInt, (⟨z, 0⟩ : H) ∈ N := fun z => by
            have hm : z * (1 : GaussianInt) ∈ idealOf N := (idealOf N).mul_mem_left z h10
            rwa [mul_one] at hm
          have hb2 : (⟨0, 2⟩ : H) ∈ N := by
            have : (⟨0, 2⟩ : H) = ⟨-w, 0⟩ * ⟨w, 2⟩ :=
              H_ext (by change 0 = -w + iPow 0 * w; rw [iPow_zero]; ring) (zero_add _).symm
            rw [this]; exact N.mul_mem (hIall (-w)) hw
          rcases hg with rfl | rfl
          · rw [e_a]
            have : (⟨1, 2⟩ : H) = ⟨1, 0⟩ * ⟨0, 2⟩ :=
              H_ext (by change 1 = 1 + iPow 0 * 0; ring) (zero_add _).symm
            rw [this]; exact N.mul_mem h10 hb2
          · rwa [e_b2]
      · by_cases h11 : (⟨⟨1, 1⟩, 0⟩ : H) ∈ N
        · have hI1i : ∀ z : GaussianInt, (2 : ℤ) ∣ z.re + z.im → (⟨z, 0⟩ : H) ∈ N := fun z hz =>
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show (⟨1, 1⟩ : GaussianInt) ∈ idealOf N from h11))
              ((span_one_add_i_mem z).mpr hz)
          by_cases hb2 : (⟨0, 2⟩ : H) ∈ N
          · refine ⟨.inr 3, ?_⟩
            apply le_antisymm
            · intro p hp
              refine ⟨hno13 p hp, ?_⟩
              by_contra hodd
              have hz : (⟨p.z, 0⟩ : H) ∈ N := by
                rcases hno13 p hp with h0 | h2k
                · cases p with | mk z k => change k = 0 at h0; subst h0; exact hp
                · have heq : (⟨p.z, 0⟩ : H) = p * (⟨0, 2⟩ : H)⁻¹ :=
                    H_ext (by change p.z = p.z + iPow p.k * -(iPow (-(2 : ZMod 4)) * 0); ring)
                          (by rw [H_mul_k, H_inv_k, h2k]; change (0 : ZMod 4) = 2 + -2; decide)
                  rw [heq]; exact N.mul_mem hp (N.inv_mem hb2)
              have hdiff : (⟨1 - p.z, 0⟩ : H) ∈ N := hI1i _
                (by change (2 : ℤ) ∣ (1 - p.z.re) + (0 - p.z.im); omega)
              have : (⟨1, 0⟩ : H) = ⟨1 - p.z, 0⟩ * ⟨p.z, 0⟩ := by
                rw [H_mul_k0]; exact H_ext (by ring) rfl
              exact h10 (this ▸ N.mul_mem hdiff hz)
            · rw [← normalClosure_eq_M (.inr 3)]
              refine Subgroup.normalClosure_le_normal ?_
              rintro _ ⟨g, hg, rfl⟩
              change g ∈ ({b ^ 2, a * b * a⁻¹ * b⁻¹} : Set _) at hg
              rcases hg with rfl | rfl
              · rwa [e_b2]
              · rw [e_comm]; exact hI1i ⟨1, -1⟩ ⟨0, by decide⟩
          · refine ⟨.inr 2, ?_⟩
            have hw_odd : ¬ (2 : ℤ) ∣ w.re + w.im := by
              intro hev
              have : (⟨0, 2⟩ : H) = ⟨-w, 0⟩ * ⟨w, 2⟩ :=
                H_ext (by change 0 = -w + iPow 0 * w; rw [iPow_zero]; ring) (zero_add _).symm
              exact hb2 (this ▸ N.mul_mem (hI1i (-w) (by change (2 : ℤ) ∣ -w.re + -w.im; omega)) hw)
            have haH : (⟨1, 2⟩ : H) ∈ N := by
              have : (⟨1, 2⟩ : H) = ⟨1 - w, 0⟩ * ⟨w, 2⟩ :=
                H_ext (by change 1 = (1 - w) + iPow 0 * w; rw [iPow_zero]; ring) (zero_add _).symm
              rw [this]
              exact N.mul_mem (hI1i (1 - w) (by change (2 : ℤ) ∣ (1 - w.re) + (0 - w.im); omega)) hw
            apply le_antisymm
            · intro p hp
              rcases hno13 p hp with h0 | h2k
              · left; refine ⟨h0, ?_⟩
                by_contra hodd
                cases p with | mk z k =>
                change k = 0 at h0; subst h0
                change ¬ (2 : ℤ) ∣ z.re + z.im at hodd
                have hdiff : (⟨1 - z, 0⟩ : H) ∈ N := hI1i _
                  (by change (2 : ℤ) ∣ (1 - z.re) + (0 - z.im); omega)
                have : (⟨1, 0⟩ : H) = ⟨1 - z, 0⟩ * ⟨z, 0⟩ := by
                  rw [H_mul_k0]; exact H_ext (by ring) rfl
                exact h10 (this ▸ N.mul_mem hdiff hp)
              · right; refine ⟨h2k, ?_⟩
                by_contra hodd
                cases p with | mk z k =>
                change k = 2 at h2k; subst h2k
                change ¬ (2 : ℤ) ∣ z.re + z.im + 1 at hodd
                have hdiff : (⟨-z, 0⟩ : H) ∈ N := hI1i _
                  (by change (2 : ℤ) ∣ (-z.re) + (-z.im); omega)
                have : (⟨0, 2⟩ : H) = ⟨-z, 0⟩ * ⟨z, 2⟩ :=
                  H_ext (by change 0 = -z + iPow 0 * z; rw [iPow_zero]; ring) (zero_add _).symm
                exact hb2 (this ▸ N.mul_mem hdiff hp)
            · rw [← normalClosure_eq_M (.inr 2)]
              refine Subgroup.normalClosure_le_normal ?_
              rintro _ ⟨g, hg, rfl⟩
              change g ∈ ({a} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
              rwa [e_a]
        · have hIeq : ∀ z : GaussianInt, (⟨z, 0⟩ : H) ∈ N → (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im := by
            intro z hz
            by_contra hne
            have hcases : ((2 : ℤ) ∣ z.re - 1 ∧ (2 : ℤ) ∣ z.im) ∨
                ((2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im - 1) ∨
                ((2 : ℤ) ∣ z.re - 1 ∧ (2 : ℤ) ∣ z.im - 1) := by omega
            rcases hcases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
            · have hdiff : (⟨1 - z, 0⟩ : H) ∈ N := hI2 _
                ⟨by change (2 : ℤ) ∣ 1 - z.re; omega, by change (2 : ℤ) ∣ 0 - z.im; omega⟩
              exact h10 ((show (⟨1, 0⟩ : H) = ⟨1 - z, 0⟩ * ⟨z, 0⟩ by
                rw [H_mul_k0]; exact H_ext (by ring) rfl) ▸ N.mul_mem hdiff hz)
            · have hiz : (⟨iPow 1 * z, 0⟩ : H) ∈ N := by
                have hc := ‹N.Normal›.conj_mem (⟨z, 0⟩ : H) hz ⟨0, 1⟩
                rwa [H_conj_b] at hc
              have hdiff : (⟨1 - iPow 1 * z, 0⟩ : H) ∈ N := hI2 _
                ⟨by rw [iPow_one, g_re_sub, g_re_mul]; dsimp; omega,
                 by rw [iPow_one, g_im_sub, g_im_mul]; dsimp; omega⟩
              exact h10 ((show (⟨1, 0⟩ : H) = ⟨1 - iPow 1 * z, 0⟩ * ⟨iPow 1 * z, 0⟩ by
                rw [H_mul_k0]; exact H_ext (by ring) rfl) ▸ N.mul_mem hdiff hiz)
            · have hdiff : (⟨⟨1, 1⟩ - z, 0⟩ : H) ∈ N := hI2 _
                ⟨by change (2 : ℤ) ∣ 1 - z.re; omega, by change (2 : ℤ) ∣ 1 - z.im; omega⟩
              exact h11 ((show (⟨⟨1, 1⟩, 0⟩ : H) = ⟨⟨1, 1⟩ - z, 0⟩ * ⟨z, 0⟩ by
                rw [H_mul_k0]; exact H_ext (by ring) rfl) ▸ N.mul_mem hdiff hz)
          have hpar_k2 : ∀ z : GaussianInt, (⟨z, 2⟩ : H) ∈ N → (2 : ℤ) ∣ z.re + z.im := by
            intro z hz
            have hc := ‹N.Normal›.conj_mem (⟨z, 2⟩ : H) hz ⟨0, 1⟩
            rw [H_conj_b] at hc
            have hm := N.mul_mem hc (N.inv_mem hz)
            have hmem : (⟨iPow 1 * z - z, 0⟩ : H) ∈ N := by
              convert hm using 1
              refine H_ext ?_ (by rw [H_mul_k, H_inv_k]; change (0 : ZMod 4) = 2 + -2; decide)
              rw [H_mul_z, H_inv_z]
              have h2 : -(2 : ZMod 4) = 2 := by decide
              rw [h2, iPow_two]; ring
            have hboth := hIeq _ hmem
            rw [iPow_one, g_re_sub, g_im_sub, g_re_mul, g_im_mul] at hboth
            dsimp at hboth
            omega
          by_cases hb2 : (⟨0, 2⟩ : H) ∈ N
          · refine ⟨.inr 0, ?_⟩
            apply le_antisymm
            · intro p hp
              rcases hno13 p hp with h0 | h2k
              · refine ⟨Or.inl h0, hIeq p.z ?_⟩
                cases p with | mk z k => change k = 0 at h0; subst h0; exact hp
              · refine ⟨Or.inr h2k, hIeq p.z ?_⟩
                have heq : (⟨p.z, 0⟩ : H) = p * (⟨0, 2⟩ : H)⁻¹ :=
                  H_ext (by change p.z = p.z + iPow p.k * -(iPow (-(2 : ZMod 4)) * 0); ring)
                        (by rw [H_mul_k, H_inv_k, h2k]; change (0 : ZMod 4) = 2 + -2; decide)
                rw [heq]; exact N.mul_mem hp (N.inv_mem hb2)
            · rw [← normalClosure_eq_M (.inr 0)]
              refine Subgroup.normalClosure_le_normal ?_
              rintro _ ⟨g, hg, rfl⟩
              change g ∈ ({b ^ 2} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
              rwa [e_b2]
          · refine ⟨.inr 1, ?_⟩
            have hw_par := hpar_k2 w hw
            have hw_odd : (2 : ℤ) ∣ w.re - 1 ∧ (2 : ℤ) ∣ w.im - 1 := by
              by_contra hnot
              have hev : (2 : ℤ) ∣ w.re ∧ (2 : ℤ) ∣ w.im := by omega
              have : (⟨0, 2⟩ : H) = ⟨-w, 0⟩ * ⟨w, 2⟩ :=
                H_ext (by change 0 = -w + iPow 0 * w; rw [iPow_zero]; ring) (zero_add _).symm
              exact hb2 (this ▸ N.mul_mem (hI2 (-w) ⟨dvd_neg.mpr hev.1, dvd_neg.mpr hev.2⟩) hw)
            have hab2 : (⟨⟨1, -1⟩, 2⟩ : H) ∈ N := by
              have hdiff : (⟨⟨1, -1⟩ - w, 0⟩ : H) ∈ N := hI2 _
                ⟨by change (2 : ℤ) ∣ 1 - w.re; omega, by change (2 : ℤ) ∣ -1 - w.im; omega⟩
              have : (⟨⟨1, -1⟩, 2⟩ : H) = ⟨⟨1, -1⟩ - w, 0⟩ * ⟨w, 2⟩ :=
                H_ext (by change ⟨1, -1⟩ = (⟨1, -1⟩ - w) + iPow 0 * w; rw [iPow_zero]; ring)
                      (zero_add _).symm
              rw [this]; exact N.mul_mem hdiff hw
            apply le_antisymm
            · intro p hp
              rcases hno13 p hp with h0 | h2k
              · left; refine ⟨h0, hIeq p.z ?_⟩
                cases p with | mk z k => change k = 0 at h0; subst h0; exact hp
              · right; refine ⟨h2k, ?_⟩
                cases p with | mk z k =>
                change k = 2 at h2k; subst h2k
                have hpar := hpar_k2 z hp
                by_contra hnot
                change ¬ ((2 : ℤ) ∣ z.re - 1 ∧ (2 : ℤ) ∣ z.im - 1) at hnot
                have hev : (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im := by omega
                have : (⟨0, 2⟩ : H) = ⟨-z, 0⟩ * ⟨z, 2⟩ :=
                  H_ext (by change 0 = -z + iPow 0 * z; rw [iPow_zero]; ring) (zero_add _).symm
                exact hb2 (this ▸ N.mul_mem (hI2 (-z) ⟨dvd_neg.mpr hev.1, dvd_neg.mpr hev.2⟩) hp)
            · rw [← normalClosure_eq_M (.inr 1)]
              refine Subgroup.normalClosure_le_normal ?_
              rintro _ ⟨g, hg, rfl⟩
              change g ∈ ({(a * b) ^ 2} : Set _) at hg; rw [Set.mem_singleton_iff] at hg; subst hg
              rwa [e_ab2]
    · refine ⟨.inl (idealOf N), ?_⟩
      ext p
      constructor
      · intro hp
        have hpk : p.k = 0 := by
          rcases zmod4_eq p.k with hk | hk | hk | hk
          · exact hk
          · exact absurd ⟨p.z, by cases p; simp at hk; subst hk; exact hp⟩ h1
          · exact absurd ⟨p.z, by cases p; simp at hk; subst hk; exact hp⟩ h2
          · refine absurd ⟨(p⁻¹).z, ?_⟩ h1
            have hinvk : (p⁻¹).k = 1 := by rw [H_inv_k, hk]; decide
            have hp' := N.inv_mem hp
            cases hp_eq : p⁻¹ with | mk z' k' =>
              rw [hp_eq] at hp' hinvk; dsimp at hinvk; subst hinvk; exact hp'
        refine ⟨hpk, ?_⟩
        change (⟨p.z, 0⟩ : H) ∈ N
        cases p with | mk z k => change k = 0 at hpk; subst hpk; exact hp
      · rintro ⟨hpk, hpz⟩
        cases p with | mk z k => change k = 0 at hpk; subst hpk; exact hpz

private lemma H_infinite : Infinite H :=
  Infinite.of_injective (fun n : ℤ => (⟨⟨n, 0⟩, 0⟩ : H)) (by
    intro m n h
    exact congrArg (fun p : H => p.z.re) h)

private lemma quot_finite_of_nonzero_ideal (N : Subgroup H) [N.Normal]
    (h : ∃ z : GaussianInt, z ≠ 0 ∧ z ∈ idealOf N) : Finite (H ⧸ N) := by
  obtain ⟨z, hz, hzI⟩ := h
  set d : ℕ := (z.re ^ 2 + z.im ^ 2).toNat
  have hd_pos : 0 < d := by
    have : 0 < z.re ^ 2 + z.im ^ 2 := by
      by_contra hle
      have h0 : z.re = 0 ∧ z.im = 0 := by constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      exact hz (by ext <;> simp [h0.1, h0.2])
    omega
  have hd_eq : (d : ℤ) = z.re ^ 2 + z.im ^ 2 := Int.toNat_of_nonneg (by positivity)
  have hdI : (⟨(d : ℤ), 0⟩ : GaussianInt) ∈ idealOf N := by
    have := (idealOf N).mul_mem_left ⟨z.re, -z.im⟩ hzI
    convert this using 1
    exact g_ext (by rw [g_re_mul]; dsimp; rw [hd_eq]; ring) (by rw [g_im_mul]; dsimp; ring)
  have hdiI : (⟨0, (d : ℤ)⟩ : GaussianInt) ∈ idealOf N := by
    have := (idealOf N).mul_mem_left ⟨z.im, z.re⟩ hzI
    convert this using 1
    exact g_ext (by rw [g_re_mul]; dsimp; ring) (by rw [g_im_mul]; dsimp; rw [hd_eq]; ring)
  have hmul : ∀ (q r : ℤ), (⟨q * (d : ℤ), r * (d : ℤ)⟩ : GaussianInt) ∈ idealOf N := by
    intro q r
    have h1 : (⟨q * (d : ℤ), 0⟩ : GaussianInt) ∈ idealOf N := by
      have := (idealOf N).mul_mem_left ⟨q, 0⟩ hdI
      convert this using 1; ext <;> simp
    have h2 : (⟨0, r * (d : ℤ)⟩ : GaussianInt) ∈ idealOf N := by
      have := (idealOf N).mul_mem_left ⟨r, 0⟩ hdiI
      convert this using 1; ext <;> simp
    convert (idealOf N).add_mem h1 h2 using 1
    ext <;> simp
  have : NeZero d := ⟨hd_pos.ne'⟩
  apply Finite.of_surjective
    (fun t : Fin d × Fin d × ZMod 4 => QuotientGroup.mk (s := N) ⟨⟨(t.1.val : ℤ), (t.2.1.val : ℤ)⟩, t.2.2⟩)
  intro x
  induction x using QuotientGroup.induction_on with
  | H p =>
    set r1 : ℤ := p.z.re % (d : ℤ)
    set r2 : ℤ := p.z.im % (d : ℤ)
    set q1 : ℤ := p.z.re / (d : ℤ)
    set q2 : ℤ := p.z.im / (d : ℤ)
    have hr1_nn : 0 ≤ r1 := Int.emod_nonneg _ (by omega)
    have hr1_lt : r1 < d := Int.emod_lt_of_pos _ (by omega)
    have hr2_nn : 0 ≤ r2 := Int.emod_nonneg _ (by omega)
    have hr2_lt : r2 < d := Int.emod_lt_of_pos _ (by omega)
    refine ⟨(⟨r1.toNat, by omega⟩, ⟨r2.toNat, by omega⟩, p.k), ?_⟩
    rw [QuotientGroup.eq]
    have hdiff : (⟨⟨(r1.toNat : ℤ), (r2.toNat : ℤ)⟩, p.k⟩ : H)⁻¹ * p =
        ⟨iPow (-p.k) * ⟨q1 * (d : ℤ), q2 * (d : ℤ)⟩, 0⟩ :=
      H_ext
        (by rw [H_mul_z, H_inv_z]
            change -(iPow (-p.k) * ⟨(r1.toNat : ℤ), (r2.toNat : ℤ)⟩) + iPow (-p.k) * p.z =
              iPow (-p.k) * ⟨q1 * (d : ℤ), q2 * (d : ℤ)⟩
            have hz_eq : p.z - ⟨(r1.toNat : ℤ), (r2.toNat : ℤ)⟩ = ⟨q1 * (d : ℤ), q2 * (d : ℤ)⟩ := by
              ext
              · change p.z.re - (r1.toNat : ℤ) = q1 * (d : ℤ)
                have h := Int.emod_add_mul_ediv p.z.re (d : ℤ)
                rw [Int.toNat_of_nonneg hr1_nn]; linarith
              · change p.z.im - (r2.toNat : ℤ) = q2 * (d : ℤ)
                have h := Int.emod_add_mul_ediv p.z.im (d : ℤ)
                rw [Int.toNat_of_nonneg hr2_nn]; linarith
            calc -(iPow (-p.k) * ⟨(r1.toNat : ℤ), (r2.toNat : ℤ)⟩) + iPow (-p.k) * p.z
                = iPow (-p.k) * (p.z - ⟨(r1.toNat : ℤ), (r2.toNat : ℤ)⟩) := by ring
              _ = iPow (-p.k) * ⟨q1 * (d : ℤ), q2 * (d : ℤ)⟩ := by rw [hz_eq])
        (by rw [H_mul_k, H_inv_k, neg_add_cancel])
    rw [hdiff]
    exact (idealOf N).mul_mem_left _ (hmul q1 q2)

private lemma quot_infinite_iff (N : Subgroup H) [N.Normal] :
    Infinite (H ⧸ N) ↔ N = ⊥ := by
  constructor
  · intro hinf
    by_contra hne
    obtain ⟨k, rfl⟩ := exists_M_eq N
    have hnz : ∃ z : GaussianInt, z ≠ 0 ∧ z ∈ @idealOf (M k) (M_normal k) := by
      match k with
      | .inl I =>
        have hI : I ≠ ⊥ := by
          intro hbot; subst hbot; apply hne
          ext p; change p.k = 0 ∧ p.z = 0 ↔ p = 1
          exact ⟨fun ⟨hk, hz⟩ => H_ext hz hk, fun hp => by subst hp; exact ⟨rfl, rfl⟩⟩
        obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        exact ⟨z, hz0, ⟨rfl, hzI⟩⟩
      | .inr j =>
        refine ⟨2, by decide, ?_⟩
        fin_cases j
        · exact ⟨Or.inl rfl, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
        · exact Or.inl ⟨rfl, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
        · exact Or.inl ⟨rfl, ⟨1, rfl⟩⟩
        · exact ⟨Or.inl rfl, ⟨1, rfl⟩⟩
        · exact Or.inl rfl
        · exact ⟨1, rfl⟩
        · exact ⟨1, rfl⟩
        · exact trivial
    have := M_normal k
    have : Finite (H ⧸ M k) := quot_finite_of_nonzero_ideal (M k) hnz
    exact not_finite (H ⧸ M k)
  · rintro rfl
    have := H_infinite
    exact (QuotientGroup.quotientBot.symm.toEquiv).infinite_iff.mp H_infinite

private lemma map_normalClosure_e (s : Set (TriangleGroup 2 4 4)) :
    (Subgroup.normalClosure s).map e.toMonoidHom = Subgroup.normalClosure (e '' s) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    have : (Subgroup.normalClosure (e '' s)).Normal := Subgroup.normalClosure_normal
    exact Subgroup.normalClosure_le_normal (fun g hg =>
      Subgroup.subset_normalClosure ⟨g, hg, rfl⟩)
  · have : ((Subgroup.normalClosure s).map e.toMonoidHom).Normal :=
      Subgroup.Normal.map Subgroup.normalClosure_normal e.toMonoidHom e.surjective
    exact Subgroup.normalClosure_le_normal (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, Subgroup.subset_normalClosure hg, rfl⟩)

end OMA.P_mo_57310_c2

theorem OMA.solution : type_of% @OMA.S_mo_57310_c2.main := by
  constructor
  · intro N hN
    let N' : Subgroup OMA.P_mo_57310_c2.H := N.map OMA.P_mo_57310_c2.e.toMonoidHom
    have : N'.Normal := Subgroup.Normal.map hN _ OMA.P_mo_57310_c2.e.surjective
    have hq : OMA.S_mo_57310_c2.TriangleGroup 2 4 4 ⧸ N ≃* OMA.P_mo_57310_c2.H ⧸ N' :=
      QuotientGroup.congr N N' OMA.P_mo_57310_c2.e rfl
    rw [hq.toEquiv.infinite_iff, OMA.P_mo_57310_c2.quot_infinite_iff N']
    constructor
    · intro hbot
      ext g
      have := SetLike.ext_iff.mp hbot (OMA.P_mo_57310_c2.e g)
      simp only [N', Subgroup.mem_map, Subgroup.mem_bot, MulEquiv.coe_toMonoidHom] at this
      constructor
      · intro hg
        exact OMA.P_mo_57310_c2.e.injective (by simpa using this.mp ⟨g, hg, rfl⟩)
      · rintro rfl; exact N.one_mem
    · rintro rfl; simp [N']
  · intro N hN
    let N' : Subgroup OMA.P_mo_57310_c2.H := N.map OMA.P_mo_57310_c2.e.toMonoidHom
    have : N'.Normal := Subgroup.Normal.map hN _ OMA.P_mo_57310_c2.e.surjective
    obtain ⟨k, hk⟩ := OMA.P_mo_57310_c2.exists_M_eq N'
    refine ⟨k, ?_, ?_⟩
    · have hmap : N.map OMA.P_mo_57310_c2.e.toMonoidHom =
          (Subgroup.normalClosure (OMA.S_mo_57310_c2.relators k)).map
            OMA.P_mo_57310_c2.e.toMonoidHom := by
        rw [OMA.P_mo_57310_c2.map_normalClosure_e, OMA.P_mo_57310_c2.normalClosure_eq_M]
        exact hk
      ext g
      have := SetLike.ext_iff.mp hmap (OMA.P_mo_57310_c2.e g)
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom] at this
      constructor
      · intro hg
        obtain ⟨g', hg', heq⟩ := this.mp ⟨g, hg, rfl⟩
        exact OMA.P_mo_57310_c2.e.injective heq ▸ hg'
      · intro hg
        obtain ⟨g', hg', heq⟩ := this.mpr ⟨g, hg, rfl⟩
        exact OMA.P_mo_57310_c2.e.injective heq ▸ hg'
    · intro k' hk'
      apply OMA.P_mo_57310_c2.M_injective
      rw [← OMA.P_mo_57310_c2.normalClosure_eq_M k', ← OMA.P_mo_57310_c2.map_normalClosure_e,
        ← hk', show N.map OMA.P_mo_57310_c2.e.toMonoidHom = N' from rfl, hk]

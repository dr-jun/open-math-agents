import OMAStatements.S_mo_481455

open OMA.S_mo_481455

theorem OMA.solution : type_of% @OMA.S_mo_481455.main := by
  intro G _ _ _ n k f
  let ptMul : GenLoop (Fin (n + 1)) G 1 → GenLoop (Fin (n + 1)) G 1 → GenLoop (Fin (n + 1)) G 1 :=
    fun a b =>
      ⟨⟨fun y => a y * b y, a.1.continuous.mul b.1.continuous⟩, fun y hy => by
        change a y * b y = 1
        rw [show a y = 1 from a.2 y hy, show b y = 1 from b.2 y hy, mul_one]⟩
  have hptMul_hom : ∀ {a₁ a₂ b₁ b₂ : GenLoop (Fin (n + 1)) G 1},
      GenLoop.Homotopic a₁ a₂ → GenLoop.Homotopic b₁ b₂ →
      GenLoop.Homotopic (ptMul a₁ b₁) (ptMul a₂ b₂) := by
    intro a₁ a₂ b₁ b₂ ⟨Ha⟩ ⟨Hb⟩
    exact ⟨{
      toFun := fun p => Ha p * Hb p
      continuous_toFun := Ha.continuous.mul Hb.continuous
      map_zero_left := fun y => by simp [ptMul]
      map_one_left := fun y => by simp [ptMul]
      prop' := fun t y hy => by
        change Ha (t, y) * Hb (t, y) = ptMul a₁ b₁ y
        have h1 : Ha (t, y) = a₁ y := Ha.prop' t y hy
        have h2 : Hb (t, y) = b₁ y := Hb.prop' t y hy
        rw [h1, h2]; rfl }⟩
  let mPt : HomotopyGroup (Fin (n + 1)) G 1 → HomotopyGroup (Fin (n + 1)) G 1 →
      HomotopyGroup (Fin (n + 1)) G 1 :=
    Quotient.lift₂ (fun a b => cls (ptMul a b)) fun _ _ _ _ ha hb =>
      Quotient.sound (hptMul_hom ha hb)
  have hmPt_unital : EckmannHilton.IsUnital mPt (1 : HomotopyGroup (Fin (n + 1)) G 1) :=
    { left_id := fun x => Quotient.inductionOn x fun a => by
        change cls (ptMul GenLoop.const a) = cls a
        congr 1; ext y; exact one_mul (a y)
      right_id := fun x => Quotient.inductionOn x fun a => by
        change cls (ptMul a GenLoop.const) = cls a
        congr 1; ext y; exact mul_one (a y) }
  have hm1_unital : EckmannHilton.IsUnital
      ((· * ·) : HomotopyGroup (Fin (n + 1)) G 1 → HomotopyGroup (Fin (n + 1)) G 1 →
        HomotopyGroup (Fin (n + 1)) G 1) 1 :=
    { left_id := one_mul, right_id := mul_one }
  have hmul_eq_trans : ∀ a b : GenLoop (Fin (n + 1)) G 1,
      cls a * cls b = cls (GenLoop.transAt (Classical.arbitrary (Fin (n + 1))) b a) := by
    intro a b
    let i0 : Fin (n + 1) := Classical.arbitrary (Fin (n + 1))
    change cls (GenLoop.fromLoop i0 ((GenLoop.toLoop i0 b).trans (GenLoop.toLoop i0 a))) = _
    rw [GenLoop.fromLoop_trans_toLoop]
  have htrans_ptMul : ∀ (i : Fin (n + 1)) (a b c d : GenLoop (Fin (n + 1)) G 1),
      GenLoop.transAt i (ptMul a b) (ptMul c d) =
        ptMul (GenLoop.transAt i a c) (GenLoop.transAt i b d) := by
    intro i a b c d
    ext y
    change (GenLoop.transAt i (ptMul a b) (ptMul c d)) y =
      (GenLoop.transAt i a c) y * (GenLoop.transAt i b d) y
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl
  have hdistrib : ∀ a b c d : HomotopyGroup (Fin (n + 1)) G 1,
      mPt a b * mPt c d = mPt (a * c) (b * d) := by
    intro a b c d
    refine Quotient.inductionOn a fun a => Quotient.inductionOn b fun b =>
      Quotient.inductionOn c fun c => Quotient.inductionOn d fun d => ?_
    calc cls (ptMul a b) * cls (ptMul c d)
        = cls (GenLoop.transAt (Classical.arbitrary (Fin (n + 1))) (ptMul c d) (ptMul a b)) :=
          hmul_eq_trans _ _
      _ = cls (ptMul (GenLoop.transAt (Classical.arbitrary (Fin (n + 1))) c a)
            (GenLoop.transAt (Classical.arbitrary (Fin (n + 1))) d b)) := by
          rw [htrans_ptMul]
      _ = mPt (cls (GenLoop.transAt (Classical.arbitrary (Fin (n + 1))) c a))
            (cls (GenLoop.transAt (Classical.arbitrary (Fin (n + 1))) d b)) := rfl
      _ = mPt (cls a * cls c) (cls b * cls d) := by
          rw [← hmul_eq_trans a c, ← hmul_eq_trans b d]
  have hm_eq : ((· * ·) : HomotopyGroup (Fin (n + 1)) G 1 →
      HomotopyGroup (Fin (n + 1)) G 1 → HomotopyGroup (Fin (n + 1)) G 1) = mPt :=
    EckmannHilton.mul hm1_unital hmPt_unital hdistrib
  have hcls_mul : ∀ a b : GenLoop (Fin (n + 1)) G 1, cls (ptMul a b) = cls a * cls b := by
    intro a b
    exact (congrFun (congrFun hm_eq (cls a)) (cls b)).symm
  have hcls_pow_nat : ∀ m : ℕ, cls (powLoop (m : ℤ) f) = cls f ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      change cls (powLoop 0 f) = cls GenLoop.const
      congr 1; ext y; change f y ^ (0 : ℤ) = 1; simp
    | succ m ih =>
      rw [pow_succ, ← ih, ← hcls_mul]
      congr 1; ext y; change f y ^ ((m + 1 : ℕ) : ℤ) = f y ^ (m : ℤ) * f y
      push_cast; exact zpow_add_one (f y) m
  cases k with
  | ofNat m => exact hcls_pow_nat m
  | negSucc m =>
    rw [zpow_negSucc]
    have hinv : cls (powLoop (Int.negSucc m) f) * cls (powLoop ((m + 1 : ℕ) : ℤ) f) = 1 := by
      rw [← hcls_mul]
      change cls (ptMul (powLoop (Int.negSucc m) f) (powLoop ((m + 1 : ℕ) : ℤ) f)) = cls GenLoop.const
      congr 1; ext y
      change f y ^ (Int.negSucc m) * f y ^ ((m + 1 : ℕ) : ℤ) = 1
      rw [← zpow_add, show Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    rw [hcls_pow_nat (m + 1)] at hinv
    exact eq_inv_of_mul_eq_one_left hinv

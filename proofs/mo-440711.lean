import OMAStatements.S_mo_440711

theorem OMA.solution : type_of% @OMA.S_mo_440711.main := by
  open Polynomial OMA.S_mo_440711 in
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    ext
    · simp only [d, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_sub, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
    · simp only [d, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_sub,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
  · let p : M k →ₐ[k] H k :=
      { toFun := fun m => TrivSqZeroExt.inl (m.fst.coeff 0) + TrivSqZeroExt.inr (m.fst.coeff 1)
        map_one' := by ext <;> simp [coeff_one]
        map_mul' := fun a b => by
          ext
          · simp [coeff_mul]
          · simp [coeff_mul, Finset.Nat.antidiagonal_succ]
        map_zero' := by ext <;> simp
        map_add' := fun a b => by ext <;> simp
        commutes' := fun r => by
          ext
          · simp [Algebra.algebraMap_eq_smul_one]
          · simp [Algebra.algebraMap_eq_smul_one, coeff_one] }
    have hp_proj : Proj k p := fun m => ⟨by simp [p], by simp [p]⟩
    refine ⟨p, hp_proj, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨f1 k a, ?_⟩
      ext
      · rw [(hp_proj (f1 k a)).1]; simp [f1]
      · rw [(hp_proj (f1 k a)).2]; simp [f1, coeff_C_mul]
    · intro m
      ext
      · rw [(hp_proj (d k m)).1]; simp [d, coeff_X_pow_mul']
      · rw [(hp_proj (d k m)).2]; simp [d, coeff_X_pow_mul']
    · intro m hdm hpm
      have hb : m.snd = 0 := by
        have h1 : X ^ 2 * m.snd = 0 := congrArg TrivSqZeroExt.fst hdm
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 X_ne_zero)
      have hc0 : m.fst.coeff 0 = 0 := by rw [← (hp_proj m).1, hpm]; rfl
      have hc1 : m.fst.coeff 1 = 0 := by rw [← (hp_proj m).2, hpm]; rfl
      have hdvd : X ^ 2 ∣ m.fst := by
        rw [Polynomial.X_pow_dvd_iff]
        intro j hj
        interval_cases j <;> assumption
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨TrivSqZeroExt.inr q, ?_⟩
      ext
      · simp [d, hq]
      · simp [d, hb]
    · intro a
      refine ⟨by ext <;> simp [d, f1], ?_⟩
      ext
      · rw [(hp_proj (f1 k a)).1]; simp [f1]
      · rw [(hp_proj (f1 k a)).2]; simp [f1, coeff_C_mul]
  · rintro ⟨g, hdg, p, hproj, hpg⟩
    let ε : H k := TrivSqZeroExt.inr 1
    let m : M k := g ε
    have hdm : d k m = 0 := hdg ε
    have hb : m.snd = 0 := by
      have h1 : X ^ 2 * m.snd = 0 := congrArg TrivSqZeroExt.fst hdm
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 X_ne_zero)
    have hpm : p m = ε := hpg ε
    have hc1 : m.fst.coeff 1 = 1 := by
      have := (hproj m).2
      rw [hpm] at this
      exact this.symm
    have hε2 : ε * ε = 0 := by ext <;> simp [ε]
    have hm2 : m * m = 0 := by
      change g ε * g ε = 0
      rw [← map_mul, hε2, map_zero]
    have ha2 : m.fst * m.fst = 0 := congrArg TrivSqZeroExt.fst hm2
    have ha0 : m.fst = 0 := (mul_eq_zero.mp ha2).elim id id
    rw [ha0, coeff_zero] at hc1
    exact zero_ne_one hc1
  · ext <;> simp [f1]
  · intro a b
    ext
    · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, f1, d, f2,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      simp only [map_add, map_mul]
      ring
    · simp [f1, d, f2]
  · intro a b c
    ext
    · simp [f1, f2]
    · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, f1, f2,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        map_add, map_mul, map_neg]
      simp only [mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg]
      ring
  · intro a b c e
    ext <;> simp [f2]
  · intro a b
    ext <;> simp [f2, mul_comm]

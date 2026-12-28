import OMAStatements.S_mo_116135

-- Problem: Rational points and Tesla cards
-- Source: https://mathoverflow.net/questions/116135
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open OMA.S_mo_116135

theorem OMA.solution : type_of% @OMA.S_mo_116135.main := by
  intro k H mods x y
  constructor
  · intro hmem
    simp only [search, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range,
      Finset.mem_filter, Finset.mem_image, squareRoots] at hmem
    rcases hmem with ⟨d, ⟨hd0, hd_lt⟩, a, ⟨⟨⟨i, hi_lt, rfl⟩, hcop, _hmod⟩, b, hb_mem, hpair⟩⟩
    set a' : ℤ := (i : ℤ) - H
    have hxy : x = (a' : ℚ) / (d : ℚ) ^ 2 ∧ y = (b : ℚ) / (d : ℚ) ^ 3 := by
      have := Prod.mk.inj hpair
      exact ⟨this.1.symm, this.2.symm⟩
    have hb_sq : b ^ 2 = a' ^ 3 + k * (d : ℤ) ^ 6 := by
      split_ifs at hb_mem with hrt
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl
        · exact hrt
        · rw [neg_sq]; exact hrt
      · simp at hb_mem
    have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hd_ne : (d : ℚ) ≠ 0 := hd_pos.ne'
    have hcop_sq : a'.natAbs.Coprime (d ^ 2) := hcop.pow_right 2
    constructor
    · rw [hxy.1, hxy.2]
      have hsq : ((b : ℤ) : ℚ) ^ 2 = (a' : ℚ) ^ 3 + (k : ℚ) * (d : ℚ) ^ 6 := by
        exact_mod_cast hb_sq
      field_simp [hd_ne]
      simpa [a', mul_comm, mul_left_comm, mul_assoc] using hsq
    · have hd2_pos : 0 < d ^ 2 := pow_pos (Nat.pos_of_ne_zero hd0) 2
      have hnum_den : x.num = a' ∧ x.den = d ^ 2 := by
        have hmul_q : (x.num : ℚ) * (d ^ 2 : ℚ) = (a' : ℚ) * (x.den : ℚ) := by
          have hx1 := hxy.1
          rw [← Rat.num_div_den x] at hx1
          have hxn_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
          field_simp [hxn_ne, hd_ne] at hx1
          linarith
        have hmul_z : x.num * (d ^ 2 : ℤ) = a' * (x.den : ℤ) := by exact_mod_cast hmul_q
        have hd_dvd : x.den ∣ d ^ 2 := by
          have h1 : (x.den : ℤ) ∣ x.num * (d ^ 2 : ℤ) := ⟨a', by linarith⟩
          have h1n : x.den ∣ x.num.natAbs * d ^ 2 := by
            have := Int.natAbs_dvd_natAbs.mpr h1
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          exact x.reduced.symm.dvd_of_dvd_mul_left h1n
        have h2_dvd : d ^ 2 ∣ x.den := by
          have h1 : (d ^ 2 : ℤ) ∣ a' * (x.den : ℤ) := ⟨x.num, by linarith⟩
          have h1n : d ^ 2 ∣ a'.natAbs * x.den := by
            have := Int.natAbs_dvd_natAbs.mpr h1
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          exact hcop_sq.symm.dvd_of_dvd_mul_left h1n
        have hden_eq : x.den = d ^ 2 := Nat.dvd_antisymm hd_dvd h2_dvd
        have hnum_eq : x.num = a' := by
          rw [hden_eq] at hmul_z
          have hz_ne : (d ^ 2 : ℤ) ≠ 0 := by positivity
          exact mul_right_cancel₀ hz_ne (by push_cast at hmul_z ⊢; exact hmul_z)
        exact ⟨hnum_eq, hden_eq⟩
      rw [hnum_den.1, hnum_den.2]
      have ha_le : a'.natAbs ≤ H := by omega
      have hd_le : d ≤ Nat.sqrt H := Nat.le_of_lt_succ hd_lt
      have hd2_le : d ^ 2 ≤ H := by
        have := Nat.mul_le_mul hd_le hd_le
        simpa [sq] using this.trans (Nat.sqrt_le H)
      exact max_le ha_le hd2_le
  · rintro ⟨heq, hmax⟩
    have ha_le : x.num.natAbs ≤ H := le_trans (le_max_left _ _) hmax
    have hden_le : x.den ≤ H := le_trans (le_max_right _ _) hmax
    have hden_pos : 0 < x.den := x.den_pos
    set a : ℤ := x.num
    set q : ℕ := x.den
    set c : ℤ := y.num
    set r : ℕ := y.den
    have hr_pos : 0 < r := y.den_pos
    have hcop_x : a.natAbs.Coprime q := x.reduced
    have hcop_y : c.natAbs.Coprime r := y.reduced
    have hcross : c ^ 2 * (q : ℤ) ^ 3 = (a ^ 3 + k * (q : ℤ) ^ 3) * (r : ℤ) ^ 2 := by
      have hx : x = (a : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
      have hy : y = (c : ℚ) / (r : ℚ) := (Rat.num_div_den y).symm
      rw [hx, hy] at heq
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      have hq_rat : (c : ℚ) ^ 2 * (q : ℚ) ^ 3 = ((a : ℚ) ^ 3 + (k : ℚ) * (q : ℚ) ^ 3) * (r : ℚ) ^ 2 := by
        field_simp [hq_ne, hr_ne] at heq
        linarith
      exact_mod_cast hq_rat
    have hq3_dvd_r2 : q ^ 3 ∣ r ^ 2 := by
      have h1 : (q : ℤ) ^ 3 ∣ (a ^ 3 + k * (q : ℤ) ^ 3) * (r : ℤ) ^ 2 := ⟨c ^ 2, by linarith⟩
      have h2 : (q : ℤ) ^ 3 ∣ a ^ 3 * (r : ℤ) ^ 2 := by
        have : a ^ 3 * (r : ℤ) ^ 2 = (a ^ 3 + k * (q : ℤ) ^ 3) * (r : ℤ) ^ 2 - k * (r : ℤ) ^ 2 * (q : ℤ) ^ 3 := by ring
        rw [this]; exact dvd_sub h1 ⟨k * (r : ℤ) ^ 2, by ring⟩
      have h2n : q ^ 3 ∣ a.natAbs ^ 3 * r ^ 2 := by
        have hna := Int.natAbs_dvd_natAbs.mpr h2
        simpa [Int.natAbs_mul, Int.natAbs_pow] using hna
      exact (hcop_x.symm.pow 3 3).dvd_of_dvd_mul_left h2n
    have hr2_dvd_q3 : r ^ 2 ∣ q ^ 3 := by
      have h1 : (r : ℤ) ^ 2 ∣ c ^ 2 * (q : ℤ) ^ 3 := ⟨a ^ 3 + k * (q : ℤ) ^ 3, by linarith⟩
      have h1n : r ^ 2 ∣ c.natAbs ^ 2 * q ^ 3 := by
        have hna := Int.natAbs_dvd_natAbs.mpr h1
        simpa [Int.natAbs_mul, Int.natAbs_pow] using hna
      exact (hcop_y.symm.pow 2 2).dvd_of_dvd_mul_left h1n
    have hq3_eq_r2 : q ^ 3 = r ^ 2 := Nat.dvd_antisymm hq3_dvd_r2 hr2_dvd_q3
    set d : ℕ := r / q
    have hd_pos : 0 < d := by
      have hq_le_r : q ≤ r := by
        by_contra hlt; push Not at hlt
        have : r ^ 2 < q ^ 3 := by
          have : r ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
          have hq2_le : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hden_pos (by norm_num)
          omega
        omega
      exact Nat.div_pos hq_le_r hden_pos
    have hq_dvd_r : q ∣ r := by
      have h2 : q ^ 2 ∣ r ^ 2 := dvd_trans (Nat.pow_dvd_pow q (by norm_num : 2 ≤ 3)) (hq3_eq_r2 ▸ dvd_rfl)
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h2
    have hq_eq_d2 : q = d ^ 2 := by
      have hr_eq : r = q * d := (Nat.mul_div_cancel' hq_dvd_r).symm
      rw [hr_eq, mul_pow] at hq3_eq_r2
      have hq2_pos : 0 < q ^ 2 := pow_pos hden_pos 2
      have : q ^ 2 * q = q ^ 2 * d ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hq2_pos this
    have hr_eq_d3 : r = d ^ 3 := by
      have hr_eq : r = q * d := (Nat.mul_div_cancel' hq_dvd_r).symm
      rw [hr_eq, hq_eq_d2]; ring
    have hc_sq : c ^ 2 = a ^ 3 + k * (d : ℤ) ^ 6 := by
      rw [hq_eq_d2, hr_eq_d3] at hcross
      have hd6_pos : (0 : ℤ) < (d : ℤ) ^ 6 := by positivity
      have h' : c ^ 2 * (d : ℤ) ^ 6 = (a ^ 3 + k * (d : ℤ) ^ 6) * (d : ℤ) ^ 6 := by
        push_cast at hcross; linarith
      exact mul_right_cancel₀ hd6_pos.ne' h'
    simp only [search, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range,
      Finset.mem_filter, Finset.mem_image, squareRoots]
    refine ⟨d, ⟨hd_pos.ne', ?_⟩, a, ⟨⟨⟨(a + H).toNat, ?_, ?_⟩, ?_, ?_⟩, c, ?_, ?_⟩⟩
    · have hd_le : d ≤ Nat.sqrt H := by
        rw [Nat.le_sqrt]; simpa [sq, hq_eq_d2] using hden_le
      omega
    · omega
    · omega
    · have : a.natAbs.Coprime (d ^ 2) := by simpa [hq_eq_d2] using hcop_x
      exact this.coprime_dvd_right (dvd_pow_self d (by norm_num : 2 ≠ 0))
    · intro m _
      refine ⟨(c : ZMod (m : ℕ)), Finset.mem_univ _, ?_⟩
      have hm_eq := congrArg (fun z : ℤ => (z : ZMod (m : ℕ))) hc_sq
      push_cast at hm_eq
      exact hm_eq
    · have hsqrt_c : Int.sqrt (c ^ 2) = (c.natAbs : ℤ) := by
        rw [sq, Int.sqrt_eq]
      have hrt : Int.sqrt (a ^ 3 + k * (d : ℤ) ^ 6) ^ 2 = a ^ 3 + k * (d : ℤ) ^ 6 := by
        rw [← hc_sq, hsqrt_c]; simp
      simp only [if_pos hrt, Finset.mem_insert, Finset.mem_singleton]
      rw [← hc_sq, hsqrt_c]
      exact Int.natAbs_eq c
    · ext
      · dsimp only
        rw [← Rat.num_div_den x]
        change (a : ℚ) / (d : ℚ) ^ 2 = (a : ℚ) / (q : ℚ)
        rw [hq_eq_d2]; push_cast; rfl
      · dsimp only
        rw [← Rat.num_div_den y]
        change (c : ℚ) / (d : ℚ) ^ 3 = (c : ℚ) / (r : ℚ)
        rw [hr_eq_d3]; push_cast; rfl

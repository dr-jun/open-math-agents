import OMAStatements.S_mo_358583_c2

namespace OMA.P_mo_358583_c2

private lemma part2 (a b : ℤ) (p n : ℕ) (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ a * b)
    (hn : 1 ≤ n) (hdvd : a ∣ (p : ℤ) ^ n - 1) :
    OMA.S_mo_358583_c2.IsSmallestSolution a b p (OMA.S_mo_358583_c2.explicitForm a b p n) := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpq_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hnda : ¬ (p : ℤ) ∣ a := fun h => hnd (dvd_mul_of_dvd_left h b)
  have hndb : ¬ (p : ℤ) ∣ b := fun h => hnd (dvd_mul_of_dvd_right h a)
  have ha0 : a ≠ 0 := fun h => hnda (by simp [h])
  have haq0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  obtain ⟨q, hq⟩ := hdvd
  set M : ℤ := b * (-q)
  have hM : a * M = b * (1 - (p : ℤ) ^ n) := by
    dsimp only [M]
    have hq' : 1 - (p : ℤ) ^ n = -(a * q) := by linarith
    rw [hq']
    ring
  have hMq : (b : ℚ) * (1 - (p : ℚ) ^ n) / (a : ℚ) = (M : ℚ) := by
    rw [div_eq_iff haq0]
    have h := congrArg (Int.cast (R := ℚ)) hM.symm
    push_cast at h
    linarith
  have hMpq : (b : ℚ) * (1 - (p : ℚ) ^ n) / ((a : ℚ) * (p : ℚ)) = (M : ℚ) / (p : ℚ) := by
    rw [← div_div, hMq]
  have hdiv_mod : (p : ℤ) * (M / (p : ℤ)) + M % (p : ℤ) = M := Int.mul_ediv_add_emod M p
  have hmod_nn : 0 ≤ M % (p : ℤ) := Int.emod_nonneg M (ne_of_gt hp_pos)
  have hmod_lt : M % (p : ℤ) < p := Int.emod_lt_of_pos M hp_pos
  have hfloor : ⌊(M : ℚ) / (p : ℚ)⌋ = M / (p : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hpq_pos]
      exact_mod_cast (by linarith : (M / (p : ℤ)) * (p : ℤ) ≤ M)
    · rw [div_lt_iff₀ hpq_pos]
      exact_mod_cast (by linarith : M < (M / (p : ℤ) + 1) * (p : ℤ))
  have hcong_dvd : (p : ℤ) ∣ b - a * (M % (p : ℤ)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨b * (p : ℤ) ^ k + a * (M / (p : ℤ)), ?_⟩
    have hx : M % (p : ℤ) = M - (p : ℤ) * (M / (p : ℤ)) := by linarith
    rw [hx]
    rw [pow_succ'] at hM
    linear_combination -hM
  refine ⟨M % (p : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_358583_c2.explicitForm
    rw [hMq, hMpq, hfloor]
    have hx : M % (p : ℤ) = M - (p : ℤ) * (M / (p : ℤ)) := by linarith
    have hx_q := congrArg (Int.cast (R := ℚ)) hx
    push_cast at hx_q
    linarith
  · have hne0 : M % (p : ℤ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at hcong_dvd
      exact hndb hcong_dvd
    omega
  · omega
  · exact Int.modEq_iff_dvd.mpr hcong_dvd
  · intro y hy1 hy
    have hdy : (p : ℤ) ∣ a * y - b := Int.modEq_iff_dvd.mp hy.symm
    have hdiff : (p : ℤ) ∣ a * (y - M % (p : ℤ)) := by
      have h := dvd_add hdy hcong_dvd
      have heq : a * y - b + (b - a * (M % (p : ℤ))) = a * (y - M % (p : ℤ)) := by ring
      rwa [heq] at h
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_yx : (p : ℤ) ∣ y - M % (p : ℤ) := (hp_int.dvd_or_dvd hdiff).resolve_left hnda
    obtain ⟨t, ht⟩ := hdvd_yx
    by_contra hlt
    push Not at hlt
    have ht_lt : t < 0 := by nlinarith
    have ht_le : t ≤ -1 := by omega
    nlinarith

private lemma part1 (a b : ℤ) (p : ℕ) (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ a * b) :
    OMA.S_mo_358583_c2.IsSmallestSolution a b p
      (OMA.S_mo_358583_c2.explicitForm a b p (Nat.totient a.natAbs)) := by
  have hnda : ¬ (p : ℤ) ∣ a := fun h => hnd (dvd_mul_of_dvd_left h b)
  have ha0 : a ≠ 0 := fun h => hnda (by simp [h])
  have hn : 1 ≤ Nat.totient a.natAbs := Nat.totient_pos.mpr (Int.natAbs_pos.mpr ha0)
  have hcop : Nat.Coprime p a.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h => hnda (Int.natCast_dvd.mpr h)
  have hmod : p ^ Nat.totient a.natAbs ≡ 1 [MOD a.natAbs] := Nat.ModEq.pow_totient hcop
  have h1le : 1 ≤ p ^ Nat.totient a.natAbs := Nat.one_le_pow _ _ hp.pos
  have hdvd_nat : a.natAbs ∣ p ^ Nat.totient a.natAbs - 1 := (Nat.modEq_iff_dvd' h1le).mp hmod.symm
  have hdvd_abs : (a.natAbs : ℤ) ∣ (p : ℤ) ^ Nat.totient a.natAbs - 1 := by
    have h := Int.natCast_dvd_natCast.mpr hdvd_nat
    rwa [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] at h
  have hdvd : a ∣ (p : ℤ) ^ Nat.totient a.natAbs - 1 := Int.natAbs_dvd.mp hdvd_abs
  exact part2 a b p (Nat.totient a.natAbs) hp hnd hn hdvd

private lemma part3 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (24 : ℤ) ∣ (p : ℤ) ^ 2 - 1 ∧
      OMA.S_mo_358583_c2.explicitForm 24 (-1) p 2 =
        ((p : ℚ) ^ 2 - 1) / 24 - p * ⌊(p : ℚ) / 24⌋ := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (hp.eq_one_or_self_of_dvd 2 h).resolve_left (by omega)
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (hp.eq_one_or_self_of_dvd 3 h).resolve_left (by omega)
    omega
  have hp_div : p = 24 * (p / 24) + p % 24 := by omega
  have hr_cases : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  constructor
  · have hpi : (p : ℤ) = 24 * ((p / 24 : ℕ) : ℤ) + ((p % 24 : ℕ) : ℤ) := by omega
    set k : ℤ := ((p / 24 : ℕ) : ℤ)
    rcases hr_cases with h | h | h | h | h | h | h | h <;>
      rw [h] at hpi <;>
      rw [hpi]
    · exact ⟨24 * k ^ 2 + 2 * k, by ring⟩
    · exact ⟨24 * k ^ 2 + 10 * k + 1, by ring⟩
    · exact ⟨24 * k ^ 2 + 14 * k + 2, by ring⟩
    · exact ⟨24 * k ^ 2 + 22 * k + 5, by ring⟩
    · exact ⟨24 * k ^ 2 + 26 * k + 7, by ring⟩
    · exact ⟨24 * k ^ 2 + 34 * k + 12, by ring⟩
    · exact ⟨24 * k ^ 2 + 38 * k + 15, by ring⟩
    · exact ⟨24 * k ^ 2 + 46 * k + 22, by ring⟩
  · set k : ℤ := ((p / 24 : ℕ) : ℤ)
    set r : ℤ := ((p % 24 : ℕ) : ℤ)
    have hpi : (p : ℤ) = 24 * k + r := by omega
    have hr1 : 1 ≤ r := by omega
    have hr23 : r ≤ 23 := by omega
    have hfl1 : ⌊(p : ℚ) / 24⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 24)]
        exact_mod_cast (by linarith : k * 24 ≤ (p : ℤ))
      · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 24)]
        exact_mod_cast (by linarith : (p : ℤ) < (k + 1) * 24)
    have hpq_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have hden_pos : (0 : ℚ) < 24 * (p : ℚ) := by positivity
    have hfl2 : ⌊(((-1 : ℤ) : ℚ) * (1 - (p : ℚ) ^ 2)) / (((24 : ℤ) : ℚ) * (p : ℚ))⌋ = k := by
      push_cast
      have hnum : (-1 : ℚ) * (1 - (p : ℚ) ^ 2) = (p : ℚ) ^ 2 - 1 := by ring
      rw [hnum, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hden_pos]
        exact_mod_cast (by nlinarith : k * (24 * (p : ℤ)) ≤ (p : ℤ) ^ 2 - 1)
      · rw [div_lt_iff₀ hden_pos]
        exact_mod_cast (by nlinarith : (p : ℤ) ^ 2 - 1 < (k + 1) * (24 * (p : ℤ)))
    unfold OMA.S_mo_358583_c2.explicitForm
    rw [hfl2, hfl1]
    push_cast
    ring

end OMA.P_mo_358583_c2

theorem OMA.solution : type_of% @OMA.S_mo_358583_c2.main :=
  ⟨OMA.P_mo_358583_c2.part1, OMA.P_mo_358583_c2.part2, OMA.P_mo_358583_c2.part3⟩

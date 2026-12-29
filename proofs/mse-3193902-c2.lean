import OMAStatements.S_mse_3193902_c2

namespace OMA.P_mse_3193902_c2

private lemma digits_sum_le_nine_mul_len (l : List ℕ) (h : ∀ x ∈ l, x < 10) :
    l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a < 10 := h a (by simp)
    have ht : t.sum ≤ 9 * t.length := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    omega

private lemma digits_len_le : ∀ (d n : ℕ), n < 10 ^ d → (Nat.digits 10 n).length ≤ d
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this
    simp
  | d + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [Nat.digits_eq_cons_digits_div (by omega) h0, List.length_cons]
      have hdiv : n / 10 < 10 ^ d := by
        have h1 : 10 ^ (d + 1) = 10 ^ d * 10 := by rw [pow_succ]
        omega
      have := digits_len_le d (n / 10) hdiv
      omega

private lemma ds_step (n : ℕ) : (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [Nat.digits_eq_cons_digits_div (by omega) h0, List.sum_cons]

private lemma digits_sum_lt_ten {n : ℕ} (hn : n < 10) : (Nat.digits 10 n).sum = n := by
  rw [ds_step]
  have h1 : n % 10 = n := Nat.mod_eq_of_lt hn
  have h2 : n / 10 = 0 := Nat.div_eq_of_lt hn
  simp [h1, h2]

private lemma digits_sum_add_mul : ∀ (b q r : ℕ), r < 10 ^ b →
    (Nat.digits 10 (r + 10 ^ b * q)).sum = (Nat.digits 10 r).sum + (Nat.digits 10 q).sum
  | 0, q, r, hr => by
    have : r = 0 := by omega
    subst this; simp
  | b + 1, q, r, hr => by
    have hpow : 10 ^ (b + 1) * q = 10 * (10 ^ b * q) := by ring
    rw [hpow, ds_step (r + 10 * (10 ^ b * q))]
    have hmod : (r + 10 * (10 ^ b * q)) % 10 = r % 10 := by omega
    have hdiv : (r + 10 * (10 ^ b * q)) / 10 = r / 10 + 10 ^ b * q := by omega
    have hrdiv : r / 10 < 10 ^ b := by
      have : 10 ^ (b + 1) = 10 ^ b * 10 := by rw [pow_succ]
      omega
    rw [hmod, hdiv, digits_sum_add_mul b q (r / 10) hrdiv, ds_step r, add_assoc]

private lemma digits_sum_split (b n : ℕ) :
    (Nat.digits 10 n).sum = (Nat.digits 10 (n % 10 ^ b)).sum + (Nat.digits 10 (n / 10 ^ b)).sum := by
  have hn : n = n % 10 ^ b + 10 ^ b * (n / 10 ^ b) := (Nat.mod_add_div n (10 ^ b)).symm
  conv_lhs => rw [hn]
  exact digits_sum_add_mul b (n / 10 ^ b) (n % 10 ^ b) (Nat.mod_lt n (Nat.pow_pos (by omega)))

private lemma digits_sum_mod_nine (n : ℕ) : (Nat.digits 10 n).sum % 9 = n % 9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [ds_step n]
      have := ih (n / 10) (Nat.div_lt_self (by omega) (by omega))
      omega

private lemma mod9_filter : ∀ r : Fin 9, r.1 ^ 105 % 9 = r.1 → r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 8 := by
  decide

private def pow105 (a : ℕ) : ℕ :=
  let a2 := a * a
  let a4 := a2 * a2
  let a8 := a4 * a4
  let a16 := a8 * a8
  let a32 := a16 * a16
  let a64 := a32 * a32
  a64 * a32 * a8 * a

private lemma pow105_eq (a : ℕ) : pow105 a = a ^ 105 := by
  dsimp only [pow105]
  ring

private lemma step_lt (x : ℕ) (hx : 450 ≤ x) : (x + 9) ^ 105 < 10 * x ^ 105 := by
  have h1 : 100 * (x + 9) ≤ 102 * x := by omega
  have h2 : (100 * (x + 9)) ^ 105 ≤ (102 * x) ^ 105 := Nat.pow_le_pow_left h1 105
  rw [mul_pow, mul_pow] at h2
  have h3 : (102 : ℕ) ^ 105 < 10 * 100 ^ 105 := by
    rw [← pow105_eq, ← pow105_eq]
    decide
  have hxpos : 0 < x ^ 105 := Nat.pow_pos (by omega)
  have h4 : 102 ^ 105 * x ^ 105 < 10 * 100 ^ 105 * x ^ 105 := Nat.mul_lt_mul_of_pos_right h3 hxpos
  have h5 : 100 ^ 105 * (x + 9) ^ 105 < 100 ^ 105 * (10 * x ^ 105) := by
    calc 100 ^ 105 * (x + 9) ^ 105 ≤ 102 ^ 105 * x ^ 105 := h2
    _ < 10 * 100 ^ 105 * x ^ 105 := h4
    _ = 100 ^ 105 * (10 * x ^ 105) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private def p9 : ℕ := 1000000000
private def p18 : ℕ := 1000000000000000000
private def p36 : ℕ := 1000000000000000000000000000000000000
private def p72 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000
private def p144 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def p288 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def p370 : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def p432 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private lemma p9_eq : p9 = 10 ^ 9 := by norm_num [p9]
private lemma p18_eq : p18 = 10 ^ 18 := by norm_num [p18]
private lemma p36_eq : p36 = 10 ^ 36 := by norm_num [p36]
private lemma p72_eq : p72 = 10 ^ 72 := by norm_num [p72]
private lemma p144_eq : p144 = 10 ^ 144 := by norm_num [p144]
private lemma p288_eq : p288 = 10 ^ 288 := by
  have h : p288 = p144 * p144 := rfl
  rw [h, p144_eq, ← pow_add]
private lemma p370_eq : p370 = 10 ^ 370 := by
  have h : p370 = p288 * p72 * 10000000000 := rfl
  rw [h, p288_eq, p72_eq, show (10000000000 : ℕ) = 10 ^ 10 by norm_num, ← pow_add, ← pow_add]
private lemma p432_eq : p432 = 10 ^ 432 := by
  have h : p432 = p288 * p144 := rfl
  rw [h, p288_eq, p144_eq, ← pow_add]

private lemma base_3339_lt : (3339 : ℕ) ^ 105 < 10 ^ 370 := by
  rw [← pow105_eq, ← p370_eq]
  decide

private lemma pow105_lt_ten_pow : ∀ (k a : ℕ), 3331 ≤ a → a ≤ 9 * (370 + k) + 9 →
    a ^ 105 < 10 ^ (370 + k)
  | 0, a, _, ha =>
    have hle : a ≤ 3339 := by clear * - ha; omega
    lt_of_le_of_lt (Nat.pow_le_pow_left hle 105) base_3339_lt
  | k + 1, a, hlo, ha => by
    by_cases hle : a ≤ 9 * (370 + k) + 9
    · exact lt_trans (pow105_lt_ten_pow k a hlo hle) (Nat.pow_lt_pow_right (by omega) (by omega))
    · have hsub_lo : 3331 ≤ a - 9 := by omega
      have hsub_hi : a - 9 ≤ 9 * (370 + k) + 9 := by omega
      have hih := pow105_lt_ten_pow k (a - 9) hsub_lo hsub_hi
      have hstep : a ^ 105 < 10 * (a - 9) ^ 105 := by
        have h := step_lt (a - 9) (by omega)
        rwa [show a - 9 + 9 = a by omega] at h
      calc a ^ 105 < 10 * (a - 9) ^ 105 := hstep
      _ < 10 * 10 ^ (370 + k) := Nat.mul_lt_mul_of_pos_left hih (by omega)
      _ = 10 ^ (370 + (k + 1)) := by rw [show 370 + (k + 1) = (370 + k) + 1 by omega, pow_succ]; ring

private def ds9 (n : ℕ) : ℕ :=
  let d0 := n % 10; let n := n / 10
  let d1 := n % 10; let n := n / 10
  let d2 := n % 10; let n := n / 10
  let d3 := n % 10; let n := n / 10
  let d4 := n % 10; let n := n / 10
  let d5 := n % 10; let n := n / 10
  let d6 := n % 10; let n := n / 10
  let d7 := n % 10; let n := n / 10
  d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + n

private def ds18 (n : ℕ) : ℕ := ds9 (n % p9) + ds9 (n / p9)
private def ds36 (n : ℕ) : ℕ := ds18 (n % p18) + ds18 (n / p18)
private def ds72 (n : ℕ) : ℕ := ds36 (n % p36) + ds36 (n / p36)
private def ds144 (n : ℕ) : ℕ := ds72 (n % p72) + ds72 (n / p72)
private def ds288 (n : ℕ) : ℕ := ds144 (n % p144) + ds144 (n / p144)
private def ds432 (n : ℕ) : ℕ := ds288 (n % p288) + ds144 (n / p288)

private lemma ds9_eq {n : ℕ} (hn : n < p9) : ds9 n = (Nat.digits 10 n).sum := by
  rw [p9_eq] at hn
  dsimp only [ds9]
  rw [ds_step n, ds_step (n / 10), ds_step (n / 10 / 10), ds_step (n / 10 / 10 / 10),
      ds_step (n / 10 / 10 / 10 / 10), ds_step (n / 10 / 10 / 10 / 10 / 10),
      ds_step (n / 10 / 10 / 10 / 10 / 10 / 10), ds_step (n / 10 / 10 / 10 / 10 / 10 / 10 / 10),
      digits_sum_lt_ten (show n / 10 / 10 / 10 / 10 / 10 / 10 / 10 / 10 < 10 by omega)]
  omega

private lemma ds18_eq {n : ℕ} (hn : n < p18) : ds18 n = (Nat.digits 10 n).sum := by
  rw [p18_eq] at hn; dsimp only [ds18]
  rw [ds9_eq (by rw [p9_eq]; exact Nat.mod_lt n (by positivity)),
      ds9_eq (by rw [p9_eq]; omega), p9_eq, ← digits_sum_split 9 n]

private lemma ds36_eq {n : ℕ} (hn : n < p36) : ds36 n = (Nat.digits 10 n).sum := by
  rw [p36_eq] at hn; dsimp only [ds36]
  rw [ds18_eq (by rw [p18_eq]; exact Nat.mod_lt n (by positivity)),
      ds18_eq (by rw [p18_eq]; omega), p18_eq, ← digits_sum_split 18 n]

private lemma ds72_eq {n : ℕ} (hn : n < p72) : ds72 n = (Nat.digits 10 n).sum := by
  rw [p72_eq] at hn; dsimp only [ds72]
  rw [ds36_eq (by rw [p36_eq]; exact Nat.mod_lt n (by positivity)),
      ds36_eq (by rw [p36_eq]; omega), p36_eq, ← digits_sum_split 36 n]

private lemma ds144_eq {n : ℕ} (hn : n < p144) : ds144 n = (Nat.digits 10 n).sum := by
  rw [p144_eq] at hn; dsimp only [ds144]
  rw [ds72_eq (by rw [p72_eq]; exact Nat.mod_lt n (by positivity)),
      ds72_eq (by rw [p72_eq]; omega), p72_eq, ← digits_sum_split 72 n]

private lemma ds288_eq {n : ℕ} (hn : n < p288) : ds288 n = (Nat.digits 10 n).sum := by
  rw [p288_eq] at hn; dsimp only [ds288]
  rw [ds144_eq (by rw [p144_eq]; exact Nat.mod_lt n (by positivity)),
      ds144_eq (by rw [p144_eq]; omega), p144_eq, ← digits_sum_split 144 n]

private lemma ds432_eq {n : ℕ} (hn : n < p432) : ds432 n = (Nat.digits 10 n).sum := by
  rw [p432_eq] at hn; dsimp only [ds432]
  have hdiv : n / p288 < p144 := by
    rw [p288_eq, p144_eq]
    exact Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  rw [ds288_eq (by rw [p288_eq]; exact Nat.mod_lt n (by positivity)),
      ds144_eq hdiv, p288_eq, ← digits_sum_split 288 n]

private def checkOne (a : ℕ) : Bool := decide (a ≤ 1) || (ds432 (pow105 a) != a)

private def checkBlock (q : ℕ) : Bool :=
  let a0 := 9 * q
  checkOne a0 && checkOne (a0 + 1) && checkOne (a0 + 8)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | q, k + 1 => checkBlock q && checkRange (q + 1) k

private lemma checkRange_sound : ∀ {q k : ℕ}, checkRange q k = true →
    ∀ i < k, checkBlock (q + i) = true
  | _, 0, _, _, hi => absurd hi (by omega)
  | q, k + 1, h, i, hi => by
    simp only [checkRange, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := checkRange_sound h.2 j (by omega)
      rwa [show q + 1 + j = q + (j + 1) by omega] at this

private lemma checkRange_append : ∀ {q k1 k2 : ℕ},
    checkRange q k1 = true → checkRange (q + k1) k2 = true → checkRange q (k1 + k2) = true
  | _, 0, _, _, h2 => by simpa using h2
  | q, k1 + 1, k2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    simp only [checkRange, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h2' : checkRange (q + 1 + k1) k2 = true := by rwa [show q + 1 + k1 = q + (k1 + 1) by omega]
    exact checkRange_append h1.2 h2'

private theorem chunk_0 : checkRange 0 25 = true := by rfl
private theorem chunk_1 : checkRange 25 25 = true := by rfl
private theorem chunk_2 : checkRange 50 25 = true := by rfl
private theorem chunk_3 : checkRange 75 25 = true := by rfl
private theorem chunk_4 : checkRange 100 25 = true := by rfl
private theorem chunk_5 : checkRange 125 25 = true := by rfl
private theorem chunk_6 : checkRange 150 25 = true := by rfl
private theorem chunk_7 : checkRange 175 25 = true := by rfl
private theorem chunk_8 : checkRange 200 25 = true := by rfl
private theorem chunk_9 : checkRange 225 25 = true := by rfl
private theorem chunk_10 : checkRange 250 25 = true := by rfl
private theorem chunk_11 : checkRange 275 25 = true := by rfl
private theorem chunk_12 : checkRange 300 25 = true := by rfl
private theorem chunk_13 : checkRange 325 25 = true := by rfl
private theorem chunk_14 : checkRange 350 21 = true := by rfl

private theorem checkRange_all : checkRange 0 371 = true := by
  have h := chunk_0
  have h := checkRange_append h chunk_1
  have h := checkRange_append h chunk_2
  have h := checkRange_append h chunk_3
  have h := checkRange_append h chunk_4
  have h := checkRange_append h chunk_5
  have h := checkRange_append h chunk_6
  have h := checkRange_append h chunk_7
  have h := checkRange_append h chunk_8
  have h := checkRange_append h chunk_9
  have h := checkRange_append h chunk_10
  have h := checkRange_append h chunk_11
  have h := checkRange_append h chunk_12
  have h := checkRange_append h chunk_13
  have h := checkRange_append h chunk_14
  exact h

private lemma checkOne_sound {a : ℕ} (ha : 1 < a) (hle : a ≤ 3338) (hc : checkOne a = true) :
    (Nat.digits 10 (a ^ 105)).sum ≠ a := by
  simp only [checkOne, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
  have hne : ds432 (pow105 a) ≠ a := hc.resolve_left (by omega)
  have hlt : a ^ 105 < p432 := by
    rw [p432_eq]
    exact lt_trans (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 105) base_3339_lt)
      (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [← ds432_eq hlt, ← pow105_eq]
  exact hne

private lemma no_hit_105 (a : ℕ) (ha : 1 < a) : (Nat.digits 10 (a ^ 105)).sum ≠ a := by
  intro hsum
  by_cases hbig : 3331 ≤ a
  · set d := (a - 1) / 9
    have hd_lo : 370 ≤ d := by omega
    have hlt : a ^ 105 < 10 ^ d := by
      have h := pow105_lt_ten_pow (d - 370) a hbig (by omega)
      rwa [show 370 + (d - 370) = d by omega] at h
    have hlen : (Nat.digits 10 (a ^ 105)).length ≤ d := digits_len_le d (a ^ 105) hlt
    have hds : (Nat.digits 10 (a ^ 105)).sum ≤ 9 * (Nat.digits 10 (a ^ 105)).length :=
      digits_sum_le_nine_mul_len _ (fun x hx => Nat.digits_lt_base (by omega) hx)
    omega
  · have hmod : (a ^ 105) % 9 = a % 9 := by
      calc a ^ 105 % 9 = (Nat.digits 10 (a ^ 105)).sum % 9 := (digits_sum_mod_nine (a ^ 105)).symm
      _ = a % 9 := by rw [hsum]
    have hmod' : (a % 9) ^ 105 % 9 = a % 9 := by
      calc (a % 9) ^ 105 % 9 = a ^ 105 % 9 := (Nat.pow_mod a 105 9).symm
      _ = a % 9 := hmod
    have hres : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 8 :=
      mod9_filter ⟨a % 9, Nat.mod_lt a (by omega)⟩ hmod'
    have hq_lt : a / 9 < 371 := by omega
    have hblk : checkBlock (a / 9) = true := by
      simpa using checkRange_sound checkRange_all (a / 9) hq_lt
    simp only [checkBlock, Bool.and_eq_true] at hblk
    rcases hres with h0 | h1 | h8
    · have haeq : a = 9 * (a / 9) := by omega
      exact checkOne_sound ha (by omega) (haeq ▸ hblk.1.1) hsum
    · have haeq : a = 9 * (a / 9) + 1 := by omega
      exact checkOne_sound ha (by omega) (haeq ▸ hblk.1.2) hsum
    · have haeq : a = 9 * (a / 9) + 8 := by omega
      exact checkOne_sound ha (by omega) (haeq ▸ hblk.2) hsum

end OMA.P_mse_3193902_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3193902_c2.main) := by
  intro h
  obtain ⟨a, ha, hsum⟩ := h 105 (by omega)
  exact OMA.P_mse_3193902_c2.no_hit_105 a ha hsum

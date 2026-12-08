import OMAStatements.S_mo_356587

namespace OMA.P_mo_356587

open OMA.S_mo_356587

private lemma wfExpect_add (N k : ℕ) (f g : ℕ → ℝ) :
    wfExpect N k (fun i => f i + g i) = wfExpect N k f + wfExpect N k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [wfExpect]
    have h : (fun i : ℕ => ((i : ℝ) / N) * (f i + g i) + (1 - (i : ℝ) / N) * (f (i + 1) + g (i + 1))) =
        fun i : ℕ => (((i : ℝ) / N) * f i + (1 - (i : ℝ) / N) * f (i + 1)) +
                     (((i : ℝ) / N) * g i + (1 - (i : ℝ) / N) * g (i + 1)) := by
      funext i; ring
    rw [h, ih]

private lemma wfExpect_smul (N k : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    wfExpect N k (fun i => a * f i) = a * wfExpect N k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [wfExpect]
    have h : (fun i : ℕ => ((i : ℝ) / N) * (a * f i) + (1 - (i : ℝ) / N) * (a * f (i + 1))) =
        fun i : ℕ => a * (((i : ℝ) / N) * f i + (1 - (i : ℝ) / N) * f (i + 1)) := by
      funext i; ring
    rw [h, ih]

private lemma wfExpect_sub (N k : ℕ) (f g : ℕ → ℝ) :
    wfExpect N k (fun i => f i - g i) = wfExpect N k f - wfExpect N k g := by
  have h : (fun i : ℕ => f i - g i) = fun i : ℕ => f i + (-1 : ℝ) * g i := by funext i; ring
  rw [h, wfExpect_add, wfExpect_smul]; ring

private lemma wfExpect_const (N k : ℕ) (c : ℝ) :
    wfExpect N k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wfExpect]
    have h : (fun i : ℕ => ((i : ℝ) / N) * c + (1 - (i : ℝ) / N) * c) = fun _ : ℕ => c := by
      funext i; ring
    rw [h, ih]

private lemma wfExpect_one (N : ℕ) (f : ℕ → ℝ) : wfExpect N 1 f = f 1 := by
  simp [wfExpect]

private lemma wfExpect_mono_zero (N k : ℕ) (hkN : k ≤ N) {f g : ℕ → ℝ}
    (h : ∀ i, i ≤ k → f i ≤ g i) : wfExpect N k f ≤ wfExpect N k g := by
  induction k generalizing f g with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    simp only [wfExpect]
    apply ih (by omega)
    intro i hi
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hp0 : 0 ≤ (i : ℝ) / N := by positivity
    have hp1 : (i : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show i ≤ N by omega))
    exact add_le_add (mul_le_mul_of_nonneg_left (h i (by omega)) hp0)
      (mul_le_mul_of_nonneg_left (h (i + 1) (by omega)) (sub_nonneg.mpr hp1))

private lemma wfExpect_mono (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) {f g : ℕ → ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ k → f i ≤ g i) : wfExpect N k f ≤ wfExpect N k g := by
  induction k, hk using Nat.le_induction generalizing f g with
  | base => simpa [wfExpect_one] using h 1 le_rfl le_rfl
  | succ k hk ih =>
    simp only [wfExpect]
    apply ih (by omega)
    intro i hi hik
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hp0 : 0 ≤ (i : ℝ) / N := by positivity
    have hp1 : (i : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show i ≤ N by omega))
    exact add_le_add (mul_le_mul_of_nonneg_left (h i hi (by omega)) hp0)
      (mul_le_mul_of_nonneg_left (h (i + 1) (by omega) (by omega)) (sub_nonneg.mpr hp1))

private lemma wfExpect_congr (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) {f g : ℕ → ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ k → f i = g i) : wfExpect N k f = wfExpect N k g :=
  le_antisymm (wfExpect_mono N k hk hkN fun i hi hj => (h i hi hj).le)
    (wfExpect_mono N k hk hkN fun i hi hj => (h i hi hj).ge)

private lemma wfExpect_abs_le (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (f : ℕ → ℝ) :
    |wfExpect N k f| ≤ wfExpect N k (fun i => |f i|) := by
  rw [abs_le]
  refine ⟨?_, wfExpect_mono N k hk hkN fun i _ _ => le_abs_self (f i)⟩
  have h1 := wfExpect_mono N k hk hkN (f := fun i => (-1 : ℝ) * |f i|) (g := f)
    fun i _ _ => by linarith [neg_abs_le (f i)]
  rw [wfExpect_smul] at h1
  linarith

/-! ### Exact falling-factorial moments of empty bins -/

private noncomputable def emptyFF (N : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | r + 1, i => ((N : ℝ) - i - r) * emptyFF N r i

private lemma emptyFF_shift (N r i : ℕ) :
    ((N : ℝ) - i) * emptyFF N r (i + 1) = emptyFF N r i * ((N : ℝ) - i - r) := by
  induction r with
  | zero => simp [emptyFF]
  | succ r ih =>
    simp only [emptyFF, Nat.cast_add, Nat.cast_one]
    calc
      ((N : ℝ) - i) * (((N : ℝ) - (i + 1) - r) * emptyFF N r (i + 1))
          = ((N : ℝ) - (i + 1) - r) * (((N : ℝ) - i) * emptyFF N r (i + 1)) := by ring
      _ = ((N : ℝ) - (i + 1) - r) * (emptyFF N r i * ((N : ℝ) - i - r)) := by rw [ih]
      _ = ((N : ℝ) - i - r) * emptyFF N r i * ((N : ℝ) - i - (r + 1)) := by ring

private lemma wfExpect_emptyFF (N k r : ℕ) (hN : 0 < N) :
    wfExpect N k (emptyFF N r) = (1 - (r : ℝ) / N) ^ k * emptyFF N r 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  induction k with
  | zero => simp [wfExpect]
  | succ k ih =>
    simp only [wfExpect]
    have hstep : (fun i : ℕ => ((i : ℝ) / N) * emptyFF N r i +
        (1 - (i : ℝ) / N) * emptyFF N r (i + 1)) =
        fun i : ℕ => (1 - (r : ℝ) / N) * emptyFF N r i := by
      funext i
      have hs := emptyFF_shift N r i
      have h1 : (1 - (i : ℝ) / N) * emptyFF N r (i + 1) =
          (((N : ℝ) - i) * emptyFF N r (i + 1)) / N := by field_simp [hN0]
      rw [h1, hs]
      field_simp [hN0]
      ring
    rw [hstep, wfExpect_smul, ih, pow_succ']
    ring

private noncomputable def mu (N k : ℕ) : ℝ :=
  (N : ℝ) * (1 - (1 - 1 / (N : ℝ)) ^ k)

private lemma wfExpect_empty1 (N k : ℕ) (hN : 0 < N) :
    wfExpect N k (fun i => (N : ℝ) - i) = (N : ℝ) * (1 - 1 / (N : ℝ)) ^ k := by
  have h1 := wfExpect_emptyFF N k 1 hN
  simp only [emptyFF, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at h1
  linarith [h1]

private lemma wfExpect_id (N k : ℕ) (hN : 0 < N) :
    wfExpect N k (fun i => (i : ℝ)) = mu N k := by
  have hfun : (fun i : ℕ => (i : ℝ)) = fun i : ℕ => (N : ℝ) - ((N : ℝ) - i) := by funext i; ring
  rw [hfun, wfExpect_sub, wfExpect_const, wfExpect_empty1 N k hN]
  unfold mu; ring

private lemma wfExpect_delta (N k : ℕ) (hN : 0 < N) :
    wfExpect N k (fun i => (k : ℝ) - i) = (k : ℝ) - mu N k := by
  rw [wfExpect_sub, wfExpect_const, wfExpect_id N k hN]

private lemma wfExpect_emptyFF2 (N k : ℕ) (hN : 0 < N) :
    wfExpect N k (fun i => ((N : ℝ) - i) * ((N : ℝ) - i - 1)) =
      (N : ℝ) * ((N : ℝ) - 1) * (1 - 2 / (N : ℝ)) ^ k := by
  have h2 := wfExpect_emptyFF N k 2 hN
  simp only [emptyFF, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at h2
  have hfun : (fun i : ℕ => ((N : ℝ) - i) * ((N : ℝ) - i - 1)) =
      fun i : ℕ => ((N : ℝ) - i - 1) * ((N : ℝ) - i) := by funext i; ring
  rw [hfun, h2]
  ring

private lemma wfExpect_var_exact (N k : ℕ) (hN : 0 < N) :
    wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) =
      (N : ℝ) * ((N : ℝ) - 1) * (1 - 2 / (N : ℝ)) ^ k +
      (N : ℝ) * (1 - 1 / (N : ℝ)) ^ k -
      (N : ℝ) ^ 2 * ((1 - 1 / (N : ℝ)) ^ k) ^ 2 := by
  set a1 : ℝ := (1 - 1 / (N : ℝ)) ^ k
  have h1 := wfExpect_empty1 N k hN
  have h2 := wfExpect_emptyFF2 N k hN
  have hexp : (fun i : ℕ => ((i : ℝ) - mu N k) ^ 2) =
      fun i : ℕ => (((N : ℝ) - i) * ((N : ℝ) - i - 1)) +
        (1 - 2 * (N : ℝ) * a1) * ((N : ℝ) - i) + ((N : ℝ) * a1) ^ 2 := by
    funext i; unfold mu; simp only [a1]; ring
  rw [hexp, wfExpect_add, wfExpect_add, wfExpect_smul, wfExpect_const, h2, h1]
  simp only [a1]; ring

private lemma wfExpect_delta_ff2_exact (N k : ℕ) (hN : 0 < N) :
    wfExpect N k (fun i => ((k : ℝ) - i) * ((k : ℝ) - i - 1)) =
      ((N : ℝ) - k) * ((N : ℝ) - k + 1) -
      2 * (N : ℝ) * ((N : ℝ) - k) * (1 - 1 / (N : ℝ)) ^ k +
      (N : ℝ) * ((N : ℝ) - 1) * (1 - 2 / (N : ℝ)) ^ k := by
  have h1 := wfExpect_empty1 N k hN
  have h2 := wfExpect_emptyFF2 N k hN
  have hexp : (fun i : ℕ => ((k : ℝ) - i) * ((k : ℝ) - i - 1)) =
      fun i : ℕ => (((N : ℝ) - i) * ((N : ℝ) - i - 1)) +
        (-2 * ((N : ℝ) - k)) * ((N : ℝ) - i) + ((N : ℝ) - k) * ((N : ℝ) - k + 1) := by
    funext i; ring
  rw [hexp, wfExpect_add, wfExpect_add, wfExpect_smul, wfExpect_const, h2, h1]
  ring

/-! ### Inductive moment bounds for collisions and centered deviations -/

private noncomputable def ff : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m + 1, x => (x - m) * ff m x

private lemma ff_succ_arg (m : ℕ) (x : ℝ) :
    ff (m + 1) (x + 1) = ff (m + 1) x + ((m + 1 : ℕ) : ℝ) * ff m x := by
  induction m with
  | zero => simp [ff]
  | succ m ih =>
    have hmul : ff (m + 1 + 1) (x + 1) = (x - m) * ff (m + 1) (x + 1) := by
      simp only [ff, Nat.cast_add, Nat.cast_one]; ring
    rw [hmul, ih]
    simp only [ff, Nat.cast_add, Nat.cast_one]; ring

private lemma ff_zero_succ (m : ℕ) : ff (m + 1) 0 = 0 := by
  induction m with
  | zero => simp [ff]
  | succ m ih => rw [ff, ih, mul_zero]

private lemma ff_nonneg_nat (m d : ℕ) : 0 ≤ ff m (d : ℝ) := by
  induction m with
  | zero => simp [ff]
  | succ m ih =>
    simp only [ff]
    by_cases h : m ≤ d
    · have hmd : (m : ℝ) ≤ d := by exact_mod_cast h
      exact mul_nonneg (sub_nonneg.mpr hmd) ih
    · have hlt : d < m := by omega
      have hzero : ∀ r : ℕ, d < r → ff r (d : ℝ) = 0 := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ihr =>
          simp only [ff]
          by_cases hEq : d = r
          · subst hEq; simp
          · rw [ihr (by omega), mul_zero]
      rw [hzero m hlt, mul_zero]

private lemma sum_pow_step (m j : ℕ) (hm : 1 ≤ m) :
    (2 * m : ℝ) * (j : ℝ) ^ (2 * m - 1) ≤ ((j + 1 : ℕ) : ℝ) ^ (2 * m) - (j : ℝ) ^ (2 * m) := by
  have hbin : ((j : ℝ) + 1) ^ (2 * m) =
      ∑ r ∈ Finset.range (2 * m + 1), (j : ℝ) ^ r * (Nat.choose (2 * m) r : ℝ) := by
    simpa [one_pow, mul_one] using add_pow (j : ℝ) (1 : ℝ) (2 * m)
  rw [Nat.cast_add, Nat.cast_one, hbin]
  have hsplit : ∑ r ∈ Finset.range (2 * m + 1), (j : ℝ) ^ r * (Nat.choose (2 * m) r : ℝ) =
      (∑ r ∈ Finset.range (2 * m), (j : ℝ) ^ r * (Nat.choose (2 * m) r : ℝ)) + (j : ℝ) ^ (2 * m) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  rw [hsplit, add_sub_cancel_right]
  have hmem : 2 * m - 1 ∈ Finset.range (2 * m) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun r => (j : ℝ) ^ r * (Nat.choose (2 * m) r : ℝ))
    (fun r _ => by positivity) hmem
  have hch : Nat.choose (2 * m) (2 * m - 1) = 2 * m := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * m ≠ 0 by omega)
    rw [hn, Nat.succ_sub_one]
    exact Nat.choose_succ_self_right n
  rw [hch, mul_comm] at hle
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hle

private lemma wfExpect_delta_ff_le (N m k : ℕ) (hN : 0 < N) (hkN : k ≤ N) :
    wfExpect N k (fun i => ff m ((k : ℝ) - i)) ≤ ((k : ℝ) ^ 2 / (2 * N)) ^ m := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  induction m generalizing k with
  | zero => simp [ff, wfExpect_const]
  | succ m ihm =>
    induction k with
    | zero =>
      simp only [wfExpect, Nat.cast_zero, sub_zero, ff_zero_succ, zero_pow (by omega : 2 ≠ 0),
        zero_div, zero_pow (Nat.succ_ne_zero m), le_refl]
    | succ k ihk =>
      simp only [wfExpect]
      have hstep : (fun i : ℕ => ((i : ℝ) / N) * ff (m + 1) (((k + 1 : ℕ) : ℝ) - i) +
          (1 - (i : ℝ) / N) * ff (m + 1) (((k + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ))) =
          fun i : ℕ => ff (m + 1) ((k : ℝ) - i) +
            ((i : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * ff m ((k : ℝ) - i) := by
        funext i
        have h1 : ((k + 1 : ℕ) : ℝ) - i = ((k : ℝ) - i) + 1 := by push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) = (k : ℝ) - i := by push_cast; ring
        rw [h1, h2, ff_succ_arg]; ring
      rw [hstep]
      have hle1 : wfExpect N k (fun i : ℕ => ff (m + 1) ((k : ℝ) - i) +
            ((i : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * ff m ((k : ℝ) - i)) ≤
          wfExpect N k (fun i : ℕ => ff (m + 1) ((k : ℝ) - i) +
            ((k : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * ff m ((k : ℝ) - i)) := by
        apply wfExpect_mono_zero N k (by omega)
        intro i hi
        have hff : 0 ≤ ff m ((k : ℝ) - i) := by
          rw [← Nat.cast_sub hi]; exact ff_nonneg_nat m (k - i)
        have hfrac : (i : ℝ) / N ≤ (k : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hi) hNp.le
        have hmp : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hfrac hmp]
      have hrhs : wfExpect N k (fun i : ℕ => ff (m + 1) ((k : ℝ) - i) +
            ((k : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * ff m ((k : ℝ) - i)) =
          wfExpect N k (fun i => ff (m + 1) ((k : ℝ) - i)) +
            ((k : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * wfExpect N k (fun i => ff m ((k : ℝ) - i)) := by
        rw [wfExpect_add, wfExpect_smul]
      have hihk := ihk (by omega)
      have hihm := ihm k (by omega)
      have hmul : ((k : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * wfExpect N k (fun i => ff m ((k : ℝ) - i)) ≤
          ((k : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ m :=
        mul_le_mul_of_nonneg_left hihm (by positivity)
      have hpow_step : ((k : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ m ≤
          (((k + 1 : ℕ) : ℝ) ^ 2 / (2 * N)) ^ (m + 1) - ((k : ℝ) ^ 2 / (2 * N)) ^ (m + 1) := by
        have hsp := sum_pow_step (m + 1) k (by omega)
        have hden : (0 : ℝ) < (2 * (N : ℝ)) ^ (m + 1) := by positivity
        have hsp' : ((2 * (m + 1) : ℕ) : ℝ) * (k : ℝ) ^ (2 * m + 1) ≤
            ((k + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) - (k : ℝ) ^ (2 * (m + 1)) := by
          simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.cast_mul, Nat.cast_ofNat] using hsp
        have hdiv := div_le_div_of_nonneg_right hsp' hden.le
        have hlhs : ((k : ℝ) / N) * ((m + 1 : ℕ) : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ m =
            ((2 * (m + 1) : ℕ) : ℝ) * (k : ℝ) ^ (2 * m + 1) / (2 * (N : ℝ)) ^ (m + 1) := by
          rw [div_pow, ← pow_mul, pow_succ]
          push_cast; field_simp [hNp.ne']; ring
        have hrhs : (((k + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) - (k : ℝ) ^ (2 * (m + 1))) /
              (2 * (N : ℝ)) ^ (m + 1) =
            (((k + 1 : ℕ) : ℝ) ^ 2 / (2 * N)) ^ (m + 1) - ((k : ℝ) ^ 2 / (2 * N)) ^ (m + 1) := by
          rw [div_pow, div_pow, ← pow_mul, ← pow_mul, sub_div]
        linarith
      linarith

private lemma mu_succ (N k : ℕ) (hN : 0 < N) :
    mu N (k + 1) = (1 - 1 / (N : ℝ)) * mu N k + 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold mu; rw [pow_succ']; field_simp [hN0]; ring

private lemma wfExpect_var_le (N k : ℕ) (hN : 0 < N) (hkN : k ≤ N) :
    wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) ≤ (k : ℝ) ^ 2 / (2 * N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  induction k with
  | zero => simp [wfExpect, mu]
  | succ k ih =>
    simp only [wfExpect]
    have hstep : ∀ i, i ≤ k →
        ((i : ℝ) / N) * ((i : ℝ) - mu N (k + 1)) ^ 2 +
          (1 - (i : ℝ) / N) * (((i + 1 : ℕ) : ℝ) - mu N (k + 1)) ^ 2 ≤
        ((i : ℝ) - mu N k) ^ 2 + (k : ℝ) / N := by
      intro i hi
      rw [mu_succ N k hN]
      set α : ℝ := 1 - 1 / (N : ℝ)
      set p : ℝ := (i : ℝ) / N
      set y : ℝ := (i : ℝ) - mu N k
      have hα0 : 0 ≤ α := sub_nonneg.mpr ((div_le_one hNp).mpr (by exact_mod_cast hN))
      have hα1 : α ≤ 1 := sub_le_self _ (by positivity)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show i ≤ N by omega))
      have hpk : p ≤ (k : ℝ) / N := div_le_div_of_nonneg_right (by exact_mod_cast hi) hNp.le
      have hid : p * ((i : ℝ) - (α * mu N k + 1)) ^ 2 +
          (1 - p) * (((i + 1 : ℕ) : ℝ) - (α * mu N k + 1)) ^ 2 =
          α ^ 2 * y ^ 2 + p * (1 - p) := by
        have h1 : (i : ℝ) - (α * mu N k + 1) = α * y - (1 - p) := by
          simp only [α, p, y]; field_simp [hNp.ne']; ring
        have h2 : ((i + 1 : ℕ) : ℝ) - (α * mu N k + 1) = α * y + p := by
          simp only [α, p, y]; push_cast; field_simp [hNp.ne']; ring
        rw [h1, h2]; ring
      rw [hid]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      have h1 : α ^ 2 * y ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
      have h2 : p * (1 - p) ≤ p := by nlinarith
      linarith
    have hle1 := wfExpect_mono_zero N k (by omega) hstep
    have hrhs : wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2 + (k : ℝ) / N) =
        wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) + (k : ℝ) / N := by
      rw [wfExpect_add, wfExpect_const]
    have hih := ih (by omega)
    have hstepk : (k : ℝ) ^ 2 / (2 * N) + (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * N) := by
      have : (k : ℝ) / N = (2 * (k : ℝ)) / (2 * N) := by ring
      rw [this, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast; nlinarith
    linarith

private lemma m4_step_pt {α p y t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpt : p ≤ t) :
    α ^ 4 * y ^ 4 + 6 * α ^ 2 * y ^ 2 * (p * (1 - p)) +
      4 * α * y * (p * (1 - p) * (2 * p - 1)) +
      p * (1 - p) * (p ^ 3 + (1 - p) ^ 3) ≤
    y ^ 4 + 8 * t * y ^ 2 + 3 * t := by
  have hpq0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hpq_le : p * (1 - p) ≤ t := by nlinarith
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  have hα4 : α ^ 4 ≤ 1 := by nlinarith [sq_nonneg α]
  have ht1 : α ^ 4 * y ^ 4 ≤ y ^ 4 := by
    have : 0 ≤ y ^ 4 := by positivity
    nlinarith
  have ht2 : 6 * α ^ 2 * y ^ 2 * (p * (1 - p)) ≤ 6 * t * y ^ 2 := by
    have ha : 6 * α ^ 2 * y ^ 2 ≤ 6 * y ^ 2 := by nlinarith [sq_nonneg y]
    have hb := mul_le_mul ha hpq_le hpq0 (by positivity)
    linarith
  have ht3 : 4 * α * y * (p * (1 - p) * (2 * p - 1)) ≤ 2 * t * (y ^ 2 + 1) := by
    have h2p : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha : |4 * α * y * (2 * p - 1)| ≤ 4 * |y| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg hα0]
      have hαp : α * |2 * p - 1| ≤ 1 := mul_le_one₀ hα1 (abs_nonneg _) h2p
      have : 4 * α * |y| * |2 * p - 1| = (4 * |y|) * (α * |2 * p - 1|) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hαp
    have h4y : 4 * |y| ≤ 2 * (y ^ 2 + 1) := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    have hyb : 4 * α * y * (2 * p - 1) ≤ 2 * (y ^ 2 + 1) :=
      le_trans (le_abs_self _) (le_trans ha h4y)
    have hmul : (4 * α * y * (2 * p - 1)) * (p * (1 - p)) ≤ (2 * (y ^ 2 + 1)) * t :=
      le_trans (mul_le_mul_of_nonneg_right hyb hpq0) (mul_le_mul_of_nonneg_left hpq_le (by positivity))
    linarith
  have ht4 : p * (1 - p) * (p ^ 3 + (1 - p) ^ 3) ≤ t := by
    have hcube : p ^ 3 + (1 - p) ^ 3 ≤ 1 := by
      have : p ^ 3 + (1 - p) ^ 3 = 1 - 3 * (p * (1 - p)) := by ring
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hcube hpq0) (by linarith)
  linarith

private lemma wfExpect_m4_le (N k : ℕ) (hN : 0 < N) (hkN : k ≤ N) :
    wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 4) ≤
      (k : ℝ) ^ 4 / (N : ℝ) ^ 2 + 3 * (k : ℝ) ^ 2 / (2 * N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  induction k with
  | zero => simp [wfExpect, mu]
  | succ k ih =>
    simp only [wfExpect]
    have hstep : ∀ i, i ≤ k →
        ((i : ℝ) / N) * ((i : ℝ) - mu N (k + 1)) ^ 4 +
          (1 - (i : ℝ) / N) * (((i + 1 : ℕ) : ℝ) - mu N (k + 1)) ^ 4 ≤
        ((i : ℝ) - mu N k) ^ 4 + (8 * ((k : ℝ) / N)) * ((i : ℝ) - mu N k) ^ 2 + 3 * ((k : ℝ) / N) := by
      intro i hi
      rw [mu_succ N k hN]
      set α : ℝ := 1 - 1 / (N : ℝ)
      set p : ℝ := (i : ℝ) / N
      set y : ℝ := (i : ℝ) - mu N k
      have hα0 : 0 ≤ α := sub_nonneg.mpr ((div_le_one hNp).mpr (by exact_mod_cast hN))
      have hα1 : α ≤ 1 := sub_le_self _ (by positivity)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show i ≤ N by omega))
      have hpk : p ≤ (k : ℝ) / N := div_le_div_of_nonneg_right (by exact_mod_cast hi) hNp.le
      have hid : p * ((i : ℝ) - (α * mu N k + 1)) ^ 4 +
          (1 - p) * (((i + 1 : ℕ) : ℝ) - (α * mu N k + 1)) ^ 4 =
          α ^ 4 * y ^ 4 + 6 * α ^ 2 * y ^ 2 * (p * (1 - p)) +
          4 * α * y * (p * (1 - p) * (2 * p - 1)) +
          p * (1 - p) * (p ^ 3 + (1 - p) ^ 3) := by
        have h1 : (i : ℝ) - (α * mu N k + 1) = α * y - (1 - p) := by
          simp only [α, p, y]; field_simp [hNp.ne']; ring
        have h2 : ((i + 1 : ℕ) : ℝ) - (α * mu N k + 1) = α * y + p := by
          simp only [α, p, y]; push_cast; field_simp [hNp.ne']; ring
        rw [h1, h2]; ring
      rw [hid]
      exact m4_step_pt hα0 hα1 hp0 hp1 hpk
    have hle1 := wfExpect_mono_zero N k (by omega) hstep
    have hrhs : wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 4 +
          (8 * ((k : ℝ) / N)) * ((i : ℝ) - mu N k) ^ 2 + 3 * ((k : ℝ) / N)) =
        wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 4) +
          (8 * ((k : ℝ) / N)) * wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) +
          3 * ((k : ℝ) / N) := by
      rw [wfExpect_add, wfExpect_add, wfExpect_smul, wfExpect_const]
    have hih := ih (by omega)
    have hvar := wfExpect_var_le N k hN (by omega)
    have hv : (8 * ((k : ℝ) / N)) * wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) ≤
        4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 8 * ((k : ℝ) / N))
      have h2 : (8 * ((k : ℝ) / N)) * ((k : ℝ) ^ 2 / (2 * N)) = 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
        field_simp [hNp.ne']; ring
      linarith
    have hstep4 : (k : ℝ) ^ 4 / (N : ℝ) ^ 2 + 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) ^ 4 / (N : ℝ) ^ 2 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hexp : ((k + 1 : ℕ) : ℝ) ^ 4 - ((k : ℝ) ^ 4 + 4 * (k : ℝ) ^ 3) =
          6 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1 := by push_cast; ring
      have : 0 ≤ 6 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1 := by positivity
      linarith
    have hstep2 : 3 * (k : ℝ) ^ 2 / (2 * N) + 3 * ((k : ℝ) / N) ≤
        3 * ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * N) := by
      push_cast
      have : 3 * ((k : ℝ) / N) = 6 * (k : ℝ) / (2 * N) := by ring
      rw [this, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith

/-! ### Alternating binomial truncations for `(1 - x) ^ k` -/

private noncomputable def P2 (k : ℕ) (x : ℝ) : ℝ :=
  1 - k * x + (k : ℝ) * (k - 1) / 2 * x ^ 2

private noncomputable def P3 (k : ℕ) (x : ℝ) : ℝ :=
  P2 k x - (k : ℝ) * (k - 1) * (k - 2) / 6 * x ^ 3

private noncomputable def P4 (k : ℕ) (x : ℝ) : ℝ :=
  P3 k x + (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / 24 * x ^ 4

private noncomputable def P5 (k : ℕ) (x : ℝ) : ℝ :=
  P4 k x - (k : ℝ) * (k - 1) * (k - 2) * (k - 3) * (k - 4) / 120 * x ^ 5

private lemma nat_ff2_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * (k - 1) := by
  rcases k with _ | _ | k
  · simp
  · simp
  · push_cast; nlinarith

private lemma nat_ff3_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * (k - 1) * (k - 2) := by
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have h : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

private lemma nat_ff4_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * (k - 1) * (k - 2) * (k - 3) := by
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · have h : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma nat_ff5_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * (k - 1) * (k - 2) * (k - 3) * (k - 4) := by
  rcases k with _ | _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · simp
  · have h : (5 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by linarith)) (by linarith)

private lemma pow_le_P2 (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ k ≤ P2 k x := by
  induction k with
  | zero => simp [P2]
  | succ k ih =>
    rw [pow_succ']
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx1)
    have h2 : (1 - x) * P2 k x = P2 (k + 1) x - (k : ℝ) * (k - 1) / 2 * x ^ 3 := by
      unfold P2; push_cast; ring
    have h3 : 0 ≤ (k : ℝ) * (k - 1) / 2 * x ^ 3 :=
      mul_nonneg (div_nonneg (nat_ff2_nonneg k) (by norm_num)) (pow_nonneg hx0 3)
    linarith

private lemma P3_le_pow (k : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    P3 k x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp [P3, P2]
  | succ k ih =>
    rw [pow_succ']
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx1)
    have h2 : (1 - x) * P3 k x = P3 (k + 1) x + (k : ℝ) * (k - 1) * (k - 2) / 6 * x ^ 4 := by
      unfold P3 P2; push_cast; ring
    have h3 : 0 ≤ (k : ℝ) * (k - 1) * (k - 2) / 6 * x ^ 4 :=
      mul_nonneg (div_nonneg (nat_ff3_nonneg k) (by norm_num)) (by positivity)
    linarith

private lemma pow_le_P4 (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ k ≤ P4 k x := by
  induction k with
  | zero => simp [P4, P3, P2]
  | succ k ih =>
    rw [pow_succ']
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx1)
    have h2 : (1 - x) * P4 k x =
        P4 (k + 1) x - (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / 24 * x ^ 5 := by
      unfold P4 P3 P2; push_cast; ring
    have h3 : 0 ≤ (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / 24 * x ^ 5 :=
      mul_nonneg (div_nonneg (nat_ff4_nonneg k) (by norm_num)) (pow_nonneg hx0 5)
    linarith

private lemma P5_le_pow (k : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    P5 k x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp [P5, P4, P3, P2]
  | succ k ih =>
    rw [pow_succ']
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx1)
    have h2 : (1 - x) * P5 k x =
        P5 (k + 1) x + (k : ℝ) * (k - 1) * (k - 2) * (k - 3) * (k - 4) / 120 * x ^ 6 := by
      unfold P5 P4 P3 P2; push_cast; ring
    have h3 : 0 ≤ (k : ℝ) * (k - 1) * (k - 2) * (k - 3) * (k - 4) / 120 * x ^ 6 :=
      mul_nonneg (div_nonneg (nat_ff5_nonneg k) (by norm_num)) (by positivity)
    linarith

/-! ### Foster-Lyapunov potential and comparison lemmas -/

private noncomputable def phi (N i : ℕ) : ℝ :=
  2 * (N : ℝ) * (1 - 1 / (i : ℝ)) - Real.log i / 3

private noncomputable def h1 (i : ℕ) : ℝ := 1 - 1 / (i : ℝ)

private noncomputable def h2 (N i : ℕ) : ℝ := ((i : ℝ) - 1) / (N : ℝ)

private noncomputable def drift (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
  f k - wfExpect N k f

private lemma delta_lower (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) * (k - 1) / (3 * N) ≤ (k : ℝ) - mu N k := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hp3 := P3_le_pow k hx1
  unfold mu
  have h1 : (k : ℝ) - (N : ℝ) * (1 - P3 k (1 / (N : ℝ))) ≤
      (k : ℝ) - (N : ℝ) * (1 - (1 - 1 / (N : ℝ)) ^ k) := by nlinarith
  have h2 : (k : ℝ) - (N : ℝ) * (1 - P3 k (1 / (N : ℝ))) =
      (k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) := by
    unfold P3 P2; field_simp [hNp.ne']; ring
  have hk2 : (k : ℝ) - 2 ≤ N := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  have hkk : 0 ≤ (k : ℝ) * (k - 1) := nat_ff2_nonneg k
  have h3 : (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) ≤ (k : ℝ) * (k - 1) / (6 * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (k : ℝ) * (k - 1) * ((k : ℝ) - 2) ≤ (k : ℝ) * (k - 1) * N :=
      mul_le_mul_of_nonneg_left hk2 hkk
    nlinarith
  have hdiff : (k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) / (6 * N) =
      (k : ℝ) * (k - 1) / (3 * N) := by field_simp [hNp.ne']; ring
  linarith

private lemma mu_ge_half_k (N k : ℕ) (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) / 2 ≤ mu N k := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hp2 := pow_le_P2 k (by positivity : 0 ≤ 1 / (N : ℝ)) hx1
  unfold mu
  have h1 : (N : ℝ) * (1 - P2 k (1 / (N : ℝ))) ≤ (N : ℝ) * (1 - (1 - 1 / (N : ℝ)) ^ k) := by
    nlinarith
  have h2 : (N : ℝ) * (1 - P2 k (1 / (N : ℝ))) = (k : ℝ) - (k : ℝ) * (k - 1) / (2 * N) := by
    unfold P2; field_simp [hNp.ne']; ring
  have hkN' : (k : ℝ) - 1 ≤ N := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  have h3 : (k : ℝ) * (k - 1) / (2 * N) ≤ (k : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  linarith

private lemma drift_h1_ge (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    1 / (6 * (N : ℝ)) ≤ drift N k h1 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hpt : ∀ i, 1 ≤ i → i ≤ k → ((k : ℝ) - i) / (k : ℝ) ^ 2 ≤ 1 / (i : ℝ) - 1 / (k : ℝ) := by
    intro i hi hik
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
    have hdiff : 1 / (i : ℝ) - 1 / (k : ℝ) = ((k : ℝ) - i) / ((k : ℝ) * i) := by
      field_simp [hip.ne', hkp.ne']
    rw [hdiff]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hdrift : drift N k h1 = wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) := by
    unfold drift h1
    rw [wfExpect_sub, wfExpect_const, wfExpect_sub, wfExpect_const]; ring
  rw [hdrift]
  have h1 := wfExpect_mono N k (by omega) hkN hpt
  have h2 : wfExpect N k (fun i => ((k : ℝ) - i) / (k : ℝ) ^ 2) =
      ((k : ℝ) - mu N k) / (k : ℝ) ^ 2 := by
    have : (fun i : ℕ => ((k : ℝ) - i) / (k : ℝ) ^ 2) =
        fun i : ℕ => (1 / (k : ℝ) ^ 2) * ((k : ℝ) - i) := by funext i; ring
    rw [this, wfExpect_smul, wfExpect_delta N k (by omega)]; ring
  have hd := delta_lower N k hN hk hkN
  have h3 : ((k : ℝ) * (k - 1) / (3 * N)) / (k : ℝ) ^ 2 ≤ ((k : ℝ) - mu N k) / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hd (by positivity)
  have h4 : 1 / (6 * (N : ℝ)) ≤ ((k : ℝ) * (k - 1) / (3 * N)) / (k : ℝ) ^ 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hkk : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * (k - 1)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hkk (by positivity : (0 : ℝ) ≤ 3 * N)]
  linarith

private lemma drift_h2_ge (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) ≤ drift N k (h2 N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hdrift : drift N k (h2 N) = ((k : ℝ) - mu N k) / (N : ℝ) := by
    unfold drift h2
    have : (fun i : ℕ => ((i : ℝ) - 1) / (N : ℝ)) =
        fun i : ℕ => (1 / (N : ℝ)) * (i : ℝ) - 1 / (N : ℝ) := by funext i; ring
    rw [this, wfExpect_sub, wfExpect_smul, wfExpect_const, wfExpect_id N k (by omega)]; ring
  rw [hdrift]
  have hd := delta_lower N k hN hk hkN
  have h1 : ((k : ℝ) * (k - 1) / (3 * N)) / (N : ℝ) ≤ ((k : ℝ) - mu N k) / (N : ℝ) :=
    div_le_div_of_nonneg_right hd hNp.le
  have h2 : (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) ≤ ((k : ℝ) * (k - 1) / (3 * N)) / (N : ℝ) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hkk : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * (k - 1)) := by nlinarith
    have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hkk hN2]
  linarith

private lemma self_prob_lt_one (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) < 1 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd_pos : 0 < (k : ℝ) - mu N k := by
    have hd := delta_lower N k hN hk hkN
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hnum : 0 < (k : ℝ) * (k - 1) := by nlinarith
    have : 0 < (k : ℝ) * (k - 1) / (3 * N) := div_pos hnum (by positivity)
    linarith
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      (k : ℝ) - i ≤ (k : ℝ) * (1 - if i = k then (1 : ℝ) else 0) := by
    intro i _ hik
    by_cases h : i = k
    · subst h; simp
    · simp only [h, ↓reduceIte, sub_zero, mul_one]; linarith
  have hle := wfExpect_mono N k (by omega) hkN hpt
  rw [wfExpect_delta N k (by omega), wfExpect_smul, wfExpect_sub, wfExpect_const] at hle
  nlinarith

private lemma mrcaTime_le_of_drift (N : ℕ) (hN : 2 ≤ N) (F : ℕ → ℝ)
    (hF1 : F 1 = 0) (hF : ∀ k, 2 ≤ k → k ≤ N → 1 ≤ drift N k F) :
    ∀ k, 1 ≤ k → k ≤ N → mrcaTime N k ≤ F k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkN
    by_cases hk1 : k ≤ 1
    · have : k = 1 := by omega
      subst this; unfold mrcaTime; simp [hF1]
    · have hk2 : 2 ≤ k := by omega
      have hp := self_prob_lt_one N k hN hk2 hkN
      have h1mp : 0 < 1 - wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) := by linarith
      rw [mrcaTime]; simp only [show ¬ k ≤ 1 by omega, ↓reduceIte]; rw [div_le_iff₀ h1mp]
      have hmono : wfExpect N k (fun i => if _ : i < k then mrcaTime N i else 0) ≤
          wfExpect N k (fun i => if i < k then F i else 0) := by
        apply wfExpect_mono N k (by omega) hkN
        intro i hi hik
        by_cases hlt : i < k
        · simp only [hlt, ↓reduceDIte, ↓reduceIte]; exact ih i hlt hi (by omega)
        · simp [hlt]
      have hsplit : wfExpect N k F =
          wfExpect N k (fun i => if i < k then F i else 0) +
          F k * wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) := by
        rw [← wfExpect_smul, ← wfExpect_add]
        apply wfExpect_congr N k (by omega) hkN
        intro i _ hik
        by_cases hlt : i < k
        · have hne : i ≠ k := by omega
          simp [hlt, hne]
        · have heq : i = k := by omega
          subst heq; simp
      have hdr := hF k hk2 hkN; unfold drift at hdr; linarith

private lemma le_mrcaTime_of_drift (N : ℕ) (hN : 2 ≤ N) (F : ℕ → ℝ)
    (hF1 : F 1 = 0) (hF : ∀ k, 2 ≤ k → k ≤ N → drift N k F ≤ 1) :
    ∀ k, 1 ≤ k → k ≤ N → F k ≤ mrcaTime N k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkN
    by_cases hk1 : k ≤ 1
    · have : k = 1 := by omega
      subst this; unfold mrcaTime; simp [hF1]
    · have hk2 : 2 ≤ k := by omega
      have hp := self_prob_lt_one N k hN hk2 hkN
      have h1mp : 0 < 1 - wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) := by linarith
      rw [mrcaTime]; simp only [show ¬ k ≤ 1 by omega, ↓reduceIte]; rw [le_div_iff₀ h1mp]
      have hmono : wfExpect N k (fun i => if i < k then F i else 0) ≤
          wfExpect N k (fun i => if _ : i < k then mrcaTime N i else 0) := by
        apply wfExpect_mono N k (by omega) hkN
        intro i hi hik
        by_cases hlt : i < k
        · simp only [hlt, ↓reduceDIte, ↓reduceIte]; exact ih i hlt hi (by omega)
        · simp [hlt]
      have hsplit : wfExpect N k F =
          wfExpect N k (fun i => if i < k then F i else 0) +
          F k * wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) := by
        rw [← wfExpect_smul, ← wfExpect_add]
        apply wfExpect_congr N k (by omega) hkN
        intro i _ hik
        by_cases hlt : i < k
        · have hne : i ≠ k := by omega
          simp [hlt, hne]
        · have heq : i = k := by omega
          subst heq; simp
      have hdr := hF k hk2 hkN; unfold drift at hdr; linarith

/-! ### Elementary real log bounds and drift decomposition -/

private lemma log_ratio_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ (b - a) / a := by
  have h1 : 1 - a / b ≤ Real.log (b / a) := by
    have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne'] at *
    linarith
  have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have eq1 : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
  have eq2 : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
  exact ⟨by linarith, by linarith⟩

private lemma drift_phi_eq (N k : ℕ) (hk : 2 ≤ k) (hkN : k ≤ N) :
    drift N k (phi N) =
      2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) -
      wfExpect N k (fun i => Real.log ((k : ℝ) / i)) / 3 := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold drift phi
  have hcongr : wfExpect N k (fun i => Real.log k - Real.log i) =
      wfExpect N k (fun i => Real.log ((k : ℝ) / i)) := by
    apply wfExpect_congr N k (by omega) hkN
    intro i hi _
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    rw [Real.log_div hkp.ne' hip.ne']
  have hlog : Real.log k - wfExpect N k (fun i => Real.log i) =
      wfExpect N k (fun i => Real.log ((k : ℝ) / i)) := by
    rw [← hcongr, wfExpect_sub, wfExpect_const]
  have hinv : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) =
      wfExpect N k (fun i => 1 / (i : ℝ)) - 1 / (k : ℝ) := by
    rw [wfExpect_sub, wfExpect_const]
  have hdiv3 : wfExpect N k (fun i : ℕ => Real.log i / 3) =
      (1 / 3 : ℝ) * wfExpect N k (fun i => Real.log i) := by
    rw [← wfExpect_smul]; congr 1; funext i; ring
  rw [wfExpect_sub, wfExpect_smul, wfExpect_sub, wfExpect_const, hdiv3]
  have hlin : 2 * (N : ℝ) * (1 - 1 / (k : ℝ)) - Real.log k / 3 -
      (2 * (N : ℝ) * (1 - wfExpect N k (fun i => 1 / (i : ℝ))) -
        1 / 3 * wfExpect N k (fun i => Real.log i)) =
      2 * (N : ℝ) * (wfExpect N k (fun i => 1 / (i : ℝ)) - 1 / (k : ℝ)) -
      (Real.log k - wfExpect N k (fun i => Real.log i)) / 3 := by ring
  rw [hlin, hinv, hlog]

/-! ### Regimes 0, 1, 2: small N, k = 2, and large k ≥ N/4 -/

private lemma regime_small_N (N k : ℕ) (hN : 2 ≤ N) (hN20 : N < 20) (hk : 2 ≤ k) (hkN : k ≤ N) :
    |drift N k (phi N) - 1| ≤ 6000 * (drift N k h1 + drift N k (h2 N)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNle : (N : ℝ) ≤ 20 := by exact_mod_cast (show N ≤ 20 by omega)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  rw [drift_phi_eq N k hk hkN]
  have hinv_lo : 0 ≤ wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) := by
    calc (0 : ℝ) = wfExpect N k (fun _ => 0) := (wfExpect_const N k 0).symm
      _ ≤ _ := wfExpect_mono N k (by omega) hkN fun i hi hik => by
          have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
          have : (i : ℝ) ≤ k := by exact_mod_cast hik
          linarith [one_div_le_one_div_of_le hip this]
  have hinv_hi : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ≤ 1 := by
    calc _ ≤ wfExpect N k (fun _ => 1) := wfExpect_mono N k (by omega) hkN fun i hi _ => by
            have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
            have h1 : 1 / (i : ℝ) ≤ 1 := div_le_one_of_le₀ hi1 (by positivity)
            have h2 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
            linarith
      _ = 1 := wfExpect_const N k 1
  have hlog_lo : 0 ≤ wfExpect N k (fun i => Real.log ((k : ℝ) / i)) := by
    calc (0 : ℝ) = wfExpect N k (fun _ => 0) := (wfExpect_const N k 0).symm
      _ ≤ _ := wfExpect_mono N k (by omega) hkN fun i hi hik => by
          have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
          exact Real.log_nonneg ((one_le_div hip).mpr (by exact_mod_cast hik))
  have hlog_hi : wfExpect N k (fun i => Real.log ((k : ℝ) / i)) ≤ k := by
    calc _ ≤ wfExpect N k (fun _ => (k : ℝ)) := wfExpect_mono N k (by omega) hkN fun i hi _ => by
            have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
            have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
            have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
            have h1 := (log_ratio_bounds hip hkp).2
            have h2 : ((k : ℝ) - i) / (i : ℝ) ≤ k := by rw [div_le_iff₀ hip]; nlinarith
            linarith
      _ = k := wfExpect_const N k (k : ℝ)
  have hd1 := drift_h1_ge N k hN hk hkN
  have hd2 := drift_h2_ge N k hN hk hkN
  have hd2_nn : 0 ≤ drift N k (h2 N) := le_trans (by positivity) hd2
  have hd1_ge : (1 : ℝ) / 120 ≤ drift N k h1 := by
    have : 1 / (120 : ℝ) ≤ 1 / (6 * (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  rw [abs_le]; constructor <;> nlinarith

private lemma regime_k2 (N : ℕ) (hN : 2 ≤ N) :
    |drift N 2 (phi N) - 1| ≤ 6 * (drift N 2 h1 + drift N 2 (h2 N)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hval : drift N 2 (phi N) = 1 - Real.log 2 / (3 * (N : ℝ)) := by
    have hwf : wfExpect N 2 (phi N) = (1 / (N : ℝ)) * phi N 1 + (1 - 1 / (N : ℝ)) * phi N 2 := by
      simp [wfExpect]
    unfold drift
    rw [hwf]
    unfold phi
    simp only [Nat.cast_ofNat, Nat.cast_one, Real.log_one, div_one, sub_self, mul_zero, zero_div,
      zero_add]
    field_simp [hNp.ne']; ring
  rw [hval]
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hd1 := drift_h1_ge N 2 hN le_rfl hN
  have hd2 := drift_h2_ge N 2 hN le_rfl hN
  have hd2_nn : 0 ≤ drift N 2 (h2 N) := le_trans (by positivity) hd2
  have hle : Real.log 2 / (3 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith
  have h6 : 1 / (N : ℝ) = 6 * (1 / (6 * (N : ℝ))) := by field_simp [hNp.ne']
  have hlog_nn : 0 ≤ Real.log 2 / (3 * (N : ℝ)) := div_nonneg hlog0 (by positivity)
  rw [abs_le]; constructor <;> linarith

private lemma regime_large_k (N k : ℕ) (hN : 20 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) (hlarge : N ≤ 4 * k) :
    |drift N k (phi N) - 1| ≤ 40000 * (drift N k h1 + drift N k (h2 N)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have h4k : (N : ℝ) ≤ 4 * k := by exact_mod_cast hlarge
  have hmu : (N : ℝ) / 8 ≤ mu N k := by
    have := mu_ge_half_k N k (by omega) (by omega) hkN
    linarith
  have hmup : 0 < mu N k := by linarith
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      1 / (i : ℝ) ≤ 2 / mu N k + 4 * ((i : ℝ) - mu N k) ^ 2 / (mu N k) ^ 2 := by
    intro i hi _
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hip : (0 : ℝ) < i := by linarith
    by_cases hge : mu N k / 2 ≤ i
    · have h1 : 1 / (i : ℝ) ≤ 2 / mu N k := by rw [div_le_div_iff₀ hip hmup]; linarith
      have h2 : 0 ≤ 4 * ((i : ℝ) - mu N k) ^ 2 / (mu N k) ^ 2 := by positivity
      linarith
    · have hlt : (i : ℝ) < mu N k / 2 := not_le.mp hge
      have h1 : 1 / (i : ℝ) ≤ 1 := div_le_one_of_le₀ hi1 hip.le
      have h2 : 1 ≤ 4 * ((i : ℝ) - mu N k) ^ 2 / (mu N k) ^ 2 := by
        rw [one_le_div (by positivity)]; nlinarith
      have h3 : 0 ≤ 2 / mu N k := by positivity
      linarith
  have hinv_le : wfExpect N k (fun i => 1 / (i : ℝ)) ≤ 144 / (N : ℝ) := by
    have h1 := wfExpect_mono N k (by omega) hkN hpt
    rw [wfExpect_add, wfExpect_const,
      show wfExpect N k (fun i => 4 * ((i : ℝ) - mu N k) ^ 2 / (mu N k) ^ 2) =
        (4 / (mu N k) ^ 2) * wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) by
        rw [← wfExpect_smul]; congr 1; funext i; ring] at h1
    have hvar := wfExpect_var_le N k (by omega) hkN
    have hvarN : wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) ≤ (N : ℝ) / 2 := by
      have : (k : ℝ) ^ 2 / (2 * N) ≤ (N : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have ht1 : 2 / mu N k ≤ 16 / (N : ℝ) := by rw [div_le_div_iff₀ hmup hNp]; linarith
    have ht2 : (4 / (mu N k) ^ 2) * wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) ≤ 128 / (N : ℝ) := by
      have hm2 : (N : ℝ) ^ 2 / 64 ≤ (mu N k) ^ 2 := by nlinarith
      have ha : (4 / (mu N k) ^ 2) * wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) ≤
          (4 / (mu N k) ^ 2) * ((N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hvarN (by positivity)
      have hb : (4 / (mu N k) ^ 2) * ((N : ℝ) / 2) ≤ 128 / (N : ℝ) := by
        rw [show (4 / (mu N k) ^ 2) * ((N : ℝ) / 2) = 2 * (N : ℝ) / (mu N k) ^ 2 by ring,
          div_le_div_iff₀ (by positivity) hNp]
        nlinarith
      linarith
    have hsum144 : 16 / (N : ℝ) + 128 / (N : ℝ) = 144 / (N : ℝ) := by ring
    linarith
  rw [drift_phi_eq N k hk hkN]
  have hinv_diff_lo : 0 ≤ wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) := by
    rw [← wfExpect_const N k 0]
    apply wfExpect_mono N k (by omega) hkN
    intro i hi hik
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have : (i : ℝ) ≤ k := by exact_mod_cast hik
    linarith [one_div_le_one_div_of_le hip this]
  have hinv_diff_hi : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ≤ 144 / (N : ℝ) := by
    rw [wfExpect_sub, wfExpect_const]
    linarith [div_nonneg zero_le_one hkp.le]
  have hlog_lo : 0 ≤ wfExpect N k (fun i => Real.log ((k : ℝ) / i)) := by
    rw [← wfExpect_const N k 0]
    apply wfExpect_mono N k (by omega) hkN
    intro i hi hik
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    exact Real.log_nonneg ((one_le_div hip).mpr (by exact_mod_cast hik))
  have hlog_hi : wfExpect N k (fun i => Real.log ((k : ℝ) / i)) ≤ 144 := by
    have h1 : wfExpect N k (fun i => Real.log ((k : ℝ) / i)) ≤
        wfExpect N k (fun i => (k : ℝ) * (1 / (i : ℝ))) := by
      apply wfExpect_mono N k (by omega) hkN
      intro i hi _
      have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have hb := (log_ratio_bounds hip hkp).2
      have : ((k : ℝ) - i) / i ≤ (k : ℝ) * (1 / (i : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hip.le
      linarith
    rw [wfExpect_smul] at h1
    have h2 : (k : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ)) ≤ (N : ℝ) * (144 / (N : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hinv_le hkp.le)
        (mul_le_mul_of_nonneg_right hkN' (by positivity))
    have h3 : (N : ℝ) * (144 / (N : ℝ)) = 144 := by field_simp [hNp.ne']
    linarith
  have h2N_hi : 2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ≤ 288 := by
    have h1 := mul_le_mul_of_nonneg_left hinv_diff_hi (by positivity : 0 ≤ 2 * (N : ℝ))
    have h2 : 2 * (N : ℝ) * (144 / (N : ℝ)) = 288 := by field_simp [hNp.ne']; ring
    linarith
  have hd1_nn : 0 ≤ drift N k h1 := le_trans (by positivity) (drift_h1_ge N k (by omega) hk hkN)
  have hd2_ge : (1 : ℝ) / 96 ≤ drift N k (h2 N) := by
    have hd2 := drift_h2_ge N k (by omega) hk hkN
    have : 1 / (96 : ℝ) ≤ (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  rw [abs_le]; constructor <;> nlinarith

/-! ### Shared polynomial error helpers for Regimes 3 and 4 -/

private lemma a_P4_err (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ P4 k x - (1 - x) ^ k ∧ P4 k x - (1 - x) ^ k ≤ (k : ℝ) ^ 5 * x ^ 5 / 120 := by
  have hhi := pow_le_P4 k hx0 hx1
  have hlo := P5_le_pow k hx1
  refine ⟨by linarith, ?_⟩
  have hdiff : P4 k x - P5 k x =
      (k : ℝ) * (k - 1) * (k - 2) * (k - 3) * (k - 4) / 120 * x ^ 5 := by
    unfold P5; ring
  have hkff : (k : ℝ) * (k - 1) * (k - 2) * (k - 3) * (k - 4) ≤ (k : ℝ) ^ 5 := by
    rcases k with _ | _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · simp
    · set r : ℝ := ((k + 5 : ℕ) : ℝ)
      have hr5 : (5 : ℝ) ≤ r := by simp only [r]; push_cast; linarith
      have h1 : r - 1 ≤ r := by linarith
      have h2 : r - 2 ≤ r := by linarith
      have h3 : r - 3 ≤ r := by linarith
      have h4 : r - 4 ≤ r := by linarith
      have hr0 : 0 ≤ r := by linarith
      have h10 : 0 ≤ r - 1 := by linarith
      have h20 : 0 ≤ r - 2 := by linarith
      have h30 : 0 ≤ r - 3 := by linarith
      have h40 : 0 ≤ r - 4 := by linarith
      have hle : r * (r - 1) * (r - 2) * (r - 3) * (r - 4) ≤ r * r * r * r * r := by gcongr
      linarith [show r * r * r * r * r = r ^ 5 by ring]
  have hmul := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hkff (by norm_num : (0 : ℝ) ≤ 120))
    (pow_nonneg hx0 5)
  have hre : (k : ℝ) ^ 5 / 120 * x ^ 5 = (k : ℝ) ^ 5 * x ^ 5 / 120 := by ring
  linarith

private lemma poly_d2_id (N k : ℝ) (hN : N ≠ 0) :
    (N - k) * (N - k + 1) - 2 * N * (N - k) * (1 - k / N + k * (k - 1) / (2 * N ^ 2) -
      k * (k - 1) * (k - 2) / (6 * N ^ 3) + k * (k - 1) * (k - 2) * (k - 3) / (24 * N ^ 4)) +
    N * (N - 1) * (1 - 2 * k / N + 4 * k * (k - 1) / (2 * N ^ 2) -
      8 * k * (k - 1) * (k - 2) / (6 * N ^ 3) + 16 * k * (k - 1) * (k - 2) * (k - 3) / (24 * N ^ 4)) =
    k * (k - 1) * (k - 2) * (3 * k - 1) / (12 * N ^ 2) +
    k * (k - 1) * (k - 2) * (-4 * N + k ^ 2 - 11 * k + 24) / (12 * N ^ 3) := by
  field_simp [hN]; ring

private lemma poly_var_id (N k : ℝ) (hN : N ≠ 0) :
    let u1 := 1 - k / N + k * (k - 1) / (2 * N ^ 2) -
      k * (k - 1) * (k - 2) / (6 * N ^ 3) + k * (k - 1) * (k - 2) * (k - 3) / (24 * N ^ 4)
    let u2 := 1 - 2 * k / N + 4 * k * (k - 1) / (2 * N ^ 2) -
      8 * k * (k - 1) * (k - 2) / (6 * N ^ 3) + 16 * k * (k - 1) * (k - 2) * (k - 3) / (24 * N ^ 4)
    N * (N - 1) * u2 + N * u1 - N ^ 2 * u1 ^ 2 - k * (k - 1) / (2 * N) =
      (-5 * k ^ 3 / 6 + 2 * k ^ 2 - 7 * k / 6) / N ^ 2 +
      (k ^ 5 / 4 - 43 * k ^ 4 / 24 + 11 * k ^ 3 / 2 - 185 * k ^ 2 / 24 + 15 * k / 4) / N ^ 3 +
      (-5 * k ^ 6 / 72 + 11 * k ^ 5 / 24 - 77 * k ^ 4 / 72 + 25 * k ^ 3 / 24 - 13 * k ^ 2 / 36) / N ^ 4 +
      (k ^ 7 / 72 - k ^ 6 / 8 + 31 * k ^ 5 / 72 - 17 * k ^ 4 / 24 + 5 * k ^ 3 / 9 - k ^ 2 / 6) / N ^ 5 +
      (-k ^ 8 / 576 + k ^ 7 / 48 - 29 * k ^ 6 / 288 + k ^ 5 / 4 -
        193 * k ^ 4 / 576 + 11 * k ^ 3 / 48 - k ^ 2 / 16) / N ^ 6 := by
  dsimp only; field_simp [hN]; ring

private lemma P4_one_div (N k : ℕ) (hN : (N : ℝ) ≠ 0) :
    P4 k (1 / (N : ℝ)) = 1 - (k : ℝ) / N + (k : ℝ) * (k - 1) / (2 * (N : ℝ) ^ 2) -
      (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 3) +
      (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 4) := by
  unfold P4 P3 P2; field_simp [hN]

private lemma P4_two_div (N k : ℕ) (hN : (N : ℝ) ≠ 0) :
    P4 k (2 / (N : ℝ)) = 1 - 2 * (k : ℝ) / N + 4 * (k : ℝ) * (k - 1) / (2 * (N : ℝ) ^ 2) -
      8 * (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 3) +
      16 * (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 4) := by
  unfold P4 P3 P2; field_simp [hN]; ring

/-! ### Regime 3: small k (3 ≤ k, 4k < N, k² < N) -/

private lemma small_k_d1_bounds (N k : ℕ) (hN : 20 ≤ N) (_h4k : 4 * k < N) :
    (k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) ≤
      wfExpect N k (fun i => (k : ℝ) - i) ∧
    wfExpect N k (fun i => (k : ℝ) - i) ≤
      (k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) +
      (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 3) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have ha1_lo := P3_le_pow k hx1
  have ha1_hi := pow_le_P4 k (by positivity : 0 ≤ 1 / (N : ℝ)) hx1
  rw [wfExpect_delta N k (by omega)]
  unfold mu
  have hlo : (k : ℝ) - (N : ℝ) * (1 - P3 k (1 / (N : ℝ))) =
      (k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) := by
    unfold P3 P2; field_simp [hNp.ne']; ring
  have hhi : (k : ℝ) - (N : ℝ) * (1 - P4 k (1 / (N : ℝ))) =
      (k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) +
      (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 3) := by
    unfold P4 P3 P2; field_simp [hNp.ne']; ring
  exact ⟨by nlinarith, by nlinarith⟩

private lemma small_k_d2_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hk2N : k ^ 2 < N) :
    |2 * (N : ℝ) * (wfExpect N k (fun i => ((k : ℝ) - i) * ((k : ℝ) - i - 1)) /
      ((k : ℝ) * (k - 1) * (k - 2))) - (3 * (k : ℝ) - 1) / (6 * N)| ≤ 20 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1n : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk2n : (k : ℝ) - 2 ≠ 0 := by linarith
  have h4k' : 4 * (k : ℝ) < N := by exact_mod_cast h4k
  have hk2N' : (k : ℝ) ^ 2 < N := by exact_mod_cast hk2N
  have hkk2 : 0 < (k : ℝ) * (k - 1) * (k - 2) := by nlinarith
  have hkk2_lb : (k : ℝ) ^ 3 / 6 ≤ (k : ℝ) * (k - 1) * (k - 2) := by
    have : (k : ℝ) * (k - 1) * (k - 2) - (k : ℝ) ^ 3 / 6 =
        (k : ℝ) * (5 * (k : ℝ) ^ 2 - 18 * k + 12) / 6 := by ring
    have hq : 0 ≤ 5 * (k : ℝ) ^ 2 - 18 * k + 12 := by nlinarith
    nlinarith
  have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hx2 : (2 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 2 ≤ N by omega))
  have he1 := a_P4_err k (by positivity : 0 ≤ 1 / (N : ℝ)) hx1
  have he2 := a_P4_err k (by positivity : 0 ≤ 2 / (N : ℝ)) hx2
  rw [wfExpect_delta_ff2_exact N k (by omega)]
  set e1 : ℝ := P4 k (1 / (N : ℝ)) - (1 - 1 / (N : ℝ)) ^ k
  set e2 : ℝ := P4 k (2 / (N : ℝ)) - (1 - 2 / (N : ℝ)) ^ k
  have hQ : ((N : ℝ) - k) * ((N : ℝ) - k + 1) -
      2 * (N : ℝ) * ((N : ℝ) - k) * (1 - 1 / (N : ℝ)) ^ k +
      (N : ℝ) * ((N : ℝ) - 1) * (1 - 2 / (N : ℝ)) ^ k =
      (k : ℝ) * (k - 1) * (k - 2) * (3 * k - 1) / (12 * (N : ℝ) ^ 2) +
      (k : ℝ) * (k - 1) * (k - 2) * (-4 * (N : ℝ) + (k : ℝ) ^ 2 - 11 * k + 24) / (12 * (N : ℝ) ^ 3) +
      2 * (N : ℝ) * ((N : ℝ) - k) * e1 - (N : ℝ) * ((N : ℝ) - 1) * e2 := by
    have ha1 : (1 - 1 / (N : ℝ)) ^ k = P4 k (1 / (N : ℝ)) - e1 := by simp [e1]
    have ha2 : (1 - 2 / (N : ℝ)) ^ k = P4 k (2 / (N : ℝ)) - e2 := by simp [e2]
    rw [ha1, ha2, P4_one_div N k hNp.ne', P4_two_div N k hNp.ne']
    have hpid := poly_d2_id (N : ℝ) (k : ℝ) hNp.ne'
    linarith
  rw [hQ]
  have hsplit : 2 * (N : ℝ) * (((k : ℝ) * (k - 1) * (k - 2) * (3 * k - 1) / (12 * (N : ℝ) ^ 2) +
        (k : ℝ) * (k - 1) * (k - 2) * (-4 * (N : ℝ) + (k : ℝ) ^ 2 - 11 * k + 24) / (12 * (N : ℝ) ^ 3) +
        2 * (N : ℝ) * ((N : ℝ) - k) * e1 - (N : ℝ) * ((N : ℝ) - 1) * e2) /
        ((k : ℝ) * (k - 1) * (k - 2))) - (3 * (k : ℝ) - 1) / (6 * N) =
      (-4 * (N : ℝ) + (k : ℝ) ^ 2 - 11 * k + 24) / (6 * (N : ℝ) ^ 2) +
      2 * (N : ℝ) * (2 * (N : ℝ) * ((N : ℝ) - k) * e1 - (N : ℝ) * ((N : ℝ) - 1) * e2) /
        ((k : ℝ) * (k - 1) * (k - 2)) := by
    field_simp [hNp.ne', hkp.ne', hk1n, hk2n]; ring
  rw [hsplit]
  have hp1 : |(-4 * (N : ℝ) + (k : ℝ) ^ 2 - 11 * k + 24) / (6 * (N : ℝ) ^ 2)| ≤ 2 / (N : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6 * (N : ℝ) ^ 2),
      div_le_div_iff₀ (by positivity) hNp]
    have hnum : |-4 * (N : ℝ) + (k : ℝ) ^ 2 - 11 * k + 24| ≤ 12 * (N : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have he1_le : e1 ≤ (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
    have h1 := he1.2
    have h2 : (k : ℝ) ^ 5 * (1 / (N : ℝ)) ^ 5 / 120 = (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
      rw [div_pow, one_pow]; field_simp [hNp.ne']
    linarith
  have he2_le : e2 ≤ 32 * (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
    have h1 := he2.2
    have h2 : (k : ℝ) ^ 5 * (2 / (N : ℝ)) ^ 5 / 120 = 32 * (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
      rw [div_pow]; norm_num; field_simp [hNp.ne']
    linarith
  have he1b : 2 * (N : ℝ) * ((N : ℝ) - k) * e1 ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
    have h1 : 2 * (N : ℝ) * ((N : ℝ) - k) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith only [hNp, hkp]
    have h3 := mul_le_mul h1 he1_le he1.1 (by positivity)
    have h4 : 2 * (N : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5)) =
        (k : ℝ) ^ 5 / (60 * (N : ℝ) ^ 3) := by field_simp [hNp.ne']; ring
    have h5 : (k : ℝ) ^ 5 / (60 * (N : ℝ) ^ 3) ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [pow_pos hNp 3])
    linarith
  have he2b : (N : ℝ) * ((N : ℝ) - 1) * e2 ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
    have h1 : (N : ℝ) * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by nlinarith only [hNp]
    have h3 := mul_le_mul h1 he2_le he2.1 (by positivity)
    have h4 : (N : ℝ) ^ 2 * (32 * (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5)) =
        4 * (k : ℝ) ^ 5 / (15 * (N : ℝ) ^ 3) := by field_simp [hNp.ne']; ring
    have h5 : 4 * (k : ℝ) ^ 5 / (15 * (N : ℝ) ^ 3) ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
      have : (k : ℝ) ^ 5 / (N : ℝ) ^ 3 = 15 * (k : ℝ) ^ 5 / (15 * (N : ℝ) ^ 3) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hkp.le 5]) (by positivity)
    linarith
  have habs : |2 * (N : ℝ) * ((N : ℝ) - k) * e1 - (N : ℝ) * ((N : ℝ) - 1) * e2| ≤
      (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
    have hnn1 : 0 ≤ 2 * (N : ℝ) * ((N : ℝ) - k) * e1 := mul_nonneg (by nlinarith only [hNp, h4k', hkp]) he1.1
    have hnn2 : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * e2 := mul_nonneg (by nlinarith only [hNp, h4k', hk3]) he2.1
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hp2 : |2 * (N : ℝ) * (2 * (N : ℝ) * ((N : ℝ) - k) * e1 - (N : ℝ) * ((N : ℝ) - 1) * e2) /
      ((k : ℝ) * (k - 1) * (k - 2))| ≤ 18 / (N : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), abs_of_pos hkk2]
    calc
      2 * (N : ℝ) * |2 * (N : ℝ) * ((N : ℝ) - k) * e1 - (N : ℝ) * ((N : ℝ) - 1) * e2| /
          ((k : ℝ) * (k - 1) * (k - 2))
          ≤ 2 * (N : ℝ) * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) / ((k : ℝ) ^ 3 / 6) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left habs (by positivity))
              (by positivity) hkk2_lb
      _ = 12 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by field_simp [hNp.ne', hkp.ne']; ring
      _ ≤ 18 / (N : ℝ) := by rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith only [hk2N', hNp]
  have h20 : 2 / (N : ℝ) + 18 / (N : ℝ) = 20 / (N : ℝ) := by ring
  exact le_trans (abs_add_le _ _) (by linarith)

private lemma small_k_d3_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hk2N : k ^ 2 < N) :
    0 ≤ 2 * (N : ℝ) * (wfExpect N k (fun i => ff 3 ((k : ℝ) - i) / (i : ℝ)) /
      ((k : ℝ) * (k - 1) * (k - 2))) ∧
    2 * (N : ℝ) * (wfExpect N k (fun i => ff 3 ((k : ℝ) - i) / (i : ℝ)) /
      ((k : ℝ) * (k - 1) * (k - 2))) ≤ 20 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2N' : (k : ℝ) ^ 2 < N := by exact_mod_cast hk2N
  have hkk2 : 0 < (k : ℝ) * (k - 1) * (k - 2) := by nlinarith
  have hkk2_lb : (k : ℝ) ^ 3 / 6 ≤ (k : ℝ) * (k - 1) * (k - 2) := by
    have : (k : ℝ) * (k - 1) * (k - 2) - (k : ℝ) ^ 3 / 6 =
        (k : ℝ) * (5 * (k : ℝ) ^ 2 - 18 * k + 12) / 6 := by ring
    have hq : 0 ≤ 5 * (k : ℝ) ^ 2 - 18 * k + 12 := by nlinarith
    nlinarith
  have hnn : 0 ≤ wfExpect N k (fun i => ff 3 ((k : ℝ) - i) / (i : ℝ)) := by
    rw [← wfExpect_const N k 0]
    apply wfExpect_mono N k (by omega) (by omega)
    intro i hi hik
    have hff : 0 ≤ ff 3 ((k : ℝ) - i) := by rw [← Nat.cast_sub hik]; exact ff_nonneg_nat 3 (k - i)
    positivity
  have hpt3 : ∀ i, 1 ≤ i → i ≤ k →
      ff 3 ((k : ℝ) - i) / (i : ℝ) ≤
        (8 / (k : ℝ)) * ff 3 ((k : ℝ) - i) + (2 / (k : ℝ)) * ff 4 ((k : ℝ) - i) := by
    intro i hi hik
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hff3 : 0 ≤ ff 3 ((k : ℝ) - i) := by rw [← Nat.cast_sub hik]; exact ff_nonneg_nat 3 (k - i)
    have hinv : 1 / (i : ℝ) ≤ 2 / (k : ℝ) + 2 * ((k : ℝ) - i) / (k : ℝ) := by
      by_cases hge : (k : ℝ) / 2 ≤ i
      · have h1 : 1 / (i : ℝ) ≤ 2 / (k : ℝ) := by rw [div_le_div_iff₀ hip hkp]; linarith
        have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
        have h2 : 0 ≤ 2 * ((k : ℝ) - i) / (k : ℝ) := div_nonneg (by linarith) hkp.le
        linarith
      · have hlt : (i : ℝ) < (k : ℝ) / 2 := not_le.mp hge
        have h1 : 1 / (i : ℝ) ≤ 1 := div_le_one_of_le₀ hi1 hip.le
        have h2 : 1 ≤ 2 * ((k : ℝ) - i) / (k : ℝ) := by rw [one_le_div hkp]; linarith
        linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkp.le]
    have hff_id : ff 3 ((k : ℝ) - i) * (2 / (k : ℝ) + 2 * ((k : ℝ) - i) / (k : ℝ)) =
        (8 / (k : ℝ)) * ff 3 ((k : ℝ) - i) + (2 / (k : ℝ)) * ff 4 ((k : ℝ) - i) := by
      simp only [ff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]
      field_simp [hkp.ne']; ring
    calc
      ff 3 ((k : ℝ) - i) / (i : ℝ) = ff 3 ((k : ℝ) - i) * (1 / (i : ℝ)) := by ring
      _ ≤ ff 3 ((k : ℝ) - i) * (2 / (k : ℝ) + 2 * ((k : ℝ) - i) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv hff3
      _ = _ := hff_id
  have hle3 := wfExpect_mono N k (by omega) (by omega) hpt3
  rw [wfExpect_add, wfExpect_smul, wfExpect_smul] at hle3
  have hm3 := wfExpect_delta_ff_le N 3 k (by omega) (by omega)
  have hm4 := wfExpect_delta_ff_le N 4 k (by omega) (by omega)
  have ha : (8 / (k : ℝ)) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 = (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
    field_simp [hkp.ne', hNp.ne']; ring
  have hb : (2 / (k : ℝ)) * ((k : ℝ) ^ 2 / (2 * N)) ^ 4 = (k : ℝ) ^ 7 / (8 * (N : ℝ) ^ 4) := by
    field_simp [hkp.ne', hNp.ne']; ring
  have h1 := mul_le_mul_of_nonneg_left hm3 (by positivity : 0 ≤ 8 / (k : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hm4 (by positivity : 0 ≤ 2 / (k : ℝ))
  have hsum : wfExpect N k (fun i => ff 3 ((k : ℝ) - i) / (i : ℝ)) ≤
      (k : ℝ) ^ 5 / (N : ℝ) ^ 3 + (k : ℝ) ^ 7 / (8 * (N : ℝ) ^ 4) := by linarith
  refine ⟨by positivity, ?_⟩
  calc
    2 * (N : ℝ) * (wfExpect N k (fun i => ff 3 ((k : ℝ) - i) / (i : ℝ)) /
        ((k : ℝ) * (k - 1) * (k - 2)))
        ≤ 2 * (N : ℝ) * (((k : ℝ) ^ 5 / (N : ℝ) ^ 3 + (k : ℝ) ^ 7 / (8 * (N : ℝ) ^ 4)) /
            ((k : ℝ) ^ 3 / 6)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsum (by positivity) hkk2_lb)
            (by positivity)
    _ = 12 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 3 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 3) := by
        field_simp [hkp.ne', hNp.ne']; ring
    _ ≤ 20 / (N : ℝ) := by
        have h1' : 12 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ 12 / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith
        have h2' : 3 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 3) ≤ 2 / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hNp]
          have hk4 : (k : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 := by nlinarith only [hk2N', hkp]
          nlinarith only [hk4, sq_pos_of_pos hNp, hNp]
        have hsum20 : 12 / (N : ℝ) + 2 / (N : ℝ) ≤ 20 / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hNp.le
        linarith

private lemma small_k_log_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hk2N : k ^ 2 < N) :
    |wfExpect N k (fun i => Real.log ((k : ℝ) / i)) / 3 - ((k : ℝ) - 1) / (6 * N)| ≤ 20 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2N' : (k : ℝ) ^ 2 < N := by exact_mod_cast hk2N
  have hd1 := small_k_d1_bounds N k hN h4k
  have hlog_lo : wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) ≤
      wfExpect N k (fun i => Real.log ((k : ℝ) / i)) := by
    rw [show wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) =
      wfExpect N k (fun i => ((k : ℝ) - i) / (k : ℝ)) by
        rw [show (fun i : ℕ => ((k : ℝ) - i) / (k : ℝ)) =
          fun i : ℕ => (1 / (k : ℝ)) * ((k : ℝ) - i) by funext i; ring, wfExpect_smul]; ring]
    apply wfExpect_mono N k (by omega) (by omega)
    intro i hi _
    exact (log_ratio_bounds (by exact_mod_cast (show 0 < i by omega)) hkp).1
  have hlog_hi : wfExpect N k (fun i => Real.log ((k : ℝ) / i)) ≤
      wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) +
      wfExpect N k (fun i => ((k : ℝ) - i) ^ 2 / ((k : ℝ) * i)) := by
    have hcongr : wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) +
        wfExpect N k (fun i => ((k : ℝ) - i) ^ 2 / ((k : ℝ) * i)) =
        wfExpect N k (fun i => ((k : ℝ) - i) / (i : ℝ)) := by
      rw [show wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) =
        wfExpect N k (fun i => ((k : ℝ) - i) / (k : ℝ)) by
          rw [show (fun i : ℕ => ((k : ℝ) - i) / (k : ℝ)) =
            fun i : ℕ => (1 / (k : ℝ)) * ((k : ℝ) - i) by funext i; ring, wfExpect_smul]; ring,
        ← wfExpect_add]
      apply wfExpect_congr N k (by omega) (by omega)
      intro i hi _
      have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      field_simp [hkp.ne', hip.ne']; ring
    rw [hcongr]
    apply wfExpect_mono N k (by omega) (by omega)
    intro i hi _
    exact (log_ratio_bounds (by exact_mod_cast (show 0 < i by omega)) hkp).2
  have hrem : wfExpect N k (fun i => ((k : ℝ) - i) ^ 2 / ((k : ℝ) * i)) ≤ 20 / (N : ℝ) := by
    have hpt : ∀ i, 1 ≤ i → i ≤ k →
        ((k : ℝ) - i) ^ 2 / ((k : ℝ) * i) ≤
          (4 / (k : ℝ) ^ 2) * ff 1 ((k : ℝ) - i) +
          (8 / (k : ℝ) ^ 2) * ff 2 ((k : ℝ) - i) +
          (2 / (k : ℝ) ^ 2) * ff 3 ((k : ℝ) - i) := by
      intro i hi hik
      have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have hinv : 1 / (i : ℝ) ≤ 2 / (k : ℝ) + 2 * ((k : ℝ) - i) / (k : ℝ) := by
        by_cases hge : (k : ℝ) / 2 ≤ i
        · have h1 : 1 / (i : ℝ) ≤ 2 / (k : ℝ) := by rw [div_le_div_iff₀ hip hkp]; linarith
          have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
          have h2 : 0 ≤ 2 * ((k : ℝ) - i) / (k : ℝ) := div_nonneg (by linarith) hkp.le
          linarith
        · have hlt : (i : ℝ) < (k : ℝ) / 2 := not_le.mp hge
          have h1 : 1 / (i : ℝ) ≤ 1 := div_le_one_of_le₀ hi1 hip.le
          have h2 : 1 ≤ 2 * ((k : ℝ) - i) / (k : ℝ) := by rw [one_le_div hkp]; linarith
          linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkp.le]
      have hmul := mul_le_mul_of_nonneg_left hinv (div_nonneg (sq_nonneg ((k : ℝ) - i)) hkp.le)
      have hl : ((k : ℝ) - i) ^ 2 / (k : ℝ) * (1 / (i : ℝ)) = ((k : ℝ) - i) ^ 2 / ((k : ℝ) * i) := by ring
      have hr : ((k : ℝ) - i) ^ 2 / (k : ℝ) * (2 / (k : ℝ) + 2 * ((k : ℝ) - i) / (k : ℝ)) =
          (4 / (k : ℝ) ^ 2) * ff 1 ((k : ℝ) - i) +
          (8 / (k : ℝ) ^ 2) * ff 2 ((k : ℝ) - i) +
          (2 / (k : ℝ) ^ 2) * ff 3 ((k : ℝ) - i) := by
        simp only [ff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]
        field_simp [hkp.ne']; ring
      linarith
    have hle := wfExpect_mono N k (by omega) (by omega) hpt
    rw [wfExpect_add, wfExpect_add, wfExpect_smul, wfExpect_smul, wfExpect_smul] at hle
    have hm1 := wfExpect_delta_ff_le N 1 k (by omega) (by omega)
    have hm2 := wfExpect_delta_ff_le N 2 k (by omega) (by omega)
    have hm3 := wfExpect_delta_ff_le N 3 k (by omega) (by omega)
    have ht1 : (4 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 / (2 * N)) ^ 1 = 2 / (N : ℝ) := by
      field_simp [hkp.ne', hNp.ne']; ring
    have ht2 : (8 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 / (2 * N)) ^ 2 ≤ 2 / (N : ℝ) := by
      have : (8 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 / (2 * N)) ^ 2 = 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
        field_simp [hkp.ne', hNp.ne']; ring
      rw [this, div_le_div_iff₀ (by positivity) hNp]; nlinarith
    have ht3 : (2 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 ≤ 1 / (N : ℝ) := by
      have : (2 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 = (k : ℝ) ^ 4 / (4 * (N : ℝ) ^ 3) := by
        field_simp [hkp.ne', hNp.ne']; ring
      rw [this, div_le_div_iff₀ (by positivity) hNp]
      have hk4 : (k : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hNp]
    have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 4 / (k : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 8 / (k : ℝ) ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hm3 (by positivity : 0 ≤ 2 / (k : ℝ) ^ 2)
    have hsum20 : 2 / (N : ℝ) + 2 / (N : ℝ) + 1 / (N : ℝ) ≤ 20 / (N : ℝ) := by
      have : 2 / (N : ℝ) + 2 / (N : ℝ) + 1 / (N : ℝ) = 5 / (N : ℝ) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hNp.le
    linarith
  have hd_k : |wfExpect N k (fun i => (k : ℝ) - i) / (3 * (k : ℝ)) - ((k : ℝ) - 1) / (6 * N)| ≤
      1 / (N : ℝ) := by
    have hlo : ((k : ℝ) - 1) / (6 * N) - ((k : ℝ) - 1) * (k - 2) / (18 * (N : ℝ) ^ 2) ≤
        wfExpect N k (fun i => (k : ℝ) - i) / (3 * (k : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hd1.1 (by positivity : 0 ≤ 3 * (k : ℝ))
      have heq : ((k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2)) /
          (3 * (k : ℝ)) =
          ((k : ℝ) - 1) / (6 * N) - ((k : ℝ) - 1) * (k - 2) / (18 * (N : ℝ) ^ 2) := by
        field_simp [hkp.ne', hNp.ne']; ring
      linarith
    have hhi : wfExpect N k (fun i => (k : ℝ) - i) / (3 * (k : ℝ)) ≤
        ((k : ℝ) - 1) / (6 * N) + (k : ℝ) ^ 3 / (72 * (N : ℝ) ^ 3) := by
      have hup : wfExpect N k (fun i => (k : ℝ) - i) ≤ (k : ℝ) * (k - 1) / (2 * N) +
          (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 3) := by
        have hpos : 0 ≤ (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) :=
          div_nonneg (nat_ff3_nonneg k) (by positivity)
        linarith [hd1.2]
      have h1 := div_le_div_of_nonneg_right hup (by positivity : 0 ≤ 3 * (k : ℝ))
      have heq : ((k : ℝ) * (k - 1) / (2 * N) +
          (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 3)) / (3 * (k : ℝ)) =
          ((k : ℝ) - 1) / (6 * N) + ((k : ℝ) - 1) * (k - 2) * (k - 3) / (72 * (N : ℝ) ^ 3) := by
        field_simp [hkp.ne', hNp.ne']; ring
      have hk3le : ((k : ℝ) - 1) * (k - 2) * (k - 3) ≤ (k : ℝ) ^ 3 := by
        have h1' : (k : ℝ) - 1 ≤ k := by linarith
        have h2' : (k : ℝ) - 2 ≤ k := by linarith
        have h3' : (k : ℝ) - 3 ≤ k := by linarith
        have h10 : 0 ≤ (k : ℝ) - 1 := by linarith
        have h20 : 0 ≤ (k : ℝ) - 2 := by linarith
        have h30 : 0 ≤ (k : ℝ) - 3 := by linarith
        have : ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) ≤ (k : ℝ) * k * k := by gcongr
        linarith [show (k : ℝ) * k * k = (k : ℝ) ^ 3 by ring]
      have h2 : ((k : ℝ) - 1) * (k - 2) * (k - 3) / (72 * (N : ℝ) ^ 3) ≤
          (k : ℝ) ^ 3 / (72 * (N : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right hk3le (by positivity)
      linarith
    have hb1 : ((k : ℝ) - 1) * (k - 2) / (18 * (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith
    have hb2 : (k : ℝ) ^ 3 / (72 * (N : ℝ) ^ 3) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNp]
      have hk3N : (k : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hNp]
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  rw [abs_le] at hd_k ⊢
  have hdiv3 : wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) / 3 =
      wfExpect N k (fun i => (k : ℝ) - i) / (3 * (k : ℝ)) := by ring
  have h20 : 1 / (N : ℝ) + 20 / (N : ℝ) / 3 ≤ 20 / (N : ℝ) := by
    have : 1 / (N : ℝ) + 20 / (N : ℝ) / 3 = (23 / 3 : ℝ) / (N : ℝ) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hNp.le
  have h1le20 : 1 / (N : ℝ) ≤ 20 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hNp.le
  exact ⟨by linarith, by linarith⟩

private lemma regime_small_k (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hk2N : k ^ 2 < N) :
    |drift N k (phi N) - 1| ≤ 6000 * (drift N k h1 + drift N k (h2 N)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1n : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk2n : (k : ℝ) - 2 ≠ 0 := by linarith
  have hk2N' : (k : ℝ) ^ 2 < N := by exact_mod_cast hk2N
  have hkk1 : 0 < (k : ℝ) * (k - 1) := by nlinarith
  rw [drift_phi_eq N k (by omega) (by omega)]
  have hnewt : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) =
      wfExpect N k (fun i => (k : ℝ) - i) / ((k : ℝ) * (k - 1)) +
      wfExpect N k (fun i => ((k : ℝ) - i) * ((k : ℝ) - i - 1)) / ((k : ℝ) * (k - 1) * (k - 2)) +
      wfExpect N k (fun i => ff 3 ((k : ℝ) - i) / (i : ℝ)) / ((k : ℝ) * (k - 1) * (k - 2)) := by
    have hcongr : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) =
        wfExpect N k (fun i : ℕ => (1 / ((k : ℝ) * (k - 1))) * ((k : ℝ) - i) +
          (1 / ((k : ℝ) * (k - 1) * (k - 2))) * (((k : ℝ) - i) * ((k : ℝ) - i - 1)) +
          (1 / ((k : ℝ) * (k - 1) * (k - 2))) * (ff 3 ((k : ℝ) - i) / (i : ℝ))) := by
      apply wfExpect_congr N k (by omega) (by omega)
      intro i hi _
      have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      simp only [ff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]
      field_simp [hip.ne', hkp.ne', hk1n, hk2n]; ring
    rw [hcongr, wfExpect_add, wfExpect_add, wfExpect_smul, wfExpect_smul, wfExpect_smul]; ring
  have hd1b := small_k_d1_bounds N k hN h4k
  have hterm1 : |2 * (N : ℝ) * (wfExpect N k (fun i => (k : ℝ) - i) / ((k : ℝ) * (k - 1))) -
      (1 - ((k : ℝ) - 2) / (3 * N))| ≤ 1 / (N : ℝ) := by
    have h1 : 2 * (N : ℝ) * (((k : ℝ) * (k - 1) / (2 * N) -
        (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2)) / ((k : ℝ) * (k - 1))) =
        1 - ((k : ℝ) - 2) / (3 * N) := by
      field_simp [hNp.ne', hkp.ne', hk1n]; ring
    have h2 : 2 * (N : ℝ) * (((k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 3)) /
        ((k : ℝ) * (k - 1))) = ((k : ℝ) - 2) * ((k : ℝ) - 3) / (12 * (N : ℝ) ^ 2) := by
      field_simp [hNp.ne', hkp.ne', hk1n]; ring
    have h3 : ((k : ℝ) - 2) * ((k : ℝ) - 3) / (12 * (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith
    have hmul_lo := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd1b.1 hkk1.le)
      (by positivity : 0 ≤ 2 * (N : ℝ))
    have hmul_hi := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd1b.2 hkk1.le)
      (by positivity : 0 ≤ 2 * (N : ℝ))
    rw [add_div, mul_add, h1, h2] at hmul_hi
    rw [h1] at hmul_lo
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hterm2 := small_k_d2_bound N k hN hk h4k hk2N
  have hterm3 := small_k_d3_bound N k hN hk h4k hk2N
  have hlog := small_k_log_bound N k hN hk h4k hk2N
  have hcancel : (1 - ((k : ℝ) - 2) / (3 * N)) + (3 * (k : ℝ) - 1) / (6 * N) -
      ((k : ℝ) - 1) / (6 * N) - 1 = 2 / (3 * N) := by field_simp [hNp.ne']; ring
  rw [hnewt, mul_add, mul_add]
  have hd1 := drift_h1_ge N k (by omega) (by omega) (by omega)
  have hd2_nn : 0 ≤ drift N k (h2 N) := le_trans (by positivity) (drift_h2_ge N k (by omega) (by omega) (by omega))
  have h1N : 1 / (N : ℝ) = 6 * (1 / (6 * (N : ℝ))) := by field_simp [hNp.ne']
  have h20N : 20 / (N : ℝ) = 20 * (1 / (N : ℝ)) := by ring
  have h23N : 2 / (3 * (N : ℝ)) = (2 / 3 : ℝ) * (1 / (N : ℝ)) := by ring
  rw [abs_le] at hterm1 hterm2 hlog ⊢
  constructor <;> linarith [div_nonneg zero_le_one hNp.le]

/-! ### Regime 4: medium k (3 ≤ k, 4k < N, N ≤ k²) -/

private lemma var_poly_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N) :
    |(N : ℝ) * ((N : ℝ) - 1) * P4 k (2 / (N : ℝ)) + (N : ℝ) * P4 k (1 / (N : ℝ)) -
      (N : ℝ) ^ 2 * (P4 k (1 / (N : ℝ))) ^ 2 - (k : ℝ) * (k - 1) / (2 * N)| ≤
      15 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2 + (k : ℝ) ^ 5 / (N : ℝ) ^ 3) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h4k' : 4 * (k : ℝ) < N := by exact_mod_cast h4k
  have hid : (N : ℝ) * ((N : ℝ) - 1) * P4 k (2 / (N : ℝ)) + (N : ℝ) * P4 k (1 / (N : ℝ)) -
      (N : ℝ) ^ 2 * (P4 k (1 / (N : ℝ))) ^ 2 - (k : ℝ) * (k - 1) / (2 * N) =
      (-5 * (k : ℝ) ^ 3 / 6 + 2 * (k : ℝ) ^ 2 - 7 * k / 6) / (N : ℝ) ^ 2 +
      ((k : ℝ) ^ 5 / 4 - 43 * (k : ℝ) ^ 4 / 24 + 11 * (k : ℝ) ^ 3 / 2 -
        185 * (k : ℝ) ^ 2 / 24 + 15 * k / 4) / (N : ℝ) ^ 3 +
      (-5 * (k : ℝ) ^ 6 / 72 + 11 * (k : ℝ) ^ 5 / 24 - 77 * (k : ℝ) ^ 4 / 72 +
        25 * (k : ℝ) ^ 3 / 24 - 13 * (k : ℝ) ^ 2 / 36) / (N : ℝ) ^ 4 +
      ((k : ℝ) ^ 7 / 72 - (k : ℝ) ^ 6 / 8 + 31 * (k : ℝ) ^ 5 / 72 -
        17 * (k : ℝ) ^ 4 / 24 + 5 * (k : ℝ) ^ 3 / 9 - (k : ℝ) ^ 2 / 6) / (N : ℝ) ^ 5 +
      (-(k : ℝ) ^ 8 / 576 + (k : ℝ) ^ 7 / 48 - 29 * (k : ℝ) ^ 6 / 288 + (k : ℝ) ^ 5 / 4 -
        193 * (k : ℝ) ^ 4 / 576 + 11 * (k : ℝ) ^ 3 / 48 - (k : ℝ) ^ 2 / 16) / (N : ℝ) ^ 6 := by
    rw [P4_one_div N k hNp.ne', P4_two_div N k hNp.ne']
    exact poly_var_id (N : ℝ) (k : ℝ) hNp.ne'
  rw [hid]
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk3]
  have hk3' : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith only [hk3, hk2]
  have hk4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith only [hk3, hk3']
  have hk5 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by nlinarith only [hk3, hk4]
  have hk6_nn : (0 : ℝ) ≤ (k : ℝ) ^ 6 := by positivity
  have hk7_nn : (0 : ℝ) ≤ (k : ℝ) ^ 7 := by positivity
  have hk8_nn : (0 : ℝ) ≤ (k : ℝ) ^ 8 := by positivity
  have ht2 : |(-5 * (k : ℝ) ^ 3 / 6 + 2 * (k : ℝ) ^ 2 - 7 * k / 6) / (N : ℝ) ^ 2| ≤
      4 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hNp),
      show 4 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2) = (4 * (k : ℝ) ^ 3) / (N : ℝ) ^ 2 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have ht3 : |((k : ℝ) ^ 5 / 4 - 43 * (k : ℝ) ^ 4 / 24 + 11 * (k : ℝ) ^ 3 / 2 -
      185 * (k : ℝ) ^ 2 / 24 + 15 * k / 4) / (N : ℝ) ^ 3| ≤
      5 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) := by
    rw [abs_div, abs_of_pos (pow_pos hNp 3),
      show 5 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) = (5 * (k : ℝ) ^ 5) / (N : ℝ) ^ 3 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have hk6_1 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 5 * N := by
    calc (k : ℝ) ^ 6 = (k : ℝ) ^ 5 * k := by ring
      _ ≤ (k : ℝ) ^ 5 * N := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hk5N1 : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 * N := by
    have : (1 : ℝ) ≤ N := by linarith
    nlinarith only [this, pow_nonneg hkp.le 5]
  have ht4 : |(-5 * (k : ℝ) ^ 6 / 72 + 11 * (k : ℝ) ^ 5 / 24 - 77 * (k : ℝ) ^ 4 / 72 +
      25 * (k : ℝ) ^ 3 / 24 - 13 * (k : ℝ) ^ 2 / 36) / (N : ℝ) ^ 4| ≤
      2 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) := by
    rw [abs_div, abs_of_pos (pow_pos hNp 4),
      show 2 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) = (2 * (k : ℝ) ^ 5 * N) / (N : ℝ) ^ 4 by
        field_simp [hNp.ne']]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have hk5N2 : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hNp, h4k', hk3]
    nlinarith only [this, pow_nonneg hkp.le 5]
  have hk6_2 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hNp, h4k', hk3]
    calc (k : ℝ) ^ 6 = (k : ℝ) ^ 5 * k := by ring
      _ ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
  have hk7_2 : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 2 := by
    have : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hkp, h4k']
    calc (k : ℝ) ^ 7 = (k : ℝ) ^ 5 * (k : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
  have ht5 : |((k : ℝ) ^ 7 / 72 - (k : ℝ) ^ 6 / 8 + 31 * (k : ℝ) ^ 5 / 72 -
      17 * (k : ℝ) ^ 4 / 24 + 5 * (k : ℝ) ^ 3 / 9 - (k : ℝ) ^ 2 / 6) / (N : ℝ) ^ 5| ≤
      2 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) := by
    rw [abs_div, abs_of_pos (pow_pos hNp 5),
      show 2 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) = (2 * (k : ℝ) ^ 5 * (N : ℝ) ^ 2) / (N : ℝ) ^ 5 by
        field_simp [hNp.ne']]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have hk5N3 : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 3 := by
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith only [hN1, sq_nonneg (N : ℝ)]
    nlinarith only [this, pow_nonneg hkp.le 5]
  have hk6_3 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 3 := by
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have : (k : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith only [hN1, h4k', hkp, sq_nonneg (N : ℝ)]
    calc (k : ℝ) ^ 6 = (k : ℝ) ^ 5 * k := by ring
      _ ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
  have hk7_3 : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 3 := by
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith only [hN1, h4k', hkp, sq_nonneg (N : ℝ)]
    calc (k : ℝ) ^ 7 = (k : ℝ) ^ 5 * (k : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
  have hk8_3 : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 3 := by
    have : (k : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ hkp.le (by linarith) 3
    calc (k : ℝ) ^ 8 = (k : ℝ) ^ 5 * (k : ℝ) ^ 3 := by ring
      _ ≤ (k : ℝ) ^ 5 * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
  have ht6 : |(-(k : ℝ) ^ 8 / 576 + (k : ℝ) ^ 7 / 48 - 29 * (k : ℝ) ^ 6 / 288 + (k : ℝ) ^ 5 / 4 -
      193 * (k : ℝ) ^ 4 / 576 + 11 * (k : ℝ) ^ 3 / 48 - (k : ℝ) ^ 2 / 16) / (N : ℝ) ^ 6| ≤
      2 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) := by
    rw [abs_div, abs_of_pos (pow_pos hNp 6),
      show 2 * ((k : ℝ) ^ 5 / (N : ℝ) ^ 3) = (2 * (k : ℝ) ^ 5 * (N : ℝ) ^ 3) / (N : ℝ) ^ 6 by
        field_simp [hNp.ne']]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have h1 := abs_add_le
    ((((-5 * (k : ℝ) ^ 3 / 6 + 2 * (k : ℝ) ^ 2 - 7 * k / 6) / (N : ℝ) ^ 2 +
      ((k : ℝ) ^ 5 / 4 - 43 * (k : ℝ) ^ 4 / 24 + 11 * (k : ℝ) ^ 3 / 2 -
        185 * (k : ℝ) ^ 2 / 24 + 15 * k / 4) / (N : ℝ) ^ 3) +
      (-5 * (k : ℝ) ^ 6 / 72 + 11 * (k : ℝ) ^ 5 / 24 - 77 * (k : ℝ) ^ 4 / 72 +
        25 * (k : ℝ) ^ 3 / 24 - 13 * (k : ℝ) ^ 2 / 36) / (N : ℝ) ^ 4) +
      ((k : ℝ) ^ 7 / 72 - (k : ℝ) ^ 6 / 8 + 31 * (k : ℝ) ^ 5 / 72 -
        17 * (k : ℝ) ^ 4 / 24 + 5 * (k : ℝ) ^ 3 / 9 - (k : ℝ) ^ 2 / 6) / (N : ℝ) ^ 5)
    ((-(k : ℝ) ^ 8 / 576 + (k : ℝ) ^ 7 / 48 - 29 * (k : ℝ) ^ 6 / 288 + (k : ℝ) ^ 5 / 4 -
        193 * (k : ℝ) ^ 4 / 576 + 11 * (k : ℝ) ^ 3 / 48 - (k : ℝ) ^ 2 / 16) / (N : ℝ) ^ 6)
  have h2 := abs_add_le
    (((-5 * (k : ℝ) ^ 3 / 6 + 2 * (k : ℝ) ^ 2 - 7 * k / 6) / (N : ℝ) ^ 2 +
      ((k : ℝ) ^ 5 / 4 - 43 * (k : ℝ) ^ 4 / 24 + 11 * (k : ℝ) ^ 3 / 2 -
        185 * (k : ℝ) ^ 2 / 24 + 15 * k / 4) / (N : ℝ) ^ 3) +
      (-5 * (k : ℝ) ^ 6 / 72 + 11 * (k : ℝ) ^ 5 / 24 - 77 * (k : ℝ) ^ 4 / 72 +
        25 * (k : ℝ) ^ 3 / 24 - 13 * (k : ℝ) ^ 2 / 36) / (N : ℝ) ^ 4)
    (((k : ℝ) ^ 7 / 72 - (k : ℝ) ^ 6 / 8 + 31 * (k : ℝ) ^ 5 / 72 -
        17 * (k : ℝ) ^ 4 / 24 + 5 * (k : ℝ) ^ 3 / 9 - (k : ℝ) ^ 2 / 6) / (N : ℝ) ^ 5)
  have h3 := abs_add_le
    ((-5 * (k : ℝ) ^ 3 / 6 + 2 * (k : ℝ) ^ 2 - 7 * k / 6) / (N : ℝ) ^ 2 +
      ((k : ℝ) ^ 5 / 4 - 43 * (k : ℝ) ^ 4 / 24 + 11 * (k : ℝ) ^ 3 / 2 -
        185 * (k : ℝ) ^ 2 / 24 + 15 * k / 4) / (N : ℝ) ^ 3)
    ((-5 * (k : ℝ) ^ 6 / 72 + 11 * (k : ℝ) ^ 5 / 24 - 77 * (k : ℝ) ^ 4 / 72 +
        25 * (k : ℝ) ^ 3 / 24 - 13 * (k : ℝ) ^ 2 / 36) / (N : ℝ) ^ 4)
  have h4 := abs_add_le
    ((-5 * (k : ℝ) ^ 3 / 6 + 2 * (k : ℝ) ^ 2 - 7 * k / 6) / (N : ℝ) ^ 2)
    (((k : ℝ) ^ 5 / 4 - 43 * (k : ℝ) ^ 4 / 24 + 11 * (k : ℝ) ^ 3 / 2 -
        185 * (k : ℝ) ^ 2 / 24 + 15 * k / 4) / (N : ℝ) ^ 3)
  linarith [div_nonneg (pow_nonneg hkp.le 3) (sq_nonneg (N : ℝ)),
    div_nonneg (pow_nonneg hkp.le 5) (pow_nonneg hNp.le 3)]

private lemma var_approx_med (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N) :
    |wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2) - (k : ℝ) * (k - 1) / (2 * N)| ≤
      20 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2 + (k : ℝ) ^ 5 / (N : ℝ) ^ 3) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h4k' : 4 * (k : ℝ) < N := by exact_mod_cast h4k
  have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hx2 : (2 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 2 ≤ N by omega))
  rw [wfExpect_var_exact N k (by omega)]
  set a1 : ℝ := (1 - 1 / (N : ℝ)) ^ k
  set a2 : ℝ := (1 - 2 / (N : ℝ)) ^ k
  set u1 : ℝ := P4 k (1 / (N : ℝ))
  set u2 : ℝ := P4 k (2 / (N : ℝ))
  have he1 := a_P4_err k (by positivity : 0 ≤ 1 / (N : ℝ)) hx1
  have he2 := a_P4_err k (by positivity : 0 ≤ 2 / (N : ℝ)) hx2
  have ha1_nn : 0 ≤ a1 := pow_nonneg (sub_nonneg.mpr hx1) k
  have ha1_le : a1 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx1) (sub_le_self _ (by positivity))
  have he1_le : u1 - a1 ≤ (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
    have h1 := he1.2
    have h2 : (k : ℝ) ^ 5 * (1 / (N : ℝ)) ^ 5 / 120 = (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
      rw [div_pow, one_pow]; field_simp [hNp.ne']
    linarith
  have he2_le : u2 - a2 ≤ 32 * (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
    have h1 := he2.2
    have h2 : (k : ℝ) ^ 5 * (2 / (N : ℝ)) ^ 5 / 120 = 32 * (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) := by
      rw [div_pow]; norm_num; field_simp [hNp.ne']
    linarith
  have hu1_le : u1 ≤ 2 := by
    have h5 : (k : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ hkp.le (by linarith) 5
    have hdiv : (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [h5, pow_pos hNp 5]
    linarith
  have hsplit : (N : ℝ) * ((N : ℝ) - 1) * a2 + (N : ℝ) * a1 - (N : ℝ) ^ 2 * a1 ^ 2 -
      (k : ℝ) * (k - 1) / (2 * N) =
      ((N : ℝ) * ((N : ℝ) - 1) * u2 + (N : ℝ) * u1 - (N : ℝ) ^ 2 * u1 ^ 2 -
        (k : ℝ) * (k - 1) / (2 * N)) -
      (N : ℝ) * ((N : ℝ) - 1) * (u2 - a2) - (N : ℝ) * (u1 - a1) +
      (N : ℝ) ^ 2 * (u1 ^ 2 - a1 ^ 2) := by ring
  rw [hsplit]
  have herr_a2 : |(N : ℝ) * ((N : ℝ) - 1) * (u2 - a2)| ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    rw [abs_of_nonneg (mul_nonneg (by nlinarith only [hNp, hN1]) he2.1)]
    have h1 : (N : ℝ) * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by nlinarith only [hNp]
    have h3 := mul_le_mul h1 he2_le he2.1 (by positivity)
    have h4 : (N : ℝ) ^ 2 * (32 * (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5)) =
        4 * (k : ℝ) ^ 5 / (15 * (N : ℝ) ^ 3) := by field_simp [hNp.ne']; ring
    have h5 : 4 * (k : ℝ) ^ 5 / (15 * (N : ℝ) ^ 3) ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
      have : (k : ℝ) ^ 5 / (N : ℝ) ^ 3 = 15 * (k : ℝ) ^ 5 / (15 * (N : ℝ) ^ 3) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hkp.le 5]) (by positivity)
    linarith
  have herr_a1 : |(N : ℝ) * (u1 - a1)| ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
    rw [abs_of_nonneg (mul_nonneg hNp.le he1.1)]
    have h3 := mul_le_mul_of_nonneg_left he1_le hNp.le
    have h4 : (N : ℝ) * ((k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5)) =
        (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 4) := by field_simp [hNp.ne']
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have h5 : (k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 4) ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [pow_pos hNp 3, hN1])
    linarith
  have herr_sq : |(N : ℝ) ^ 2 * (u1 ^ 2 - a1 ^ 2)| ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
    have hfac : u1 ^ 2 - a1 ^ 2 = (u1 - a1) * (u1 + a1) := by ring
    rw [abs_of_nonneg (by rw [hfac]; exact mul_nonneg (by positivity) (mul_nonneg he1.1 (by linarith))), hfac]
    have h3 := mul_le_mul he1_le (by linarith : u1 + a1 ≤ 3) (by linarith) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (N : ℝ) ^ 2)
    have h5 : (N : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (120 * (N : ℝ) ^ 5) * 3) =
        (k : ℝ) ^ 5 / (40 * (N : ℝ) ^ 3) := by field_simp [hNp.ne']; ring
    have h6 : (k : ℝ) ^ 5 / (40 * (N : ℝ) ^ 3) ≤ (k : ℝ) ^ 5 / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [pow_pos hNp 3])
    linarith
  have hpoly : |(N : ℝ) * ((N : ℝ) - 1) * u2 + (N : ℝ) * u1 - (N : ℝ) ^ 2 * u1 ^ 2 -
      (k : ℝ) * (k - 1) / (2 * N)| ≤ 15 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2 + (k : ℝ) ^ 5 / (N : ℝ) ^ 3) :=
    var_poly_bound N k hN hk h4k
  have ha := abs_add_le
    ((((N : ℝ) * ((N : ℝ) - 1) * u2 + (N : ℝ) * u1 - (N : ℝ) ^ 2 * u1 ^ 2 -
        (k : ℝ) * (k - 1) / (2 * N)) -
      (N : ℝ) * ((N : ℝ) - 1) * (u2 - a2)) - (N : ℝ) * (u1 - a1))
    ((N : ℝ) ^ 2 * (u1 ^ 2 - a1 ^ 2))
  have hb := abs_sub
    (((N : ℝ) * ((N : ℝ) - 1) * u2 + (N : ℝ) * u1 - (N : ℝ) ^ 2 * u1 ^ 2 -
        (k : ℝ) * (k - 1) / (2 * N)) -
      (N : ℝ) * ((N : ℝ) - 1) * (u2 - a2))
    ((N : ℝ) * (u1 - a1))
  have hc := abs_sub
    ((N : ℝ) * ((N : ℝ) - 1) * u2 + (N : ℝ) * u1 - (N : ℝ) ^ 2 * u1 ^ 2 -
        (k : ℝ) * (k - 1) / (2 * N))
    ((N : ℝ) * ((N : ℝ) - 1) * (u2 - a2))
  linarith [div_nonneg (pow_nonneg hkp.le 3) (sq_nonneg (N : ℝ)),
    div_nonneg (pow_nonneg hkp.le 5) (pow_nonneg hNp.le 3)]

private lemma med_cubic_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hNk2 : N ≤ k ^ 2) :
    |2 * (N : ℝ) * wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 3 / ((mu N k) ^ 3 * i))| ≤
      256 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hNk2' : (N : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hNk2
  set m : ℝ := mu N k
  have hm_ge : (k : ℝ) / 2 ≤ m := mu_ge_half_k N k (by omega) (by omega) (by omega)
  have hmp : 0 < m := by linarith
  have hm4_ge : (k : ℝ) ^ 4 / 16 ≤ m ^ 4 := by
    have : ((k : ℝ) / 2) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by positivity) hm_ge 4
    linarith [show ((k : ℝ) / 2) ^ 4 = (k : ℝ) ^ 4 / 16 by ring]
  have hvar_le : wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) ≤ (k : ℝ) ^ 2 / (2 * N) :=
    wfExpect_var_le N k (by omega) (by omega)
  have hm4_le : wfExpect N k (fun i => ((i : ℝ) - m) ^ 4) ≤ 5 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) := by
    have h1 := wfExpect_m4_le N k (by omega) (by omega)
    have h2 : 3 * (k : ℝ) ^ 2 / (2 * N) ≤ 3 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hNk2' (by positivity : 0 ≤ 6 * (k : ℝ) ^ 2 * N)
      linarith
    have h3 : (k : ℝ) ^ 4 / (N : ℝ) ^ 2 + 3 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) =
        5 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) := by ring
    linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
  have habs := wfExpect_abs_le N k (by omega) (by omega) (fun i => ((i : ℝ) - m) ^ 3 / (m ^ 3 * i))
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      |((i : ℝ) - m) ^ 3 / (m ^ 3 * i)| ≤
        (1 / m ^ 4) * ((i : ℝ) - m) ^ 2 + (3 / m ^ 4) * ((i : ℝ) - m) ^ 4 := by
    intro i hi _
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hip : (0 : ℝ) < i := by linarith
    set y : ℝ := (i : ℝ) - m
    have hm3i : 0 < m ^ 3 * (i : ℝ) := mul_pos (pow_pos hmp 3) hip
    have habs_eq : |y ^ 3 / (m ^ 3 * i)| = |y| ^ 3 / (m ^ 3 * i) := by
      rw [abs_div, abs_pow, abs_of_pos hm3i]
    rw [habs_eq]
    have hinv : 1 / (i : ℝ) ≤ 2 / m + 2 * |y| / m := by
      by_cases hge : m / 2 ≤ i
      · have h1 : 1 / (i : ℝ) ≤ 2 / m := by rw [div_le_div_iff₀ hip hmp]; linarith
        linarith [div_nonneg (by positivity : 0 ≤ 2 * |y|) hmp.le]
      · have hlt : (i : ℝ) < m / 2 := not_le.mp hge
        have h1 : 1 / (i : ℝ) ≤ 1 := div_le_one_of_le₀ hi1 hip.le
        have hy_ge : m / 2 ≤ |y| := by linarith [neg_le_abs y]
        have h2 : 1 ≤ 2 * |y| / m := by rw [one_le_div hmp]; linarith
        linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hmp.le]
    have hy4 : |y| ^ 4 = y ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have h1 : |y| ^ 3 / (m ^ 3 * i) ≤ 2 * |y| ^ 3 / m ^ 4 + 2 * y ^ 4 / m ^ 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hinv
        (div_nonneg (pow_nonneg (abs_nonneg y) 3) (pow_nonneg hmp.le 3))
      have hl : |y| ^ 3 / m ^ 3 * (1 / (i : ℝ)) = |y| ^ 3 / (m ^ 3 * i) := by ring
      have hr : |y| ^ 3 / m ^ 3 * (2 / m + 2 * |y| / m) =
          2 * |y| ^ 3 / m ^ 4 + 2 * y ^ 4 / m ^ 4 := by rw [← hy4]; ring
      linarith
    have h2 : 2 * |y| ^ 3 ≤ y ^ 2 + y ^ 4 := by
      have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
      have hnn : 0 ≤ |y| ^ 2 * (|y| - 1) ^ 2 := by positivity
      nlinarith
    have h3 : 2 * |y| ^ 3 / m ^ 4 ≤ (y ^ 2 + y ^ 4) / m ^ 4 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (y ^ 2 + y ^ 4) / m ^ 4 + 2 * y ^ 4 / m ^ 4 =
        (1 / m ^ 4) * y ^ 2 + (3 / m ^ 4) * y ^ 4 := by ring
    linarith
  have hle := wfExpect_mono N k (by omega) (by omega) hpt
  rw [wfExpect_add, wfExpect_smul, wfExpect_smul] at hle
  have he1 := mul_le_mul_of_nonneg_left hvar_le (by positivity : 0 ≤ 1 / m ^ 4)
  have he2 := mul_le_mul_of_nonneg_left hm4_le (by positivity : 0 ≤ 3 / m ^ 4)
  have hre : 1 / m ^ 4 * ((k : ℝ) ^ 2 / (2 * N)) + 3 / m ^ 4 * (5 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2)) =
      ((k : ℝ) ^ 2 / (2 * N) + 15 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2)) / m ^ 4 := by ring
  have hsum : wfExpect N k (fun i => |((i : ℝ) - m) ^ 3 / (m ^ 3 * i)|) ≤
      ((k : ℝ) ^ 2 / (2 * N) + 15 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2)) / m ^ 4 := by linarith
  have hdiv : ((k : ℝ) ^ 2 / (2 * N) + 15 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2)) / m ^ 4 ≤
      ((k : ℝ) ^ 2 / (2 * N) + 15 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2)) / ((k : ℝ) ^ 4 / 16) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hm4_ge
  have hsimp : 2 * (N : ℝ) * (((k : ℝ) ^ 2 / (2 * N) + 15 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2)) /
      ((k : ℝ) ^ 4 / 16)) = 16 / (k : ℝ) ^ 2 + 240 / (N : ℝ) := by
    field_simp [hkp.ne', hNp.ne']; ring
  have h16 : 16 / (k : ℝ) ^ 2 ≤ 16 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith
  have hsum256 : 16 / (N : ℝ) + 240 / (N : ℝ) = 256 / (N : ℝ) := by ring
  have hmul := mul_le_mul_of_nonneg_left (le_trans habs (le_trans hsum hdiv))
    (by positivity : 0 ≤ 2 * (N : ℝ))
  linarith

private lemma med_det_inv_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N) :
    |2 * (N : ℝ) * (1 / mu N k - 1 / (k : ℝ)) - (1 - 1 / (k : ℝ) + (k : ℝ) / (6 * N))| ≤
      20 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  set m : ℝ := mu N k
  set d1 : ℝ := (k : ℝ) - m
  have hm_ge : (k : ℝ) / 2 ≤ m := mu_ge_half_k N k (by omega) (by omega) (by omega)
  have hmp : 0 < m := by linarith
  have hd1b := small_k_d1_bounds N k hN h4k
  rw [wfExpect_delta N k (by omega)] at hd1b
  have hd1_nn : 0 ≤ d1 := by
    have := delta_lower N k (by omega) (by omega) (by omega)
    have : 0 ≤ (k : ℝ) * (k - 1) / (3 * N) := div_nonneg (nat_ff2_nonneg k) (by positivity)
    linarith
  have hd1_ub : d1 ≤ (k : ℝ) ^ 2 / (2 * N) := by
    have hp2 := pow_le_P2 k (by positivity : 0 ≤ 1 / (N : ℝ)) hx1
    have heq : (k : ℝ) - (N : ℝ) * (1 - P2 k (1 / (N : ℝ))) = (k : ℝ) * (k - 1) / (2 * N) := by
      unfold P2; field_simp [hNp.ne']; ring
    have h1 : d1 ≤ (k : ℝ) * (k - 1) / (2 * N) := by
      have : d1 = (k : ℝ) - (N : ℝ) * (1 - (1 - 1 / (N : ℝ)) ^ k) := rfl
      nlinarith
    have h2 : (k : ℝ) * (k - 1) / (2 * N) ≤ (k : ℝ) ^ 2 / (2 * N) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hdecomp : 2 * (N : ℝ) * (1 / m - 1 / (k : ℝ)) =
      2 * (N : ℝ) * d1 / (k : ℝ) ^ 2 + 2 * (N : ℝ) * d1 ^ 2 / (k : ℝ) ^ 3 +
      2 * (N : ℝ) * d1 ^ 3 / ((k : ℝ) ^ 3 * m) := by
    have hm_eq : m = (k : ℝ) - d1 := by simp [d1]
    field_simp [hmp.ne', hkp.ne']; rw [hm_eq]; ring
  rw [hdecomp]
  have hp1 : |2 * (N : ℝ) * d1 / (k : ℝ) ^ 2 - (1 - 1 / (k : ℝ) - (k : ℝ) / (3 * N))| ≤
      4 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    have hlo : 1 - 1 / (k : ℝ) - (k : ℝ) / (3 * N) + 1 / (N : ℝ) - 2 / (3 * (k : ℝ) * N) ≤
        2 * (N : ℝ) * d1 / (k : ℝ) ^ 2 := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd1b.1 (by positivity : 0 ≤ 2 * (N : ℝ))) (by positivity : 0 ≤ (k : ℝ) ^ 2)
      have heq : 2 * (N : ℝ) * ((k : ℝ) * (k - 1) / (2 * N) -
          (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2)) / (k : ℝ) ^ 2 =
          1 - 1 / (k : ℝ) - (k : ℝ) / (3 * N) + 1 / (N : ℝ) - 2 / (3 * (k : ℝ) * N) := by
        field_simp [hNp.ne', hkp.ne']; ring
      linarith
    have hhi : 2 * (N : ℝ) * d1 / (k : ℝ) ^ 2 ≤
        1 - 1 / (k : ℝ) - (k : ℝ) / (3 * N) + 1 / (N : ℝ) + (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd1b.2 (by positivity : 0 ≤ 2 * (N : ℝ))) (by positivity : 0 ≤ (k : ℝ) ^ 2)
      have heq : 2 * (N : ℝ) * ((k : ℝ) * (k - 1) / (2 * N) -
          (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) +
          (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (24 * (N : ℝ) ^ 3)) / (k : ℝ) ^ 2 =
          1 - 1 / (k : ℝ) - (k : ℝ) / (3 * N) + 1 / (N : ℝ) - 2 / (3 * (k : ℝ) * N) +
          ((k : ℝ) - 1) * (k - 2) * (k - 3) / (12 * (k : ℝ) * (N : ℝ) ^ 2) := by
        field_simp [hNp.ne', hkp.ne']; ring
      have hk3le : ((k : ℝ) - 1) * (k - 2) * (k - 3) ≤ (k : ℝ) ^ 3 := by
        have h1' : (k : ℝ) - 1 ≤ k := by linarith
        have h2' : (k : ℝ) - 2 ≤ k := by linarith
        have h3' : (k : ℝ) - 3 ≤ k := by linarith
        have h10 : 0 ≤ (k : ℝ) - 1 := by linarith
        have h20 : 0 ≤ (k : ℝ) - 2 := by linarith
        have h30 : 0 ≤ (k : ℝ) - 3 := by linarith
        have : ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) ≤ (k : ℝ) * k * k := by gcongr
        linarith [show (k : ℝ) * k * k = (k : ℝ) ^ 3 by ring]
      have h3 : ((k : ℝ) - 1) * (k - 2) * (k - 3) / (12 * (k : ℝ) * (N : ℝ) ^ 2) ≤
          (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by
        have : (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) = (k : ℝ) ^ 3 / (12 * (k : ℝ) * (N : ℝ) ^ 2) := by
          field_simp [hkp.ne']
        rw [this]; exact div_le_div_of_nonneg_right hk3le (by positivity)
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 3 * (k : ℝ) * N)]
    have hkn : 2 / (3 * (k : ℝ) * N) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith
    have h12 : (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) = (1 / 12 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
    rw [abs_le]; constructor <;> linarith [div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ)),
      div_nonneg zero_le_one hNp.le]
  have hp2 : |2 * (N : ℝ) * d1 ^ 2 / (k : ℝ) ^ 3 - (k : ℝ) / (2 * N)| ≤
      4 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    have hd1_diff : |d1 - (k : ℝ) ^ 2 / (2 * N)| ≤ (k : ℝ) / (2 * N) + (k : ℝ) ^ 3 / (4 * (N : ℝ) ^ 2) := by
      have hlo' : (k : ℝ) ^ 2 / (2 * N) - (k : ℝ) / (2 * N) - (k : ℝ) ^ 3 / (6 * (N : ℝ) ^ 2) ≤ d1 := by
        have hkk3 : (k : ℝ) * (k - 1) * (k - 2) ≤ (k : ℝ) ^ 3 := by
          have : (k : ℝ) * (k - 1) * (k - 2) = (k : ℝ) ^ 3 - 3 * (k : ℝ) ^ 2 + 2 * k := by ring
          nlinarith
        have h1 : (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2) ≤ (k : ℝ) ^ 3 / (6 * (N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hkk3 (by positivity)
        have heq : (k : ℝ) * (k - 1) / (2 * N) = (k : ℝ) ^ 2 / (2 * N) - (k : ℝ) / (2 * N) := by ring
        linarith
      have h64 : (k : ℝ) ^ 3 / (6 * (N : ℝ) ^ 2) ≤ (k : ℝ) ^ 3 / (4 * (N : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [sq_pos_of_pos hNp])
      rw [abs_le]
      exact ⟨by linarith,
             by linarith [div_nonneg hkp.le (by positivity : 0 ≤ 2 * (N : ℝ)),
               div_nonneg (pow_nonneg hkp.le 3) (by positivity : 0 ≤ 4 * (N : ℝ) ^ 2)]⟩
    have hsq_diff : |d1 ^ 2 - ((k : ℝ) ^ 2 / (2 * N)) ^ 2| ≤
        ((k : ℝ) / (2 * N) + (k : ℝ) ^ 3 / (4 * (N : ℝ) ^ 2)) * ((k : ℝ) ^ 2 / (N : ℝ)) := by
      have hadd_nn : 0 ≤ d1 + (k : ℝ) ^ 2 / (2 * N) := by positivity
      have hadd_le : d1 + (k : ℝ) ^ 2 / (2 * N) ≤ (k : ℝ) ^ 2 / (N : ℝ) := by
        have : (k : ℝ) ^ 2 / (2 * N) + (k : ℝ) ^ 2 / (2 * N) = (k : ℝ) ^ 2 / (N : ℝ) := by ring
        linarith
      rw [show d1 ^ 2 - ((k : ℝ) ^ 2 / (2 * N)) ^ 2 = (d1 - (k : ℝ) ^ 2 / (2 * N)) *
          (d1 + (k : ℝ) ^ 2 / (2 * N)) by ring, abs_mul, abs_of_nonneg hadd_nn]
      exact mul_le_mul hd1_diff hadd_le hadd_nn (by positivity)
    have heq : 2 * (N : ℝ) * d1 ^ 2 / (k : ℝ) ^ 3 - (k : ℝ) / (2 * N) =
        2 * (N : ℝ) * (d1 ^ 2 - ((k : ℝ) ^ 2 / (2 * N)) ^ 2) / (k : ℝ) ^ 3 := by
      field_simp [hkp.ne', hNp.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), abs_of_pos (pow_pos hkp 3)]
    calc
      2 * (N : ℝ) * |d1 ^ 2 - ((k : ℝ) ^ 2 / (2 * N)) ^ 2| / (k : ℝ) ^ 3
          ≤ 2 * (N : ℝ) * (((k : ℝ) / (2 * N) + (k : ℝ) ^ 3 / (4 * (N : ℝ) ^ 2)) *
              ((k : ℝ) ^ 2 / (N : ℝ))) / (k : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_diff (by positivity)) (by positivity)
      _ = 1 / (N : ℝ) + (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) := by field_simp [hkp.ne', hNp.ne']; ring
      _ ≤ 4 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
          have : (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) = (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
          linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]
  have hp3 : 0 ≤ 2 * (N : ℝ) * d1 ^ 3 / ((k : ℝ) ^ 3 * m) ∧
      2 * (N : ℝ) * d1 ^ 3 / ((k : ℝ) ^ 3 * m) ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have hd3 : d1 ^ 3 ≤ ((k : ℝ) ^ 2 / (2 * N)) ^ 3 := pow_le_pow_left₀ hd1_nn hd1_ub 3
    calc
      2 * (N : ℝ) * d1 ^ 3 / ((k : ℝ) ^ 3 * m)
          ≤ 2 * (N : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 / ((k : ℝ) ^ 3 * ((k : ℝ) / 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd3 (by positivity))
              (by positivity) (mul_le_mul_of_nonneg_left hm_ge (by positivity))
      _ = (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) := by field_simp [hkp.ne', hNp.ne']
      _ ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
          have : (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) = (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
          linarith [div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]
  have hcomb : (1 - 1 / (k : ℝ) - (k : ℝ) / (3 * N)) + (k : ℝ) / (2 * N) =
      1 - 1 / (k : ℝ) + (k : ℝ) / (6 * N) := by ring
  rw [abs_le] at hp1 hp2 ⊢
  constructor <;> linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]

private lemma med_log_rnd_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hNk2 : N ≤ k ^ 2) :
    0 ≤ wfExpect N k (fun i => Real.log (mu N k / (i : ℝ))) ∧
      wfExpect N k (fun i => Real.log (mu N k / (i : ℝ))) ≤
        84 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hNk2' : (N : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hNk2
  set m : ℝ := mu N k
  have hm_ge : (k : ℝ) / 2 ≤ m := mu_ge_half_k N k (by omega) (by omega) (by omega)
  have hmp : 0 < m := by linarith
  have hm3_ge : (k : ℝ) ^ 3 / 8 ≤ m ^ 3 := by
    have : ((k : ℝ) / 2) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by positivity) hm_ge 3
    linarith [show ((k : ℝ) / 2) ^ 3 = (k : ℝ) ^ 3 / 8 by ring]
  have hvar_le : wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) ≤ (k : ℝ) ^ 2 / (2 * N) :=
    wfExpect_var_le N k (by omega) (by omega)
  have hm4_le : wfExpect N k (fun i => ((i : ℝ) - m) ^ 4) ≤ 5 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) := by
    have h1 := wfExpect_m4_le N k (by omega) (by omega)
    have h2 : 3 * (k : ℝ) ^ 2 / (2 * N) ≤ 3 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hNk2' (by positivity : 0 ≤ 6 * (k : ℝ) ^ 2 * N)
      linarith
    have h3 : (k : ℝ) ^ 4 / (N : ℝ) ^ 2 + 3 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) =
        5 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) := by ring
    linarith
  have hmean0 : wfExpect N k (fun i => (m - i) / m) = 0 := by
    rw [show (fun i : ℕ => (m - i) / m) = fun i : ℕ => (1 / m) * (m - i) by funext i; ring,
      wfExpect_smul, wfExpect_sub, wfExpect_const, wfExpect_id N k (by omega)]
    simp [m]
  have hlo : 0 ≤ wfExpect N k (fun i => Real.log (m / (i : ℝ))) := by
    rw [← hmean0]
    apply wfExpect_mono N k (by omega) (by omega)
    intro i hi _
    exact (log_ratio_bounds (by exact_mod_cast (show 0 < i by omega)) hmp).1
  have hhi : wfExpect N k (fun i => Real.log (m / (i : ℝ))) ≤
      wfExpect N k (fun i => ((i : ℝ) - m) ^ 2 / (m * i)) := by
    have heq : wfExpect N k (fun i => ((i : ℝ) - m) ^ 2 / (m * i)) =
        wfExpect N k (fun i => (m - i) / (i : ℝ)) := by
      have : wfExpect N k (fun i => (m - i) / (i : ℝ)) =
          wfExpect N k (fun i => (m - i) / m + ((i : ℝ) - m) ^ 2 / (m * i)) := by
        apply wfExpect_congr N k (by omega) (by omega)
        intro i hi _
        have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
        field_simp [hip.ne', hmp.ne']; ring
      rw [this, wfExpect_add, hmean0, zero_add]
    rw [heq]
    apply wfExpect_mono N k (by omega) (by omega)
    intro i hi _
    exact (log_ratio_bounds (by exact_mod_cast (show 0 < i by omega)) hmp).2
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      ((i : ℝ) - m) ^ 2 / (m * i) ≤
        (2 / m ^ 2) * ((i : ℝ) - m) ^ 2 + (4 / m ^ 3) * ((i : ℝ) - m) ^ 4 := by
    intro i hi _
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hip : (0 : ℝ) < i := by linarith
    by_cases hge : m / 2 ≤ i
    · have h1 : 1 / (i : ℝ) ≤ 2 / m := by rw [div_le_div_iff₀ hip hmp]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg ((i : ℝ) - m)) hmp.le)
      have h3 : 0 ≤ (4 / m ^ 3) * ((i : ℝ) - m) ^ 4 := by positivity
      linarith [show ((i : ℝ) - m) ^ 2 / m * (1 / (i : ℝ)) = ((i : ℝ) - m) ^ 2 / (m * i) by ring,
        show ((i : ℝ) - m) ^ 2 / m * (2 / m) = (2 / m ^ 2) * ((i : ℝ) - m) ^ 2 by ring]
    · have hlt : (i : ℝ) < m / 2 := not_le.mp hge
      have h1 : 1 / (i : ℝ) ≤ 1 := div_le_one_of_le₀ hi1 hip.le
      have h2 : 1 ≤ 4 * ((i : ℝ) - m) ^ 2 / m ^ 2 := by rw [one_le_div (by positivity)]; nlinarith only [hlt]
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (div_nonneg (sq_nonneg ((i : ℝ) - m)) hmp.le)
      have h4 : 0 ≤ (2 / m ^ 2) * ((i : ℝ) - m) ^ 2 := by positivity
      linarith [show ((i : ℝ) - m) ^ 2 / m * (1 / (i : ℝ)) = ((i : ℝ) - m) ^ 2 / (m * i) by ring,
        show ((i : ℝ) - m) ^ 2 / m * (4 * ((i : ℝ) - m) ^ 2 / m ^ 2) =
          (4 / m ^ 3) * ((i : ℝ) - m) ^ 4 by ring]
  have hle := wfExpect_mono N k (by omega) (by omega) hpt
  rw [wfExpect_add, wfExpect_smul, wfExpect_smul] at hle
  have hvar_nn : 0 ≤ wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) := by
    rw [← wfExpect_const N k 0]; exact wfExpect_mono N k (by omega) (by omega) fun _ _ _ => sq_nonneg _
  have hm4_nn : 0 ≤ wfExpect N k (fun i => ((i : ℝ) - m) ^ 4) := by
    rw [← wfExpect_const N k 0]; exact wfExpect_mono N k (by omega) (by omega) fun _ _ _ => by positivity
  have ht1 : (2 / m ^ 2) * wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) ≤ 4 / (N : ℝ) := by
    have hm2 : (k : ℝ) ^ 2 / 4 ≤ m ^ 2 := by nlinarith only [hm_ge, hkp]
    calc
      (2 / m ^ 2) * wfExpect N k (fun i => ((i : ℝ) - m) ^ 2)
          ≤ (2 / ((k : ℝ) ^ 2 / 4)) * ((k : ℝ) ^ 2 / (2 * N)) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm2)
              hvar_le hvar_nn (by positivity)
      _ = 4 / (N : ℝ) := by field_simp [hkp.ne', hNp.ne']
  have ht2 : (4 / m ^ 3) * wfExpect N k (fun i => ((i : ℝ) - m) ^ 4) ≤ 80 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    calc
      (4 / m ^ 3) * wfExpect N k (fun i => ((i : ℝ) - m) ^ 4)
          ≤ (4 / ((k : ℝ) ^ 3 / 8)) * (5 * (k : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2)) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm3_ge)
              hm4_le hm4_nn (by positivity)
      _ = 80 * (k : ℝ) / (N : ℝ) ^ 2 := by field_simp [hkp.ne', hNp.ne']; ring
      _ ≤ 80 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith only [hk3]) (by positivity)
  have h4N : 4 / (N : ℝ) = 4 * (1 / (N : ℝ)) := by ring
  have h80N : 80 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 80 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  exact ⟨hlo, by linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]⟩

private lemma med_log_bound (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hNk2 : N ≤ k ^ 2) :
    |wfExpect N k (fun i => Real.log ((k : ℝ) / i)) / 3 - (k : ℝ) / (6 * N)| ≤
      100 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  set m : ℝ := mu N k
  set d1 : ℝ := (k : ℝ) - m
  have hm_ge : (k : ℝ) / 2 ≤ m := mu_ge_half_k N k (by omega) (by omega) (by omega)
  have hmp : 0 < m := by linarith
  have hd1b := small_k_d1_bounds N k hN h4k
  rw [wfExpect_delta N k (by omega)] at hd1b
  have hd1_nn : 0 ≤ d1 := by
    have := delta_lower N k (by omega) (by omega) (by omega)
    have : 0 ≤ (k : ℝ) * (k - 1) / (3 * N) := div_nonneg (nat_ff2_nonneg k) (by positivity)
    linarith
  have hd1_ub : d1 ≤ (k : ℝ) ^ 2 / (2 * N) := by
    have hp2 := pow_le_P2 k (by positivity : 0 ≤ 1 / (N : ℝ)) hx1
    have heq : (k : ℝ) - (N : ℝ) * (1 - P2 k (1 / (N : ℝ))) = (k : ℝ) * (k - 1) / (2 * N) := by
      unfold P2; field_simp [hNp.ne']; ring
    have h1 : d1 ≤ (k : ℝ) * (k - 1) / (2 * N) := by
      have : d1 = (k : ℝ) - (N : ℝ) * (1 - (1 - 1 / (N : ℝ)) ^ k) := rfl
      nlinarith
    exact le_trans h1 (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
  have hsplit : wfExpect N k (fun i => Real.log ((k : ℝ) / i)) =
      Real.log ((k : ℝ) / m) + wfExpect N k (fun i => Real.log (m / (i : ℝ))) := by
    rw [← wfExpect_const N k (Real.log ((k : ℝ) / m)), ← wfExpect_add]
    apply wfExpect_congr N k (by omega) (by omega)
    intro i hi _
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    rw [Real.log_div hkp.ne' hip.ne', Real.log_div hkp.ne' hmp.ne', Real.log_div hmp.ne' hip.ne']
    ring
  rw [hsplit]
  have hlog_det : |Real.log ((k : ℝ) / m) / 3 - (k : ℝ) / (6 * N)| ≤
      4 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    have hb := log_ratio_bounds hmp hkp
    have hlo1 : d1 / (3 * (k : ℝ)) ≤ Real.log ((k : ℝ) / m) / 3 := by
      have : d1 / (k : ℝ) ≤ Real.log ((k : ℝ) / m) := hb.1
      have : d1 / (3 * (k : ℝ)) = d1 / (k : ℝ) / 3 := by ring
      linarith
    have hhi1 : Real.log ((k : ℝ) / m) / 3 ≤ d1 / (3 * (k : ℝ)) + d1 ^ 2 / (3 * (k : ℝ) * m) := by
      have h1 : Real.log ((k : ℝ) / m) ≤ d1 / m := hb.2
      have h2 : d1 / m = d1 / (k : ℝ) + d1 ^ 2 / ((k : ℝ) * m) := by
        have hm_eq : m = (k : ℝ) - d1 := by simp [d1]
        field_simp [hmp.ne', hkp.ne']; rw [hm_eq]; ring
      have h3 : (d1 / (k : ℝ) + d1 ^ 2 / ((k : ℝ) * m)) / 3 =
          d1 / (3 * (k : ℝ)) + d1 ^ 2 / (3 * (k : ℝ) * m) := by ring
      linarith
    have hrem : d1 ^ 2 / (3 * (k : ℝ) * m) ≤ (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) := by
      have hd2 : d1 ^ 2 ≤ ((k : ℝ) ^ 2 / (2 * N)) ^ 2 := pow_le_pow_left₀ hd1_nn hd1_ub 2
      calc
        d1 ^ 2 / (3 * (k : ℝ) * m)
            ≤ ((k : ℝ) ^ 2 / (2 * N)) ^ 2 / (3 * (k : ℝ) * ((k : ℝ) / 2)) :=
              div_le_div₀ (by positivity) hd2 (by positivity) (by nlinarith)
        _ = (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) := by field_simp [hkp.ne', hNp.ne']; ring
    have hd1_k : |d1 / (3 * (k : ℝ)) - (k : ℝ) / (6 * N)| ≤
        1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have hlo' : (k : ℝ) / (6 * N) - 1 / (6 * N) - (k : ℝ) ^ 2 / (18 * (N : ℝ) ^ 2) ≤
          d1 / (3 * (k : ℝ)) := by
        have h1 := div_le_div_of_nonneg_right hd1b.1 (by positivity : 0 ≤ 3 * (k : ℝ))
        have heq : ((k : ℝ) * (k - 1) / (2 * N) - (k : ℝ) * (k - 1) * (k - 2) / (6 * (N : ℝ) ^ 2)) /
            (3 * (k : ℝ)) =
            (k : ℝ) / (6 * N) - 1 / (6 * N) - ((k : ℝ) - 1) * (k - 2) / (18 * (N : ℝ) ^ 2) := by
          field_simp [hkp.ne', hNp.ne']; ring
        have h2 : ((k : ℝ) - 1) * (k - 2) / (18 * (N : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 / (18 * (N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        linarith
      have hhi' : d1 / (3 * (k : ℝ)) ≤ (k : ℝ) / (6 * N) := by
        have h1 := div_le_div_of_nonneg_right hd1_ub (by positivity : 0 ≤ 3 * (k : ℝ))
        have heq : ((k : ℝ) ^ 2 / (2 * N)) / (3 * (k : ℝ)) = (k : ℝ) / (6 * N) := by
          field_simp [hkp.ne', hNp.ne']; ring
        linarith
      have h16N : 1 / (6 * (N : ℝ)) = (1 / 6 : ℝ) * (1 / (N : ℝ)) := by ring
      have h18N : (k : ℝ) ^ 2 / (18 * (N : ℝ) ^ 2) = (1 / 18 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
      rw [abs_le]
      exact ⟨by linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))],
             by linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]⟩
    have h6N2 : (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) = (1 / 6 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
    rw [abs_le] at hd1_k ⊢
    exact ⟨by linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))],
           by linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]⟩
  have hlog_rnd : 0 ≤ wfExpect N k (fun i => Real.log (m / (i : ℝ))) ∧
      wfExpect N k (fun i => Real.log (m / (i : ℝ))) ≤
        84 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) :=
    med_log_rnd_bound N k hN hk h4k hNk2
  rw [add_div]
  rw [abs_le] at hlog_det ⊢
  exact ⟨by linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))],
         by linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]⟩

private lemma regime_med_k (N k : ℕ) (hN : 20 ≤ N) (hk : 3 ≤ k) (h4k : 4 * k < N)
    (hNk2 : N ≤ k ^ 2) :
    |drift N k (phi N) - 1| ≤ 6000 * (drift N k h1 + drift N k (h2 N)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hNk2' : (N : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hNk2
  set m : ℝ := mu N k
  set d1 : ℝ := (k : ℝ) - m
  have hm_ge : (k : ℝ) / 2 ≤ m := mu_ge_half_k N k (by omega) (by omega) (by omega)
  have hmp : 0 < m := by linarith
  have hm3_ge : (k : ℝ) ^ 3 / 8 ≤ m ^ 3 := by
    have : ((k : ℝ) / 2) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by positivity) hm_ge 3
    linarith [show ((k : ℝ) / 2) ^ 3 = (k : ℝ) ^ 3 / 8 by ring]
  have hd1_nn : 0 ≤ d1 := by
    have := delta_lower N k (by omega) (by omega) (by omega)
    have : 0 ≤ (k : ℝ) * (k - 1) / (3 * N) := div_nonneg (nat_ff2_nonneg k) (by positivity)
    linarith
  have hd1_ub : d1 ≤ (k : ℝ) ^ 2 / (2 * N) := by
    have hx1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
    have hp2 := pow_le_P2 k (by positivity : 0 ≤ 1 / (N : ℝ)) hx1
    have heq : (k : ℝ) - (N : ℝ) * (1 - P2 k (1 / (N : ℝ))) = (k : ℝ) * (k - 1) / (2 * N) := by
      unfold P2; field_simp [hNp.ne']; ring
    have h1 : d1 ≤ (k : ℝ) * (k - 1) / (2 * N) := by
      have : d1 = (k : ℝ) - (N : ℝ) * (1 - (1 - 1 / (N : ℝ)) ^ k) := rfl
      nlinarith
    exact le_trans h1 (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
  have hm_le : m ≤ k := by linarith
  rw [drift_phi_eq N k (by omega) (by omega)]
  have hexp_inv : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) =
      (1 / m - 1 / (k : ℝ)) +
      wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) / m ^ 3 -
      wfExpect N k (fun i => ((i : ℝ) - m) ^ 3 / (m ^ 3 * i)) := by
    have hmean0 : wfExpect N k (fun i => (i : ℝ) - m) = 0 := by
      rw [wfExpect_sub, wfExpect_id N k (by omega), wfExpect_const]; simp [m]
    have hcongr : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) =
        wfExpect N k (fun i : ℕ => (1 / m - 1 / (k : ℝ)) - (1 / m ^ 2) * ((i : ℝ) - m) +
          (1 / m ^ 3) * ((i : ℝ) - m) ^ 2 - ((i : ℝ) - m) ^ 3 / (m ^ 3 * i)) := by
      apply wfExpect_congr N k (by omega) (by omega)
      intro i hi _
      have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      field_simp [hip.ne', hkp.ne', hmp.ne']; ring
    rw [hcongr, wfExpect_sub, wfExpect_add, wfExpect_sub, wfExpect_const, wfExpect_smul,
      wfExpect_smul, hmean0]; ring
  have hvar_term : |2 * (N : ℝ) * (wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) / m ^ 3) -
      1 / (k : ℝ)| ≤ 350 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    have hva := var_approx_med N k hN hk h4k
    have hpart1 : |2 * (N : ℝ) * ((wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) -
        (k : ℝ) * (k - 1) / (2 * N)) / m ^ 3)| ≤
        320 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), abs_of_pos (pow_pos hmp 3)]
      calc
        2 * (N : ℝ) * (|wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) - (k : ℝ) * (k - 1) / (2 * N)| / m ^ 3)
            ≤ 2 * (N : ℝ) * ((20 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2 + (k : ℝ) ^ 5 / (N : ℝ) ^ 3)) /
                ((k : ℝ) ^ 3 / 8)) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hva (by positivity) hm3_ge)
                (by positivity)
        _ = 320 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by field_simp [hkp.ne', hNp.ne']; ring
    have hpart2 : |2 * (N : ℝ) * (((k : ℝ) * (k - 1) / (2 * N)) / m ^ 3) - 1 / (k : ℝ)| ≤
        20 / (N : ℝ) := by
      have hid : 2 * (N : ℝ) * (((k : ℝ) * (k - 1) / (2 * N)) / m ^ 3) - 1 / (k : ℝ) =
          ((k : ℝ) ^ 3 - m ^ 3 - (k : ℝ) ^ 2) / ((k : ℝ) * m ^ 3) := by
        field_simp [hNp.ne', hkp.ne', hmp.ne']; ring
      rw [hid, abs_div, abs_of_pos (mul_pos hkp (pow_pos hmp 3))]
      have hnum : |(k : ℝ) ^ 3 - m ^ 3 - (k : ℝ) ^ 2| ≤ 3 * (k : ℝ) ^ 4 / (2 * N) + (k : ℝ) ^ 2 := by
        have hfac : (k : ℝ) ^ 3 - m ^ 3 = d1 * ((k : ℝ) ^ 2 + k * m + m ^ 2) := by simp [d1]; ring
        have h1 : 0 ≤ (k : ℝ) ^ 3 - m ^ 3 := by rw [hfac]; exact mul_nonneg hd1_nn (by positivity)
        have h2 : (k : ℝ) ^ 3 - m ^ 3 ≤ 3 * (k : ℝ) ^ 4 / (2 * N) := by
          rw [hfac]
          have hsq : (k : ℝ) ^ 2 + k * m + m ^ 2 ≤ 3 * (k : ℝ) ^ 2 := by nlinarith
          have hmul := mul_le_mul hd1_ub hsq (by positivity) (by positivity)
          linarith [show (k : ℝ) ^ 2 / (2 * N) * (3 * (k : ℝ) ^ 2) = 3 * (k : ℝ) ^ 4 / (2 * N) by ring]
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      calc
        |(k : ℝ) ^ 3 - m ^ 3 - (k : ℝ) ^ 2| / ((k : ℝ) * m ^ 3)
            ≤ (3 * (k : ℝ) ^ 4 / (2 * N) + (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) ^ 3 / 8)) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (mul_le_mul_of_nonneg_left hm3_ge hkp.le)
        _ = 12 / (N : ℝ) + 8 / (k : ℝ) ^ 2 := by field_simp [hkp.ne', hNp.ne']; ring
        _ ≤ 20 / (N : ℝ) := by
            have h8 : 8 / (k : ℝ) ^ 2 ≤ 8 / (N : ℝ) := by rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith
            have h20 : 12 / (N : ℝ) + 8 / (N : ℝ) = 20 / (N : ℝ) := by ring
            linarith
    have hsplit : 2 * (N : ℝ) * (wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) / m ^ 3) - 1 / (k : ℝ) =
        2 * (N : ℝ) * ((wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) -
          (k : ℝ) * (k - 1) / (2 * N)) / m ^ 3) +
        (2 * (N : ℝ) * (((k : ℝ) * (k - 1) / (2 * N)) / m ^ 3) - 1 / (k : ℝ)) := by ring
    rw [hsplit]
    have h20N : 20 / (N : ℝ) = 20 * (1 / (N : ℝ)) := by ring
    have := abs_add_le
      (2 * (N : ℝ) * ((wfExpect N k (fun i => ((i : ℝ) - m) ^ 2) - (k : ℝ) * (k - 1) / (2 * N)) / m ^ 3))
      (2 * (N : ℝ) * (((k : ℝ) * (k - 1) / (2 * N)) / m ^ 3) - 1 / (k : ℝ))
    linarith [div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ)), div_nonneg zero_le_one hNp.le]
  have hcub : |2 * (N : ℝ) * wfExpect N k (fun i => ((i : ℝ) - m) ^ 3 / (m ^ 3 * i))| ≤ 256 / (N : ℝ) :=
    med_cubic_bound N k hN hk h4k hNk2
  have hdet : |2 * (N : ℝ) * (1 / m - 1 / (k : ℝ)) - (1 - 1 / (k : ℝ) + (k : ℝ) / (6 * N))| ≤
      20 * (1 / (N : ℝ) + (k : ℝ) ^ 2 / (N : ℝ) ^ 2) :=
    med_det_inv_bound N k hN hk h4k
  have hlog := med_log_bound N k hN hk h4k hNk2
  rw [hexp_inv, mul_sub, mul_add]
  have hd1 := drift_h1_ge N k (by omega) (by omega) (by omega)
  have hd2 := drift_h2_ge N k (by omega) (by omega) (by omega)
  have h1N : 1 / (N : ℝ) = 6 * (1 / (6 * (N : ℝ))) := by field_simp [hNp.ne']
  have h256N : 256 / (N : ℝ) = 256 * (1 / (N : ℝ)) := by ring
  have hk2N2 : (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 6 * ((k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2)) := by
    field_simp [hNp.ne']
  rw [abs_le] at hcub hvar_term hdet hlog ⊢
  constructor <;> linarith [div_nonneg zero_le_one hNp.le, div_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (N : ℝ))]

private lemma drift_err_bound (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) (hkN : k ≤ N) :
    |drift N k (phi N) - 1| ≤ 40000 * (drift N k h1 + drift N k (h2 N)) := by
  have hd1_nn : 0 ≤ drift N k h1 := le_trans (by positivity) (drift_h1_ge N k hN hk hkN)
  have hd2_nn : 0 ≤ drift N k (h2 N) := le_trans (by positivity) (drift_h2_ge N k hN hk hkN)
  by_cases hN20 : N < 20
  · linarith [regime_small_N N k hN hN20 hk hkN]
  · by_cases hk2 : k = 2
    · subst hk2; linarith [regime_k2 N hN]
    · by_cases hlarge : N ≤ 4 * k
      · exact regime_large_k N k (by omega) hk hkN hlarge
      · by_cases hk2N : k ^ 2 < N
        · linarith [regime_small_k N k (by omega) (by omega) (by omega) hk2N]
        · linarith [regime_med_k N k (by omega) (by omega) (by omega) (by omega)]

end OMA.P_mo_356587

theorem OMA.solution : type_of% @OMA.S_mo_356587.main := by
  refine ⟨80002, fun N hN => ?_⟩
  set C : ℝ := 40000
  let Fhi : ℕ → ℝ := fun i => OMA.P_mo_356587.phi N i + C * (OMA.P_mo_356587.h1 i + OMA.P_mo_356587.h2 N i)
  let Flo : ℕ → ℝ := fun i => OMA.P_mo_356587.phi N i - C * (OMA.P_mo_356587.h1 i + OMA.P_mo_356587.h2 N i)
  have hphi1 : OMA.P_mo_356587.phi N 1 = 0 := by simp [OMA.P_mo_356587.phi]
  have hh11 : OMA.P_mo_356587.h1 1 = 0 := by simp [OMA.P_mo_356587.h1]
  have hh21 : OMA.P_mo_356587.h2 N 1 = 0 := by simp [OMA.P_mo_356587.h2]
  have hFhi_drift : ∀ k, 2 ≤ k → k ≤ N → 1 ≤ OMA.P_mo_356587.drift N k Fhi := by
    intro k hk hkN
    have hlin : OMA.P_mo_356587.drift N k Fhi =
        OMA.P_mo_356587.drift N k (OMA.P_mo_356587.phi N) +
        C * (OMA.P_mo_356587.drift N k OMA.P_mo_356587.h1 + OMA.P_mo_356587.drift N k (OMA.P_mo_356587.h2 N)) := by
      unfold OMA.P_mo_356587.drift Fhi
      rw [OMA.P_mo_356587.wfExpect_add, OMA.P_mo_356587.wfExpect_smul, OMA.P_mo_356587.wfExpect_add]; ring
    have hb := (abs_le.mp (OMA.P_mo_356587.drift_err_bound N k hN hk hkN)).1
    linarith
  have hFlo_drift : ∀ k, 2 ≤ k → k ≤ N → OMA.P_mo_356587.drift N k Flo ≤ 1 := by
    intro k hk hkN
    have hlin : OMA.P_mo_356587.drift N k Flo =
        OMA.P_mo_356587.drift N k (OMA.P_mo_356587.phi N) -
        C * (OMA.P_mo_356587.drift N k OMA.P_mo_356587.h1 + OMA.P_mo_356587.drift N k (OMA.P_mo_356587.h2 N)) := by
      unfold OMA.P_mo_356587.drift Flo
      rw [OMA.P_mo_356587.wfExpect_sub, OMA.P_mo_356587.wfExpect_smul, OMA.P_mo_356587.wfExpect_add]; ring
    have hb := (abs_le.mp (OMA.P_mo_356587.drift_err_bound N k hN hk hkN)).2
    linarith
  have hub := OMA.P_mo_356587.mrcaTime_le_of_drift N hN Fhi (by simp [Fhi, hphi1, hh11, hh21])
    hFhi_drift N (by omega) le_rfl
  have hlb := OMA.P_mo_356587.le_mrcaTime_of_drift N hN Flo (by simp [Flo, hphi1, hh11, hh21])
    hFlo_drift N (by omega) le_rfl
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hphiN : OMA.P_mo_356587.phi N N = 2 * (N : ℝ) - Real.log N / 3 - 2 := by
    unfold OMA.P_mo_356587.phi; field_simp [hNp.ne']; ring
  have hh1N_nn : 0 ≤ OMA.P_mo_356587.h1 N := by
    unfold OMA.P_mo_356587.h1
    have : (1 : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (show 1 ≤ N by omega))
    linarith
  have hh1N_le : OMA.P_mo_356587.h1 N ≤ 1 := by
    unfold OMA.P_mo_356587.h1; linarith [div_nonneg zero_le_one hNp.le]
  have hh2N_nn : 0 ≤ OMA.P_mo_356587.h2 N N := by
    unfold OMA.P_mo_356587.h2
    have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact div_nonneg (by linarith) hNp.le
  have hh2N_le : OMA.P_mo_356587.h2 N N ≤ 1 := by
    unfold OMA.P_mo_356587.h2; rw [div_le_one hNp]; linarith
  rw [abs_le]
  simp only [Fhi, Flo, hphiN] at hub hlb
  exact ⟨by linarith, by linarith⟩

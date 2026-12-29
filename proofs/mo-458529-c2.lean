import OMAStatements.S_mo_458529_c2

namespace OMA.P_mo_458529_c2

open Polynomial Finset OMA.S_mo_458529_c2

private lemma diff_zero (f : ℝ → ℝ) : diff 0 f = f := rfl

private lemma diff_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diff (n + 1) f x = diff n f (x + 1) - diff n f x := by
  simp [diff, Function.iterate_succ_apply', fwdDiff]

private lemma diff_congr {j : ℕ} {f g : ℝ → ℝ} {y : ℝ}
    (h : ∀ k ≤ j, f (y + k) = g (y + k)) : diff j f y = diff j g y := by
  induction j generalizing y with
  | zero => simpa [diff_zero] using h 0 le_rfl
  | succ j ih =>
    rw [diff_succ, diff_succ]
    have h1 : diff j f (y + 1) = diff j g (y + 1) := ih fun k hk => by
      have := h (k + 1) (Nat.succ_le_succ hk)
      simpa [add_assoc, add_comm, add_left_comm] using this
    have h0 : diff j f y = diff j g y := ih fun k hk => h k (Nat.le_succ_of_le hk)
    rw [h1, h0]

private lemma diff_sub (j : ℕ) (f g : ℝ → ℝ) (y : ℝ) :
    diff j (fun t => f t - g t) y = diff j f y - diff j g y := by
  induction j generalizing y with
  | zero => simp [diff_zero]
  | succ j ih =>
    rw [diff_succ, diff_succ, diff_succ, ih, ih]
    ring

private lemma diff_const_mul (j : ℕ) (c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    diff j (fun t => c * f t) y = c * diff j f y := by
  induction j generalizing y with
  | zero => simp [diff_zero]
  | succ j ih =>
    rw [diff_succ, diff_succ, ih, ih]
    ring

private lemma part1 :
    ¬ ∀ (n : ℕ) (f g : ℝ → ℝ) (x : ℝ), diff n (fun t => f t * g t) x =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * diff k f x * diff (n - k) g (x - k) := by
  intro h
  have h0 := h 1 id id 0
  simp [Finset.sum_range_succ, diff_succ, diff_zero] at h0
  norm_num at h0

private lemma part2 (n : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    diff n (fun t => f t * g t) x =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * diff k f x * diff (n - k) g (x + k) := by
  induction n generalizing x with
  | zero => simp [diff_zero]
  | succ n ih =>
    rw [diff_succ, ih, ih, ← Finset.sum_sub_distrib]
    have hsplit : ∀ k ∈ range (n + 1),
        (n.choose k : ℝ) * diff k f (x + 1) * diff (n - k) g (x + 1 + k) -
          (n.choose k : ℝ) * diff k f x * diff (n - k) g (x + k) =
        (n.choose k : ℝ) * diff k f x * diff (n + 1 - k) g (x + k) +
          (n.choose k : ℝ) * diff (k + 1) f x * diff (n - k) g (x + (k + 1)) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, diff_succ, diff_succ]
      have harg : x + 1 + (k : ℝ) = x + ((k : ℝ) + 1) := by ring
      rw [harg]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    conv_lhs =>
      arg 1; rw [Finset.sum_range_succ']
    conv_rhs =>
      rw [Finset.sum_range_succ']
    have hterm : ∀ k ∈ range n,
        (n.choose (k + 1) : ℝ) * diff (k + 1) f x * diff (n + 1 - (k + 1)) g (x + ↑(k + 1)) +
          (n.choose k : ℝ) * diff (k + 1) f x * diff (n - k) g (x + (↑k + 1)) =
        ((n + 1).choose (k + 1) : ℝ) * diff (k + 1) f x *
          diff (n + 1 - (k + 1)) g (x + ↑(k + 1)) := by
      intro k _
      rw [show n + 1 - (k + 1) = n - k by omega, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ,
        Nat.cast_add]
      ring
    have hrhs_split :
        ∑ k ∈ range (n + 1),
            (n.choose k : ℝ) * diff (k + 1) f x * diff (n - k) g (x + (↑k + 1)) =
          ∑ k ∈ range n,
            (n.choose k : ℝ) * diff (k + 1) f x * diff (n - k) g (x + (↑k + 1)) +
          (n.choose n : ℝ) * diff (n + 1) f x * diff 0 g (x + (↑n + 1)) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hrhs_split]
    have hlhs_split :
        ∑ k ∈ range (n + 1),
            ((n + 1).choose (k + 1) : ℝ) * diff (k + 1) f x *
              diff (n + 1 - (k + 1)) g (x + ↑(k + 1)) =
          ∑ k ∈ range n,
            ((n + 1).choose (k + 1) : ℝ) * diff (k + 1) f x *
              diff (n + 1 - (k + 1)) g (x + ↑(k + 1)) +
          ((n + 1).choose (n + 1) : ℝ) * diff (n + 1) f x * diff 0 g (x + ↑(n + 1)) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hlhs_split]
    have hsum_eq :
        ∑ k ∈ range n,
            (n.choose (k + 1) : ℝ) * diff (k + 1) f x * diff (n + 1 - (k + 1)) g (x + ↑(k + 1)) +
          ∑ k ∈ range n,
            (n.choose k : ℝ) * diff (k + 1) f x * diff (n - k) g (x + (↑k + 1)) =
          ∑ k ∈ range n,
            ((n + 1).choose (k + 1) : ℝ) * diff (k + 1) f x *
              diff (n + 1 - (k + 1)) g (x + ↑(k + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, add_zero,
      Nat.sub_zero, Nat.cast_add] at hsum_eq ⊢
    linarith

private lemma falling_zero (z : ℝ) : falling z 0 = 1 := by
  unfold OMA.S_mo_458529_c2.falling
  simp

private lemma falling_succ_right (z : ℝ) (k : ℕ) :
    falling z (k + 1) = falling z k * (z - k) := by
  unfold OMA.S_mo_458529_c2.falling
  simp [descPochhammer_succ_right]

private lemma falling_succ_left (z : ℝ) (k : ℕ) :
    falling z (k + 1) = z * falling (z - 1) k := by
  induction k with
  | zero => simp [falling_zero, falling_succ_right]
  | succ k ih =>
    rw [falling_succ_right, ih, falling_succ_right]
    push_cast
    ring

private lemma falling_add (z : ℝ) (k m : ℕ) :
    falling z (k + m) = falling z k * falling (z - k) m := by
  induction m with
  | zero => simp [falling_zero]
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, falling_succ_right, ih, falling_succ_right]
    push_cast
    ring

private lemma falling_ne_zero_sub {z : ℝ} {j k : ℕ} (h : falling z (j + 1) ≠ 0) (hk : k ≤ j) :
    z - k ≠ 0 := by
  have heq := falling_add z k (j + 1 - k)
  rw [show k + (j + 1 - k) = j + 1 by omega] at heq
  rw [heq] at h
  have h2 : falling (z - k) (j + 1 - k) ≠ 0 := right_ne_zero_of_mul h
  rw [show j + 1 - k = (j - k) + 1 by omega, falling_succ_left] at h2
  exact left_ne_zero_of_mul h2

private lemma diff_inv_sub (m : ℕ) (x y : ℝ) (h : falling (x - y) (m + 1) ≠ 0) :
    diff m (fun t => 1 / (x - t)) y = (m.factorial : ℝ) / falling (x - y) (m + 1) := by
  induction m generalizing y with
  | zero =>
    simp [diff_zero, falling_succ_right, falling_zero]
  | succ m ih =>
    rw [diff_succ]
    have hL : falling (x - y) (m + 2) = (x - y) * falling (x - (y + 1)) (m + 1) := by
      rw [falling_succ_left]
      ring_nf
    have hR : falling (x - y) (m + 2) = falling (x - y) (m + 1) * (x - y - (m + 1)) := by
      rw [falling_succ_right]
      push_cast
      ring
    have h1 : falling (x - (y + 1)) (m + 1) ≠ 0 := by
      rw [hL] at h; exact right_ne_zero_of_mul h
    have h2 : falling (x - y) (m + 1) ≠ 0 := by
      rw [hR] at h; exact left_ne_zero_of_mul h
    have hx1 : x - y ≠ 0 := by rw [hL] at h; exact left_ne_zero_of_mul h
    have hx2 : x - y - (m + 1) ≠ 0 := by rw [hR] at h; exact right_ne_zero_of_mul h
    rw [ih (y + 1) h1, ih y h2]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hrel : falling (x - y) (m + 1) * (x - y - ((m : ℝ) + 1)) =
        (x - y) * falling (x - (y + 1)) (m + 1) := by rw [← hR, hL]
    rw [show m + 1 + 1 = m + 2 by omega, hL,
      div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero hx1 h1)]
    linear_combination (m.factorial : ℝ) * falling (x - (y + 1)) (m + 1) * hrel

private lemma part3 (j : ℕ) (f : ℝ → ℝ) (x y : ℝ) (h : falling (x - y) (j + 1) ≠ 0) :
    diff j (fun t => f t / (x - t)) y = closedForm j f x y := by
  have hfun : (fun t => f t / (x - t)) = (fun t => f t * (1 / (x - t))) := by
    ext t; ring
  rw [hfun, part2, closedForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : falling (x - y) (j + 1) = falling (x - y) k * falling (x - (y + k)) (j - k + 1) := by
    have := falling_add (x - y) k (j - k + 1)
    rw [show k + (j - k + 1) = j + 1 by omega] at this
    convert this using 2; ring
  have hk1 : falling (x - y) k ≠ 0 := by rw [hfac] at h; exact left_ne_zero_of_mul h
  have hk2 : falling (x - (y + k)) (j - k + 1) ≠ 0 := by rw [hfac] at h; exact right_ne_zero_of_mul h
  rw [diff_inv_sub (j - k) x (y + k) hk2]
  have hch : (j.choose k : ℝ) * (k.factorial : ℝ) * ((j - k).factorial : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hfac]
  field_simp [hk1, hk2, hkf]
  linear_combination diff k f y * hch

private lemma ip_comm (N : ℕ) (ρ : ℕ → ℝ) (f g : ℝ[X]) : ip N ρ f g = ip N ρ g f := by
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma ip_add_left (N : ℕ) (ρ : ℕ → ℝ) (f g h : ℝ[X]) :
    ip N ρ (f + g) h = ip N ρ f h + ip N ρ g h := by
  simp only [ip, eval_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma ip_sub_left (N : ℕ) (ρ : ℕ → ℝ) (f g h : ℝ[X]) :
    ip N ρ (f - g) h = ip N ρ f h - ip N ρ g h := by
  simp only [ip, eval_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma ip_C_mul_left (N : ℕ) (ρ : ℕ → ℝ) (c : ℝ) (f g : ℝ[X]) :
    ip N ρ (C c * f) g = c * ip N ρ f g := by
  simp only [ip, eval_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma ip_sum_left {ι : Type*} (s : Finset ι) (N : ℕ) (ρ : ℕ → ℝ)
    (F : ι → ℝ[X]) (g : ℝ[X]) :
    ip N ρ (∑ i ∈ s, F i) g = ∑ i ∈ s, ip N ρ (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ip_add_left, ih, Finset.sum_insert ha]

private lemma ip_X_mul_comm (N : ℕ) (ρ : ℕ → ℝ) (f g : ℝ[X]) :
    ip N ρ (X * f) g = ip N ρ f (X * g) := by
  refine Finset.sum_congr rfl fun k _ => by simp only [eval_mul, eval_X]; ring

private lemma ip_self_pos {N : ℕ} {ρ : ℕ → ℝ} (hρ : ∀ k ≤ N, 0 < ρ k)
    {f : ℝ[X]} (hf0 : f ≠ 0) (hdeg : f.natDegree ≤ N) : 0 < ip N ρ f f := by
  have hnn : ∀ k ∈ range (N + 1), 0 ≤ f.eval (k : ℝ) * f.eval (k : ℝ) * ρ k := by
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_nonneg (mul_self_nonneg _) (le_of_lt (hρ k hk'))
  have hge : 0 ≤ ip N ρ f f := Finset.sum_nonneg hnn
  refine lt_of_le_of_ne hge (Ne.symm fun hzero => ?_)
  have hall : ∀ k ∈ range (N + 1), f.eval (k : ℝ) * f.eval (k : ℝ) * ρ k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
  have hsub : (range (N + 1)).image (fun k : ℕ => (k : ℝ)) ⊆ f.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmul := hall k hk
    have hev : f.eval (k : ℝ) = 0 := by
      have := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt (hρ k hk'))
      exact mul_self_eq_zero.mp this
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    exact hev
  have hcard1 : ((range (N + 1)).image (fun k : ℕ => (k : ℝ))).card = N + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : f.roots.toFinset.card ≤ f.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' f)
  have hle : N + 1 ≤ f.natDegree := by
    calc N + 1 = ((range (N + 1)).image (fun k : ℕ => (k : ℝ))).card := hcard1.symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.natDegree := hcard2
  omega

private lemma ip_P_pos {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) {k : ℕ} (hk : k ≤ N) :
    0 < ip N ρ (P k) (P k) :=
  ip_self_pos hρ (hP.1 k hk).1.ne_zero (le_of_eq (hP.1 k hk).2 |>.trans hk)

private lemma expand_in_basis {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonal N ρ P) :
    ∀ m ≤ N, ∀ Q : ℝ[X], Q.natDegree ≤ m →
      ∃ c : ℕ → ℝ, Q = ∑ i ∈ range (m + 1), C (c i) * P i := by
  intro m hm
  induction m with
  | zero =>
    intro Q hQ
    refine ⟨fun _ => Q.coeff 0, ?_⟩
    have hP0 : P 0 = 1 := (Polynomial.eq_one_of_monic_natDegree_zero (hP.1 0 hm).1 (hP.1 0 hm).2)
    have hQ0 : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
    simp only [Nat.zero_add, Finset.sum_range_one, hP0, mul_one]
    exact hQ0
  | succ m ih =>
    intro Q hQ
    let a := Q.coeff (m + 1)
    let R := Q - C a * P (m + 1)
    have hRdeg : R.natDegree ≤ m := by
      have hPm := hP.1 (m + 1) hm
      have hcoeff : R.coeff (m + 1) = 0 := by
        have hlc : (P (m + 1)).coeff (m + 1) = 1 := by simpa [hPm.2] using hPm.1.coeff_natDegree
        simp only [R, a, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hlc, mul_one, sub_self]
      by_cases hle : R.natDegree ≤ m + 1
      · rcases eq_or_lt_of_le hle with heq | hlt
        · have hR0 : R = 0 := by
            by_contra hne
            have := Polynomial.leadingCoeff_ne_zero.mpr hne
            rw [Polynomial.leadingCoeff, heq, hcoeff] at this
            exact this rfl
          simp [hR0]
        · exact Nat.lt_succ_iff.mp hlt
      · exfalso
        have h1 : (C a * P (m + 1)).natDegree ≤ m + 1 :=
          le_trans (Polynomial.natDegree_C_mul_le a (P (m + 1))) (le_of_eq hPm.2)
        have h2 : R.natDegree ≤ max Q.natDegree (C a * P (m + 1)).natDegree :=
          Polynomial.natDegree_sub_le Q _
        omega
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm) R hRdeg
    refine ⟨fun i => if i = m + 1 then a else c i, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ i ∈ range (m + 1), C (if i = m + 1 then a else c i) * P i =
        ∑ i ∈ range (m + 1), C (c i) * P i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≠ m + 1 := Nat.ne_of_lt (Finset.mem_range.mp hi)
      simp [this]
    rw [hsum, ← hc]
    simp [R]

private lemma ip_orth_poly {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonal N ρ P) {m k : ℕ} (hmk : m < k) (hk : k ≤ N)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ m) : ip N ρ Q (P k) = 0 := by
  obtain ⟨c, rfl⟩ := expand_in_basis hP m (le_trans (le_of_lt hmk) hk) Q hQ
  rw [ip_sum_left]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ip_C_mul_left, hP.2 i (le_trans hi' (le_trans (le_of_lt hmk) hk)) k hk (by omega), mul_zero]

private lemma monic_X_mul_sub_deg_le {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonal N ρ P) {k : ℕ} (hk : k < N) :
    (X * P k - P (k + 1)).natDegree ≤ k := by
  have h1 := hP.1 k (le_of_lt hk)
  have h2 := hP.1 (k + 1) hk
  have hm1 : (X * P k).Monic := Polynomial.monic_X.mul h1.1
  have hd1 : (X * P k).natDegree = k + 1 := by
    rw [Polynomial.monic_X.natDegree_mul h1.1, Polynomial.natDegree_X, h1.2]; omega
  have hcoeff : (X * P k - P (k + 1)).coeff (k + 1) = 0 := by
    rw [Polynomial.coeff_sub]
    have c1 : (X * P k).coeff (k + 1) = 1 := by rw [← hd1]; exact hm1.coeff_natDegree
    have c2 : (P (k + 1)).coeff (k + 1) = 1 := by simpa [h2.2] using h2.1.coeff_natDegree
    rw [c1, c2, sub_self]
  have hle : (X * P k - P (k + 1)).natDegree ≤ k + 1 := by
    calc (X * P k - P (k + 1)).natDegree
        ≤ max (X * P k).natDegree (P (k + 1)).natDegree := Polynomial.natDegree_sub_le _ _
      _ = k + 1 := by rw [hd1, h2.2, max_self]
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h0 : X * P k - P (k + 1) = 0 := by
      by_contra hne
      have := Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [Polynomial.leadingCoeff, heq, hcoeff] at this
      exact this rfl
    simp [h0]
  · exact Nat.lt_succ_iff.mp hlt

private lemma three_term_zero {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonal N ρ P) (hN : 1 ≤ N) :
    ∃ α : ℝ, X * P 0 = P 1 + C α * P 0 := by
  have hdeg := monic_X_mul_sub_deg_le hP (show 0 < N by omega)
  obtain ⟨c, hc⟩ := expand_in_basis hP 0 (Nat.zero_le N) (X * P 0 - P 1) hdeg
  refine ⟨c 0, ?_⟩
  simp at hc
  linear_combination hc

private lemma three_term_succ {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N) :
    ∃ α : ℝ, X * P k = P (k + 1) + C α * P k +
      C (ip N ρ (P k) (P k) / ip N ρ (P (k - 1)) (P (k - 1))) * P (k - 1) := by
  have hdeg := monic_X_mul_sub_deg_le hP hk2
  obtain ⟨c, hc⟩ := expand_in_basis hP k (le_of_lt hk2) (X * P k - P (k + 1)) hdeg
  have hci : ∀ i ≤ k, c i * ip N ρ (P i) (P i) = ip N ρ (X * P k - P (k + 1)) (P i) := by
    intro i hi
    have hsum : ip N ρ (X * P k - P (k + 1)) (P i) =
        ∑ j ∈ range (k + 1), c j * ip N ρ (P j) (P i) := by
      rw [hc, ip_sum_left]
      exact Finset.sum_congr rfl fun j _ => ip_C_mul_left N ρ (c j) (P j) (P i)
    rw [hsum, Finset.sum_eq_single i]
    · intro j hj hji
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hP.2 j (le_trans hj' (le_of_lt hk2)) i (le_trans hi (le_of_lt hk2)) hji, mul_zero]
    · intro hi'; exfalso; exact hi' (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hczero : ∀ i, i + 1 < k → c i = 0 := by
    intro i hi
    have hi_le : i ≤ k := by omega
    have hpos := ne_of_gt (ip_P_pos hρ hP (le_trans hi_le (le_of_lt hk2)))
    have hip : ip N ρ (X * P k - P (k + 1)) (P i) = 0 := by
      rw [ip_sub_left, hP.2 (k + 1) hk2 i (by omega) (by omega), sub_zero,
        ip_X_mul_comm, ip_comm]
      have hXdeg : (X * P i).natDegree ≤ i + 1 := by
        calc (X * P i).natDegree ≤ X.natDegree + (P i).natDegree := Polynomial.natDegree_mul_le
          _ = 1 + i := by rw [Polynomial.natDegree_X, (hP.1 i (by omega)).2]
          _ = i + 1 := by omega
      exact ip_orth_poly hP hi (le_of_lt hk2) hXdeg
    have := hci i hi_le
    rw [hip] at this
    exact (mul_eq_zero.mp this).resolve_right hpos
  have hcb : c (k - 1) = ip N ρ (P k) (P k) / ip N ρ (P (k - 1)) (P (k - 1)) := by
    have hpos := ne_of_gt (ip_P_pos hρ hP (show k - 1 ≤ N by omega))
    have hip : ip N ρ (X * P k - P (k + 1)) (P (k - 1)) = ip N ρ (P k) (P k) := by
      rw [ip_sub_left, hP.2 (k + 1) hk2 (k - 1) (by omega) (by omega), sub_zero,
        ip_X_mul_comm, ip_comm]
      have hsub := monic_X_mul_sub_deg_le hP (show k - 1 < N by omega)
      have heq : X * P (k - 1) = (X * P (k - 1) - P k) + P k := by ring
      rw [show k - 1 + 1 = k by omega] at hsub
      rw [heq, ip_add_left, ip_orth_poly hP (show k - 1 < k by omega) (le_of_lt hk2) hsub,
        zero_add]
    have := hci (k - 1) (by omega)
    rw [hip] at this
    exact eq_div_of_mul_eq hpos this
  refine ⟨c k, ?_⟩
  have hsum_eq : ∑ i ∈ range (k + 1), C (c i) * P i =
      C (c k) * P k + C (c (k - 1)) * P (k - 1) := by
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    rw [Finset.sum_eq_single (k - 1)]
    · intro i hi hne
      have hi' : i < k := Finset.mem_range.mp hi
      rw [hczero i (by omega), map_zero, zero_mul]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  rw [hsum_eq, hcb] at hc
  linear_combination hc

private lemma christoffel_darboux {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N) (x y : ℝ) :
    (x - y) * kernel N ρ P (n - 1) x y =
      ((P n).eval x * (P (n - 1)).eval y - (P (n - 1)).eval x * (P n).eval y) /
        ip N ρ (P (n - 1)) (P (n - 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨α, hα⟩ := three_term_zero hP hn2
      have hx := congr_arg (Polynomial.eval x) hα
      have hy := congr_arg (Polynomial.eval y) hα
      simp only [eval_mul, eval_X, eval_add, eval_C] at hx hy
      simp only [Nat.zero_add, Nat.sub_self, kernel, Finset.sum_range_one]
      have hnum : (x - y) * ((P 0).eval x * (P 0).eval y) =
          (P 1).eval x * (P 0).eval y - (P 0).eval x * (P 1).eval y := by
        linear_combination (P 0).eval y * hx - (P 0).eval x * hy
      have h0ne := ne_of_gt (ip_P_pos hρ hP (Nat.zero_le N))
      field_simp [h0ne]
      linear_combination hnum
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hk2 : k + 1 < N := hn2
      have hih := ih hk1 (le_of_lt hk2)
      obtain ⟨α, hα⟩ := three_term_succ hρ hP hk1 hk2
      have hx := congr_arg (Polynomial.eval x) hα
      have hy := congr_arg (Polynomial.eval y) hα
      simp only [Nat.add_sub_cancel, eval_mul, eval_X, eval_add, eval_C] at hx hy hih ⊢
      have hkn : ip N ρ (P (k + 1)) (P (k + 1)) ≠ 0 :=
        ne_of_gt (ip_P_pos hρ hP (le_of_lt hk2))
      have hkn1 : ip N ρ (P k) (P k) ≠ 0 :=
        ne_of_gt (ip_P_pos hρ hP (by omega))
      have hker : kernel N ρ P (k + 1) x y =
          kernel N ρ P k x y + (P (k + 1)).eval x * (P (k + 1)).eval y /
            ip N ρ (P (k + 1)) (P (k + 1)) := by
        simp [kernel, Finset.sum_range_succ]
      rw [hker, mul_add, hih]
      have hstep : (x - y) * ((P (k + 1)).eval x * (P (k + 1)).eval y) =
          ((P (k + 2)).eval x * (P (k + 1)).eval y - (P (k + 1)).eval x * (P (k + 2)).eval y) -
          ip N ρ (P (k + 1)) (P (k + 1)) / ip N ρ (P k) (P k) *
            ((P (k + 1)).eval x * (P k).eval y - (P k).eval x * (P (k + 1)).eval y) := by
        linear_combination (P (k + 1)).eval y * hx - (P (k + 1)).eval x * hy
      field_simp [hkn, hkn1] at hstep ⊢
      linear_combination hstep

private lemma not_both_zero {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N) (x : ℝ) :
    ¬ ((P n).eval x = 0 ∧ (P (n - 1)).eval x = 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rintro ⟨_, h0⟩
      have hP0 : P 0 = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (hP.1 0 (Nat.zero_le N)).1
          (hP.1 0 (Nat.zero_le N)).2
      simp [hP0] at h0
    | succ k =>
      rintro ⟨h2, h1⟩
      obtain ⟨α, hα⟩ := three_term_succ hρ hP (Nat.succ_pos k) hn2
      have hx := congr_arg (Polynomial.eval x) hα
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, eval_mul, eval_X, eval_add, eval_C] at hx
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, h2] at hx
      simp only [mul_zero, zero_add] at hx
      have hβ : ip N ρ (P (k + 1)) (P (k + 1)) / ip N ρ (P k) (P k) ≠ 0 :=
        div_ne_zero (ne_of_gt (ip_P_pos hρ hP (le_of_lt hn2)))
          (ne_of_gt (ip_P_pos hρ hP (by omega)))
      have h0 : (P k).eval x = 0 := (mul_eq_zero.mp hx.symm).resolve_left hβ
      exact ih (Nat.succ_pos k) (le_of_lt hn2) ⟨h1, h0⟩

private lemma part4 (N : ℕ) (ρ : ℕ → ℝ) (P : ℕ → ℝ[X]) (hρ : ∀ k ≤ N, 0 < ρ k)
    (hP : IsMonicOrthogonal N ρ P) (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ N) (j : ℕ) :
    ∃ A B : ℝ → ℝ → ℝ,
      (∀ x y : ℝ, x ≠ y → diff j (fun t => kernel N ρ P (n - 1) x t) y =
        A x y * (P n).eval x + B x y * (P (n - 1)).eval x) ∧
      ∀ x y : ℝ, falling (x - y) (j + 1) ≠ 0 →
        A x y = closedForm j (fun t => (P (n - 1)).eval t) x y /
            ip N ρ (P (n - 1)) (P (n - 1)) ∧
        B x y = -(closedForm j (fun t => (P n).eval t) x y /
            ip N ρ (P (n - 1)) (P (n - 1))) := by
  classical
  let A : ℝ → ℝ → ℝ := fun x y =>
    if falling (x - y) (j + 1) ≠ 0 then
      closedForm j (fun t => (P (n - 1)).eval t) x y / ip N ρ (P (n - 1)) (P (n - 1))
    else if (P n).eval x ≠ 0 then
      diff j (fun t => kernel N ρ P (n - 1) x t) y / (P n).eval x
    else 0
  let B : ℝ → ℝ → ℝ := fun x y =>
    if falling (x - y) (j + 1) ≠ 0 then
      -(closedForm j (fun t => (P n).eval t) x y / ip N ρ (P (n - 1)) (P (n - 1)))
    else if (P n).eval x ≠ 0 then 0
    else diff j (fun t => kernel N ρ P (n - 1) x t) y / (P (n - 1)).eval x
  refine ⟨A, B, ?_, ?_⟩
  · intro x y _
    by_cases hf : falling (x - y) (j + 1) ≠ 0
    · dsimp only [A, B]
      rw [if_pos hf, if_pos hf]
      have hcongr : diff j (fun t => kernel N ρ P (n - 1) x t) y =
          diff j (fun t =>
            ((P n).eval x / ip N ρ (P (n - 1)) (P (n - 1))) * ((P (n - 1)).eval t / (x - t)) -
            ((P (n - 1)).eval x / ip N ρ (P (n - 1)) (P (n - 1))) * ((P n).eval t / (x - t))) y := by
        refine diff_congr fun k hk => ?_
        have hne : x - (y + (k : ℝ)) ≠ 0 := by
          have := falling_ne_zero_sub hf hk
          intro h0
          exact this (by linarith)
        have hcd := christoffel_darboux hρ hP hn1 hn2 x (y + k)
        have hne_ip := ne_of_gt (ip_P_pos hρ hP (show n - 1 ≤ N by omega))
        field_simp [hne, hne_ip] at hcd ⊢
        linarith
      rw [hcongr, diff_sub, diff_const_mul, diff_const_mul,
        part3 j (fun t => (P (n - 1)).eval t) x y hf,
        part3 j (fun t => (P n).eval t) x y hf]
      ring
    · dsimp only [A, B]
      rw [if_neg hf, if_neg hf]
      by_cases hPn : (P n).eval x ≠ 0
      · rw [if_pos hPn, if_pos hPn, zero_mul, add_zero]
        exact (div_mul_cancel₀ _ hPn).symm
      · push Not at hPn
        have hPn1 : (P (n - 1)).eval x ≠ 0 := fun h => not_both_zero hρ hP hn1 hn2 x ⟨hPn, h⟩
        rw [if_neg (not_not.mpr hPn), if_neg (not_not.mpr hPn), zero_mul, zero_add]
        exact (div_mul_cancel₀ _ hPn1).symm
  · intro x y hf
    simp [A, B, hf]

end OMA.P_mo_458529_c2

theorem OMA.solution : type_of% @OMA.S_mo_458529_c2.main := by
  exact ⟨OMA.P_mo_458529_c2.part1, OMA.P_mo_458529_c2.part2,
    OMA.P_mo_458529_c2.part3, OMA.P_mo_458529_c2.part4⟩

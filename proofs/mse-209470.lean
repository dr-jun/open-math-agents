import OMAStatements.S_mse_209470

namespace OMA.P_mse_209470

private lemma rad_le_self {m : ℕ} (hm : 0 < m) : OMA.S_mse_209470.rad m ≤ m := by
  unfold OMA.S_mse_209470.rad
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma proof (K : ℕ) (hK : 0 < K)
    (abc : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      c ≤ K * (OMA.S_mse_209470.rad (a * b * c)) ^ 2)
    (x y z n : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : x.Coprime y) (hn : 0 < n) (h : x ^ n + y ^ n = z ^ n) : n < K + 6 := by
  have h1 := abc (x ^ n) (y ^ n) (z ^ n) (pow_pos hx n) (pow_pos hy n) (hc.pow n n) h
  have hrad_eq : OMA.S_mse_209470.rad (x ^ n * y ^ n * z ^ n) = OMA.S_mse_209470.rad (x * y * z) := by
    unfold OMA.S_mse_209470.rad
    rw [← mul_pow, ← mul_pow, Nat.primeFactors_pow _ (ne_of_gt hn)]
  rw [hrad_eq] at h1
  have hxz : x ≤ z := by
    have : x ^ n ≤ z ^ n := by omega
    exact le_of_not_gt fun hgt => not_lt_of_ge this (Nat.pow_lt_pow_left hgt (ne_of_gt hn))
  have hyz : y ≤ z := by
    have : y ^ n ≤ z ^ n := by omega
    exact le_of_not_gt fun hgt => not_lt_of_ge this (Nat.pow_lt_pow_left hgt (ne_of_gt hn))
  have hrad_le : OMA.S_mse_209470.rad (x * y * z) ≤ z ^ 3 := by
    calc OMA.S_mse_209470.rad (x * y * z)
        ≤ x * y * z := rad_le_self (by positivity)
      _ ≤ z * z * z := Nat.mul_le_mul_right z (Nat.mul_le_mul hxz hyz)
      _ = z ^ 3 := by ring
  have hbound : z ^ n ≤ K * z ^ 6 := by
    calc z ^ n ≤ K * (OMA.S_mse_209470.rad (x * y * z)) ^ 2 := h1
      _ ≤ K * (z ^ 3) ^ 2 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hrad_le 2)
      _ = K * z ^ 6 := by ring
  have hz2 : 2 ≤ z := by
    by_contra hlt
    have hz1 : z = 1 := by omega
    subst hz1
    have hx1 : x = 1 := by omega
    have hy1 : y = 1 := by omega
    subst hx1 hy1
    norm_num at h
  by_contra hge
  push_neg at hge
  have hsplit : z ^ n = z ^ (n - 6) * z ^ 6 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit] at hbound
  have hK_ge : z ^ (n - 6) ≤ K := Nat.le_of_mul_le_mul_right hbound (pow_pos hz 6)
  have h2_le : 2 ^ (n - 6) ≤ K := le_trans (Nat.pow_le_pow_left hz2 (n - 6)) hK_ge
  have hlt_pow : n - 6 < 2 ^ (n - 6) := Nat.lt_two_pow_self
  omega

end OMA.P_mse_209470

theorem OMA.solution : type_of% @OMA.S_mse_209470.main :=
  OMA.P_mse_209470.proof

import OMAStatements.S_mse_4265002

namespace OMA.P_mse_4265002

private lemma proof (n q s t i : ℚ) (k : ℕ) (hi : i ≠ 0)
    (h1 : i * s = 2 * n ^ 2) (h2 : i * q ^ k = t) (h3 : (q - 1) * s = q ^ (k + 1) - 1) :
    i = q * t - 2 * (q - 1) * n ^ 2 ∧ n ^ 2 - q ^ k = (i ^ 2 * s - 2 * t) / (2 * i) := by
  constructor
  · have hmul : i * ((q - 1) * s) = i * (q ^ (k + 1) - 1) := congr_arg (i * ·) h3
    have hlhs : i * ((q - 1) * s) = 2 * (q - 1) * n ^ 2 := by
      calc i * ((q - 1) * s) = (q - 1) * (i * s) := by ring
        _ = (q - 1) * (2 * n ^ 2) := by rw [h1]
        _ = 2 * (q - 1) * n ^ 2 := by ring
    have hrhs : i * (q ^ (k + 1) - 1) = q * t - i := by
      calc i * (q ^ (k + 1) - 1) = q * (i * q ^ k) - i := by ring
        _ = q * t - i := by rw [h2]
    linarith
  · field_simp [hi]
    calc (n ^ 2 - q ^ k) * i * 2 = i * (2 * n ^ 2) - 2 * (i * q ^ k) := by ring
      _ = i * (i * s) - 2 * t := by rw [← h1, h2]
      _ = i ^ 2 * s - 2 * t := by ring

end OMA.P_mse_4265002

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main :=
  OMA.P_mse_4265002.proof

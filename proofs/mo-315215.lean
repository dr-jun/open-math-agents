import OMAStatements.S_mo_315215

namespace OMA.P_mo_315215

private lemma proof (n : ℕ) (A B V W : Matrix (Fin n) (Fin n) ℂ)
    (hVW : V * W = 1) (hWV : W * V = 1) :
    ((V * A * W) * (V * B * W) = (V * B * W) * (V * A * W) ↔ A * B = B * A) := by
  constructor
  · intro h
    have h1 : W * ((V * A * W) * (V * B * W)) * V = W * ((V * B * W) * (V * A * W)) * V := by
      rw [h]
    have hlhs : W * ((V * A * W) * (V * B * W)) * V = A * B := by
      calc W * ((V * A * W) * (V * B * W)) * V
          = (W * V) * A * (W * V) * B * (W * V) := by simp only [Matrix.mul_assoc]
        _ = A * B := by simp [hWV]
    have hrhs : W * ((V * B * W) * (V * A * W)) * V = B * A := by
      calc W * ((V * B * W) * (V * A * W)) * V
          = (W * V) * B * (W * V) * A * (W * V) := by simp only [Matrix.mul_assoc]
        _ = B * A := by simp [hWV]
    rwa [hlhs, hrhs] at h1
  · intro h
    calc (V * A * W) * (V * B * W)
        = V * A * (W * V) * B * W := by simp only [Matrix.mul_assoc]
      _ = V * (A * B) * W := by simp [hWV, Matrix.mul_assoc]
      _ = V * (B * A) * W := by rw [h]
      _ = V * B * (W * V) * A * W := by simp [hWV, Matrix.mul_assoc]
      _ = (V * B * W) * (V * A * W) := by simp only [Matrix.mul_assoc]

end OMA.P_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main :=
  OMA.P_mo_315215.proof

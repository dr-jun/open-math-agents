import OMAStatements.S_mo_405118

theorem OMA.solution : type_of% @OMA.S_mo_405118.main := by
  intro ⟨a, b, c⟩ ⟨d, e, f⟩ h1 h2 h3
  dsimp at h1 h2 h3 ⊢
  have hd : d = -a := by omega
  have he : e = -b := by omega
  have hf : f = -c := by omega
  subst hd; subst he; subst hf
  refine ⟨rfl, ?_⟩
  unfold OMA.S_mo_405118.dot OMA.S_mo_405118.sub
  dsimp
  have hx : (a - -a) * (a - -a) = 4 * (a * a) := by
    have : a - -a = 2 * a := by omega
    rw [this, Int.mul_assoc, ← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  have hy : (b - -b) * (b - -b) = 4 * (b * b) := by
    have : b - -b = 2 * b := by omega
    rw [this, Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  have hz : (c - -c) * (c - -c) = 4 * (c * c) := by
    have : c - -c = 2 * c := by omega
    rw [this, Int.mul_assoc, ← Int.mul_assoc c 2 c, Int.mul_comm c 2, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  rw [hx, hy, hz]
  omega

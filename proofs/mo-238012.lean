import OMAStatements.S_mo_238012

namespace OMA.P_mo_238012

private abbrev Q := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

private def toMat (t : Q) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![t.1, t.2.1; t.2.2.1, t.2.2.2]

private def fromMat (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Q :=
  (A 0 0, A 0 1, A 1 0, A 1 1)

private def detQ (t : Q) : ZMod 2 :=
  t.1 * t.2.2.2 - t.2.1 * t.2.2.1

private def addQ (x y : Q) : Q :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private lemma toMat_fromMat (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) : toMat (fromMat A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma fromMat_toMat (t : Q) : fromMat (toMat t) = t := rfl

private lemma det_eq_detQ (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) : A.det = detQ (fromMat A) := by
  rw [Matrix.det_fin_two]; rfl

private lemma fromMat_add (B C : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    fromMat (B + C) = addQ (fromMat B) (fromMat C) := rfl

private def sl2List : List Q :=
  [(1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 1, 1, 0)]

private lemma mem_sl2 (q : Q) : detQ q = 1 ↔ q ∈ sl2List := by
  rcases q with ⟨a, b, c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma check_list : ∀ a b c d : ZMod 2,
    (∃ x ∈ sl2List, ∃ y ∈ sl2List, ∃ z ∈ sl2List,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (a, b, c, d) = addQ (addQ x y) z) ↔
    detQ (a, b, c, d) = 0 := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma proof : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
    (∃ B C D : Matrix (Fin 2) (Fin 2) (ZMod 2), B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := by
  intro A
  rw [det_eq_detQ]
  have ha := check_list (A 0 0) (A 0 1) (A 1 0) (A 1 1)
  change _ ↔ detQ (A 0 0, A 0 1, A 1 0, A 1 1) = 0
  rw [← ha]
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, hA⟩
    refine ⟨fromMat B, (mem_sl2 _).mp (by rwa [← det_eq_detQ]),
            fromMat C, (mem_sl2 _).mp (by rwa [← det_eq_detQ]),
            fromMat D, (mem_sl2 _).mp (by rwa [← det_eq_detQ]), ?_, ?_, ?_, ?_⟩
    · intro h; exact hBC (by rw [← toMat_fromMat B, ← toMat_fromMat C, h])
    · intro h; exact hBD (by rw [← toMat_fromMat B, ← toMat_fromMat D, h])
    · intro h; exact hCD (by rw [← toMat_fromMat C, ← toMat_fromMat D, h])
    · change fromMat A = _; rw [hA, fromMat_add, fromMat_add]
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hA⟩
    refine ⟨toMat x, toMat y, toMat z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [det_eq_detQ, fromMat_toMat]; exact (mem_sl2 _).mpr hx
    · rw [det_eq_detQ, fromMat_toMat]; exact (mem_sl2 _).mpr hy
    · rw [det_eq_detQ, fromMat_toMat]; exact (mem_sl2 _).mpr hz
    · intro h; exact hxy (by rw [← fromMat_toMat x, ← fromMat_toMat y, h])
    · intro h; exact hxz (by rw [← fromMat_toMat x, ← fromMat_toMat z, h])
    · intro h; exact hyz (by rw [← fromMat_toMat y, ← fromMat_toMat z, h])
    · rw [← toMat_fromMat A]; change toMat (A 0 0, A 0 1, A 1 0, A 1 1) = _; rw [hA]
      ext i j; fin_cases i <;> fin_cases j <;> rfl

end OMA.P_mo_238012

theorem OMA.solution : type_of% @OMA.S_mo_238012.main :=
  OMA.P_mo_238012.proof

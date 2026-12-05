import Mathlib

namespace Raf1Response

abbrev Level := Fin 3
abbrev Grid := Level → Level → Level
abbrev Unknowns := Fin 5 → Level

/-- Rows index Rasgap, columns index Kras. Rkip is absent from the minimal support. -/
def grid (p : Unknowns) : Grid :=
  ![![p 0, p 1, 2], ![p 2, p 3, p 4], ![0, 0, 1]]

def read (g : Grid) : Unknowns := ![g 0 0, g 0 1, g 1 0, g 1 1, g 1 2]

def fitsMiddle (g : Grid) : Prop :=
  g 0 2 = 2 ∧ g 2 0 = 0 ∧ g 2 1 = 0 ∧ g 2 2 = 1 ∧
  (∀ i, g i 0 ≤ g i 1 ∧ g i 1 ≤ g i 2) ∧
  (∀ j, g 2 j ≤ g 1 j ∧ g 1 j ≤ g 0 j)

def admissible (p : Unknowns) : Prop :=
  p 0 ≤ p 1 ∧ p 2 ≤ p 3 ∧ p 3 ≤ p 4 ∧ p 2 ≤ p 0 ∧ p 3 ≤ p 1 ∧ 1 ≤ p 4

instance (p : Unknowns) : Decidable (admissible p) := by unfold admissible; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem bijection_conditions (p : Unknowns) : fitsMiddle (grid p) ↔ admissible p := by
  revert p
  unfold fitsMiddle admissible grid
  decide +kernel

theorem reconstruct (g : Grid) (h : fitsMiddle g) : grid (read g) = g := by
  obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := h
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h₁.symm | exact h₂.symm | exact h₃.symm | exact h₄.symm

theorem read_grid (p : Unknowns) : read (grid p) = p := by
  funext i
  fin_cases i <;> rfl

def modelEquiv : {g : Grid // fitsMiddle g} ≃ {p : Unknowns // admissible p} where
  toFun g := ⟨read g, (bijection_conditions _).mp (by rw [reconstruct g.val g.property]; exact g.property)⟩
  invFun p := ⟨grid p, (bijection_conditions _).mpr p.property⟩
  left_inv g := Subtype.ext (reconstruct _ g.property)
  right_inv p := Subtype.ext (read_grid _)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem middle_count : Nat.card {g : Grid // fitsMiddle g} = 34 := by
  rw [Nat.card_congr modelEquiv, Nat.card_eq_fintype_card]
  decide +kernel

def center : Unknowns := ![1, 1, 0, 1, 1]
def alternate : Fin 5 → Unknowns :=
  ![![0,1,0,1,1], ![1,2,0,1,1], ![1,1,1,1,1], ![1,1,0,0,1], ![1,1,0,1,2]]

theorem necessary_observations : admissible center ∧ ∀ i : Fin 5,
    admissible (alternate i) ∧ alternate i i ≠ center i ∧
    ∀ j : Fin 5, j ≠ i → alternate i j = center j := by decide +kernel

/-- At output zero the sole minimal support is decreasing Rasgap.
At output two it is increasing Kras. These counts use the original observations. -/
theorem endpoint_counts :
    (Finset.univ.filter (fun f : Level → Level =>
      f 0 = 2 ∧ f 2 = 0 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0)).card = 3 ∧
    (Finset.univ.filter (fun f : Level → Level =>
      f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 2 ∧ f 0 ≤ f 1 ∧ f 1 ≤ f 2)).card = 1 := by
  decide +kernel

#print axioms middle_count
#print axioms necessary_observations
#print axioms endpoint_counts

end Raf1Response

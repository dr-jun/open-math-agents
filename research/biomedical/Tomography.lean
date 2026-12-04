import Mathlib

/-! Equal projected histograms for all color classes, and the risk bound.
The geometry and smoothing from centers to densities are proved in the report. -/
namespace Tomography
open Finset
variable {m k : ℕ} [NeZero k]

def color (x : Fin m → ZMod k) : ZMod k := ∑ i, x i

def jump (j : Fin m) (a : ZMod k) : Fin m → ZMod k :=
  fun i => if i = j then a else 0

omit [NeZero k] in
theorem color_shift (x : Fin m → ZMod k) (j : Fin m) (a : ZMod k) :
    color (x + jump j a) = color x + a := by
  classical
  simp [color, jump, Pi.add_apply, Finset.sum_add_distrib]

/-- The observed coordinate can take any values; a shift at j is invisible.
Cardinalities are tested separately in each observed bin. -/
theorem projected_counts {B : Type*} [DecidableEq B] (j : Fin m)
    (obs : (Fin m → ZMod k) → B)
    (invisible : ∀ x a, obs (x + jump j a) = obs x)
    (a b : ZMod k) (v : B) :
    ((univ : Finset (Fin m → ZMod k)).filter (fun x => color x = a ∧ obs x = v)).card =
    ((univ : Finset (Fin m → ZMod k)).filter (fun x => color x = b ∧ obs x = v)).card := by
  classical
  apply Finset.card_bij (fun x _ => x + jump j (b-a))
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [color_shift, hx.1, invisible]
    exact ⟨by abel, hx.2⟩
  · intro x _ y _ h
    exact add_right_cancel h
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    let x := y + jump j (a-b)
    have hback : x + jump j (b-a) = y := by
      funext i
      by_cases hi : i = j <;> simp [x, jump, hi]
      abel
    refine ⟨x, ?_, hback⟩
    simp only [mem_filter, mem_univ, true_and]
    change color (y + jump j (a-b)) = a ∧ obs (y + jump j (a-b)) = v
    rw [color_shift, hy.1, invisible]
    exact ⟨by abel, hy.2⟩

/-- Any proposed probability estimate assigns at most 1/k to one of k
pairwise disjoint supports. This also applies to its expected support masses. -/
theorem some_risk (n : ℕ) (hn : 0 < n) (mass : Fin n → ℝ)
    (hbudget : ∑ i, mass i ≤ 1) :
    ∃ i, 1 - (n : ℝ)⁻¹ ≤ 1 - mass i := by
  classical
  by_contra! h
  have ht : ∀ i, (n : ℝ)⁻¹ < mass i := fun i => by linarith [h i]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n))
    (fun i _ => ht i)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [nsmul_eq_mul, hn'] at hs
  linarith

#print axioms projected_counts
#print axioms some_risk
end Tomography

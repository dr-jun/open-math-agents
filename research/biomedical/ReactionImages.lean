import Mathlib

/-! A non-identifiability result for mo-431707. L acts on the scalar
concentration on a lattice. The second channel is measured relative to its
equilibrium. The same arbitrary scalar observation may include RGB rounding. -/
namespace ReactionImages
variable {I : Type*}

def step (L : (I → ℝ) → (I → ℝ)) (h b : ℝ) (w : (I → ℝ) × (I → ℝ)) :
    (I → ℝ) × (I → ℝ) :=
  (fun i => w.1 i + h*(L w.1 i + w.1 i - w.1 i ^ 3 + b*w.2 i),
   fun i => w.2 i + h*(L w.2 i - w.2 i))

theorem identical_runs (L : (I → ℝ) → (I → ℝ)) (hL : L 0 = 0)
    (h b c : ℝ) (u : I → ℝ) (n : ℕ) :
    (step L h b)^[n] (u, 0) = (step L h c)^[n] (u, 0) ∧
      ((step L h c)^[n] (u, 0)).2 = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    constructor
    · apply Prod.ext
      · funext i
        simp [step, ih.2]
      · rfl
    · funext i
      simp [step, ih.2, hL]

theorem identical_photos {B : Type*} (photo : ((I → ℝ) × (I → ℝ)) → B)
    (L : (I → ℝ) → (I → ℝ)) (hL : L 0 = 0) (h b c : ℝ) (u : I → ℝ) (n : ℕ) :
    photo ((step L h b)^[n] (u, 0)) = photo ((step L h c)^[n] (u, 0)) :=
  congrArg photo (identical_runs L hL h b c u n).1

/-- At one site a calibrated change in the second concentration suffices
to recover the coupling from one step when the other terms are known. -/
theorem recover (h y b u lap next : ℝ) (hh : h ≠ 0) (hy : y ≠ 0)
    (eqn : next = u + h*(lap + u - u^3 + b*y)) :
    (next - u - h*(lap + u - u^3))/(h*y) = b := by
  rw [eqn, div_eq_iff (mul_ne_zero hh hy)]
  ring

#print axioms identical_photos
#print axioms recover
end ReactionImages

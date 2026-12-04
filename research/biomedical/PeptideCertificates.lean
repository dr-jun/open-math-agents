import Mathlib

namespace Biomedical

/-- Given any linear measurements, a contrast vanishes on their nullspace
exactly when it can be written as a linear combination of the measurements.
In the accompanying proof the coordinates forced to zero are removed first. -/
theorem contrast_certificate {a b : ℕ}
    (M : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (ell : (Fin a → ℝ) →ₗ[ℝ] ℝ) :
    (∀ w, M w = 0 → ell w = 0) ↔ ell ∈ LinearMap.range M.dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  rfl

/-- After discarding coordinates forced to zero, one positive feasible point
suffices to test a contrast against the row space of the measurement map. -/
theorem positive_kernel_certificate {a b : ℕ}
    (M : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (ell : (Fin a → ℝ) →ₗ[ℝ] ℝ)
    (base : Fin a → ℝ) (hb : M base = 0) (hp : ∀ i, 0 < base i) :
    (∀ w, M w = 0 → (∀ i, 0 < w i) → ell w = 0) ↔
      ell ∈ LinearMap.range M.dualMap := by
  rw [← contrast_certificate]
  constructor
  · intro hi w hw
    let c : ℝ := 1 + ∑ i, |w i| / base i
    have hpos (i : Fin a) : 0 < (c • base + w) i := by
      have hsum : |w i| / base i ≤ ∑ k, |w k| / base k :=
        Finset.single_le_sum (f := fun k => |w k| / base k)
          (fun k _ => div_nonneg (abs_nonneg _) (hp k).le) (Finset.mem_univ i)
      have hlt : |w i| / base i < c := by dsimp [c]; linarith
      have hmul := (div_lt_iff₀ (hp i)).mp hlt
      change 0 < c * base i + w i
      linarith [neg_le_abs (w i)]
    have hb' := hi base hb hp
    have hw' := hi (c • base + w) (by simp [hb, hw]) hpos
    simpa [hb'] using hw'
  · intro h w hw _
    exact h w hw

/-- The four peptide observations AB, AC, BC and CD. The last four
inequalities require positive denominators for all four observed ratios. -/
def Obs (a b c d u v w z : ℝ) : Prop :=
  a+b = 2*(u+v) ∧ a+c = 2*(u+w) ∧ b+c = 2*(v+w) ∧ c+d = 3*(w+z) ∧
  0 < u+v ∧ 0 < u+w ∧ 0 < v+w ∧ 0 < w+z

def Box (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

theorem observed_relations {a b c d u v w z : ℝ} (h : Obs a b c d u v w z) :
    a = 2*u ∧ b = 2*v ∧ c = 2*w ∧ d = w+3*z := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Exactly the possible fold changes of D with bounded nonnegative
abundances and a positive denominator for D. -/
theorem exact_D_range (r : ℝ) :
    (∃ a b c d u v w z : ℝ, Obs a b c d u v w z ∧
      Box a ∧ Box b ∧ Box c ∧ Box d ∧ Box u ∧ Box v ∧ Box w ∧ Box z ∧
      0 < z ∧ d/z = r) ↔ 3 ≤ r := by
  constructor
  · rintro ⟨a,b,c,d,u,v,w,z,h,_,_,_,_,_,_,hw,_,hz,rfl⟩
    apply (le_div_iff₀ hz).2
    linarith [(observed_relations h).2.2.2, hw.1]
  · intro hr
    let t : ℝ := 1/(2*r)
    have ht : 0 < t := by dsimp [t]; positivity
    have hrt : r*t = 1/2 := by dsimp [t]; field_simp
    refine ⟨2*t,2*t,2*((r-3)*t),r*t,t,t,(r-3)*t,t,?_,?_,?_,?_,?_,?_,?_,?_,?_,ht,?_⟩
    · unfold Obs
      have hw : 0 ≤ (r-3)*t := mul_nonneg (by linarith) ht.le
      refine ⟨by ring,by ring,by ring,by ring,by linarith,by linarith,by linarith,by linarith⟩
    all_goals first
      | exact (div_eq_iff (ne_of_gt ht)).2 rfl
      | unfold Box; constructor <;> nlinarith [mul_nonneg (show 0 ≤ r-3 by linarith) ht.le]

end Biomedical

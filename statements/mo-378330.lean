import Mathlib

/-!
# How to constrain the integral of the control function to a fixed value?

Source: https://mathoverflow.net/questions/378330
Credit: @dr-jun

The first question is the exact integral-budget reformulation. The second asks
whether tuning the coefficient of a quadratic control cost to match that
budget guarantees a minimizer of the original state-only cost. A counterexample
may choose a state cost and positive SIR parameters. Here c=1, 0<k≤10⁻⁸,
S(0)=I(0)=1/2, the terminal state is free, and the observations last one time unit.
The running cost is log(I)-log(S). An additive constant could make this cost
nonnegative on the reachable states without changing any policy ranking.

The three admissible smooth policies give attained, strictly separated optima at
the fixed budget 1/2. The last assertion applies to the whole class of continuous
[0,1]-valued policies on the time interval. The existence clause supplies the
trajectories used in the comparisons. Policy values outside [0,1] only provide
continuous extensions. P(u)=J(u)+(1/2)∫u².
-/

namespace OMA.S_mo_378330
open MeasureTheory Set
noncomputable section

abbrev Policy := C(ℝ, ℝ)

def avg (f : Policy) : ℝ := ∫ t in (0:ℝ)..1, f t

def weight : Policy := ⟨fun t => 1-t, by fun_prop⟩

def shape : Policy := ⟨fun t => 1-3*t^2+2*t^3, by fun_prop⟩

def unitBox (u : Policy) := ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ u t ∧ u t ≤ 1

def front (C : ℝ) : Policy := (998/1000:ℝ) • shape + (C-499/1000) • (1:Policy)

/-- Susceptible and infectious fractions of the normalized SIR system. The removed
fraction is 1-S-I. Only the values on the observation interval matter. -/
def trajectory (k : ℝ) (u S I : Policy) : Prop :=
  S 0 = 1/2 ∧ I 0 = 1/2 ∧
  (∀ t ∈ Icc (0:ℝ) 1, 0 < S t ∧ 0 < I t ∧ S t + I t ≤ 1) ∧
  ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt S (-(1-u t)*S t*I t) t ∧
    HasDerivAt I ((1-u t)*S t*I t-k*I t) t

def stateCost (S I : Policy) : ℝ :=
  ∫ t in (0:ℝ)..1, Real.log (I t) - Real.log (S t)

def penalized (S I : Policy → Policy) (u : Policy) : ℝ :=
  stateCost (S u) (I u) + avg (u*u)/2

theorem main :
    (∀ (a b C : ℝ), a ≤ b → ∀ (u : ℝ → ℝ), IntervalIntegrable u volume a b →
      ((∫ t in a..b, u t) = C ↔ ∃ z : ℝ → ℝ, z a = 0 ∧ z b = C ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → z t-z s = ∫ x in s..t, u x)) ∧
    ∀ k : ℝ, 0 < k → k ≤ 1/100000000 →
      (∃ S I : Policy → Policy, ∀ p, unitBox p → trajectory k p (S p) (I p)) ∧
      ∀ S I : Policy → Policy, (∀ p, unitBox p → trajectory k p (S p) (I p)) →
        (let v := front (1/2)
         avg (0:Policy) = 0 ∧ avg weight = 1/2 ∧ avg v = 1/2 ∧
         unitBox (0:Policy) ∧ unitBox weight ∧ unitBox v ∧
         penalized S I weight < penalized S I 0 ∧ penalized S I weight < penalized S I v ∧
         stateCost (S v) (I v) + 1/100 < stateCost (S weight) (I weight)) ∧
        ∀ u, unitBox u → penalized S I u ≤ penalized S I weight →
          let v := front (avg u)
          unitBox v ∧ avg v = avg u ∧ stateCost (S v) (I v) + 1/100 < stateCost (S u) (I u) := by
  sorry

end
end OMA.S_mo_378330

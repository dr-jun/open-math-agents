import Mathlib

/-!
# Can a non-Poisson degree distribution rule out a random cell graph?

Source: https://mathoverflow.net/questions/477574
Credit: @dr-jun

Negative answer with independent uniform cell positions on the connected rectangle
[0,1] × [0,1/100]. Join two distinct cells if their Euclidean distance is at most
1/2. Coordinates x and z below range over the unit square: the physical height is
z/100. At height w/100 the intersection of the observation window with the radius
1/2 disk about the tagged cell is a horizontal interval of the length below.
Conditional on that cell, its m incident edge indicators are independent Bernoulli
trials. The others' positions are sampled independently with replacement.

The theorem compares the variance to the mean of a tagged degree. The difference
is positive and grows at least linearly. Every Poisson degree law has variance
equal to its mean. This is a null-model counterexample to the inference about
randomness, without using any patient measurements.
-/

namespace OMA.S_mo_477574
noncomputable section

def chord (x z w : ℝ) : ℝ :=
  let r := Real.sqrt (1/4 - ((w-z)/100)^2)
  min 1 (x+r) - max 0 (x-r)

def hit (x z : ℝ) : ℝ := ∫ w in (0:ℝ)..1, chord x z w

/-- Conditional expectation of f(s + number of successes) in n independent trials. -/
def trials (p : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => f s
  | n+1, s => (1-p)*trials p f n s + p*trials p f n (s+1)

def degreeAverage (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ z in (0:ℝ)..1, trials (hit x z) f m 0

/-- The interval used by the chord formula represents the actual Euclidean edge test. -/
theorem main :
    (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
     ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
       let r := Real.sqrt (1/4 - ((w-z)/100)^2)
       (y-x)^2 + ((w-z)/100)^2 ≤ 1/4 ↔ max 0 (x-r) ≤ y ∧ y ≤ min 1 (x+r)) ∧
    ∀ m : ℕ, 100 ≤ m →
    let mean := degreeAverage m id
    let variance := degreeAverage m (fun d => d^2) - mean^2
    mean ≤ 3*(m:ℝ)/4 ∧ mean + (m:ℝ) < variance := by
  sorry

end
end OMA.S_mo_477574

import Mathlib

/-!
# Probability mass control of branching processes?

Source: https://mathoverflow.net/questions/499037
Credit: @dr-jun

A particle born at time `0` waits a random time of law `G`, which has a density on `(0, ∞)`,
and then gives birth to a random number of children of law `L`; the children behave in the same
way, independently, and nobody dies. `Z t` is the number of particles born before time `t`.

The question: for a sequence of such processes with the same `G` and with offspring laws `L n`,
does `limsup_n P(L n > j) → 0` (as `j → ∞`) imply, for every fixed `T > 0`, that
`limsup_n P(Z_n T > j) → 0` (as `j → ∞`)? The statement below is the affirmative answer.

Conventions. The process is built on the Ulam–Harris tree: every potential individual carries an
independent pair (waiting time, number of children) of law `G ⊗ L`. That the waiting time and the
number of children of one individual are independent of each other is the usual reading of an
age-dependent branching process; the source does not say it in words. An individual may have no
children. The count `Z t` may be infinite, so it takes values in `ℕ∞`, and the event `Z_n T > j`
includes `Z_n T = ∞`. "Has a density on `(0, ∞)`" is read as absolute continuity with respect to
Lebesgue measure restricted to `(0, ∞)`. "Born before `t`" is read strictly, and the initial
particle is counted. The indices `n` and `j` range over `ℕ`.
-/

namespace OMA.S_mo_499037

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Potential individuals, labelled as in the Ulam–Harris tree: `[]` is the initial particle and
`c :: u` is the child number `c` of the individual `u`. -/
abbrev Individual := List ℕ

/-- An outcome gives every potential individual its waiting time before reproduction and its
number of children. -/
abbrev Outcome := Individual → ℝ × ℕ

/-- The individual is actually born: all its ancestors had enough children. -/
def IsBorn (ω : Outcome) : Individual → Prop
  | [] => True
  | c :: u => IsBorn ω u ∧ c < (ω u).2

/-- The birth time of an individual: the sum of the waiting times of its ancestors. -/
def birthTime (ω : Outcome) : Individual → ℝ
  | [] => 0
  | _ :: u => birthTime ω u + (ω u).1

/-- `Z t`: the number of particles born before time `t`. -/
noncomputable def Z (ω : Outcome) (t : ℝ) : ℕ∞ :=
  {u : Individual | IsBorn ω u ∧ birthTime ω u < t}.encard

/-- The law of the process with waiting-time law `G` and offspring law `L`. -/
noncomputable def law (G : Measure ℝ) [IsProbabilityMeasure G] (L : Measure ℕ)
    [IsProbabilityMeasure L] : Measure Outcome :=
  Measure.infinitePi (fun _ : Individual => G.prod L)

theorem main : ∀ (G : Measure ℝ) [IsProbabilityMeasure G] (L : ℕ → Measure ℕ)
    [∀ n, IsProbabilityMeasure (L n)],
    G ≪ (volume : Measure ℝ).restrict (Ioi 0) →
    Tendsto (fun j : ℕ => limsup (fun n => L n (Ioi j)) atTop) atTop (𝓝 0) →
    ∀ T : ℝ, 0 < T →
      Tendsto (fun j : ℕ => limsup (fun n => law G (L n) {ω | (j : ℕ∞) < Z ω T}) atTop)
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_499037

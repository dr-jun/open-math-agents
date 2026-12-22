import Mathlib

/-!
# Polynomial time decodable binary linear codes achieving the GV bound?

Source: https://mathoverflow.net/questions/333084
Credit: Hydrogen

Question (first bullet): are there explicit or random constructions of binary linear codes
(alphabet size `q = 2`) that achieve the Gilbert–Varshamov bound with polynomial-time decoding?

Formalization notes:
* A binary linear code of block length `n` is a `ZMod 2`-submodule `C` of `Fin n → ZMod 2`.
* `binEntropy δ = -δ log₂ δ - (1 - δ) log₂ (1 - δ)` is the binary entropy function on `(0, 1)`.
* Achieving the Gilbert–Varshamov bound means: for every relative distance parameter
  `δ ∈ (0, 1/2)` and every slack `ε > 0`, there is an infinite family of binary linear codes
  `C i` of strictly increasing positive block lengths `n i` with rate at least `1 - H₂(δ) - ε`
  and minimum distance `d i` at least `(δ - ε) * n i`.
* Polynomial-time decoding means unique decoding up to half the minimum distance
  (`2 * hammingDist y c < d i`) by a single `Turing.TM2ComputableInPolyTime` machine on bit
  strings `List Bool`.
* The source asks a yes/no question; `main` states the affirmative answer across all
  `δ ∈ (0, 1/2)`, and a disproof answers no.
-/

namespace OMA.S_mo_333084

/-- Binary entropy function `H₂(δ) = -δ log₂ δ - (1 - δ) log₂ (1 - δ)`. -/
noncomputable def binEntropy (δ : ℝ) : ℝ :=
  -(δ * Real.log δ / Real.log 2) - ((1 - δ) * Real.log (1 - δ) / Real.log 2)

/-- Hamming distance between two binary vectors of length `n`. -/
def hammingDist {n : ℕ} (x y : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Standard bit-string encoding of a binary vector of length `n`. -/
def encodeWord {n : ℕ} (v : Fin n → ZMod 2) : List Bool :=
  List.ofFn fun i : Fin n => decide (v i = 1)

/-- Affirmative reading of the first bullet of MathOverflow 333084: for every `δ ∈ (0, 1/2)` and
every `ε > 0`, there is an infinite family of binary linear codes achieving the Gilbert–Varshamov
bound that admits uniform polynomial-time unique decoding up to half the minimum distance. -/
theorem main :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∀ ε : ℝ, 0 < ε →
        ∃ (n d : ℕ → ℕ) (C : ∀ i : ℕ, Submodule (ZMod 2) (Fin (n i) → ZMod 2))
          (dec : List Bool → List Bool),
          StrictMono n ∧ (∀ i, 0 < n i) ∧
          Nonempty (Turing.TM2ComputableInPolyTime id id dec) ∧
          ∀ i : ℕ,
            (1 - binEntropy δ - ε) * (n i : ℝ) ≤ (Module.finrank (ZMod 2) (C i) : ℝ) ∧
            (δ - ε) * (n i : ℝ) ≤ (d i : ℝ) ∧
            (∀ c ∈ C i, c ≠ 0 → d i ≤ hammingDist c 0) ∧
            (∀ c ∈ C i, ∀ y : Fin (n i) → ZMod 2,
              2 * hammingDist y c < d i → dec (encodeWord y) = encodeWord c) := by
  sorry

end OMA.S_mo_333084

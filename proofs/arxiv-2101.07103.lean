import OMAStatements.S_arxiv_2101_07103

/-!
# Five-vertex counterexample to Estrada-Mugnolo, Conjecture 4.13

A 4-clique on vertices 0..3 with one pendant leaf at vertex 4 connected to hub 0
has ordinary Kirchhoff index 17/2 > 33856/4317 (hubs-repelling Kirchhoff index),
refuting Conjecture 4.13 on a 5-vertex graph.
-/

open OMA.S_arxiv_2101_07103

private def G : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i ≠ 4 ∧ j ≠ 4)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel G.Adj := fun _ _ => by dsimp [G]; infer_instance

private def mk (q a b c d e f g h k l : ℚ) (i j : Fin 5) : ℚ :=
  (match i, j with
  | 0, 0 => a | 0, 4 => c | 0, _ => b
  | 4, 0 => h | 4, 4 => l | 4, _ => k
  | _, 0 => d | _, 4 => g | _, _ => if i = j then e else f) / q

private def P : Bias → Matrix (Fin 5) (Fin 5) ℚ
  | .attracting => mk 130000 17056 (-9906) (-5434) (-11024) 26799 (-3201) (-7189) 16016 (-10491) 27001
  | .ordinary => mk 100 16 (-4) (-4) (-4) 26 1 (-24) (-4) (-24) 76
  | .repelling => mk 64755 3456 (-11124) 3492 2880 28144 10876 (-5724) (-12096) (-38772) 13680

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_07103.main) := by
  intro claimed
  let f := Rat.castHom ℝ
  have r (v : Fin 5) : G.Reachable 0 v :=
    if h : 0 = v then h ▸ .refl _ else SimpleGraph.Adj.reachable ⟨h, .inl rfl⟩
  have hp (b : Bias) : Penrose ((lap G b).map f) ((P b).map f) := by
    have h : Penrose (lap G b) (P b) := by cases b <;> unfold Penrose <;> decide +kernel
    rcases h with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [← Matrix.map_mul, ← Matrix.transpose_map, h1, h2, h3, h4]
  have h := (claimed G ⟨fun i j => (r i).symm.trans (r j)⟩ (fun b => (P b).map f) hp).2.1
  have hi (A : Matrix (Fin 5) (Fin 5) ℚ) : index (A.map f) = ((index A : ℚ) : ℝ) := by
    simp [index, f, Rat.cast_sum]
  rw [hi, hi] at h
  exact not_lt.mpr (Rat.cast_le.mp h) (by decide +kernel : index (P .repelling) < index (P .ordinary))

import OMAStatements.S_wp_square_packing_in_a_square

namespace OMA.P_wp_square_packing_in_a_square

private lemma proof (a : ℝ) : (∃ p, OMA.S_wp_square_packing_in_a_square.fits a p) ↔ 4 ≤ a := by
  constructor
  · rintro ⟨p, hbox, hsep⟩
    by_contra hlt
    push_neg at hlt
    let cell : Fin 12 → Fin 3 × Fin 3 := fun i =>
      (⟨⌊(p i).1⌋₊, by
        have h1 : (p i).1 < 3 := by linarith [(hbox i).2.1]
        exact (Nat.floor_lt (hbox i).1).mpr (by exact_mod_cast h1)⟩,
       ⟨⌊(p i).2⌋₊, by
        have h2 : (p i).2 < 3 := by linarith [(hbox i).2.2.2]
        exact (Nat.floor_lt (hbox i).2.2.1).mpr (by exact_mod_cast h2)⟩)
    have hcard : Fintype.card (Fin 3 × Fin 3) < Fintype.card (Fin 12) := by decide
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
    have hx_eq : ⌊(p i).1⌋₊ = ⌊(p j).1⌋₊ := congrArg (fun q => q.1.val) heq
    have hy_eq : ⌊(p i).2⌋₊ = ⌊(p j).2⌋₊ := congrArg (fun q => q.2.val) heq
    have hx1 : |(p i).1 - (p j).1| < 1 := by
      rw [abs_lt]
      have li := Nat.floor_le (hbox i).1
      have ui := Nat.lt_floor_add_one (p i).1
      have lj := Nat.floor_le (hbox j).1
      have uj := Nat.lt_floor_add_one (p j).1
      have hcast : (⌊(p i).1⌋₊ : ℝ) = (⌊(p j).1⌋₊ : ℝ) := by exact_mod_cast hx_eq
      constructor <;> linarith
    have hy1 : |(p i).2 - (p j).2| < 1 := by
      rw [abs_lt]
      have li := Nat.floor_le (hbox i).2.2.1
      have ui := Nat.lt_floor_add_one (p i).2
      have lj := Nat.floor_le (hbox j).2.2.1
      have uj := Nat.lt_floor_add_one (p j).2
      have hcast : (⌊(p i).2⌋₊ : ℝ) = (⌊(p j).2⌋₊ : ℝ) := by exact_mod_cast hy_eq
      constructor <;> linarith
    rcases hsep i j hij with h | h <;> linarith
  · intro ha
    refine ⟨fun i => (((i.val / 4 : ℕ) : ℝ), ((i.val % 4 : ℕ) : ℝ)), ?_, ?_⟩
    · intro i
      have hdiv : i.val / 4 ≤ 2 := by omega
      have hmod : i.val % 4 ≤ 3 := by omega
      refine ⟨Nat.cast_nonneg _, ?_, Nat.cast_nonneg _, ?_⟩
      · have : ((i.val / 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hdiv
        linarith
      · have : ((i.val % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hmod
        linarith
    · intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hd : i.val / 4 = j.val / 4
      · right
        have hm : i.val % 4 ≠ j.val % 4 := by omega
        by_cases hlt : i.val % 4 < j.val % 4
        · have hle : ((i.val % 4 : ℕ) : ℝ) + 1 ≤ ((j.val % 4 : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hle : ((j.val % 4 : ℕ) : ℝ) + 1 ≤ ((i.val % 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j.val % 4 < i.val % 4)
          rw [abs_of_nonneg (by linarith)]; linarith
      · left
        by_cases hlt : i.val / 4 < j.val / 4
        · have hle : ((i.val / 4 : ℕ) : ℝ) + 1 ≤ ((j.val / 4 : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hle : ((j.val / 4 : ℕ) : ℝ) + 1 ≤ ((i.val / 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j.val / 4 < i.val / 4)
          rw [abs_of_nonneg (by linarith)]; linarith

end OMA.P_wp_square_packing_in_a_square

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main :=
  OMA.P_wp_square_packing_in_a_square.proof

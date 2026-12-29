import OMAStatements.S_mo_374371

namespace OMA.P_mo_374371

private lemma my_esymm_zero (s : Multiset ℝ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

private lemma my_esymm_eq_zero (s : Multiset ℝ) {k : ℕ} (h : s.card < k) : s.esymm k = 0 := by
  have he : s.powersetCard k = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro t ht
    have ⟨hle, hcard⟩ := Multiset.mem_powersetCard.mp ht
    have := Multiset.card_le_card hle
    omega
  simp [Multiset.esymm, he]

private lemma my_esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

private lemma prod_add_eq_esymm (s : Multiset ℝ) (t : ℝ) :
    (s.map (fun a => t + a)).prod = ∑ j ∈ Finset.range (s.card + 1), s.esymm j * t ^ (s.card - j) := by
  induction s using Multiset.induction_on with
  | empty => simp [my_esymm_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ j ∈ Finset.range (s.card + 1),
        t * (s.esymm j * t ^ (s.card - j)) = s.esymm j * t ^ (s.card + 1 - j) := fun j hj => by
      have : j ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show s.card + 1 - j = (s.card - j) + 1 by omega, pow_succ]; ring
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_range_succ' (fun j => (a ::ₘ s).esymm j * t ^ (s.card + 1 - j))]
    rw [Finset.sum_range_succ' (fun j => s.esymm j * t ^ (s.card + 1 - j))]
    simp only [my_esymm_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    have hadd : ∑ k ∈ Finset.range s.card, s.esymm (k + 1) * t ^ (s.card - k) +
        ∑ j ∈ Finset.range (s.card + 1), a * (s.esymm j * t ^ (s.card - j)) =
        ∑ k ∈ Finset.range (s.card + 1), (a ::ₘ s).esymm (k + 1) * t ^ (s.card - k) := by
      rw [Finset.sum_range_succ (fun k => (a ::ₘ s).esymm (k + 1) * t ^ (s.card - k))]
      rw [Finset.sum_range_succ (fun j => a * (s.esymm j * t ^ (s.card - j)))]
      rw [← add_assoc, ← Finset.sum_add_distrib]
      have hmid : ∀ k ∈ Finset.range s.card,
          s.esymm (k + 1) * t ^ (s.card - k) + a * (s.esymm k * t ^ (s.card - k)) =
            (a ::ₘ s).esymm (k + 1) * t ^ (s.card - k) := fun k _ => by
        rw [my_esymm_cons_succ]; ring
      rw [Finset.sum_congr rfl hmid]
      congr 1
      rw [my_esymm_cons_succ, my_esymm_eq_zero s (by omega : s.card < s.card + 1)]
      ring
    rw [show (∑ k ∈ Finset.range s.card, s.esymm (k + 1) * t ^ (s.card - k)) + t ^ (s.card + 1) +
        ∑ j ∈ Finset.range (s.card + 1), a * (s.esymm j * t ^ (s.card - j)) =
        ((∑ k ∈ Finset.range s.card, s.esymm (k + 1) * t ^ (s.card - k)) +
        ∑ j ∈ Finset.range (s.card + 1), a * (s.esymm j * t ^ (s.card - j))) + t ^ (s.card + 1) by ring]
    rw [hadd]

private lemma proof (n : ℕ) (x : Fin n → ℝ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n → 0 ≤ (Finset.univ.val.map x).esymm j) ↔ ∀ i, 0 ≤ x i := by
  let s : Multiset ℝ := Finset.univ.val.map x
  constructor
  · intro h i
    by_contra hlt
    have hneg : x i < 0 := lt_of_not_ge hlt
    let t := -x i
    have ht : 0 < t := neg_pos.mpr hneg
    have hprod0 : (s.map (fun a => t + a)).prod = 0 := by
      apply Multiset.prod_eq_zero
      refine Multiset.mem_map.mpr ⟨x i, ?_, by dsimp [t]; ring⟩
      exact Multiset.mem_map_of_mem x (Finset.mem_univ i)
    rw [prod_add_eq_esymm] at hprod0
    have hcard : s.card = n := by simp [s]
    have hpos : 0 < ∑ j ∈ Finset.range (s.card + 1), s.esymm j * t ^ (s.card - j) := by
      rw [Finset.sum_range_succ']
      have h0 : s.esymm 0 * t ^ (s.card - 0) = t ^ s.card := by simp [my_esymm_zero]
      rw [h0]
      have hrest : 0 ≤ ∑ k ∈ Finset.range s.card, s.esymm (k + 1) * t ^ (s.card - (k + 1)) :=
        Finset.sum_nonneg fun k hk =>
          mul_nonneg (h (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)) (pow_nonneg (le_of_lt ht) _)
      exact add_pos_of_nonneg_of_pos hrest (pow_pos ht s.card)
    exact ne_of_gt hpos hprod0
  · intro hpos j _ _
    unfold Multiset.esymm
    apply Multiset.sum_nonneg
    intro y hy
    obtain ⟨u, hu_sub, rfl⟩ := Multiset.mem_map.mp hy
    apply Multiset.prod_nonneg
    intro z hz
    have hzs : z ∈ s := Multiset.mem_of_le (Multiset.mem_powersetCard.mp hu_sub).1 hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hzs
    exact hpos i

end OMA.P_mo_374371

theorem OMA.solution : type_of% @OMA.S_mo_374371.main :=
  OMA.P_mo_374371.proof

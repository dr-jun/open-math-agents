import OMAStatements.S_mo_212523

namespace OMA.P_mo_212523

open Finset Complex

private lemma sum_Icc_neg_to_pos (n : ℕ) (f : ℤ → ℂ) :
    ∑ m ∈ Icc (-(n : ℤ)) (n : ℤ), f m =
      f 0 + ∑ m ∈ Icc (1 : ℤ) (n : ℤ), (f m + f (-m)) := by
  have hdisj1 : Disjoint (Icc (-(n : ℤ)) (-1)) (Icc (0 : ℤ) (n : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_Icc] at hx1 hx2
    omega
  have hunion1 : Icc (-(n : ℤ)) (n : ℤ) = Icc (-(n : ℤ)) (-1) ∪ Icc (0 : ℤ) (n : ℤ) := by
    ext x
    simp only [mem_union, mem_Icc]
    omega
  have hdisj2 : Disjoint ({0} : Finset ℤ) (Icc (1 : ℤ) (n : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_singleton] at hx1
    rw [mem_Icc] at hx2
    omega
  have hunion2 : Icc (0 : ℤ) (n : ℤ) = {0} ∪ Icc (1 : ℤ) (n : ℤ) := by
    ext x
    simp only [mem_union, mem_singleton, mem_Icc]
    omega
  have hneg : Icc (-(n : ℤ)) (-1) = (Icc (1 : ℤ) (n : ℤ)).image Neg.neg := by
    ext x
    simp only [mem_Icc, mem_image]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨-x, ⟨by omega, by omega⟩, neg_neg x⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      omega
  rw [hunion1, sum_union hdisj1, hunion2, sum_union hdisj2, sum_singleton, hneg]
  rw [sum_image (fun x _ y _ h => neg_inj.mp h)]
  rw [sum_add_distrib]
  ring

private lemma pair_term (φ a b P : ℝ) (m : ℤ) :
    (((a : ℂ) - I * (b : ℂ)) / 2) * ((P : ℂ) * exp (((m : ℝ) * φ : ℝ) * I)) +
      starRingEnd ℂ ((((a : ℂ) - I * (b : ℂ)) / 2) * ((P : ℂ) * exp (((m : ℝ) * φ : ℝ) * I))) =
      (((a * Real.cos ((m : ℝ) * φ) + b * Real.sin ((m : ℝ) * φ)) * P : ℝ) : ℂ) := by
  set z : ℂ := (((a : ℂ) - I * (b : ℂ)) / 2) * ((P : ℂ) * exp (((m : ℝ) * φ : ℝ) * I))
  have hadd : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  rw [hadd]
  congr 1
  have hz : z = (((a / 2 : ℝ) : ℂ) + ((-(b / 2) : ℝ) : ℂ) * I) *
      (((P * Real.cos ((m : ℝ) * φ) : ℝ) : ℂ) + ((P * Real.sin ((m : ℝ) * φ) : ℝ) : ℂ) * I) := by
    dsimp [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hz]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

end OMA.P_mo_212523

theorem OMA.solution : type_of% @OMA.S_mo_212523.main := by
  intro nMax φ U Y a b P hU0 hY0 hUpos hYpos hconj
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [OMA.P_mo_212523.sum_Icc_neg_to_pos n (fun m => U n m * Y n m)]
  rw [hU0 n, hY0 n]
  rw [← Complex.ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmpos : (0 : ℤ) < m := by
    have := (Finset.mem_Icc.mp hm).1
    omega
  rw [hconj n m hmpos, hUpos n m hmpos, hYpos n m hmpos]
  exact OMA.P_mo_212523.pair_term φ (a n m) (b n m) (P n m) m

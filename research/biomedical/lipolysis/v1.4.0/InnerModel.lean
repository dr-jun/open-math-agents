import Depletion

namespace Depletion
open Set

/-- The parameter δ is 1/κ and both physical concentrations are multiplied by κ. -/
def Trajectory (δ K L V T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, 0 ≤ X t ∧ 0 ≤ Y t) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt X (-(X t/(K+δ*X t))+V*(Y t)^2) t) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt Y
    (L*(X t/(K+δ*X t)-V*(Y t/(1+δ*Y t)+2*(Y t)^2))) t)

theorem mass_bound {δ K L V T M : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) (hV : 0 < V)
    {X Y : ℝ → ℝ} (h : Trajectory δ K L V T X Y) (hm : X 0+Y 0/L ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) : X t ≤ M ∧ Y t ≤ L*M := by
  let Z := fun t => X t + Y t/L
  have diff s (hs : s ∈ Icc 0 T) : HasDerivAt Z (-V*(Y s/(1+δ*Y s)+(Y s)^2)) s := by
    apply ((h.2.1 s hs).add ((h.2.2 s hs).div_const L)).congr_deriv
    field_simp; ring
  have dec : AntitoneOn Z (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (diff s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (diff s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hys := (h.1 s (interior_subset hs)).2
      rw [(diff s (interior_subset hs)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hZ := (dec (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans hm
  change X t + Y t/L ≤ M at hZ
  obtain ⟨hx,hy⟩ := h.1 t ht
  constructor
  · linarith [div_nonneg hy hL.le]
  · rw [mul_comm L M,← div_le_iff₀ hL]; linarith

/-- Exact and limiting depletion equations, with arbitrary nonnegative initial
states. The bound holds for every duration. No positive substrate floor occurs. -/
theorem model_error {δ K L V T M : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hL : 0 < L)
    (hV : 0 < V) (hT : 0 ≤ T) {X Y x y : ℝ → ℝ}
    (h : Trajectory δ K L V T X Y) (h0 : Trajectory 0 K L V T x y)
    (hm : X 0+Y 0/L ≤ M) :
    |X T-x T|+(3/4)*|(Y T-y T)/L| ≤
      max (|X 0-x 0|+(3/4)*|(Y 0-y 0)/L|)
        (((7/4)*(δ*M^2/K^2)+(3/4)*V*(δ*(L*M)^2))/min (1/(4*K)) (L*V)) := by
  let u := fun t => X t-x t
  let v := fun t => (Y t-y t)/L
  let b := fun t => V*L*(Y t+y t)
  let r := fun t => X t/K-X t/(K+δ*X t)
  let w := fun t => -(r t)+V*(Y t-Y t/(1+δ*Y t))
  apply uniform_error (u := u) (v := v) (b := b) (r := r) (w := w)
    (a := 1/K) (g := L*V) hT (lt_min (by positivity) (mul_pos hL hV)) _ (min_le_right _ _)
  · intro t ht
    apply ((h.2.1 t ht).sub (h0.2.1 t ht)).congr_deriv
    dsimp [u,v,b,r]; simp only [zero_mul,add_zero]
    field_simp; ring
  · intro t ht
    apply (((h.2.2 t ht).sub (h0.2.2 t ht)).div_const L).congr_deriv
    dsimp [u,v,b,r,w]; simp only [zero_mul,add_zero,div_one]
    field_simp; ring
  · intro t ht
    exact mul_nonneg (mul_pos hV hL).le (add_nonneg (h.1 t ht).2 (h0.1 t ht).2)
  · intro t ht
    obtain ⟨hX,hY⟩ := mass_bound hδ hL hV h hm ht
    obtain ⟨xpos,ypos⟩ := h.1 t ht
    obtain ⟨_,hrpos,hrb⟩ := saturation_error hK hδ xpos
    have ⟨_,hypos,hyb⟩ := saturation_error (k := 1) (by norm_num) hδ ypos
    simp only [div_one,one_pow] at hypos hyb
    have hrb' : |r t| ≤ δ*M^2/K^2 := by
      rw [abs_of_nonneg hrpos]
      exact hrb.trans (by gcongr)
    have hyb' : |V*(Y t-Y t/(1+δ*Y t))| ≤ V*(δ*(L*M)^2) := by
      rw [abs_of_nonneg (mul_nonneg hV.le hypos)]
      apply mul_le_mul_of_nonneg_left _ hV.le
      exact hyb.trans (by gcongr)
    have hw := abs_add_le (-(r t)) (V*(Y t-Y t/(1+δ*Y t)))
    rw [abs_neg] at hw
    dsimp only [w]
    linarith
  · have hh := min_le_left (1/(4*K)) (L*V)
    calc
      _ ≤ 4*(1/(4*K)) := by gcongr
      _ = _ := by field_simp

end Depletion

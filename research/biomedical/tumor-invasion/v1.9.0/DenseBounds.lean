import Ramp
import Flux

namespace DenseMatrix
open Set Filter Real OMA.WaveSpeedProof OMA.S_arxiv_2107_11106
open scoped Topology

/-- d has log-odds κ S, so S is the exposure where the ECM coefficient equals 1/2. -/
noncomputable def density (k S : ℝ) := exp (k*S)/(1+exp (k*S))

theorem density_range (k S : ℝ) : density k S ∈ Ioo (0:ℝ) 1 := by
  unfold density
  exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩

theorem logistic_coef (k S s : ℝ) : coef k (density k S) s = 1/(1+exp (k*(S-s))) := by
  unfold coef oddsDen density
  rw [show k*(S-s)=k*S+(-k*s) by ring,exp_add]
  have h : 0 < 1+exp (k*S) := by positivity
  have g : 0 < 1+exp (k*S)*exp (-k*s) := by positivity
  generalize exp (k*S) = A at *
  generalize exp (-k*s) = B at *
  have den : 1-A/(1+A)+A/(1+A)*B = (1+A*B)/(1+A) := by
    field_simp [h.ne']; ring
  rw [den]
  field_simp [h.ne',g.ne']; ring

theorem wave_lower {k S c : ℝ} (hk : 0 < k) (hS : 0 < S)
    (wave : c ∈ waveSpeeds k (density k S)) : 1 ≤ c^2*S+2*c := by
  have hc := wave.1
  have cs := sq_pos_of_pos hc
  obtain ⟨N,F,h⟩ := exposure_flux ⟨(density_range k S).1.le,(density_range k S).2⟩ wave
  by_cases endpt : 1/c^2 ≤ S
  · have := (div_le_iff₀ cs).1 endpt
    linarith [mul_comm S (c^2)]
  let r := 1/c^2
  have lr : S ≤ r := (lt_of_not_ge endpt).le
  let P := fun t : ℝ => F t + c^2/2*(t-c^2*t^2/2)
  have dP t (ht : 0 < t) : HasDerivAt P
      (-c^2*coef k (density k S) t*(1-N t)+c^2/2*(1-c^2*t)) t := by
    apply ((h t ht).2.2.2.add (((hasDerivAt_id t).sub
      ((((hasDerivAt_id t).pow 2).const_mul (c^2)).div_const 2)).const_mul (c^2/2))).congr_deriv
    simp only [id_eq]; ring
  have sign t (ht : t ∈ Icc S r) :
      -c^2*coef k (density k S) t*(1-N t)+c^2/2*(1-c^2*t) ≤ 0 := by
    have a : 1/2 ≤ coef k (density k S) t := by
      rw [logistic_coef]
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
      have := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr ht.1))
      linarith
    have cr := (le_div_iff₀ cs).1 ht.2
    have lin := (h t (hS.trans_le ht.1)).1
    have prod := mul_le_mul a (sub_le_sub_left lin 1)
      (show 0 ≤ 1-c^2*t by linarith [mul_comm t (c^2)]) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left prod cs.le]
  have dec : AntitoneOn P (Icc S r) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc S r)
    (fun t ht => (dP t (hS.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (dP t (hS.trans_le (interior_subset ht).1)).hasDerivWithinAt)
    (fun t ht => sign t (interior_subset ht))
  have cmp := dec (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) lr
  have lo := (h r (hS.trans_le lr)).2.2.1
  have hi := (h S hS).2.1
  have val : c^2/2*(r-c^2*r^2/2)=1/4 := by dsimp [r]; field_simp; ring
  dsimp only [P] at cmp
  rw [val] at cmp
  have sq : (1-c^2*S)^2 ≤ (2*c)^2 := by nlinarith only [lo,hi,cmp]
  have hl : 0 ≤ 1-c^2*S := by
    have := (le_div_iff₀ cs).1 lr
    linarith [mul_comm S (c^2)]
  have := (sq_le_sq₀ hl (by linarith : 0 ≤ 2*c)).mp sq
  linarith

theorem minimum_lower {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    1/(x+2) ≤ minimalSpeed k (density k (x^2)) := by
  apply le_csInf (speeds_nonempty hk ⟨(density_range _ _).1.le,(density_range _ _).2⟩)
  intro c wave
  have L := wave_lower hk (sq_pos_of_pos hx) wave
  apply (div_le_iff₀ (by linarith)).2
  by_contra! small
  have hc := wave.1
  have c2 : 0 < 1-2*c := by nlinarith [mul_pos hx hc]
  have cmp := mul_self_lt_mul_self (mul_pos hx hc).le (show x*c < 1-2*c by linarith)
  have gap := mul_pos hc c2
  nlinarith only [cmp,gap,L]

end DenseMatrix

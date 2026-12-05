import JointDensity
import SparseLimit
namespace TumourInvasion
open Real Set Filter OMA.S_arxiv_2107_11106
open scoped Topology

/-- For finite positive scaled density λ, every upper tolerance above
min(λ,π²) eventually bounds the scaled speed deficit. -/
theorem critical_upper {d : ℝ → ℝ} {Λ C : ℝ}
    (hd : ∀ᶠ x in atTop, d x ∈ Ioo (0:ℝ) 1)
    (hg : Tendsto (fun x => x^2*d x) atTop (𝓝 Λ))
    (hC : min Λ (π^2) < C) :
    ∀ᶠ x : ℝ in atTop, x^2*(2-minimalSpeed (exp x) (d x)) < C := by
  have hsmall : Tendsto d atTop (𝓝 0) := by
    have hh := hg.div_atTop (tendsto_pow_atTop (show 2 ≠ 0 by decide))
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp
  rcases lt_or_ge Λ (π^2) with hΛ | hΛ
  · have hLC : Λ < C := by simpa [min_eq_left hΛ.le] using hC
    have hs : Tendsto (fun x => sqrt (1-d x)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hsmall).sqrt
    have hh : Tendsto (fun x => 2*(x^2*d x)/(1+sqrt (1-d x))) atTop (𝓝 Λ) := by
      convert (hg.const_mul 2).div (hs.const_add 1) (by norm_num) using 1
      · funext x; rfl
      · norm_num
    filter_upwards [hd,hh.eventually (eventually_lt_nhds hLC)] with x hx hbound
    have h := leading_edge_floor (exp_pos x) hx
    have z := sqrt_nonneg (1-d x)
    have z2 := sq_sqrt (sub_nonneg.mpr (le_of_lt hx.2))
    have id : x^2*(2-2*sqrt (1-d x)) = 2*(x^2*d x)/(1+sqrt (1-d x)) := by
      apply (eq_div_iff (show 1+sqrt (1-d x) ≠ 0 by positivity)).2
      nlinarith only [congrArg (fun a : ℝ => x^2*a) z2]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h 2) (sq_nonneg _)).trans_lt (id.trans_lt hbound)
  · have hπC : π^2 < C := by simpa [min_eq_right hΛ] using hC
    have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have H := tendsto_exp_atTop.eventually (log_squared_deficit half.1 half.2 hπC)
    filter_upwards [H,hd,hsmall.eventually (eventually_lt_nhds half.1)] with x hx hdx cap
    rw [log_exp] at hx
    have m := OMA.WaveSpeedProof.entire_statement.2 (exp x) (exp_pos x)
      ⟨hdx.1.le,hdx.2⟩ ⟨half.1.le,half.2⟩ cap.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left m 2) (sq_nonneg _)) hx.2
end TumourInvasion

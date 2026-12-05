import AllDensities

namespace TumourInvasion
open Real Set Filter
open scoped Topology

private noncomputable def oddsLog (x : ℝ) := log x - log (1-x)

private theorem oddsLog_strict {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (lt : x < y) : oddsLog x < oddsLog y := by
  exact sub_lt_sub (strictMonoOn_log hx.1 hy.1 lt)
    (strictMonoOn_log (sub_pos.mpr hy.2) (sub_pos.mpr hx.2) (by linarith))

private theorem oddsLog_cont {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContinuousAt oddsLog x :=
  (continuousAt_log hx.1.ne').sub
    ((continuousAt_log (sub_pos.mpr hx.2).ne').comp (continuousAt_const.sub continuousAt_id))

private theorem oddsLog_rate {k y : ℝ} {m n : ℝ → ℝ} (h : m y ∈ Ioo (0:ℝ) 1)
    (dm : HasDerivAt m (k*m y*(1-m y)*n y) y) :
    HasDerivAt (fun t => oddsLog (m t)) (k*n y) y := by
  apply ((dm.log h.1.ne').sub ((dm.const_sub 1).log (sub_pos.mpr h.2).ne')).congr_deriv
  field_simp [h.1.ne',(sub_pos.mpr h.2).ne']
  ring

/-- Two globally positive normalized shots ordered by Lemma 3.3 have
strictly ordered interior limiting ECM densities, even below speed two. -/
theorem strictly_ordered_endpoints {m₁ m₂ n₁ n₂ : ℝ → ℝ} {d₁ d₂ k : ℝ}
    (hk : 0 < k) (hd₁ : d₁ ∈ Ioo (0:ℝ) 1) (hd₂ : d₂ ∈ Ioo (0:ℝ) 1)
    (h₁ : ∀ y, m₁ y ∈ Ioo (0:ℝ) 1) (h₂ : ∀ y, m₂ y ∈ Ioo (0:ℝ) 1)
    (hm : ∀ y, m₁ y < m₂ y) (hn : ∀ y, n₁ y < n₂ y)
    (dm₁ : ∀ y, HasDerivAt m₁ (k*m₁ y*(1-m₁ y)*n₁ y) y)
    (dm₂ : ∀ y, HasDerivAt m₂ (k*m₂ y*(1-m₂ y)*n₂ y) y)
    (end₁ : Tendsto m₁ atTop (𝓝 d₁)) (end₂ : Tendsto m₂ atTop (𝓝 d₂)) : d₁ < d₂ := by
  let G := fun y => oddsLog (m₂ y) - oddsLog (m₁ y)
  have dG (y : ℝ) : HasDerivAt G (k*n₂ y-k*n₁ y) y :=
    (oddsLog_rate (h₂ y) (dm₂ y)).sub (oddsLog_rate (h₁ y) (dm₁ y))
  have mono : Monotone G := monotone_of_deriv_nonneg (fun y => (dG y).differentiableAt) (fun y => by
    rw [(dG y).deriv]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hn y).le hk.le))
  have lim : Tendsto G atTop (𝓝 (oddsLog d₂ - oddsLog d₁)) :=
    ((oddsLog_cont hd₂).tendsto.comp end₂).sub ((oddsLog_cont hd₁).tendsto.comp end₁)
  have gap := mono.ge_of_tendsto lim 0
  have start : 0 < G 0 := sub_pos.mpr (oddsLog_strict (h₁ 0) (h₂ 0) (hm 0))
  apply lt_of_le_of_ne (le_of_tendsto_of_tendsto' end₁ end₂ (fun y => (hm y).le))
  intro same
  rw [same,sub_self] at gap
  exact (not_lt_of_ge gap) start

/-- A linear-speed wave for density d is too slow to be a positive wave
ending at any smaller interior ECM density. -/
theorem exclude_smaller_endpoint {k d e : ℝ} (hk : 0 < k) (hd : d ∈ Ioo (0:ℝ) 1)
    (he : e ∈ Ioo (0:ℝ) 1) (lt : e < d) :
    2*sqrt (1-d) ∉ OMA.S_arxiv_2107_11106.waveSpeeds k e := by
  intro W
  have bound := (leading_edge_floor hk he).trans
    (csInf_le (show BddBelow (OMA.S_arxiv_2107_11106.waveSpeeds k e) from ⟨0,fun _ h => h.1.le⟩) W)
  have root := Real.sqrt_lt_sqrt (sub_pos.mpr hd.2).le (sub_lt_sub_left lt 1)
  linarith

end TumourInvasion

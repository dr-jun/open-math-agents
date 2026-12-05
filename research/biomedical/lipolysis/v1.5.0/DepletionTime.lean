import Hitting

namespace LipolysisClock
open Set Real Filter
open scoped Topology

/-- The measured fraction yet to be released as fatty acids is precisely the pool
in the passage theorem, from all three source equations. -/
theorem fatty_acid_fraction {K L V κ T : ℝ} {s q f : ℝ → ℝ} (hL : 0 < L)
    (sol : Source K L V κ T s q) (f0 : f 0 = 0)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (s t/(K+s t)+V*(q t/(1+q t))) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 1-f t/2 = pool L s q t := by
  let G := fun t => pool L s q t + f t/2
  have dg u (hu : u ∈ Icc 0 T) : HasDerivAt G 0 u := by
    apply ((pool_deriv hL sol hu).add ((df u hu).div_const 2)).congr_deriv
    ring
  have mon : MonotoneOn G (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (dg u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu; rw [(dg u (interior_subset hu)).deriv]
  have ant : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (dg u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu; rw [(dg u (interior_subset hu)).deriv]
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have val := le_antisymm (ant h0 ht ht.1) (mon h0 ht ht.1)
  change pool L s q t + f t/2 = _ at val
  have init : G 0 = 1 := by simp [G,pool,sol.start.1,sol.start.2,f0]
  rw [init] at val
  linarith

/-- Finite-κ bound on the time for the unreleased fraction to reach M/κ. -/
theorem depletion_clock {K L V κ a M T : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hk : 0 < κ) (ha : 0 < a) (hM : 0 < M)
    (err : |T-(2*(1-M/κ)-2*K*log (M/κ))| ≤
      (2*(1/(2*L)+V*(K+1))/(a*sqrt (K*V*κ)))*(1/sqrt (M/κ)-1)) :
    |T-2*K*log κ-(2-2*K*log M)| ≤
      2*M/κ+2*(1/(2*L)+V*(K+1))/(a*sqrt (K*V*M)) := by
  let D := 1/(2*L)+V*(K+1)
  have Dpos : 0 < D := by dsimp [D]; positivity
  let A := T-(2*(1-M/κ)-2*K*log (M/κ))
  have e : T-2*K*log κ-(2-2*K*log M) = A-2*M/κ := by
    dsimp [A]; rw [log_div hM.ne' hk.ne']; ring
  rw [e]
  calc
    _ ≤ |A| + |2*M/κ| := abs_sub _ _
    _ ≤ (2*D/(a*sqrt (K*V*κ)))*(1/sqrt (M/κ)-1) + 2*M/κ := by
      rw [abs_of_pos (by positivity : 0 < 2*M/κ)]; exact add_le_add err le_rfl
    _ ≤ _ := by
      have prod : sqrt (K*V*κ)*sqrt (M/κ) = sqrt (K*V*M) := by
        rw [← sqrt_mul (by positivity)]; congr 1; field_simp
      have iden : (2*D/(a*sqrt (K*V*κ)))*(1/sqrt (M/κ)) = 2*D/(a*sqrt (K*V*M)) := by
        rw [← prod]; ring
      change _ ≤ 2*M/κ + 2*D/(a*sqrt (K*V*M))
      rw [mul_sub,mul_one,iden]
      linarith [show 0 ≤ 2*D/(a*sqrt (K*V*κ)) by positivity]

/-- Fixed M, increasing transacylation: the time coefficient is 2K. -/
theorem log_clock_limit {K M C : ℝ} (hM : 0 < M) {T : ℝ → ℝ}
    (h : ∀ᶠ κ : ℝ in atTop, |T κ-2*K*log κ-(2-2*K*log M)| ≤ 2*M/κ+C) :
    Tendsto (fun κ => T κ/log κ) atTop (𝓝 (2*K)) := by
  have ext : ∀ᶠ κ : ℝ in atTop, |T κ - 2*K*log κ| ≤ (2*M+C)+|2-2*K*log M| := by
    filter_upwards [eventually_ge_atTop (1:ℝ),h] with κ hk hκ
    have h1 : 2*M/κ ≤ 2*M := div_le_self (by positivity) hk
    have tri := abs_sub_le (T κ-2*K*log κ) (2-2*K*log M) 0
    simp only [sub_zero] at tri; linarith
  let N := (2*M+C)+|2-2*K*log M|
  have hi : Tendsto (fun κ : ℝ => N/log κ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  have lo : Tendsto (fun κ : ℝ => 2*K-N/log κ) atTop (𝓝 (2*K)) := by simpa using (tendsto_const_nhds (x:=2*K)).sub hi
  have up : Tendsto (fun κ : ℝ => 2*K+N/log κ) atTop (𝓝 (2*K)) := by simpa using hi.const_add (2*K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · filter_upwards [ext,eventually_gt_atTop (1:ℝ)] with κ hκ hk
    have hn : 0 < log κ := log_pos hk
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul,div_mul_cancel₀ _ hn.ne']; linarith [(abs_le.mp hκ).1]
  · filter_upwards [ext,eventually_gt_atTop (1:ℝ)] with κ hκ hk
    have hn : 0 < log κ := log_pos hk
    apply (div_le_iff₀ hn).mpr
    rw [add_mul,div_mul_cancel₀ _ hn.ne']; linarith [(abs_le.mp hκ).2]
end LipolysisClock

import OMAStatements.S_mo_477574

/-! A fair choice between two perfect matchings. The official theorem concerns a graph on four vertices. -/
namespace CellGraphProof
open OMA.S_mo_477574 MeasureTheory ProbabilityTheory
open scoped ENNReal

private def partner (b : Bool) : Fin 4 → Fin 4 :=
  if b then ![1,0,3,2] else ![2,3,0,1]

private lemma partner_twice (b : Bool) (i : Fin 4) : partner b (partner b i) = i := by
  cases b <;> fin_cases i <;> decide

private def matching (b : Bool) : SimpleGraph (Fin 4) where
  Adj i j := partner b i = j
  symm := ⟨by intro i j h; change partner b i = j at h; subst j; exact partner_twice b i⟩
  loopless := ⟨by intro i; cases b <;> fin_cases i <;> decide⟩

private lemma matching_degree (b : Bool) (v : Fin 4) : graphDegree (matching b) v = 1 := by
  have hs : (matching b).neighborSet v = {partner b v} := by
    ext i
    exact eq_comm
  simp [graphDegree, hs]

private lemma poisson_gap : poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < 1 := by
  have he : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg]
    simpa [one_div] using (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).2 Real.exp_one_gt_two
  rw [poissonMeasure_singleton]
  norm_num only [NNReal.coe_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 1)).mpr
    (show Real.exp (-1) + 1/2 < 1 by linarith)
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num)] at h
  simpa [ENNReal.ofReal_div_of_pos] using h

private theorem solution : type_of% @OMA.S_mo_477574.main := by
  let U := PMF.uniformOfFintype Bool
  refine ⟨U.map matching, ⟨matching true, matching false, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have he := congrArg (fun g : SimpleGraph (Fin 4) => g.Adj 0 1) h
    have h1 : (matching true).Adj 0 1 := rfl
    have h2 : ¬ (matching false).Adj 0 1 := by change ¬ ((2 : Fin 4) = 1); decide
    exact h2 (he.mp h1)
  · apply (PMF.mem_support_map_iff ..).mpr
    exact ⟨true, PMF.mem_support_uniformOfFintype _, rfl⟩
  · apply (PMF.mem_support_map_iff ..).mpr
    exact ⟨false, PMF.mem_support_uniformOfFintype _, rfl⟩
  · intro v
    have hm : (U.map matching).map (graphDegree · v) = PMF.pure 1 := by
      rw [PMF.map_comp]
      have hc : (fun G => graphDegree G v) ∘ matching = Function.const Bool 1 :=
        funext (fun b => matching_degree b v)
      rw [hc, PMF.map_const]
    exact ⟨hm, by simpa [hm] using poisson_gap⟩

end CellGraphProof

/-! Independent spatial example for the CD30-positive cell graph in the source question.
Cells are independently uniform on a 100:1 rectangle and adjacent within radius one half
of the long side. Conditional on a tagged cell, its incident edges are independent.
Source: https://mathoverflow.net/questions/477574
Source study, §4.4 and Figure 3: https://doi.org/10.1093/bioinformatics/btv542
-/
namespace HodgkinRectangle
noncomputable section
open MeasureTheory Set


def chord (x z w : ℝ) : ℝ :=
  let r := Real.sqrt (1/4 - ((w-z)/100)^2)
  min 1 (x+r) - max 0 (x-r)

def hit (x z : ℝ) : ℝ := ∫ w in (0:ℝ)..1, chord x z w

/-- Conditional expectation of f(s + number of successes) in n independent trials. -/
def trials (p : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => f s
  | n+1, s => (1-p)*trials p f n s + p*trials p f n (s+1)

def degreeAverage (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ z in (0:ℝ)..1, trials (hit x z) f m 0



private noncomputable def profile (x : ℝ) := min 1 (x+1/2) - max 0 (x-1/2)

private lemma profile_cont : Continuous profile := by unfold profile; fun_prop

private lemma chord_cont : Continuous (fun v : (ℝ × ℝ) × ℝ => chord v.1.1 v.1.2 v.2) := by
  unfold chord
  fun_prop

private lemma hit_cont : Continuous (fun v : ℝ × ℝ => hit v.1 v.2) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' chord_cont 0 1

private lemma chord_bounds {x z w : ℝ} (_hx : x ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (hw : w ∈ Icc 0 1) :
    profile x - 1/500 ≤ chord x z w ∧ chord x z w ≤ profile x := by
  let r := Real.sqrt (1/4 - ((w-z)/100)^2)
  have ha : 0 ≤ (1-(w-z))*(1+(w-z)) := mul_nonneg (by linarith [hz.1,hw.2]) (by linarith [hz.2,hw.1])
  have hsq : r^2 = 1/4 - ((w-z)/100)^2 := Real.sq_sqrt (by nlinarith)
  have hr := Real.sqrt_nonneg (1/4 - ((w-z)/100)^2)
  change 0 ≤ r at hr
  have hl : 499/1000 ≤ r := by nlinarith
  have hu : r ≤ 1/2 := by nlinarith [sq_nonneg ((w-z)/100)]
  change _ ≤ min 1 (x+r) - max 0 (x-r) ∧ _ ≤ _
  unfold profile
  constructor
  · have h₁ : min 1 (x+1/2) - 1/1000 ≤ min 1 (x+r) := by
      apply le_min <;> linarith [min_le_left (1:ℝ) (x+1/2),min_le_right (1:ℝ) (x+1/2)]
    have h₂ : max 0 (x-r) ≤ max 0 (x-1/2) + 1/1000 := by
      apply max_le <;> linarith [le_max_left (0:ℝ) (x-1/2),le_max_right (0:ℝ) (x-1/2)]
    linarith
  · exact sub_le_sub (min_le_min_left _ (by linarith)) (max_le_max_left _ (by linarith))

private lemma profile_left {x : ℝ} (h : x ∈ Icc 0 (1/2)) : profile x = x+1/2 := by
  unfold profile
  rw [min_eq_right (by linarith [h.2]),max_eq_left (by linarith [h.2]),sub_zero]

private lemma profile_right {x : ℝ} (h : x ∈ Icc (1/2) 1) : profile x = 3/2-x := by
  unfold profile
  rw [min_eq_left (by linarith [h.1]),max_eq_right (by linarith [h.1])]
  ring

private lemma bounds {x z : ℝ} (hx : x ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    0 ≤ hit x z ∧ hit x z ≤ profile x ∧ profile x ^ 2 - 1/250 ≤ hit x z ^ 2 := by
  have hc : Continuous (chord x z) := chord_cont.comp (f := fun w => ((x,z),w)) (by fun_prop)
  have hL := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) zero_le_one
    (f:=fun _ => profile x - 1/500) (g:=chord x z) (continuous_const.intervalIntegrable ..)
    (hc.intervalIntegrable ..) (fun w hw => (chord_bounds hx hz hw).1)
  have hU := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) zero_le_one
    (f:=chord x z) (g:=fun _ => profile x) (hc.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) (fun w hw => (chord_bounds hx hz hw).2)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hL hU
  change profile x - 1/500 ≤ hit x z at hL
  change hit x z ≤ profile x at hU
  have hp : 1/2 ≤ profile x ∧ profile x ≤ 1 := by
    rcases le_total x (1/2) with h|h
    · rw [profile_left ⟨hx.1,h⟩]; constructor <;> linarith [hx.1]
    · rw [profile_right ⟨h,hx.2⟩]; constructor <;> linarith [hx.2]
  refine ⟨by linarith [hp.1],hU,?_⟩
  nlinarith [mul_nonneg (show 0 ≤ hit x z - (profile x-1/500) by linarith)
    (show 0 ≤ hit x z + (profile x-1/500) by linarith [hp.1]), hp.2]

private lemma profile_integrals :
    (∫ x in (0:ℝ)..1, profile x) = 3/4 ∧ (∫ x in (0:ℝ)..1, profile x^2) = 7/12 := by
  have hl : ∀ x ∈ uIcc (0:ℝ) (1/2), profile x = x+1/2 := by
    rw [uIcc_of_le (by norm_num)]; exact fun _ => profile_left
  have hr : ∀ x ∈ uIcc (1/2:ℝ) 1, profile x = 3/2-x := by
    rw [uIcc_of_le (by norm_num)]; exact fun _ => profile_right
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b:=1/2)
      (profile_cont.intervalIntegrable ..) (profile_cont.intervalIntegrable ..),
      intervalIntegral.integral_congr hl,intervalIntegral.integral_congr hr]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_sub] <;> norm_num [integral_id]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (f:=fun x => profile x^2) (b:=1/2)
      ((profile_cont.pow 2).intervalIntegrable ..) ((profile_cont.pow 2).intervalIntegrable ..)]
    have ha : ∀ x ∈ uIcc (0:ℝ) (1/2), profile x^2 = x^2+x+1/4 := by
      intro x hx; rw [hl x hx]; ring
    have hb : ∀ x ∈ uIcc (1/2:ℝ) 1, profile x^2 = x^2-3*x+9/4 := by
      intro x hx; rw [hr x hx]; ring
    rw [intervalIntegral.integral_congr ha,intervalIntegral.integral_congr hb]
    rw [intervalIntegral.integral_add (f:=fun x:ℝ => x^2+x) (g:=fun _ => 1/4),
      intervalIntegral.integral_add (f:=fun x:ℝ => x^2) (g:=fun x => x),
      intervalIntegral.integral_add (f:=fun x:ℝ => x^2-3*x) (g:=fun _ => 9/4),
      intervalIntegral.integral_sub (f:=fun x:ℝ => x^2) (g:=fun x => 3*x)] <;>
      first | (apply Continuous.intervalIntegrable; fun_prop)
            | (rw [intervalIntegral.integral_const_mul (3:ℝ) (fun x : ℝ => x)]; norm_num [integral_pow,integral_id])

private lemma first_moment (p : ℝ) (m : ℕ) (s : ℝ) :
    trials p id m s = s + m*p := by
  induction m generalizing s with
  | zero => simp [trials]
  | succ m ih => simp only [trials,ih,Nat.cast_succ]; ring

private lemma second_moment (p : ℝ) (m : ℕ) (s : ℝ) :
    trials p (fun d => d^2) m s =
      s^2 + (2*s+1)*(m:ℝ)*p + m*(m-1:ℝ)*p^2 := by
  induction m generalizing s with
  | zero => simp [trials]
  | succ m ih => simp only [trials,ih,Nat.cast_succ]; ring

private noncomputable def areaAvg (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ z in (0:ℝ)..1, f (x,z)

private lemma inner_cont {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ z in (0:ℝ)..1, f (x,z)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun x z => f (x,z)) hf 0 1

private lemma slice_cont {f : ℝ × ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Continuous (fun z => f (x,z)) := hf.comp (by fun_prop : Continuous (fun z : ℝ => (x,z)))

private lemma avg_mono {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, f (x,z) ≤ g (x,z)) :
    areaAvg f ≤ areaAvg g := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((inner_cont hf).intervalIntegrable ..) ((inner_cont hg).intervalIntegrable ..)
  intro x hx
  exact intervalIntegral.integral_mono_on zero_le_one ((slice_cont hf x).intervalIntegrable ..)
    ((slice_cont hg x).intervalIntegrable ..) (h x hx)

private lemma avg_mul (a : ℝ) (f : ℝ × ℝ → ℝ) :
    areaAvg (fun v => a*f v) = a*areaAvg f := by
  simp only [areaAvg,intervalIntegral.integral_const_mul]

private lemma avg_add {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    areaAvg (fun v => f v + g v) = areaAvg f + areaAvg g := by
  unfold areaAvg
  simp only [intervalIntegral.integral_add ((slice_cont hf _).intervalIntegrable ..)
    ((slice_cont hg _).intervalIntegrable ..),intervalIntegral.integral_add
    ((inner_cont hf).intervalIntegrable ..) ((inner_cont hg).intervalIntegrable ..)]

private lemma avg_horizontal (f : ℝ → ℝ) :
    areaAvg (fun v => f v.1) = ∫ x in (0:ℝ)..1, f x := by
  simp [areaAvg]

private lemma disk_section {x z y w : ℝ} (hz : z ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hw : w ∈ Icc 0 1) :
    let r := Real.sqrt (1/4 - ((w-z)/100)^2)
    (y-x)^2 + ((w-z)/100)^2 ≤ 1/4 ↔ max 0 (x-r) ≤ y ∧ y ≤ min 1 (x+r) := by
  let r := Real.sqrt (1/4 - ((w-z)/100)^2)
  have ha : 0 ≤ (1-(w-z))*(1+(w-z)) := mul_nonneg (by linarith [hz.1,hw.2]) (by linarith [hz.2,hw.1])
  have hsq : r^2 = 1/4 - ((w-z)/100)^2 := Real.sq_sqrt (by nlinarith)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  change _ ↔ max 0 (x-r) ≤ y ∧ y ≤ min 1 (x+r)
  rw [max_le_iff,le_min_iff]
  constructor
  · intro h
    have hd : (y-x)^2 ≤ r^2 := by linarith
    have habs : |y-x| ≤ r := (sq_le_sq.mp hd).trans_eq (abs_of_nonneg hr)
    obtain ⟨hl,hu⟩ := abs_le.mp habs
    exact ⟨⟨hy.1,by linarith⟩,hy.2,by linarith⟩
  · rintro ⟨⟨_,hl⟩,_,hu⟩
    nlinarith [mul_nonneg (show 0 ≤ r-(y-x) by linarith) (show 0 ≤ r+(y-x) by linarith)]

/-- Uniform independent cell positions can give an overdispersed degree. -/
theorem degree_overdispersion :
    (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
     ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
       let r := Real.sqrt (1/4 - ((w-z)/100)^2)
       (y-x)^2 + ((w-z)/100)^2 ≤ 1/4 ↔ max 0 (x-r) ≤ y ∧ y ≤ min 1 (x+r)) ∧
    ∀ m : ℕ, 100 ≤ m →
    let mean := degreeAverage m id
    let variance := degreeAverage m (fun d => d^2) - mean^2
    mean ≤ 3*(m:ℝ)/4 ∧ mean + (m:ℝ) < variance := by
  refine ⟨fun _ _ _ hz _ hy _ hw => disk_section hz hy hw, ?_⟩
  intro m hm
  let p : ℝ × ℝ → ℝ := fun v => hit v.1 v.2
  let q : ℝ × ℝ → ℝ := fun v => profile v.1
  have hp : Continuous p := hit_cont
  have hq : Continuous q := profile_cont.comp continuous_fst
  have hmR : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  have hA0 : 0 ≤ areaAvg p := by
    have h := avg_mono (f:=fun _ => 0) (g:=p) continuous_const hp
      (fun x hx z hz => (bounds hx hz).1)
    simpa [areaAvg] using h
  have hA : areaAvg p ≤ 3/4 := by
    have h := avg_mono hp hq (fun x hx z hz => (bounds hx hz).2.1)
    rwa [show areaAvg q = 3/4 by
      exact (avg_horizontal profile).trans profile_integrals.1] at h
  have hB : 7/12-1/250 ≤ areaAvg (fun v => p v^2) := by
    have h := avg_mono (f:=fun v => q v^2-1/250) (g:=fun v => p v^2)
      ((hq.pow 2).sub continuous_const) (hp.pow 2)
      (fun x hx z hz => (bounds hx hz).2.2)
    have step : areaAvg (fun v => q v^2-1/250) = 7/12-1/250 := by
      rw [show areaAvg (fun v => q v^2-1/250) =
          (∫ x in (0:ℝ)..1, profile x^2-1/250) from
            avg_horizontal (fun x => profile x^2-1/250),
        intervalIntegral.integral_sub (f:=fun x => profile x^2) (g:=fun _ => 1/250) ((profile_cont.pow 2).intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..),profile_integrals.2]
      norm_num
    rwa [step] at h
  have h1 : degreeAverage m id = m*areaAvg p := by
    simp only [degreeAverage,first_moment,zero_add]
    exact avg_mul (m:ℝ) p
  have h2 : degreeAverage m (fun d => d^2) =
      m*areaAvg p + ((m:ℝ)*(m-1))*areaAvg (fun v => p v^2) := by
    simp only [degreeAverage,second_moment,zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_add,one_mul]
    change areaAvg (fun v => (m:ℝ)*p v + (m*(m-1))*(p v)^2) = _
    rw [avg_add (f:=fun v => (m:ℝ)*p v) (g:=fun v => ((m:ℝ)*(m-1))*p v^2) (continuous_const.mul hp) (continuous_const.mul (hp.pow 2)),
      avg_mul,avg_mul (m*(m-1):ℝ) (fun v => p v^2)]
  dsimp only
  rw [h1,h2]
  have hM := mul_le_mul_of_nonneg_left hA hm0
  have hM0 := mul_nonneg hm0 hA0
  have hQ := mul_self_le_mul_self hM0 hM
  have hC := mul_le_mul_of_nonneg_left hB (mul_nonneg hm0 (sub_nonneg.mpr (by linarith : 1 ≤ (m:ℝ))))
  constructor
  · linarith
  · nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hmR)]

end
end HodgkinRectangle

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := CellGraphProof.solution

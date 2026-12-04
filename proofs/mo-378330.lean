import OMAStatements.S_mo_378330

open MeasureTheory Set OMA.S_mo_378330
namespace BudgetCertificate
noncomputable section

private lemma avg_add (f g : Policy) : avg (f+g) = avg f + avg g :=
  intervalIntegral.integral_add (f.continuous.intervalIntegrable 0 1) (g.continuous.intervalIntegrable 0 1)
private lemma avg_sub (f g : Policy) : avg (f-g) = avg f - avg g :=
  intervalIntegral.integral_sub (f.continuous.intervalIntegrable 0 1) (g.continuous.intervalIntegrable 0 1)
private lemma avg_smul (a : ℝ) (f : Policy) : avg (a • f) = a * avg f :=
  intervalIntegral.integral_const_mul a _
private lemma avg_one : avg 1 = 1 := by simp [avg]
private lemma avg_mono {f g : Policy} (h : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) :
    avg f ≤ avg g := intervalIntegral.integral_mono_on (by norm_num)
      (f.continuous.intervalIntegrable 0 1) (g.continuous.intervalIntegrable 0 1) h

private lemma polynomial_integral (f F : ℝ → ℝ) (hf : Continuous f)
    (hF : ∀ t, HasDerivAt F (f t) t) :
    (∫ t in (0:ℝ)..1, f t) = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hf.intervalIntegrable 0 1)

private lemma moments : avg weight = 1/2 ∧ avg (weight*weight) = 1/3 ∧
    avg shape = 1/2 ∧ avg (weight*shape) = 7/20 := by
  unfold avg
  change (∫ t in (0:ℝ)..1, 1-t) = _ ∧ (∫ t in (0:ℝ)..1, (1-t)*(1-t)) = _ ∧
    (∫ t in (0:ℝ)..1, 1-3*t^2+2*t^3) = _ ∧
    (∫ t in (0:ℝ)..1, (1-t)*(1-3*t^2+2*t^3)) = _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [polynomial_integral _ (fun t => t-t^2/2) (by fun_prop) (by intro t; convert! ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)) using 1; simp only [id_eq]; ring)]
    norm_num
  · rw [polynomial_integral _ (fun t => t-t^2+t^3/3) (by fun_prop) (by intro t; convert! (((hasDerivAt_id t).sub ((hasDerivAt_id t).pow 2)).add (((hasDerivAt_id t).pow 3).div_const 3)) using 1; simp only [id_eq]; ring)]
    norm_num
  · rw [polynomial_integral _ (fun t => t-t^3+t^4/2) (by fun_prop) (by intro t; convert! (((hasDerivAt_id t).sub ((hasDerivAt_id t).pow 3)).add (((hasDerivAt_id t).pow 4).div_const 2)) using 1; simp only [id_eq]; ring)]
    norm_num
  · rw [polynomial_integral _ (fun t => t-t^2/2-t^3+5*t^4/4-2*t^5/5) (by fun_prop) (by intro t; convert! (((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).sub ((hasDerivAt_id t).pow 3)).add ((((hasDerivAt_id t).pow 4).const_mul 5).div_const 4)).sub ((((hasDerivAt_id t).pow 5).const_mul 2).div_const 5)) using 1; simp only [id_eq]; ring)]
    norm_num

lemma weight_box : unitBox weight := by
  intro t h
  change 0 ≤ 1-t ∧ 1-t ≤ 1
  constructor <;> linarith [h.1,h.2]
lemma shape_box : unitBox shape := by
  intro t h
  change 0 ≤ 1-3*t^2+2*t^3 ∧ 1-3*t^2+2*t^3 ≤ 1
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ 1+2*t by linarith [h.1])]
  · nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3-2*t by linarith [h.2])]

/-- State dynamics can perturb the linear cost by at most k, up to a common constant. -/
def approximates (J : Policy → ℝ) (k : ℝ) : Prop :=
  ∀ u, unitBox u → -avg (weight*u)-k ≤ J u ∧ J u ≤ -avg (weight*u)

private lemma front_props {C : ℝ} (lo : 499/1000 ≤ C) (hi : C ≤ 501/1000) :
    unitBox (front C) ∧ avg (front C) = C ∧ 349/1000 ≤ avg (weight * front C) := by
  obtain ⟨hw, _, hs, hws⟩ := moments
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := shape_box t ht
    change 0 ≤ 998/1000 * shape t + (C-499/1000)*1 ∧ 998/1000 * shape t + (C-499/1000)*1 ≤ 1
    constructor <;> linarith
  · rw [front, avg_add, avg_smul, avg_smul, hs, avg_one]; ring
  · have h : weight * front C =
        (998/1000:ℝ) • (weight*shape) + (C-499/1000) • weight := by
      ext t
      change _ * (998/1000 * _ + (C-499/1000)*1) = 998/1000 * (_*_) + (C-499/1000)*_
      ring
    rw [h, avg_add, avg_smul, avg_smul, hws, hw]
    linarith

/-- Every policy doing at least as well as the ramp for the penalized objective
admits an explicitly given policy of the same budget improving the state cost. -/
theorem same_budget_improvement (J : Policy → ℝ) (k : ℝ) (hk : k ≤ 1/100000000)
    (hJ : approximates J k) (u : Policy) (hu : unitBox u)
    (hpen : J u + avg (u*u)/2 ≤ J weight + avg (weight*weight)/2) :
    unitBox (front (avg u)) ∧ avg (front (avg u)) = avg u ∧
      J (front (avg u)) + 1/100 < J u := by
  obtain ⟨hw,hww,_,_⟩ := moments
  have ju := hJ u hu
  have jw := hJ weight weight_box
  let d := u-weight
  have expand : d*d = (u*u-weight*u) - (weight*u-weight*weight) := by dsimp [d]; ring
  have small : avg (d*d) ≤ 2*k := by
    rw [expand, avg_sub, avg_sub, avg_sub]; linarith [ju.1,jw.2]
  let major : Policy := (500:ℝ) • (d*d) + (1/2000:ℝ) • (1:Policy)
  have mj : avg major ≤ 1/1000 := by
    dsimp only [major]; rw [avg_add,avg_smul,avg_smul,avg_one]; linarith
  have dev (t : ℝ) : |d t| ≤ major t := by
    change |d t| ≤ 500*(d t*d t)+(1/2000)*1
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (d t-1/1000),sq_nonneg (d t+1/1000)]
  have upper := avg_mono (f := u-weight) (g := major) (fun t _ => (le_abs_self (d t)).trans (dev t))
  have lower := avg_mono (f := weight-u) (g := major) (by
    intro t _; have h := (neg_abs_le (d t)); have g := dev t
    change weight t - u t ≤ major t
    change -|d t| ≤ u t-weight t at h
    linarith)
  have weighted := avg_mono (f := weight*u-weight*weight) (g := major) (by
    intro t ht
    have h := weight_box t ht
    have hi := mul_le_mul_of_nonneg_left (le_abs_self (d t)) h.1
    have hj := mul_le_mul_of_nonneg_right h.2 (abs_nonneg (d t))
    have hd : d t = u t - weight t := rfl
    change weight t*u t - weight t*weight t ≤ major t
    nlinarith [dev t])
  rw [avg_sub,hw] at upper lower
  rw [avg_sub,hww] at weighted
  obtain ⟨fc, fm, fw⟩ := front_props (C := avg u) (by linarith) (by linarith)
  exact ⟨fc,fm,by linarith [(hJ _ fc).2, ju.1]⟩

private lemma removed_bound {k : ℝ} {u S I : Policy} (hk : 0 ≤ k)
    (h : trajectory k u S I) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ 1-(S t+I t) ∧ 1-(S t+I t) ≤ k := by
  obtain ⟨s0,i0,pos,de⟩ := h
  have hm : MonotoneOn (fun z => S z + I z + k*z) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => k*(1-I z)) (convex_Icc _ _) (by fun_prop)
    · intro z hz
      rw [interior_Icc] at hz
      obtain ⟨hs,hi⟩ := de z hz
      have der := (hs.add hi).add ((hasDerivAt_id z).const_mul k)
      exact (der.congr_deriv (by ring)).hasDerivWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      obtain ⟨sp,_,tot⟩ := pos z ⟨hz.1.le,hz.2.le⟩
      exact mul_nonneg hk (by linarith)
  have z := hm (show (0:ℝ) ∈ Icc 0 1 by norm_num) ht ht.1
  dsimp at z
  rw [s0,i0] at z
  constructor
  · linarith [(pos t ht).2.2]
  · nlinarith [mul_le_mul_of_nonneg_left ht.2 hk]

private def drift (k : ℝ) (u S I : Policy) : Policy :=
  (1-u)*(S+I) - k • (1:Policy)

private lemma cost_identity {k : ℝ} {u S I : Policy} (h : trajectory k u S I) :
    stateCost S I = avg (weight*drift k u S I) := by
  obtain ⟨s0,i0,pos,de⟩ := h
  let q := fun t => Real.log (I t) - Real.log (S t)
  have qc : ContinuousOn q (Icc (0:ℝ) 1) :=
    (I.continuous.continuousOn.log (fun x hx => (pos x hx).2.1.ne')).sub
      (S.continuous.continuousOn.log (fun x hx => (pos x hx).1.ne'))
  have qd {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt q (drift k u S I t) t := by
    obtain ⟨hs,hi⟩ := de t ht
    obtain ⟨sp,ip,_⟩ := pos t ⟨ht.1.le,ht.2.le⟩
    apply ((hi.log ip.ne').sub (hs.log sp.ne')).congr_deriv
    change _ / I t - _ / S t = (1-u t)*(S t+I t)-k*1
    field_simp
    ring
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (u := (weight:ℝ → ℝ)) (u' := fun _ => (-1:ℝ))
    (v := q) (v' := (drift k u S I : ℝ → ℝ))
    weight.continuous.continuousOn (by simpa using qc)
    (fun x _ => by exact (hasDerivAt_id x).const_sub (1:ℝ))
    (fun x hx => qd (by simpa using hx))
    (by exact continuous_const.intervalIntegrable 0 1)
    ((drift k u S I).continuous.intervalIntegrable 0 1)
  change (∫ t in (0:ℝ)..1, q t) = _
  change _ = ∫ t in (0:ℝ)..1, weight t * drift k u S I t
  rw [ip, intervalIntegral.integral_const_mul]
  simp [weight,q,i0,s0]

private lemma cost_envelope {k : ℝ} {u S I : Policy} (hk : 0 ≤ k) (hu : unitBox u)
    (tr : trajectory k u S I) :
    let J := stateCost S I - (1-k)/2;
    -avg (weight*u)-k ≤ J ∧ J ≤ -avg (weight*u) := by
  let ref : Policy := (1-k) • weight - weight*u
  have r : avg ref = (1-k)/2 - avg (weight*u) := by
    dsimp only [ref]; rw [avg_sub,avg_smul,moments.1]; ring
  have lhs : avg (ref-k • (1:Policy)) ≤ avg (weight*drift k u S I) := by
    apply avg_mono
    intro t ht
    have ww := weight_box t ht
    have uu := hu t ht
    obtain ⟨r0,rk⟩ := removed_bound hk tr ht
    have d1 := mul_le_mul_of_nonneg_right (show weight t*(1-u t) ≤ 1 by
      nlinarith [mul_nonneg ww.1 uu.1]) r0
    change (1-k)*weight t-weight t*u t-k*1 ≤ weight t*((1-u t)*(S t+I t)-k*1)
    nlinarith
  have rhs : avg (weight*drift k u S I) ≤ avg ref := by
    apply avg_mono
    intro t ht
    have ww := weight_box t ht
    have uu := hu t ht
    obtain ⟨r0,_⟩ := removed_bound hk tr ht
    have d1 := mul_nonneg (mul_nonneg ww.1 (sub_nonneg.mpr uu.2)) r0
    change weight t*((1-u t)*(S t+I t)-k*1) ≤ (1-k)*weight t-weight t*u t
    nlinarith
  rw [avg_sub,avg_smul,avg_one,r] at lhs
  rw [r] at rhs
  dsimp only
  rw [cost_identity tr]
  constructor <;> linarith

/-- Formulate the cost through the actual SIR trajectories for each policy.
Any control meeting the penalized benchmark loses at a fixed, matched budget. -/
theorem sir_matched_budget {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100000000)
    (S I : Policy → Policy) (sol : ∀ p, unitBox p → trajectory k p (S p) (I p))
    (u : Policy) (hu : unitBox u)
    (competitive : stateCost (S u) (I u) + avg (u*u)/2 ≤
      stateCost (S weight) (I weight) + avg (weight*weight)/2) :
    let v := front (avg u)
    unitBox v ∧ avg v = avg u ∧ stateCost (S v) (I v) + 1/100 < stateCost (S u) (I u) := by
  let J := fun p => stateCost (S p) (I p) - (1-k)/2
  have approx : approximates J k := fun p hp => cost_envelope hk.le hp (sol p hp)
  obtain ⟨hv,hm,hj⟩ := same_budget_improvement J k hk' approx u hu (by dsimp [J]; linarith)
  exact ⟨hv,hm,by dsimp [J] at hj; linarith⟩

private lemma menu_result {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100000000)
    (S I : Policy → Policy) (sol : ∀ p, unitBox p → trajectory k p (S p) (I p)) :
    let v := front (1/2)
    avg (0:Policy) = 0 ∧ avg weight = 1/2 ∧ avg v = 1/2 ∧
    unitBox (0:Policy) ∧ unitBox weight ∧ unitBox v ∧
    penalized S I weight < penalized S I 0 ∧ penalized S I weight < penalized S I v ∧
    stateCost (S v) (I v) + 1/100 < stateCost (S weight) (I weight) := by
  obtain ⟨hw,hww,_,_⟩ := moments
  have zbox : unitBox (0:Policy) := by intro t ht; exact ⟨le_rfl,zero_le_one⟩
  have az : avg (0:Policy) = 0 := by simp [avg]
  obtain ⟨hv,hb,_⟩ := front_props (C := 1/2) (by norm_num) (by norm_num)
  have wz := cost_envelope hk.le weight_box (sol weight weight_box)
  have zz := cost_envelope hk.le zbox (sol 0 zbox)
  dsimp only at wz zz
  simp only [mul_zero,az] at zz
  have hz : penalized S I weight < penalized S I 0 := by
    simp only [penalized,zero_mul,az,hww]
    linarith [wz.2, zz.1]
  have imp := (sir_matched_budget hk hk' S I sol weight weight_box le_rfl).2.2
  rw [hw] at imp
  have hvp : penalized S I weight < penalized S I (front (1/2)) := by
    by_contra! le
    have impossible := (sir_matched_budget hk hk' S I sol (front (1/2)) hv le).2.2
    rw [hb] at impossible
    linarith
  exact ⟨az,hw,hb,zbox,weight_box,hv,hz,hvp,imp⟩

/-- Integral-form budget accumulator for arbitrary interval-integrable controls. -/
private lemma budget_exact (a b C : ℝ) (hab : a ≤ b) (u : ℝ → ℝ)
    (hu : IntervalIntegrable u volume a b) :
    (∫ t in a..b, u t) = C ↔ ∃ z : ℝ → ℝ, z a = 0 ∧ z b = C ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → z t - z s = ∫ x in s..t, u x := by
  constructor
  · intro h
    refine ⟨fun t => ∫ x in a..t, u x, by simp, h, ?_⟩
    intro s hs t ht hst
    have h₁ : IntervalIntegrable u volume a s := hu.mono_set (by
      rw [uIcc_of_le hs.1,uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hs.2)
    have h₂ : IntervalIntegrable u volume s t := hu.mono_set (by
      rw [uIcc_of_le hst,uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
    linarith [intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  · rintro ⟨z,za,zb,h⟩
    simpa [za,zb] using (h a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab).symm

private def capped (x : ℝ) := Real.exp (min x 0)

private lemma capLip : LipschitzWith 1 capped := by
  have he : LipschitzOnWith 1 Real.exp (Iic 0) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiableAt_exp)
      (fun x hx => by
        change |deriv Real.exp x| ≤ (1:ℝ)
        rw [Real.deriv_exp,abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_one_iff.mpr hx) (convex_Iic _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := he.dist_le_mul (min x 0) (show min x 0 ∈ Iic (0:ℝ) from min_le_right x 0)
      (min y 0) (show min y 0 ∈ Iic (0:ℝ) from min_le_right y 0)
  have m := abs_min_sub_min_le_max x 0 y 0
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h ⊢
  change |Real.exp (min x 0)-Real.exp (min y 0)| ≤ |x-y|
  exact h.trans (by simpa using m)

private lemma sigmoidLip : LipschitzWith 1 Real.sigmoid :=
  lipschitzWith_of_nnnorm_deriv_le differentiable_sigmoid (fun x => by
    change |deriv Real.sigmoid x| ≤ (1:ℝ)
    rw [Real.deriv_sigmoid]
    have lo := Real.sigmoid_nonneg x
    have hi := Real.sigmoid_le_one x
    rw [abs_of_nonneg (mul_nonneg lo (sub_nonneg.mpr hi))]
    nlinarith [sq_nonneg (Real.sigmoid x)])

/-- Coordinates are log(I/S) and log(S+I). -/
private def field (k : ℝ) (u : Policy) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((1-u t)*capped x.2-k, -k * Real.sigmoid x.1)

private lemma field_picard {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) {u : Policy}
    (hu : unitBox u) :
    IsPicardLindelof (field k u) (⟨0,by norm_num⟩ : Icc (0:ℝ) 1) (0,0) 2 0 2 1 := by
  constructor
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    obtain ⟨u0,u1⟩ := hu t ht
    have hc := capLip.dist_le_mul x.2 y.2
    have hs := sigmoidLip.dist_le_mul x.1 y.1
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hc hs
    simp only [field,Prod.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,max_le_iff]
    constructor
    · rw [show (1-u t)*capped x.2-k-((1-u t)*capped y.2-k) =
          (1-u t)*(capped x.2-capped y.2) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr u1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hc.trans (le_max_right _ _))
    · rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg hk]
      exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans (hs.trans (le_max_left _ _))
  · intro x _
    unfold field
    fun_prop
  · intro t ht x _
    obtain ⟨u0,u1⟩ := hu t ht
    have c0 : 0 ≤ capped x.2 := (Real.exp_pos _).le
    have c1 : capped x.2 ≤ 1 := Real.exp_le_one_iff.mpr (min_le_right _ _)
    have ss := Real.sigmoid_nonneg x.1
    have ss1 := Real.sigmoid_le_one x.1
    change max (abs ((1-u t)*capped x.2-k)) (abs (-k*Real.sigmoid x.1)) ≤ (2:ℝ)
    rw [max_le_iff,abs_le,abs_le]
    constructor <;> constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr u1) c0, mul_nonneg u0 c0,
                 mul_le_of_le_one_right hk ss1, mul_nonneg hk ss]
  · change (2:ℝ)*max (1-0) (0-0) ≤ 2-0
    norm_num

private lemma exists_trajectory {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) {u : Policy}
    (hu : unitBox u) : ∃ S I, trajectory k u S I := by
  obtain ⟨a, a0, da⟩ := (field_picard hk hk1 hu).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let D := Icc (0:ℝ) 1
  have ca : ContinuousOn a D := fun t ht => (da t ht).continuousWithinAt
  let b : ℝ → ℝ × ℝ := Set.IccExtend (zero_le_one : (0:ℝ) ≤ 1) (D.domRestrict a)
  have cb : Continuous b := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp ca)
  have ba (t : ℝ) (ht : t ∈ D) : b t = a t := by simp [b,Set.IccExtend,Set.projIcc_of_mem _ ht,D,Set.domRestrict]
  have bz : b 0 = (0,0) := (ba 0 (by norm_num [D])).trans a0
  have db (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt b (field k u t (b t)) t := by
    have dht : t ∈ D := ⟨ht.1.le,ht.2.le⟩
    rw [ba t dht]
    exact ((da t dht).congr_of_mem (fun y hy => ba y hy) dht).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  let x : Policy := ⟨fun t => (b t).1,cb.fst⟩
  let z : Policy := ⟨fun t => (b t).2,cb.snd⟩
  have dx (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt x ((1-u t)*capped (z t)-k) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (db t ht)
  have dz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt z (-k*Real.sigmoid (x t)) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (db t ht)
  have z0 : z 0 = 0 := congrArg Prod.snd bz
  have x0 : x 0 = 0 := congrArg Prod.fst bz
  have zm : AntitoneOn z D := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -k*Real.sigmoid (x t))
        (convex_Icc _ _) z.continuous.continuousOn
    · intro t ht
      exact (dz t (by simpa [D,interior_Icc] using ht)).hasDerivWithinAt
    · intro t _
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (Real.sigmoid_nonneg _)
  have zle (t : ℝ) (ht : t ∈ D) : z t ≤ 0 := by
    simpa only [z0] using zm (show 0 ∈ D by norm_num [D]) ht ht.1
  let f : Policy := ⟨fun t => Real.sigmoid (x t), continuous_sigmoid.comp x.continuous⟩
  let N : Policy := ⟨fun t => Real.exp (z t),Real.continuous_exp.comp z.continuous⟩
  have f0 : f 0 = 1/2 := by change Real.sigmoid (x 0) = _; rw [x0,Real.sigmoid_zero]; norm_num
  have N0 : N 0 = 1 := by change Real.exp (z 0) = _; rw [z0,Real.exp_zero]
  refine ⟨N*(1-f),N*f,?_,?_,?_,?_⟩
  · change N 0*(1-f 0) = _; rw [N0,f0]; norm_num
  · change N 0*f 0 = _; rw [N0,f0,one_mul]
  · intro t ht
    have ep : 0 < N t := Real.exp_pos _
    have e1 : N t ≤ 1 := Real.exp_le_one_iff.mpr (zle t ht)
    have fl : 0 < f t := Real.sigmoid_pos _
    have fh : f t < 1 := Real.sigmoid_lt_one _
    change 0 < N t*(1-f t) ∧ 0 < N t*f t ∧ N t*(1-f t)+N t*f t ≤ 1
    exact ⟨mul_pos ep (sub_pos.mpr fh),mul_pos ep fl,by linarith only [e1,show N t*(1-f t)+N t*f t = N t by ring]⟩
  · intro t ht
    have cp : capped (z t) = N t := by
      change Real.exp (min (z t) 0) = Real.exp (z t)
      rw [min_eq_left (zle t ⟨ht.1.le,ht.2.le⟩)]
    have x' := dx t ht
    rw [cp] at x'
    have f' : HasDerivAt f (f t*(1-f t)*((1-u t)*N t-k)) t :=
      (Real.hasDerivAt_sigmoid (x t)).comp t x'
    have N' : HasDerivAt N (N t*(-k*f t)) t := (dz t ht).exp
    constructor
    · apply (N'.mul (f'.const_sub 1)).congr_deriv
      change _ = -(1-u t)*(N t*(1-f t))*(N t*f t)
      ring
    · apply (N'.mul f').congr_deriv
      change _ = (1-u t)*(N t*(1-f t))*(N t*f t)-k*(N t*f t)
      ring

end
end BudgetCertificate

open BudgetCertificate
theorem OMA.solution : type_of% @OMA.S_mo_378330.main := by
  refine ⟨budget_exact, ?_⟩
  intro k hk hk'
  constructor
  · classical
    have E (u : Policy) : ∃ S I : Policy, unitBox u → trajectory k u S I := by
      by_cases h : unitBox u
      · obtain ⟨S,I,t⟩ := exists_trajectory hk.le (by linarith) h
        exact ⟨S,I,fun _ => t⟩
      · exact ⟨0,0,fun hu => (h hu).elim⟩
    choose S I h using E
    exact ⟨S,I,h⟩
  · intro S I h
    exact ⟨menu_result hk hk' S I h, fun u hu hp => sir_matched_budget hk hk' S I h u hu hp⟩

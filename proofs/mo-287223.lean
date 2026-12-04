import OMAStatements.S_mo_287223

noncomputable section
namespace OMA.S_mo_287223

-- The signed coordinate increments are -a on the left and b on the right.
-- This is the second-order Taylor formula with a third-order remainder bound.
def axisTaylor (R h : ℝ) (v : Site → ℝ) (p : Site) (axis : Bool) (first second M : ℝ) : Prop :=
  let L := arms R h p axis false
  let H := arms R h p axis true
  |v L.node - (v p - L.dist*first + L.dist^2*second/2)| ≤ M*L.dist^3/6 ∧
  |v H.node - (v p + H.dist*first + H.dist^2*second/2)| ≤ M*H.dist^3/6

def regular (R h dt D r B M : ℝ) (U : ℕ → Site → ℝ) : Prop :=
  ∀ n p, active R h p → ∃ ux uxx uy uyy : ℝ,
    axisTaylor R h (U n) p true ux uxx M ∧ axisTaylor R h (U n) p false uy uyy M ∧
    |U (n+1) p - (U n p + dt*(D*(uxx+uyy) + r*U n p*(1-U n p)))| ≤ B*dt^2/2

def geometric (R h : ℝ) : Prop := ∀ p, active R h p →
  ∀ axis f, 0 < (arms R h p axis f).dist ∧ (arms R h p axis f).dist ≤ h

private lemma local_mono (s b x y : ℝ) (hb : 0 ≤ b) (hc : s+b ≤ 1)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    0 ≤ 1-s+b*(1-x-y) ∧ 1-s+b*(1-x-y) ≤ 1-s+b := by
  constructor
  · nlinarith [mul_nonneg hb (sub_nonneg.mpr x1), mul_nonneg hb (sub_nonneg.mpr y1)]
  · nlinarith [mul_nonneg hb x0, mul_nonneg hb y0]

private lemma close (w₁ w₂ w₃ w₄ b x y l₁ l₂ l₃ l₄ m₁ m₂ m₃ m₄ E : ℝ)
    (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (h₄ : 0 ≤ w₄)
    (hb : 0 ≤ b) (hc : w₁+w₂+w₃+w₄+b ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hE : 0 ≤ E)
    (hxy : |x-y| ≤ E) (e₁ : |l₁-m₁| ≤ E) (e₂ : |l₂-m₂| ≤ E)
    (e₃ : |l₃-m₃| ≤ E) (e₄ : |l₄-m₄| ≤ E) :
    |(x+w₁*(l₁-x)+w₂*(l₂-x)+w₃*(l₃-x)+w₄*(l₄-x)+b*x*(1-x))-
     (y+w₁*(m₁-y)+w₂*(m₂-y)+w₃*(m₃-y)+w₄*(m₄-y)+b*y*(1-y))| ≤ (1+b)*E := by
  let s := w₁+w₂+w₃+w₄
  let c := 1-s+b*(1-x-y)
  have hc' := local_mono s b x y hb hc hx.1 hx.2 hy.1 hy.2
  have aux (a d : ℝ) (ha : 0 ≤ a) (hd : |d| ≤ E) : |a*d| ≤ a*E := by
    rw [abs_mul,abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hd ha
  have hC : 0 ≤ c := hc'.1
  have tri (A B C D F : ℝ) : |A+B+C+D+F| ≤ |A|+|B|+|C|+|D|+|F| := by
    linarith only [abs_add_le A B, abs_add_le (A+B) C, abs_add_le (A+B+C) D, abs_add_le (A+B+C+D) F]
  calc
    _ = |c*(x-y)+w₁*(l₁-m₁)+w₂*(l₂-m₂)+w₃*(l₃-m₃)+w₄*(l₄-m₄)| := by congr 1; dsimp [c,s]; ring
    _ ≤ |c*(x-y)| + |w₁*(l₁-m₁)| + |w₂*(l₂-m₂)| + |w₃*(l₃-m₃)| + |w₄*(l₄-m₄)| := tri ..
    _ ≤ c*E+w₁*E+w₂*E+w₃*E+w₄*E := by gcongr <;> apply aux <;> assumption
    _ ≤ (1+b)*E := by
      have hh := mul_le_mul_of_nonneg_right hc'.2 hE
      dsimp [c,s] at *; linarith only [hh]

private lemma inrange (w₁ w₂ w₃ w₄ b x y₁ y₂ y₃ y₄ : ℝ)
    (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (h₄ : 0 ≤ w₄)
    (hb : 0 ≤ b) (hc : w₁+w₂+w₃+w₄+b ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 1) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 1)
    (hy₃ : 0 ≤ y₃ ∧ y₃ ≤ 1) (hy₄ : 0 ≤ y₄ ∧ y₄ ≤ 1) :
    let v := x+w₁*(y₁-x)+w₂*(y₂-x)+w₃*(y₃-x)+w₄*(y₄-x)+b*x*(1-x)
    0 ≤ v ∧ v ≤ 1 := by
  dsimp only
  have hS : 0 ≤ 1-(w₁+w₂+w₃+w₄) := by linarith
  have hB : 0 ≤ 1-(w₁+w₂+w₃+w₄)-b*x := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hx.2)]
  constructor
  · nlinarith only [mul_nonneg hS hx.1, mul_nonneg h₁ hy₁.1,mul_nonneg h₂ hy₂.1,mul_nonneg h₃ hy₃.1,
      mul_nonneg h₄ hy₄.1,mul_nonneg (mul_nonneg hb hx.1) (sub_nonneg.mpr hx.2)]
  · nlinarith only [mul_nonneg hB (sub_nonneg.mpr hx.2),mul_nonneg h₁ (sub_nonneg.mpr hy₁.2),
      mul_nonneg h₂ (sub_nonneg.mpr hy₂.2),mul_nonneg h₃ (sub_nonneg.mpr hy₃.2),mul_nonneg h₄ (sub_nonneg.mpr hy₄.2)]

private lemma axis_error (a b h M z l u d d₂ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ah : a ≤ h) (bh : b ≤ h) (hm : 0 ≤ M)
    (el : |l-(z-a*d+a^2*d₂/2)| ≤ M*a^3/6)
    (er : |u-(z+b*d+b^2*d₂/2)| ≤ M*b^3/6) :
    |weight a b*(l-z)+weight b a*(u-z)-d₂| ≤ M*h/3 := by
  let w := weight a b
  let v := weight b a
  have hw : 0 ≤ w := by dsimp [w,weight]; positivity
  have hv : 0 ≤ v := by dsimp [v,weight]; positivity
  have hi : weight a b*(l-z)+weight b a*(u-z)-d₂ =
      w*(l-(z-a*d+a^2*d₂/2)) + v*(u-(z+b*d+b^2*d₂/2)) := by
    dsimp [w,v,weight]; field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt (add_pos ha hb),
      ne_of_gt (add_pos hb ha)]; ring
  rw [hi]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg hv]
  apply (add_le_add (mul_le_mul_of_nonneg_left el hw) (mul_le_mul_of_nonneg_left er hv)).trans
  dsimp [w,v,weight]
  rw [show b+a=a+b by ring]
  field_simp [ne_of_gt ha,ne_of_gt hb,ne_of_gt (add_pos ha hb)]
  nlinarith [mul_nonneg hm
    (add_nonneg (mul_nonneg (le_of_lt ha) (sub_nonneg.mpr ah)) (mul_nonneg (le_of_lt hb) (sub_nonneg.mpr bh)))]

private lemma edge (x q h : ℝ) (hh : 0 < h) (hin : x^2 < q) (hout : q ≤ (x+h)^2) :
    0 < Real.sqrt q-x ∧ Real.sqrt q-x ≤ h := by
  have hq : 0 ≤ q := by nlinarith [sq_nonneg x]
  have hs := Real.sq_sqrt hq
  have hp := Real.sqrt_nonneg q
  have hx : x < Real.sqrt q := by
    by_contra! bad
    nlinarith [mul_self_le_mul_self hp bad]
  have hneg : -x < Real.sqrt q := by
    by_contra! bad
    nlinarith [mul_self_le_mul_self hp bad]
  refine ⟨by linarith, ?_⟩
  by_contra! bad
  have k := mul_pos (show 0 < Real.sqrt q-(x+h) by linarith)
    (show 0 < Real.sqrt q+(x+h) by linarith)
  nlinarith

private lemma disk_geometry (R h : ℝ) (hh : 0 < h) : geometric R h := by
  intro p hp axis f
  cases p with
  | wall => exact False.elim hp
  | grid i j =>
    change (i*h)^2+(j*h)^2 < R^2 at hp
    cases axis <;> cases f
    · by_cases hn : interior R h i (j - 1)
      · simp [arms,arm,sub_eq_add_neg] at hn ⊢
        simp [hn,hh]
      · have outside := hn
        simp only [interior,not_lt,Int.cast_sub,Int.cast_one] at outside
        have e := edge (-((j:ℝ)*h)) (R^2-((i:ℝ)*h)^2) h hh (by nlinarith only [hp]) (by nlinarith only [outside])
        simp [sub_eq_add_neg] at hn
        simpa [arms,arm,sub_eq_add_neg,hn] using e
    · by_cases hn : interior R h i (j + 1)
      · simp [arms,arm,sub_eq_add_neg] at hn ⊢
        simp [hn,hh]
      · have outside := hn
        simp only [interior,not_lt,Int.cast_add,Int.cast_one] at outside
        have e := edge ((j:ℝ)*h) (R^2-((i:ℝ)*h)^2) h hh (by nlinarith only [hp]) (by nlinarith only [outside])

        simpa [arms,arm,sub_eq_add_neg,hn] using e
    · by_cases hn : interior R h (i - 1) j
      · simp [arms,arm,sub_eq_add_neg] at hn ⊢
        simp [hn,hh]
      · have outside := hn
        simp only [interior,not_lt,Int.cast_sub,Int.cast_one] at outside
        have e := edge (-((i:ℝ)*h)) (R^2-((j:ℝ)*h)^2) h hh (by nlinarith only [hp]) (by nlinarith only [outside])
        simp [sub_eq_add_neg] at hn
        simpa [arms,arm,sub_eq_add_neg,hn] using e
    · by_cases hn : interior R h (i + 1) j
      · simp [arms,arm,sub_eq_add_neg] at hn ⊢
        simp [hn,hh]
      · have outside := hn
        simp only [interior,not_lt,Int.cast_add,Int.cast_one] at outside
        have e := edge ((i:ℝ)*h) (R^2-((j:ℝ)*h)^2) h hh (by nlinarith only [hp]) (by nlinarith only [outside])

        simpa [arms,arm,sub_eq_add_neg,hn] using e

private lemma weights_nonneg {R h dt D : ℝ} {p : Site} (hg : geometric R h)
    (hp : active R h p) (ht : 0 ≤ dt) (hd : 0 ≤ D) (a f : Bool) :
    0 ≤ coeff R h dt D p a f := by
  unfold coeff weight
  have h₁ := (hg p hp a f).1
  have h₂ := (hg p hp a (!f)).1
  positivity

private lemma consistency (R h dt D r B M : ℝ) (U : ℕ → Site → ℝ)
    (hg : geometric R h) (ht : 0 ≤ dt) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (reg : regular R h dt D r B M U) (n : ℕ) (p : Site) (hp : active R h p) :
    |stencil R h dt D r (U n) p-U (n+1) p| ≤ dt*(B*dt/2 + 2*D*M*h/3) := by
  obtain ⟨dx,xx,dy,yy,ex,ey,et⟩ := reg n p hp
  let A := arms R h p
  let z := U n p
  let axisValue := fun (a : Bool) =>
    weight (A a false).dist (A a true).dist * (U n (A a false).node-z) +
    weight (A a true).dist (A a false).dist * (U n (A a true).node-z)
  have bound (a : Bool) (d dd : ℝ) (e : axisTaylor R h (U n) p a d dd M) :
      |axisValue a-dd| ≤ M*h/3 :=
    axis_error _ _ _ _ _ _ _ _ _ (hg p hp a false).1 (hg p hp a true).1
      (hg p hp a false).2 (hg p hp a true).2 hm e.1 e.2
  have hx := bound true dx xx ex
  have hy := bound false dy yy ey
  let pred := z + dt*(D*(xx+yy)+r*z*(1-z))
  have he : |pred-U (n+1) p| ≤ B*dt^2/2 := by rw [abs_sub_comm]; exact et
  have hs : stencil R h dt D r (U n) p-U (n+1) p =
      dt*D*((axisValue true-xx)+(axisValue false-yy))+(pred-U (n+1) p) := by
    simp only [stencil,coeff,axisValue,pred,A,z,Bool.not_true,Bool.not_false]; ring
  rw [hs]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg ht hd)]
  have he₂ := (abs_add_le (axisValue true-xx) (axisValue false-yy)).trans (add_le_add hx hy)
  have he₃ := add_le_add (mul_le_mul_of_nonneg_left he₂ (mul_nonneg ht hd)) he
  linarith only [he₃]

private theorem certified (R h dt D r B M : ℝ) (data U : ℕ → Site → ℝ)
    (hh : 0 < h) (ht : 0 < dt) (hd : 0 ≤ D) (hr : 0 ≤ r) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (cfl : admissible R h dt D r)
    (hu : ∀ n p, 0 ≤ U n p ∧ U n p ≤ 1)
    (initial : data 0 = U 0) (wall : ∀ n p, ¬active R h p → data n p = U n p)
    (reg : regular R h dt D r B M U) :
    ∀ n p, (0 ≤ simulate R h dt D r data n p ∧ simulate R h dt D r data n p ≤ 1) ∧
    |simulate R h dt D r data n p-U n p| ≤
      n*dt*(1+dt*r)^n*(B*dt/2 + 2*D*M*h/3) := by
  let V := simulate R h dt D r data
  let L := 1+dt*r
  let K := B*dt/2 + 2*D*M*h/3
  have hg := disk_geometry R h hh
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [mul_nonneg ht.le hr]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL0 : 0 ≤ L := by linarith
  intro n
  induction n with
  | zero =>
    intro p
    simp only [simulate,initial,sub_self,abs_zero,Nat.cast_zero,zero_mul,and_true,le_refl]
    exact hu 0 p
  | succ n ih =>
    intro p
    let E := (n:ℝ)*dt*L^n*K
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have grow : L*E+dt*K ≤ ((n+1:ℕ):ℝ)*dt*L^(n+1)*K := by
      have hpw : 1 ≤ L^(n+1) := one_le_pow₀ hL
      have hc := mul_le_mul_of_nonneg_left hpw (mul_nonneg ht.le hK)
      dsimp [E]
      push_cast
      rw [pow_succ]
      rw [pow_succ] at hc
      linarith only [hc]
    classical
    by_cases hp : active R h p
    · let w := coeff R h dt D p
      have hw := weights_nonneg hg hp ht.le hd
      have hh' : simulate R h dt D r data (n+1) p = stencil R h dt D r (V n) p := by
        simp [simulate,hp,V]
      rw [hh']
      have c := cfl p hp
      constructor
      · exact inrange _ _ _ _ _ _ _ _ _ _ (hw ..) (hw ..) (hw ..) (hw ..) (mul_nonneg ht.le hr)
          c (ih p).1 (ih _).1 (ih _).1 (ih _).1 (ih _).1
      · have near : |stencil R h dt D r (V n) p-stencil R h dt D r (U n) p| ≤ L*E :=
          close _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hw ..) (hw ..) (hw ..) (hw ..)
            (mul_nonneg ht.le hr) c (ih p).1 (hu n p) hE (ih p).2 (ih _).2 (ih _).2 (ih _).2 (ih _).2
        exact ((abs_sub_le ..).trans (add_le_add near (consistency R h dt D r B M U hg ht.le hd hm reg n p hp))).trans grow
    · simp only [simulate,if_neg hp,wall _ _ hp,sub_self,abs_zero]
      exact ⟨hu _ _,by positivity⟩

open Set


private lemma space_taylor {f : ℝ → ℝ} (z M : ℝ) (hz : 0 ≠ z) (hf : ContDiff ℝ 3 f)
    (bound : ∀ t ∈ uIoo 0 z, |iteratedDeriv 3 f t| ≤ M) :
    |f z - (f 0 + z*deriv f 0 + z^2*iteratedDeriv 2 f 0 / 2)| ≤ M*|z|^3/6 := by
  let s := uIcc (0:ℝ) z
  have huniq : UniqueDiffOn ℝ s := uniqueDiffOn_uIcc hz
  have hmem : (0:ℝ) ∈ s := left_mem_uIcc
  have hi (i : ℕ) (hle : i ≤ 3) :
      iteratedDerivWithin i f s 0 = iteratedDeriv i f 0 := by
    apply iteratedDerivWithin_eq_iteratedDeriv huniq _ hmem
    exact hf.contDiffAt.of_le (by exact_mod_cast hle)
  obtain ⟨t,ht,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hz hf.contDiffOn
  have tp : taylorWithinEval f 2 s 0 z = f 0+z*deriv f 0 +z^2*iteratedDeriv 2 f 0/2 := by
    rw [taylorWithinEval_succ f 1 s 0 z, taylorWithinEval_succ f 0 s 0 z, taylor_within_zero_eval]
    norm_num [hi, smul_eq_mul, iteratedDeriv_one]
    ring
  change f z - taylorWithinEval f 2 s 0 z = _ at e
  rw [← tp,e]
  norm_num [abs_div,abs_mul,abs_pow]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_right (bound t ht) (by positivity)

private lemma time_taylor {f : ℝ → ℝ} (z B : ℝ) (hz : 0 < z) (hf : ContDiff ℝ 2 f)
    (bound : ∀ t ∈ uIoo 0 z, |iteratedDeriv 2 f t| ≤ B) :
    |f z - (f 0+z*deriv f 0)| ≤ B*z^2/2 := by
  let s := uIcc (0:ℝ) z
  have huniq : UniqueDiffOn ℝ s := uniqueDiffOn_uIcc hz.ne
  have hi : iteratedDerivWithin 1 f s 0 = iteratedDeriv 1 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv huniq (hf.contDiffAt.of_le (by norm_num)) left_mem_uIcc
  obtain ⟨t,ht,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) hz.ne hf.contDiffOn
  have tp : taylorWithinEval f 1 s 0 z = f 0+z*deriv f 0 := by
    rw [show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval]
    norm_num [hi, smul_eq_mul, iteratedDeriv_one]
  change f z - taylorWithinEval f 1 s 0 z = _ at e
  rw [← tp,e]
  norm_num [abs_div,abs_mul,abs_pow,abs_of_pos hz]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_right (bound t ht) (by positivity)

private lemma reaches {R h : ℝ} {p : Site} (hp : active R h p) (a f : Bool) :
    position R h (arms R h p a f).node =
      shift (position R h p) a ((if f then 1 else -1)*(arms R h p a f).dist) := by
  cases p with
  | wall => exact False.elim hp
  | grid i j =>
    cases a <;> cases f
    · by_cases hn : interior R h i (j - 1)
      · simp only [sub_eq_add_neg] at hn
        simp [arms,arm,position,shift,hn]; ring
      · simp only [sub_eq_add_neg] at hn
        simp [arms,arm,position,shift,sub_eq_add_neg,hn]
    · by_cases hn : interior R h i (j + 1)
      · simp [arms,arm,position,shift,hn]; ring
      · simp [arms,arm,position,shift,sub_eq_add_neg,hn]
    · by_cases hn : interior R h (i - 1) j
      · simp only [sub_eq_add_neg] at hn
        simp [arms,arm,position,shift,hn]; ring
      · simp only [sub_eq_add_neg] at hn
        simp [arms,arm,position,shift,sub_eq_add_neg,hn]
    · by_cases hn : interior R h (i + 1) j
      · simp [arms,arm,position,shift,hn]; ring
      · simp [arms,arm,position,shift,sub_eq_add_neg,hn]

private lemma axis_regular {R h : ℝ} (p : Site) (hp : active R h p) (hg : geometric R h)
    (a : Bool) (u : ℝ × ℝ → ℝ) (M : ℝ) :
    let F := fun z => u (shift (position R h p) a z)
    ContDiff ℝ 3 F →
    (∀ z ∈ Set.Icc (-(arms R h p a false).dist) (arms R h p a true).dist, |iteratedDeriv 3 F z| ≤ M) →
    axisTaylor R h (fun q => u (position R h q)) p a (deriv F 0) (iteratedDeriv 2 F 0) M := by
  intro F hf hb
  let l := (arms R h p a false).dist
  let d := (arms R h p a true).dist
  have hl : 0 < l := (hg p hp a false).1
  have hd : 0 < d := (hg p hp a true).1
  have hL : F (-l) = u (position R h (arms R h p a false).node) := by
    rw [reaches hp]; simp [F,l]
  have hR : F d = u (position R h (arms R h p a true).node) := by
    rw [reaches hp]; simp [F,d]
  have hz : F 0 = u (position R h p) := by cases a <;> simp [F,shift]
  have left := space_taylor (-l) M (by linarith) hf (by
    intro z hz; rw [Set.uIoo_of_gt (by linarith : -l < 0)] at hz
    exact hb z ⟨hz.1.le,le_trans hz.2.le hd.le⟩)
  have right := space_taylor d M hd.ne hf (by
    intro z hz; rw [Set.uIoo_of_lt hd] at hz
    exact hb z ⟨le_trans (by linarith) hz.1.le,hz.2.le⟩)
  rw [hL,hz] at left
  rw [hR,hz] at right
  refine ⟨?_,?_⟩
  · simpa only [neg_mul,← sub_eq_add_neg,neg_sq,abs_neg,abs_of_pos hl] using left
  · simpa only [abs_of_pos hd] using right

private lemma regular_of_classical {R h dt D r B M : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hh : 0 < h) (ht : 0 < dt) (hs : classicalSolution R h dt D r B M u) :
    regular R h dt D r B M (sample R h dt u) := by
  intro n p hp
  let t : ℝ := n*dt
  let q := position R h p
  let X := fun z => u t (shift q true z)
  let Y := fun z => u t (shift q false z)
  let T := fun s => u (t+s) q
  have hn : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨hx,hy,htime,bx,byy,bt,pde⟩ := hs t hn p hp
  refine ⟨deriv X 0,iteratedDeriv 2 X 0,deriv Y 0,iteratedDeriv 2 Y 0,?_,?_,?_⟩
  · exact axis_regular p hp (disk_geometry R h hh) true (u t) M hx bx
  · exact axis_regular p hp (disk_geometry R h hh) false (u t) M hy byy
  · have result := time_taylor (f:=T) dt B ht htime (by
        intro s hs'; rw [Set.uIoo_of_lt ht] at hs'; exact bt s ⟨hs'.1.le,hs'.2.le⟩)
    have hpde : deriv T 0 = D*(iteratedDeriv 2 X 0+iteratedDeriv 2 Y 0)+r*u t q*(1-u t q) := pde
    rw [hpde] at result
    simpa [sample,T,t,q,Nat.cast_add,add_mul] using result

private theorem witness (R h dt D r B M : ℝ) (data : ℕ → Site → ℝ) (u : ℝ → ℝ × ℝ → ℝ)
    (hh : 0 < h) (ht : 0 < dt) (hd : 0 ≤ D) (hr : 0 ≤ r) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (cfl : admissible R h dt D r) (smooth : classicalSolution R h dt D r B M u)
    (hu : ∀ n p, 0 ≤ sample R h dt u n p ∧ sample R h dt u n p ≤ 1)
    (initial : data 0 = sample R h dt u 0)
    (wall : ∀ n p, ¬active R h p → data n p = sample R h dt u n p) :
    ∀ n p, (0 ≤ simulate R h dt D r data n p ∧ simulate R h dt D r data n p ≤ 1) ∧
      |simulate R h dt D r data n p-sample R h dt u n p| ≤
      n*dt*(1+dt*r)^n*(B*dt/2 + 2*D*M*h/3) :=
  certified R h dt D r B M data (sample R h dt u) hh ht hd hr hb hm cfl hu initial wall
    (regular_of_classical hh ht smooth)

end OMA.S_mo_287223

theorem OMA.solution : type_of% @OMA.S_mo_287223.main := OMA.S_mo_287223.witness

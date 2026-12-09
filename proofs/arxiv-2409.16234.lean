import OMAStatements.S_arxiv_2409_16234

open Set Filter Topology Polynomial
namespace OMA.S_arxiv_2409_16234

private lemma smallScale {q e : ℝ} (hq : q < 0) :
    ∃ h : ℝ, 0 < h ∧ q + h*e < 0 := by
  let h := -q / (|e| + 1)
  have hd : 0 < |e| + 1 := by positivity
  have hp : 0 < h := div_pos (neg_pos.mpr hq) hd
  have he := mul_lt_mul_of_pos_left (show e < |e|+1 by linarith [le_abs_self e]) hp
  have hh : h*(|e|+1) = -q := by dsimp [h]; field_simp
  exact ⟨h,hp,by linarith⟩

private lemma negativeLeading {a b c : ℝ} (ha : a < 0) :
    ∃ z : ℝ, 0 < z ∧ a*z^2+b*z+c < 0 := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, c*t^2+b*t+a < 0 := by
    apply (show ContinuousAt (fun t : ℝ => c*t^2+b*t+a) 0 by fun_prop).eventually_lt
      continuousAt_const
    simpa using ha
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp ev
  let t := d/2
  have ht : 0 < t := by dsimp [t]; positivity
  have h := hh (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith)
  refine ⟨1/t,by positivity,?_⟩
  have id : (a*(1/t)^2+b*(1/t)+c)*t^2 = c*t^2+b*t+a := by field_simp; ring
  by_contra! H
  exact (not_lt_of_ge (mul_nonneg H (sq_nonneg t))) (id.trans_lt h)

private lemma quadratic {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (∃ z : ℝ, 0 < z ∧ a*z^2+b*z+c < 0) ↔ b < 0 ∧ 0 < b^2-4*a*c := by
  constructor
  · rintro ⟨z,hz,h⟩
    have hb : b < 0 := by
      by_contra! hb
      have := mul_nonneg hb hz.le
      nlinarith [mul_nonneg ha (sq_nonneg z)]
    refine ⟨hb,?_⟩
    rcases ha.eq_or_lt with h0 | hp
    · rw [←h0]; nlinarith [sq_pos_of_neg hb]
    · nlinarith [mul_neg_of_pos_of_neg hp h,sq_nonneg (2*a*z+b)]
  · rintro ⟨hb,hd⟩
    rcases ha.eq_or_lt with h0 | hp
    · subst a
      refine ⟨(c+1)/(-b),div_pos (by linarith) (by linarith),?_⟩
      have id : b*((c+1)/(-b)) = -(c+1) := by field_simp [ne_of_lt hb]
      rw [id]; linarith
    · refine ⟨-b/(2*a),div_pos (by linarith) (by positivity),?_⟩
      have ident : (a*(-b/(2*a))^2+b*(-b/(2*a))+c)*(4*a) = -(b^2-4*a*c) := by
        field_simp; ring
      by_contra! H
      exact (not_lt_of_ge (mul_nonneg H (by positivity))) (ident.trans_lt (by linarith))

private lemma critical {B D : ℝ[X]} (h0 : 0 < B.eval 0)
    (hlarge : ∀ x : ℝ, ∃ r, x < r ∧ 0 < B.eval r)
    (hedge : ∀ x : ℝ, 0 ≤ x → B.eval x = 0 → D.eval x ≤ 0) :
    (∃ x : ℝ, 0 < x ∧ B.eval x < 0 ∧ 0 < D.eval x) ↔
    ∃ w : ℝ, 0 < w ∧ B.eval w < 0 ∧ 0 < D.eval w ∧ D.derivative.eval w = 0 := by
  constructor
  · rintro ⟨x,hx,hb,hd⟩
    obtain ⟨r,hr,hbr⟩ := hlarge x
    let K := Icc (0:ℝ) r ∩ {y | B.eval y ≤ 0}
    have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le B.continuous continuous_const)
    have hxK : x ∈ K := ⟨⟨hx.le,hr.le⟩,hb.le⟩
    obtain ⟨w,hw,hm⟩ := hk.exists_isMaxOn ⟨x,hxK⟩ D.continuous.continuousOn
    have hwD := hd.trans_le (hm hxK)
    have leB : B.eval w ≤ 0 := hw.2
    have hwB : B.eval w < 0 := lt_of_le_of_ne leB (fun h => (not_lt_of_ge (hedge w hw.1.1 h)) hwD)
    have hw0 : 0 < w := lt_of_le_of_ne hw.1.1 (fun h => by rw [←h] at hwB; linarith)
    have hwr : w < r := lt_of_le_of_ne hw.1.2 (fun h => by rw [h] at hwB; linarith)
    have hK : K ∈ 𝓝 w := inter_mem (Icc_mem_nhds hw0 hwr)
      (Filter.mem_of_superset ((isOpen_lt B.continuous continuous_const).mem_nhds hwB)
        (fun t (ht : B.eval t < 0) => show B.eval t ≤ 0 from ht.le))
    exact ⟨w,hw0,hwB,hwD,by simpa only [← Polynomial.deriv] using (hm.isLocalMax hK).deriv_eq_zero⟩
  · rintro ⟨w,hw,hb,hd,_⟩
    exact ⟨w,hw,hb,hd⟩


namespace Form
noncomputable section
variable (s : Form)

private lemma liftFace (x z : ℝ) (hx : 0<x) (hz : 0<z) (hf : s.face x z < 0) :
    ∃ u v w : ℝ, 0<u ∧ 0<v ∧ 0<w ∧ s.full u v w < 0 := by
  obtain ⟨h,hh,he⟩ := smallScale (e := s.rest x z) hf
  refine ⟨x*h,h,z,mul_pos hx hh,hh,hz,?_⟩
  simpa [full,ne_of_gt hh] using (mul_neg_of_pos_of_neg (pow_pos hh 4) he)

private lemma degB (hs : 0 < s.b4) : s.B.natDegree = 4 := by
  unfold B; compute_degree!; exact hs.ne'

private lemma degD (hs : 0 < s.b4) : s.D.natDegree = 8 := by
  have h₁ : (s.B^2).natDegree = 8 := by rw [natDegree_pow, s.degB hs]
  have h₂ : (4*s.A*s.C0).natDegree ≤ 6 := by unfold A C0; compute_degree
  exact (natDegree_sub_eq_left_of_natDegree_lt (by omega : (4*s.A*s.C0).natDegree < (s.B^2).natDegree)).trans h₁

theorem classify (H : s.Admissible) :
    (∃ u v w : ℝ, 0<u ∧ 0<v ∧ 0<w ∧ s.full u v w < 0) ↔
    s.a < 0 ∨ ∃ x ∈ s.D.derivative.roots, 0 < x ∧ s.B.eval x < 0 ∧ 0 < s.D.eval x := by
  rcases H with ⟨ha2,ha3,ha4,hb0,hb4,hc0,hc1,hc2,he2,he3,hf1,hf2⟩
  by_cases h : s.a < 0
  · constructor
    · exact fun _ => Or.inl h
    · intro _
      have hA : s.A.eval 1 < 0 := by simp [A]; exact mul_neg_of_neg_of_pos h (by positivity)
      obtain ⟨z,hz,hq⟩ := negativeLeading (b:=s.B.eval 1) (c:=s.C0.eval 1) hA
      exact s.liftFace 1 z zero_lt_one hz hq
  have ha := le_of_not_gt h
  have hA (x : ℝ) (hx : 0≤x) : 0 ≤ s.A.eval x := by simp [A]; positivity
  have hC (x : ℝ) (hx : 0≤x) : 0 < s.C0.eval x := by simp [C0]; positivity
  have hr (x z : ℝ) (hx : 0<x) (hz : 0<z) : 0 ≤ s.rest x z := by unfold rest; positivity
  have degreeB := s.degB hb4
  have lead : s.B.leadingCoeff = s.b4 := by
    rw [←coeff_natDegree,degreeB]; simp [B,coeff_X_pow,coeff_C_mul]
  have ht := s.B.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (by omega)) (lead.symm ▸ hb4.le)
  have hbL (x : ℝ) : ∃ r, x < r ∧ 0 < s.B.eval r :=
    ((eventually_gt_atTop x).and (ht.eventually_gt_atTop 0)).exists
  have edge (x : ℝ) (hx : 0≤x) (hb : s.B.eval x=0) : s.D.eval x ≤ 0 := by
    simp [D,hb]; exact mul_nonneg (mul_nonneg (by norm_num) (hA x hx)) (hC x hx).le
  have Z : s.D.derivative ≠ 0 := by
    intro e
    have k := Polynomial.natDegree_derivative s.D
    rw [e, natDegree_zero, s.degD hb4] at k
    norm_num at k
  have hcrit := critical (B:=s.B) (D:=s.D) (by simpa [B] using hb0) hbL edge
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,H⟩
    let x := u/v
    have hx : 0<x := div_pos hu hv
    have hq : s.face x w < 0 := by
      by_contra! hq
      exact (not_lt_of_ge (mul_nonneg (pow_nonneg hv.le _) (add_nonneg hq (mul_nonneg hv.le (hr x w hx hw))))) H
    obtain ⟨hb,hd⟩ := (quadratic (hA x hx.le) (hC x hx.le)).mp ⟨w,hw,hq⟩
    obtain ⟨t,ht',hb',hd',hz⟩ := hcrit.mp ⟨x,hx,hb,by simpa [D] using hd⟩
    exact Or.inr ⟨t,(mem_roots Z).mpr hz,ht',hb',hd'⟩
  · rintro (hn|⟨x,_,hx,hb,hd⟩)
    · contradiction
    obtain ⟨w,hw,hq⟩ := (quadratic (hA x hx.le) (hC x hx.le)).mpr ⟨hb,by simpa [D] using hd⟩
    exact s.liftFace x w hx hw hq

theorem atMostSeven (h : 0 < s.b4) : s.D.derivative.roots.card ≤ 7 := by
  calc
    _ ≤ s.D.derivative.natDegree := Polynomial.card_roots' _
    _ = 7 := by rw [natDegree_derivative, s.degD h]

end
end Form

namespace Kinetics
variable (r : Kinetics)

private theorem admissible (h : r.Positive) : r.form.Admissible := by
  rcases r with ⟨K1,K2,K3,K4,k3,k6,k9,k12⟩
  dsimp [Positive] at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  dsimp [Form.Admissible,form]
  repeat' apply And.intro
  all_goals positivity

set_option maxHeartbeats 1500000 in
theorem scaling (x y z : ℝ) (hy : 0<y) : r.form.full x y z = r.paper x y z := by
  rcases r with ⟨K1,K2,K3,K4,k3,k6,k9,k12⟩
  simp [form,paper,Form.full,Form.face,Form.rest,Form.A,Form.B,Form.C0]
  field_simp [hy.ne']; ring

theorem signTest (h : r.Positive) :
    ((∃ u v w : ℝ, 0<u ∧ 0<v ∧ 0<w ∧ r.paper u v w < 0) ↔
      r.form.a < 0 ∨ ∃ x ∈ r.form.D.derivative.roots,
        0 < x ∧ r.form.B.eval x < 0 ∧ 0 < r.form.D.eval x) ∧
    r.form.D.derivative.roots.card ≤ 7 := by
  have adm := r.admissible h
  refine ⟨?_, r.form.atMostSeven adm.2.2.2.2.1⟩
  rw [←r.form.classify adm]
  constructor <;> rintro ⟨u,v,w,hu,hv,hw,H⟩ <;> refine ⟨u,v,w,hu,hv,hw,?_⟩
  · rwa [r.scaling u v w hv]
  · rwa [←r.scaling u v w hv]

end Kinetics
end OMA.S_arxiv_2409_16234

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_16234.main := by
  intro r h
  exact r.signTest h

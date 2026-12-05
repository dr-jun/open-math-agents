import Source

namespace LipolysisClock
open Real Set

/-- Two estimates on a trajectory. The second bounds the instantaneous
error in the integrated substrate clock. -/
theorem clock_rates {K L V κ T a t : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hk : 0 < κ) (ha : 0 < a)
    (ha1 : a ≤ 1/(2*(K+1))) (ha2 : a ≤ L*V/(1+2*L))
    (sol : Source K L V κ T s q) (ht : t ∈ Icc 0 T) (hZ : 0 < pool L s q t) :
    let Z := pool L s q t
    let v := -(s t/(K+s t)+V*(q t/(1+q t)))/2
    a*Z ≤ -v ∧
      |1+2*(K/Z+1)*v| * sqrt Z ≤ (1/(2*L)+V*(K+1))/sqrt (K*V*κ) := by
  let S := s t
  let Q := q t
  let Z := pool L s q t
  let A := S/(K+S)
  let B := Q/(1+Q)
  let D := 1/(2*L)+V*(K+1)
  let r := sqrt (K*V*κ)
  obtain ⟨s0,q0⟩ := sol.pos t ht
  change 0 ≤ S at s0
  change 0 ≤ Q at q0
  change 0 < Z at hZ
  have z1 : Z ≤ 1 := pool_le_one hK hL hV sol ht
  have zz : Z = S+Q/(2*L) := rfl
  have sz : S ≤ Z := by rw [zz]; linarith [div_nonneg q0 (by positivity : (0:ℝ) ≤ 2*L)]
  have qs : Q ≤ 2*L := by
    have h : Q/(2*L) ≤ 1 := by linarith [zz]
    simpa using (div_le_iff₀ (by positivity)).mp h
  have sd : 0 < K+S := by positivity
  have qd : 0 < 1+Q := by positivity
  have srate : 2*a*S ≤ A := by
    apply (le_div_iff₀ sd).2
    have wall := (le_div_iff₀ (by positivity)).1 ha1
    have u := mul_le_mul_of_nonneg_left (sz.trans z1) (by positivity : (0:ℝ) ≤ 2*a)
    nlinarith [mul_le_mul_of_nonneg_right (show 2*a*(K+S) ≤ 1 by linarith) s0]
  have qrate : a*Q/L ≤ V*B := by
    change a*Q/L ≤ V*(Q/(1+Q))
    rw [← mul_div_assoc,div_le_div_iff₀ hL qd]
    have wall := (le_div_iff₀ (by positivity)).1 ha2
    nlinarith [mul_le_mul_of_nonneg_right (show a*(1+Q) ≤ L*V by
      nlinarith [mul_le_mul_of_nonneg_left qs ha.le]) q0]
  change a*Z ≤ -(-(A+V*B)/2) ∧
    |1+2*(K/Z+1)*(-(A+V*B)/2)| * sqrt Z ≤ D/r
  constructor
  · have iden : 2*(a*Z) = 2*a*S + a*Q/L := by rw [zz]; ring
    linarith
  have bound : V*κ*Q^2 ≤ S/(K+S) := tg_nullcline hK hL hV hk sol t ht
  have r0 : 0 < r := sqrt_pos.mpr (by positivity)
  have rr : r^2 = K*V*κ := sq_sqrt (by positivity)
  have sqz : (sqrt Z)^2 = Z := sq_sqrt hZ.le
  have root : r*Q ≤ sqrt Z := by
    have b' := (le_div_iff₀ sd).1 bound
    have nn := mul_nonneg (mul_nonneg (mul_pos hV hk).le (sq_nonneg Q)) s0
    have sq : (r*Q)^2 ≤ (sqrt Z)^2 := by rw [mul_pow,rr,sqz]; nlinarith only [b',nn,sz]
    exact (sq_le_sq₀ (mul_nonneg r0.le q0) (sqrt_nonneg _)).mp sq
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have pre : Z-(K+Z)*A = K*(Z-S)/(K+S) := by dsimp [A]; field_simp; ring
  have cancel : 0 ≤ Z-(K+Z)*A  := by rw [pre]; exact div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr sz)) sd.le
  have small : Z-(K+Z)*A ≤ Q/(2*L) := by
    rw [pre,div_le_iff₀ sd]
    have hdiff : Z-S = Q/(2*L) := by rw [zz]; ring
    rw [hdiff]; nlinarith [mul_nonneg s0 (div_nonneg q0 (by positivity : (0:ℝ) ≤ 2*L))]
  have b0 : 0 ≤ B := by dsimp [B]; positivity
  have bl : B ≤ Q := (div_le_iff₀ qd).mpr (by nlinarith [sq_nonneg Q])
  have bcap : (K+Z)*(V*B) ≤ V*(K+1)*Q := by
    nlinarith [mul_le_mul (by linarith : K+Z ≤ K+1) (mul_le_mul_of_nonneg_left bl hV.le)
      (mul_nonneg hV.le b0) (by positivity)]
  have absb : |Z-(K+Z)*(A+V*B)| ≤ D*Q := by
    apply abs_le.mpr
    rw [show D*Q = Q/(2*L)+V*(K+1)*Q by dsimp [D]; ring]
    constructor <;> nlinarith only [small,cancel,bcap,mul_nonneg (by positivity : 0 ≤ K+Z) (mul_nonneg hV.le b0),
      mul_nonneg (by positivity : 0 ≤ V*(K+1)) q0,div_nonneg q0 (by positivity : (0:ℝ) ≤ 2*L)]
  have iden : 1+2*(K/Z+1)*(-(A+V*B)/2) = (Z-(K+Z)*(A+V*B))/Z := by field_simp; ring
  rw [iden,abs_div,abs_of_pos hZ]
  have sz0 := sqrt_pos.mpr hZ
  have eq : |Z-(K+Z)*(A+V*B)| / Z*sqrt Z = |Z-(K+Z)*(A+V*B)| / sqrt Z := by
    field_simp; nlinarith only [sqz,congrArg (fun v : ℝ => |Z-(K+Z)*(A+V*B)| * v) sqz]
  rw [eq,div_le_div_iff₀ sz0 r0]
  nlinarith only [mul_le_mul_of_nonneg_right absb r0.le,mul_le_mul_of_nonneg_left root hD]
end LipolysisClock

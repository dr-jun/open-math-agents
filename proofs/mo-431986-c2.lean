import OMAStatements.S_mo_431986_c2

-- Problem: Shub-Smale Lemma 2: nonzero critical points of ‖f‖² for generic polynomial systems are not local minima
-- Source: https://lefttosolve.com/p/mo-431986-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Filter Topology MeasureTheory
open OMA.S_mo_431986_c2

namespace OMA.Mo431986C2

private instance instIsAddLeftInvariantPi {ι G : Type*} [Fintype ι] [AddGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [ContinuousAdd G]
    (μ : ι → Measure G) [∀ i, Measure.IsAddLeftInvariant (μ i)] [∀ i, SigmaFinite (μ i)] :
    Measure.IsAddLeftInvariant (Measure.pi μ) := by
  constructor; intro g
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_const_add g) (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : ι → G => g + x) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => (g i + ·) ⁻¹' s i := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => measure_preimage_add (μ i) (g i) (s i)

private lemma isAddHaarMeasure_volume_coeff (n d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Coeff n d)) := by
  have hC : Measure.IsAddHaarMeasure (volume : Measure ℂ) := by
    have he := Complex.volume_preserving_equiv_real_prod.symm
    have hmap : (volume : Measure (ℝ × ℝ)).map Complex.equivRealProdCLM.symm = (volume : Measure ℂ) :=
      he.map_eq
    rw [← hmap]
    exact Complex.equivRealProdCLM.symm.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have : Measure.IsAddHaarMeasure (volume : Measure ℂ) := hC
  have : Measure.IsAddLeftInvariant (volume : Measure (Mon n d → ℂ)) :=
    instIsAddLeftInvariantPi (fun _ => volume)
  have : Measure.IsAddHaarMeasure (volume : Measure (Mon n d → ℂ)) := ⟨⟩
  have : Measure.IsAddLeftInvariant (volume : Measure (Coeff n d)) :=
    instIsAddLeftInvariantPi (fun _ => volume)
  exact ⟨⟩

/-- Monomial value `∏ j, z j ^ (m.1 j : ℕ)`. -/
private noncomputable def monVal {n d : ℕ} (m : Mon n d) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∏ j : Fin n, z j ^ (m.1 j : ℕ)

/-- Formal first partial derivative `∂_k (monVal m)`. -/
private noncomputable def monD1 {n d : ℕ} (m : Mon n d) (k : Fin n) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  if (m.1 k : ℕ) = 0 then 0
  else ((m.1 k : ℕ) : ℂ) * z k ^ ((m.1 k : ℕ) - 1) * ∏ j ∈ Finset.univ.erase k, z j ^ (m.1 j : ℕ)

/-- Formal second partial derivative `∂_l ∂_k (monVal m)`. -/
private noncomputable def monD2 {n d : ℕ} (m : Mon n d) (k l : Fin n) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  if l = k then
    if (m.1 k : ℕ) < 2 then 0
    else ((m.1 k : ℕ) : ℂ) * (((m.1 k : ℕ) - 1 : ℕ) : ℂ) * z k ^ ((m.1 k : ℕ) - 2) *
      ∏ j ∈ Finset.univ.erase k, z j ^ (m.1 j : ℕ)
  else
    if (m.1 k : ℕ) = 0 ∨ (m.1 l : ℕ) = 0 then 0
    else ((m.1 k : ℕ) : ℂ) * ((m.1 l : ℕ) : ℂ) *
      z k ^ ((m.1 k : ℕ) - 1) * z l ^ ((m.1 l : ℕ) - 1) *
      ∏ j ∈ (Finset.univ.erase k).erase l, z j ^ (m.1 j : ℕ)

/-- The constant monomial `0`. -/
private def mon0 (n d : ℕ) : Mon n d := ⟨fun _ => ⟨0, Nat.succ_pos d⟩, by simp⟩

/-- The linear monomial `e_k` (for `1 ≤ d`). -/
private def mon1 {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) : Mon n d :=
  ⟨fun j => if j = k then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
    have : ∑ j : Fin n, (((if j = k then (⟨1, by omega⟩ : Fin (d + 1)) else ⟨0, by omega⟩) : Fin (d + 1)) : ℕ) =
        ∑ j : Fin n, if j = k then 1 else 0 := Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [this]; simp [hd]⟩

/-- The quadratic monomial `e_a + e_b` (for `2 ≤ d`). -/
private def mon2 {n d : ℕ} (hd : 2 ≤ d) (a b : Fin n) : Mon n d :=
  ⟨fun j => ⟨(if j = a then 1 else 0) + (if j = b then 1 else 0), by split_ifs <;> omega⟩, by
    have : ∑ j : Fin n, (((if j = a then 1 else 0) + (if j = b then 1 else 0)) : ℕ) =
        (∑ j : Fin n, if j = a then 1 else 0) + (∑ j : Fin n, if j = b then 1 else 0) :=
      Finset.sum_add_distrib
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega⟩

private lemma mon0_ne_mon1 {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) : mon0 n d ≠ mon1 hd k := by
  intro h; have := congrArg (fun m : Mon n d => (m.1 k : ℕ)) h; simp [mon0, mon1] at this

private lemma mon1_inj {n d : ℕ} (hd : 1 ≤ d) {k₁ k₂ : Fin n} (h : mon1 (n := n) hd k₁ = mon1 hd k₂) :
    k₁ = k₂ := by
  by_contra hne
  have := congrArg (fun m : Mon n d => (m.1 k₁ : ℕ)) h
  simp [mon1, hne] at this

private lemma mon0_ne_mon2 {n d : ℕ} (hd : 2 ≤ d) (a b : Fin n) : mon0 n d ≠ mon2 hd a b := by
  intro h; have := congrArg (fun m : Mon n d => (m.1 a : ℕ)) h; simp [mon0, mon2] at this; omega

private lemma mon1_ne_mon2 {n d : ℕ} (hd : 2 ≤ d) (k a b : Fin n) :
    mon1 (by omega : 1 ≤ d) k ≠ mon2 hd a b := by
  intro h
  have hs := congrArg (fun m : Mon n d => ∑ j : Fin n, (m.1 j : ℕ)) h
  have h1 : ∑ j : Fin n, ((mon1 (by omega : 1 ≤ d) k).1 j : ℕ) = 1 := by
    have : ∑ j : Fin n, ((mon1 (by omega : 1 ≤ d) k).1 j : ℕ) = ∑ j : Fin n, if j = k then 1 else 0 :=
      Finset.sum_congr rfl fun j _ => by simp [mon1]; split_ifs <;> rfl
    rw [this]; simp
  have h2 : ∑ j : Fin n, ((mon2 hd a b).1 j : ℕ) = 2 := by
    change ∑ j : Fin n, ((if j = a then 1 else 0) + (if j = b then 1 else 0)) = 2
    rw [Finset.sum_add_distrib]; simp
  omega

private lemma mon2_inj_left {n d : ℕ} (hd : 2 ≤ d) {a b₁ b₂ : Fin n}
    (h : mon2 hd a b₁ = mon2 hd a b₂) : b₁ = b₂ := by
  by_contra hne
  have := congrArg (fun m : Mon n d => (m.1 b₁ : ℕ)) h
  simp [mon2, hne] at this

private lemma monVal_mon0 {n d : ℕ} (z : EuclideanSpace ℂ (Fin n)) : monVal (mon0 n d) z = 1 := by
  simp [monVal, mon0]

private lemma monVal_mon1 {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    monVal (mon1 hd k) z = z k := by
  unfold monVal
  rw [Finset.prod_eq_single k]
  · simp [mon1]
  · intro j _ hne; simp [mon1, hne]
  · intro h; simp at h

private lemma monD1_mon0 {n d : ℕ} (k : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    monD1 (mon0 n d) k z = 0 := by simp [monD1, mon0]

private lemma monD1_mon1 {n d : ℕ} (hd : 1 ≤ d) (k l : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    monD1 (mon1 hd k) l z = if l = k then 1 else 0 := by
  unfold monD1
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte, mon1, Nat.one_ne_zero, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul]
    exact Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  · simp [mon1, hlk]

private lemma monD2_mon0 {n d : ℕ} (k l : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    monD2 (mon0 n d) k l z = 0 := by simp [monD2, mon0]

private lemma monD2_mon1 {n d : ℕ} (hd : 1 ≤ d) (k a b : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    monD2 (mon1 hd k) a b z = 0 := by
  unfold monD2
  by_cases hba : b = a
  · subst hba; simp only [↓reduceIte, mon1]; split_ifs <;> simp
  · simp only [hba, ↓reduceIte, mon1]
    by_cases ha : a = k
    · subst ha; simp [hba]
    · simp [ha]

private lemma monD2_mon2 {n d : ℕ} (hd : 2 ≤ d) (j₀ k a b : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    monD2 (mon2 hd j₀ k) a b z =
      (if a = j₀ ∧ b = k then 1 else 0) + (if a = k ∧ b = j₀ then 1 else 0) := by
  unfold monD2
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte, mon2]
    by_cases haj : b = j₀ <;> by_cases hak : b = k
    · subst haj; have hjk : b = k := hak; subst hjk
      have hp : ∏ j ∈ Finset.univ.erase b, z j ^ ((if j = b then 1 else 0) + (if j = b then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      simp [hp]; norm_num
    · have hjk : j₀ ≠ k := fun h => hak (haj.trans h)
      simp [haj, hak, hjk]
    · have hkj : k ≠ j₀ := fun h => haj (hak.trans h)
      simp [haj, hak, hkj]
    · simp [haj, hak]
  · rw [if_neg hba]
    simp only [mon2]
    by_cases ha1 : a = j₀
    · subst ha1
      by_cases hb2 : b = k
      · subst hb2
        have hp : ∏ j ∈ (Finset.univ.erase a).erase b, z j ^ ((if j = a then 1 else 0) + (if j = b then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
            have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hja, hjb]
        have hab : a ≠ b := Ne.symm hba
        simp [hab, hba, hp]
      · simp [hba, hb2]
    · by_cases ha2 : a = k
      · subst ha2
        by_cases hb1 : b = j₀
        · subst hb1
          have hp : ∏ j ∈ (Finset.univ.erase a).erase b, z j ^ ((if j = b then 1 else 0) + (if j = a then 1 else 0)) = 1 :=
            Finset.prod_eq_one fun j hj => by
              have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
              have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [hja, hjb]
          have hab : a ≠ b := Ne.symm hba
          simp [hab, hba, hp]
        · simp [ha1, hb1, hba]
      · simp [ha1, ha2]

/-- HasDerivAt of `monVal m` along a line `t ↦ θ + (t : ℂ) • v`. -/
private lemma hasDerivAt_monVal_line {n d : ℕ} (m : Mon n d) (θ v : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => monVal m (θ + (s : ℂ) • v))
      (∑ k : Fin n, monD1 m k (θ + (t : ℂ) • v) * v k) t := by
  have hcoord : ∀ j : Fin n,
      HasDerivAt (fun s : ℝ => (θ + (s : ℂ) • v) j ^ (m.1 j : ℕ))
        (if (m.1 j : ℕ) = 0 then 0 else ((m.1 j : ℕ) : ℂ) * (θ + (t : ℂ) • v) j ^ ((m.1 j : ℕ) - 1) * v j) t := by
    intro j
    have hlin : HasDerivAt (fun s : ℝ => θ j + (s : ℂ) * v j) (v j) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const (v j)).const_add (θ j)
    have hlin' : HasDerivAt (fun s : ℝ => (θ + (s : ℂ) • v) j) (v j) t := hlin
    cases hm : (m.1 j : ℕ) with
    | zero => simpa using hasDerivAt_const t (1 : ℂ)
    | succ r =>
      have hp := hlin'.pow (r + 1)
      refine hp.congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
  have hprod := HasDerivAt.finsetProd (u := Finset.univ) (fun j _ => hcoord j)
  have hprod' : HasDerivAt (fun s : ℝ => monVal m (θ + (s : ℂ) • v))
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (θ + (t : ℂ) • v) j ^ (m.1 j : ℕ)) •
        (if (m.1 i : ℕ) = 0 then 0 else ((m.1 i : ℕ) : ℂ) * (θ + (t : ℂ) • v) i ^ ((m.1 i : ℕ) - 1) * v i)) t :=
    hprod.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [monVal])
  refine hprod'.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [monD1]
  by_cases hk : (m.1 k : ℕ) = 0 <;> simp [hk] <;> ring

/-- 2nd derivative of `monVal m` along `t ↦ θ + (t : ℂ) • v` at `t = 0`. -/
private lemma hasDerivAt_monD1_line {n d : ℕ} (m : Mon n d) (k : Fin n) (θ v : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => monD1 m k (θ + (s : ℂ) • v))
      (∑ l : Fin n, monD2 m k l (θ + (t : ℂ) • v) * v l) t := by
  dsimp [monD1]
  by_cases hmk : (m.1 k : ℕ) = 0
  · simp only [hmk, ↓reduceIte]
    have hsum0 : ∑ l : Fin n, monD2 m k l (θ + (t : ℂ) • v) * v l = 0 :=
      Finset.sum_eq_zero fun l _ => by dsimp [monD2]; split_ifs <;> simp_all
    exact (hasDerivAt_const t (0 : ℂ)).congr_deriv hsum0.symm
  · simp only [hmk, ↓reduceIte]
    have hlin : ∀ j : Fin n, HasDerivAt (fun s : ℝ => (θ + (s : ℂ) • v) j) (v j) t := fun j => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const (v j)).const_add (θ j)
    have hfirst : HasDerivAt
        (fun s : ℝ => ((m.1 k : ℕ) : ℂ) * (θ + (s : ℂ) • v) k ^ ((m.1 k : ℕ) - 1))
        (if (m.1 k : ℕ) < 2 then 0
          else ((m.1 k : ℕ) : ℂ) * (((m.1 k : ℕ) - 1 : ℕ) : ℂ) * (θ + (t : ℂ) • v) k ^ ((m.1 k : ℕ) - 2) * v k) t := by
      cases hm : (m.1 k : ℕ) with
      | zero => exact (hmk hm).elim
      | succ r =>
        cases r with
        | zero => simpa using hasDerivAt_const t (1 : ℂ)
        | succ r' =>
          have hp := ((hlin k).pow (r' + 1)).const_mul ((r' + 2 : ℕ) : ℂ)
          rw [show (r' + 1 + 1 : ℕ) - 1 = r' + 1 by omega, if_neg (by omega : ¬(r' + 1 + 1 < 2))]
          refine hp.congr_deriv ?_
          rw [show (r' + 1 + 1 : ℕ) - 2 = r' by omega, show (r' + 1 : ℕ) - 1 = r' by omega]
          push_cast; ring
    have hrest : HasDerivAt
        (fun s : ℝ => ∏ j ∈ Finset.univ.erase k, (θ + (s : ℂ) • v) j ^ (m.1 j : ℕ))
        (∑ l ∈ Finset.univ.erase k,
          (if (m.1 l : ℕ) = 0 then 0
            else ((m.1 l : ℕ) : ℂ) * (θ + (t : ℂ) • v) l ^ ((m.1 l : ℕ) - 1) * v l) *
          ∏ j ∈ (Finset.univ.erase k).erase l, (θ + (t : ℂ) • v) j ^ (m.1 j : ℕ)) t := by
      have hcoord : ∀ j : Fin n,
          HasDerivAt (fun s : ℝ => (θ + (s : ℂ) • v) j ^ (m.1 j : ℕ))
            (if (m.1 j : ℕ) = 0 then 0 else ((m.1 j : ℕ) : ℂ) * (θ + (t : ℂ) • v) j ^ ((m.1 j : ℕ) - 1) * v j) t := by
        intro j
        cases hm : (m.1 j : ℕ) with
        | zero => simpa using hasDerivAt_const t (1 : ℂ)
        | succ r =>
          refine ((hlin j).pow (r + 1)).congr_deriv ?_
          rw [Nat.add_sub_cancel]; push_cast; ring
      have hp := HasDerivAt.finsetProd (u := Finset.univ.erase k) fun j _ => hcoord j
      have hp' : HasDerivAt (fun s : ℝ => ∏ j ∈ Finset.univ.erase k, (θ + (s : ℂ) • v) j ^ (m.1 j : ℕ))
          (∑ i ∈ Finset.univ.erase k,
            (∏ j ∈ (Finset.univ.erase k).erase i, (θ + (t : ℂ) • v) j ^ (m.1 j : ℕ)) •
              if (m.1 i : ℕ) = 0 then 0 else ((m.1 i : ℕ) : ℂ) * (θ + (t : ℂ) • v) i ^ ((m.1 i : ℕ) - 1) * v i) t :=
        hp.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
      exact hp'.congr_deriv (Finset.sum_congr rfl fun l _ => by simp only [smul_eq_mul]; ring)
    refine (hfirst.mul hrest).congr_deriv ?_
    have hsplit : ∑ l : Fin n, monD2 m k l (θ + (t : ℂ) • v) * v l =
        monD2 m k k (θ + (t : ℂ) • v) * v k +
        ∑ l ∈ Finset.univ.erase k, monD2 m k l (θ + (t : ℂ) • v) * v l := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    change _ = ∑ l : Fin n, monD2 m k l (θ + (t : ℂ) • v) * v l
    rw [hsplit]
    congr 1
    · dsimp [monD2]; simp only [↓reduceIte]; split_ifs <;> ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      dsimp [monD2]; simp only [hlk, ↓reduceIte, hmk, false_or]
      split_ifs <;> ring

/-- System Jacobian `J(c, θ) i k = ∂_k f_i(θ)`. -/
private noncomputable def sysJ {n d : ℕ} (c : Coeff n d) (θ : EuclideanSpace ℂ (Fin n)) (i k : Fin n) : ℂ :=
  ∑ m : Mon n d, c i m * monD1 m k θ

/-- System Hessian `H(c, θ) i k l = ∂_l ∂_k f_i(θ)`. -/
private noncomputable def sysH {n d : ℕ} (c : Coeff n d) (θ : EuclideanSpace ℂ (Fin n)) (i k l : Fin n) : ℂ :=
  ∑ m : Mon n d, c i m * monD2 m k l θ

/-- 2nd derivative of `t ↦ normSqSys c (θ + t • v)` (for real `t`, along `v ∈ ℂⁿ`). -/
private lemma normSqSys_line_derivs {n d : ℕ} (c : Coeff n d) (θ v : EuclideanSpace ℂ (Fin n)) :
    let u := sys c θ
    let a : Fin n → ℂ := fun i => ∑ k : Fin n, sysJ c θ i k * v k
    let b : Fin n → ℂ := fun i => ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * v l
    deriv (fun s : ℝ => normSqSys c (θ + (s : ℂ) • v)) 0 =
      2 * ∑ i : Fin n, (starRingEnd ℂ (u i) * a i).re ∧
    deriv (deriv (fun s : ℝ => normSqSys c (θ + (s : ℂ) • v))) 0 =
      2 * ∑ i : Fin n, (‖a i‖ ^ 2 + (starRingEnd ℂ (u i) * b i).re) := by
  have hnorm_eq : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ ^ 2 = ∑ i : Fin n, ((z i).re ^ 2 + (z i).im ^ 2) := by
    intro z; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  let F : ℝ → Fin n → ℂ := fun s i => sys c (θ + (s : ℂ) • v) i
  let A : ℝ → Fin n → ℂ := fun s i => ∑ k : Fin n, sysJ c (θ + (s : ℂ) • v) i k * v k
  let B : ℝ → Fin n → ℂ := fun s i => ∑ k : Fin n, ∑ l : Fin n, sysH c (θ + (s : ℂ) • v) i k l * v k * v l
  have hFd : ∀ s i, HasDerivAt (fun t => F t i) (A s i) s := fun s i => by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      (hasDerivAt_monVal_line m θ v s).const_mul (c i m)
    refine hsum.congr_deriv ?_
    dsimp [A, sysJ]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  have hAd : ∀ s i, HasDerivAt (fun t => A t i) (B s i) s := fun s i => by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
        (hasDerivAt_monD1_line m k θ v s).const_mul (c i m)).mul_const (v k)
    refine hsum.congr_deriv ?_
    dsimp [B, sysH]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hd1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => normSqSys c (θ + (t : ℂ) • v))
      (2 * ∑ i : Fin n, (starRingEnd ℂ (F s i) * A s i).re) s := by
    intro s
    have hfn : (fun t : ℝ => normSqSys c (θ + (t : ℂ) • v)) =
        fun t : ℝ => ∑ i : Fin n, ((F t i).re ^ 2 + (F t i).im ^ 2) := by
      ext t; exact hnorm_eq _
    rw [hfn]
    have hsum_d : HasDerivAt (fun t : ℝ => ∑ i : Fin n, ((F t i).re ^ 2 + (F t i).im ^ 2))
        (∑ i : Fin n, (2 * (F s i).re * (A s i).re + 2 * (F s i).im * (A s i).im)) s := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
      have hre : HasDerivAt (fun t => (F t i).re) (A s i).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hFd s i)
      have him : HasDerivAt (fun t => (F t i).im) (A s i).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hFd s i)
      exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
    refine hsum_d.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]; ring
  constructor
  · have h := (hd1 0).deriv
    simpa [F, A] using h
  · have heq : deriv (fun s : ℝ => normSqSys c (θ + (s : ℂ) • v)) =
        fun s : ℝ => 2 * ∑ i : Fin n, (starRingEnd ℂ (F s i) * A s i).re :=
      funext fun s => (hd1 s).deriv
    rw [heq]
    have hd2 : HasDerivAt (fun s : ℝ => 2 * ∑ i : Fin n, (starRingEnd ℂ (F s i) * A s i).re)
        (2 * ∑ i : Fin n, (‖A 0 i‖ ^ 2 + (starRingEnd ℂ (F 0 i) * B 0 i).re)) 0 := by
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_).const_mul 2
      have hreF : HasDerivAt (fun s => (F s i).re) (A 0 i).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hFd 0 i)
      have himF : HasDerivAt (fun s => (F s i).im) (A 0 i).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hFd 0 i)
      have hreA : HasDerivAt (fun s => (A s i).re) (B 0 i).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hAd 0 i)
      have himA : HasDerivAt (fun s => (A s i).im) (B 0 i).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hAd 0 i)
      have hterm : (fun s => (starRingEnd ℂ (F s i) * A s i).re) =
          fun s => (F s i).re * (A s i).re + (F s i).im * (A s i).im := by
        ext s; simp [Complex.mul_re]
      rw [hterm]
      refine ((hreF.mul hreA).add (himF.mul himA)).congr_deriv ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]; ring
    simpa [F, A, B] using hd2.deriv

/-- Smoothness of `normSqSys c` (in fact `C²` everywhere). -/
private lemma contDiff_normSqSys {n d : ℕ} (c : Coeff n d) : ContDiff ℝ 2 (normSqSys c) := by
  have hnorm_eq : normSqSys c = fun z => ∑ i : Fin n, ((sys c z i).re ^ 2 + (sys c z i).im ^ 2) := by
    ext z; dsimp [normSqSys]; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm_eq]
  refine ContDiff.sum fun i _ => ?_
  have hsys_i : ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) => sys c z i) := by
    dsimp [sys]
    refine ContDiff.sum fun m _ => contDiff_const.mul ?_
    have hprod_cd : ∀ s : Finset (Fin n),
        ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) => ∏ j ∈ s, z j ^ (m.1 j : ℕ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using contDiff_const
      | cons a s ha ih =>
        have ha_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) => z a ^ (m.1 a : ℕ)) :=
          (((EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ).contDiff).pow (m.1 a : ℕ)
        simpa [Finset.prod_insert ha] using ha_cd.mul ih
    exact hprod_cd Finset.univ
  exact ((Complex.reCLM.contDiff.comp hsys_i).pow 2).add ((Complex.imCLM.contDiff.comp hsys_i).pow 2)

/-- 2nd derivative of `t ↦ g (θ + t • v)` equals `fderiv ℝ (fderiv ℝ g) θ v v`. -/
private lemma second_deriv_line {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (θ v : EuclideanSpace ℂ (Fin n)) :
    deriv (deriv (fun s : ℝ => g (θ + s • v))) 0 = fderiv ℝ (fderiv ℝ g) θ v v := by
  have hd1 : deriv (fun s : ℝ => g (θ + s • v)) = fun s : ℝ => fderiv ℝ g (θ + s • v) v := by
    ext s
    have h1 := (hg.differentiable (by norm_num) (θ + s • v)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => θ + t • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v |>.const_add θ
    exact (h1.comp_hasDerivAt s h2).deriv
  rw [hd1]
  have hf' : DifferentiableAt ℝ (fderiv ℝ g) θ :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) θ
  have hcomp := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const v θ)
  have hcomp0 : HasFDerivAt (fun w => fderiv ℝ g w v) ((fderiv ℝ (fderiv ℝ g) θ).flip v)
      (θ + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hcomp.congr_fderiv (by ext u; simp)
  have hline0 : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add θ
  exact (hcomp0.comp_hasDerivAt (0 : ℝ) hline0).deriv

/-- If `θ` is a local minimum of a `C²` function `g`, then its Hessian is PSD. -/
private lemma hess_nonneg_of_isLocalMin {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {θ : EuclideanSpace ℂ (Fin n)} (hmin : IsLocalMin g θ)
    (v : EuclideanSpace ℂ (Fin n)) : 0 ≤ fderiv ℝ (fderiv ℝ g) θ v v := by
  rw [← second_deriv_line hg θ v]
  by_contra hneg
  push Not at hneg
  let φ : ℝ → ℝ := fun s => g (θ + s • v)
  have hφ_cd : ContDiff ℝ 2 φ := hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_min : IsLocalMin φ 0 := by
    have hcont : ContinuousAt (fun s : ℝ => θ + s • v) 0 := by fun_prop
    have hev : ∀ᶠ s : ℝ in 𝓝 0, g θ ≤ g (θ + s • v) :=
      hcont.tendsto.eventually (by simpa [IsLocalMin, IsMinFilter] using hmin)
    simpa [IsLocalMin, IsMinFilter, φ] using hev
  have hd0 : deriv φ 0 = 0 := hφ_min.deriv_eq_zero
  have hd_diff : DifferentiableAt ℝ (deriv φ) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp 0
      ((hφ_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0).hasFDerivAt).differentiableAt
  have hslope : Tendsto (fun t : ℝ => (deriv φ t - deriv φ 0) / (t - 0)) (𝓝[>] 0) (𝓝 (deriv (deriv φ) 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd_diff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ ht => ne_of_gt ht)
    exact h.congr fun t => by simp [slope_def_field]
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv φ t < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht0
    rw [hd0, sub_zero, sub_zero] at ht
    rcases div_neg_iff.mp ht with ⟨_, hneg'⟩ | ⟨hneg', _⟩
    · exact absurd hneg' (not_lt_of_gt ht0)
    · exact hneg'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hφ_min
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
  set r := min δ δ' / 2
  have hr_pos : 0 < r := by positivity
  have hanti : StrictAntiOn φ (Set.Icc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r) (hφ_cd.continuous.continuousOn) fun t ht => ?_
    rw [interior_Icc] at ht
    have hdist : dist t 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      have : r < δ' := by dsimp [r]; linarith [min_le_right δ δ', hδ_pos, hδ'_pos]
      linarith [ht.2]
    exact hδ' hdist ht.1
  have hlt : φ r < φ 0 := hanti ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos
  have hle : φ 0 ≤ φ r := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_pos.le]
    dsimp [r]; linarith [min_le_left δ δ', hδ_pos, hδ'_pos])
  linarith

/-- Symmetric bilinear form `B` with `B w w ≥ 0` and `B v v = 0` satisfies `B v w = 0`. -/
private lemma bil_eq_zero_of_psd_diag_zero {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ)
    (hsym : ∀ v w, B v w = B w v) (hpsd : ∀ w, 0 ≤ B w w)
    {v : EuclideanSpace ℂ (Fin n)} (hvv : B v v = 0) (w : EuclideanSpace ℂ (Fin n)) :
    B v w = 0 := by
  by_contra hne
  let t : ℝ := -B w w / (2 * B v w)
  have h := hpsd (w + t • v)
  have hexp : B (w + t • v) (w + t • v) = B w w + 2 * t * B v w + t ^ 2 * B v v := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym w v]
    ring
  rw [hexp, hvv] at h
  -- Take t shifted slightly in the negative direction of B v w
  let t' : ℝ := -(B w w + 1) / (2 * B v w)
  have h' := hpsd (w + t' • v)
  have hexp' : B (w + t' • v) (w + t' • v) = B w w + 2 * t' * B v w + t' ^ 2 * B v v := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym w v]
    ring
  rw [hexp', hvv] at h'
  have hval : B w w + 2 * t' * B v w = -1 := by dsimp [t']; field_simp [hne]; ring
  linarith

/-- Necessary algebraic conditions at a nonzero local minimum of `normSqSys c`:
`u = sys c θ ≠ 0`, `J(θ)ᴴ u = 0`, `∃ v ≠ 0, J(θ) v = 0 ∧ (∑ ū_i H_i(θ)) v = 0`. -/
private lemma crit_min_conditions {n d : ℕ} (c : Coeff n d) (θ : EuclideanSpace ℂ (Fin n))
    (hθ_ne : sys c θ ≠ 0) (hcrit : fderiv ℝ (normSqSys c) θ = 0)
    (hmin : IsLocalMin (normSqSys c) θ) :
    (∀ k : Fin n, ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * sysJ c θ i k = 0) ∧
    ∃ v : EuclideanSpace ℂ (Fin n), v ≠ 0 ∧
      (∀ i : Fin n, ∑ k : Fin n, sysJ c θ i k * v k = 0) ∧
      (∀ l : Fin n, ∑ k : Fin n, (∑ i : Fin n, starRingEnd ℂ (sys c θ i) * sysH c θ i k l) * v k = 0) := by
  have hcd := contDiff_normSqSys c
  have hre_zero : ∀ w : EuclideanSpace ℂ (Fin n),
      ∑ i : Fin n, (starRingEnd ℂ (sys c θ i) * (∑ k : Fin n, sysJ c θ i k * w k)).re = 0 := by
    intro w
    have h1 := (normSqSys_line_derivs c θ w).1
    have h2 : deriv (fun s : ℝ => normSqSys c (θ + (s : ℂ) • w)) 0 = 0 := by
      have hd : HasFDerivAt (normSqSys c) (fderiv ℝ (normSqSys c) θ) (θ + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]; exact (hcd.differentiable (by norm_num) θ).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => θ + s • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add θ
      have := (hd.comp_hasDerivAt (0 : ℝ) hl).deriv
      change deriv (fun s : ℝ => normSqSys c (θ + s • w)) 0 = _ at this
      rw [hcrit] at this; simpa [Complex.real_smul] using this
    linarith
  have horth : ∀ w : EuclideanSpace ℂ (Fin n),
      ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * (∑ k : Fin n, sysJ c θ i k * w k) = 0 := by
    intro w
    apply Complex.ext
    · simpa using hre_zero w
    · have hi := hre_zero (Complex.I • w)
      have heq : (∑ i : Fin n, starRingEnd ℂ (sys c θ i) * (∑ k : Fin n, sysJ c θ i k * (Complex.I • w) k)) =
          Complex.I * ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * (∑ k : Fin n, sysJ c θ i k * w k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hi' : (∑ i : Fin n, starRingEnd ℂ (sys c θ i) * (∑ k : Fin n, sysJ c θ i k * (Complex.I • w) k)).re = 0 := by
        rw [Complex.re_sum]; exact hi
      rw [heq, Complex.mul_re, Complex.I_re, Complex.I_im] at hi'
      simpa using hi'
  have hJtu : ∀ k : Fin n, ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * sysJ c θ i k = 0 := by
    intro k
    have h := horth (EuclideanSpace.single k 1)
    rw [show (∑ i : Fin n, starRingEnd ℂ (sys c θ i) *
        ∑ j : Fin n, sysJ c θ i j * (EuclideanSpace.single k (1 : ℂ)) j) =
        ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * sysJ c θ i k by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; simp [PiLp.single_apply, hne]
      · intro h; simp at h] at h
    exact h
  refine ⟨hJtu, ?_⟩
  -- J(θ) is not surjective (sys c θ ≠ 0 is orthogonal to its range), hence has a nonzero kernel vector v!
  let Jmap : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.mulVecLin (sysJ c θ)
  have hnot_surj : ¬ Function.Surjective Jmap := by
    intro hsurj
    obtain ⟨w, hw⟩ := hsurj (fun i => sys c θ i)
    have h := horth (WithLp.toLp 2 w)
    have heq : ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * (∑ k : Fin n, sysJ c θ i k * w k) =
        ∑ i : Fin n, (‖sys c θ i‖ ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwi : ∑ k : Fin n, sysJ c θ i k * w k = sys c θ i := congrFun hw i
      rw [hwi, Complex.conj_mul']
    rw [heq] at h
    have hreal : ∑ i : Fin n, ‖sys c θ i‖ ^ 2 = 0 := by exact_mod_cast h
    have hzero : ‖sys c θ‖ ^ 2 = 0 := by rwa [EuclideanSpace.norm_sq_eq]
    exact hθ_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hnot_inj : ¬ Function.Injective Jmap := fun hinj =>
    hnot_surj (LinearMap.injective_iff_surjective.mp hinj)
  have hker_ne : LinearMap.ker Jmap ≠ ⊥ := fun hk => hnot_inj (LinearMap.ker_eq_bot.mp hk)
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v₀
  have hv_ne : v ≠ 0 := fun h => hv₀_ne (by ext k; exact congrArg (fun x : EuclideanSpace ℂ (Fin n) => x k) h)
  have hJv : ∀ i : Fin n, ∑ k : Fin n, sysJ c θ i k * v k = 0 := fun i => congrFun hv₀_ker i
  refine ⟨v, hv_ne, hJv, ?_⟩
  -- Use PSD Hessian at θ: B v v = 0 and B (I • v) (I • v) = -B v v, so B v v = 0, hence B v w = 0 for all w!
  let B := fderiv ℝ (fderiv ℝ (normSqSys c)) θ
  have hsym : ∀ x y, B x y = B y x := fun x y => by
    exact (hcd.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq x y
  have hpsd : ∀ w, 0 ≤ B w w := fun w => hess_nonneg_of_isLocalMin hcd hmin w
  have hBvv_eq : B v v = 2 * ∑ i : Fin n,
      (starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * v l).re := by
    rw [← second_deriv_line hcd θ v]
    have h := (normSqSys_line_derivs c θ v).2
    simpa [hJv, Complex.real_smul] using h
  have hBivv_eq : B (Complex.I • v) (Complex.I • v) = -B v v := by
    rw [← second_deriv_line hcd θ (Complex.I • v)]
    have h := (normSqSys_line_derivs c θ (Complex.I • v)).2
    have hJiv : ∀ i : Fin n, ∑ k : Fin n, sysJ c θ i k * (Complex.I • v) k = 0 := fun i => by
      simp_rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
      calc ∑ k : Fin n, sysJ c θ i k * Complex.I * v k
          = Complex.I * ∑ k : Fin n, sysJ c θ i k * v k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hJv i, mul_zero]
    rw [hBvv_eq]
    have hneg : ∑ i : Fin n, (starRingEnd ℂ (sys c θ i) *
        ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * (Complex.I • v) k * (Complex.I • v) l).re =
        -∑ i : Fin n, (starRingEnd ℂ (sys c θ i) *
        ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * v l).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hII : ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * (Complex.I • v) k * (Complex.I • v) l =
          -∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * v l := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
        simp only [PiLp.smul_apply, smul_eq_mul]
        calc sysH c θ i k l * (Complex.I * v k) * (Complex.I * v l)
            = (Complex.I * Complex.I) * (sysH c θ i k l * v k * v l) := by ring
          _ = -(sysH c θ i k l * v k * v l) := by rw [Complex.I_mul_I]; ring
      rw [hII, mul_neg, Complex.neg_re]
    have := h
    simp only [hJiv, norm_zero, sq, mul_zero, zero_add] at this
    rw [show (fun s : ℝ => normSqSys c (θ + s • (Complex.I • v))) =
        fun s : ℝ => normSqSys c (θ + (s : ℂ) • (Complex.I • v)) from rfl, this, hneg]; ring
  have hBvv : B v v = 0 := by linarith [hpsd v, hpsd (Complex.I • v), hBivv_eq]
  have hBvw : ∀ w, B v w = 0 := fun w => bil_eq_zero_of_psd_diag_zero B hsym hpsd hBvv w
  -- Compute B v w = 2 Re ∑ ū_i ∑_{k,l} H_i(k,l) v_k w_l using polarization!
  have hpol : ∀ w : EuclideanSpace ℂ (Fin n),
      ∑ i : Fin n, (starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * w l).re = 0 := by
    intro w
    have h1 : B (v + w) (v + w) = B v v + 2 * B v w + B w w := by
      simp only [map_add, ContinuousLinearMap.add_apply, hsym w v]; ring
    rw [hBvv, hBvw w] at h1
    have h2 : B (v + w) (v + w) - B w w = 0 := by linarith
    have hd_vw := (normSqSys_line_derivs c θ (v + w)).2
    have hd_w := (normSqSys_line_derivs c θ w).2
    have hJvw : ∀ i : Fin n, ∑ k : Fin n, sysJ c θ i k * (v + w) k =
        ∑ k : Fin n, sysJ c θ i k * w k := fun i => by
      simp_rw [PiLp.add_apply, mul_add, Finset.sum_add_distrib, hJv i, zero_add]
    have hHsym : ∀ i k l, sysH c θ i k l = sysH c θ i l k := fun i k l => by
      dsimp [sysH]; refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; dsimp [monD2]
      by_cases hlk : l = k
      · subst hlk; simp
      · have hkl : k ≠ l := Ne.symm hlk
        simp only [hlk, hkl, ↓reduceIte]
        by_cases h0 : (m.1 k : ℕ) = 0 ∨ (m.1 l : ℕ) = 0
        · rw [if_pos h0, if_pos h0.symm]
        · rw [if_neg h0, if_neg (fun h => h0 h.symm)]
          rw [Finset.erase_right_comm]; ring
    have hBdiff : B (v + w) (v + w) - B w w = B v v +
        4 * ∑ i : Fin n, (starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * w l).re := by
      rw [← second_deriv_line hcd θ (v + w), ← second_deriv_line hcd θ w, hBvv_eq]
      rw [show (fun s : ℝ => normSqSys c (θ + s • (v + w))) =
          fun s : ℝ => normSqSys c (θ + (s : ℂ) • (v + w)) from rfl, hd_vw,
        show (fun s : ℝ => normSqSys c (θ + s • w)) =
          fun s : ℝ => normSqSys c (θ + (s : ℂ) • w) from rfl, hd_w]
      simp_rw [hJvw]
      have hsub : (∑ i : Fin n, (‖∑ k, sysJ c θ i k * w k‖ ^ 2 +
            (starRingEnd ℂ (sys c θ i) * ∑ k, ∑ l, sysH c θ i k l * (v + w) k * (v + w) l).re)) -
          (∑ i : Fin n, (‖∑ k, sysJ c θ i k * w k‖ ^ 2 +
            (starRingEnd ℂ (sys c θ i) * ∑ k, ∑ l, sysH c θ i k l * w k * w l).re)) =
          (∑ i : Fin n, (starRingEnd ℂ (sys c θ i) * ∑ k, ∑ l, sysH c θ i k l * v k * v l).re) +
          2 * ∑ i : Fin n, (starRingEnd ℂ (sys c θ i) * ∑ k, ∑ l, sysH c θ i k l * v k * w l).re := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcross : ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * w k * v l =
            ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * w l := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hHsym]; ring
        have hexp : ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * (v + w) k * (v + w) l =
            (∑ k, ∑ l, sysH c θ i k l * v k * v l) +
            2 * (∑ k, ∑ l, sysH c θ i k l * v k * w l) +
            (∑ k, ∑ l, sysH c θ i k l * w k * w l) := by
          calc _ = ∑ k, ∑ l, (sysH c θ i k l * v k * v l + sysH c θ i k l * v k * w l +
                    sysH c θ i k l * w k * v l + sysH c θ i k l * w k * w l) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                  simp only [PiLp.add_apply]; ring
            _ = (∑ k, ∑ l, sysH c θ i k l * v k * v l) + (∑ k, ∑ l, sysH c θ i k l * v k * w l) +
                (∑ k, ∑ l, sysH c θ i k l * w k * v l) + (∑ k, ∑ l, sysH c θ i k l * w k * w l) := by
                simp only [Finset.sum_add_distrib]
            _ = _ := by rw [hcross]; ring
        rw [hexp, mul_add, mul_add, Complex.add_re, Complex.add_re]
        rw [show (starRingEnd ℂ (sys c θ i) * (2 * ∑ k, ∑ l, sysH c θ i k l * v k * w l)).re =
            2 * (starRingEnd ℂ (sys c θ i) * ∑ k, ∑ l, sysH c θ i k l * v k * w l).re by
          rw [show starRingEnd ℂ (sys c θ i) * (2 * ∑ k, ∑ l, sysH c θ i k l * v k * w l) =
              ((2 : ℝ) : ℂ) * (starRingEnd ℂ (sys c θ i) * ∑ k, ∑ l, sysH c θ i k l * v k * w l) by push_cast; ring,
            Complex.re_ofReal_mul]]
        ring
      linarith
    rw [hBvv] at hBdiff; linarith
  intro l
  have hsum_eq : ∀ w : EuclideanSpace ℂ (Fin n),
      ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ t : Fin n, sysH c θ i k t * v k * w t = 0 := by
    intro w
    apply Complex.ext
    · simpa [Complex.re_sum] using hpol w
    · have hi := hpol (Complex.I • w)
      have heq : ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ t : Fin n, sysH c θ i k t * v k * (Complex.I • w) t =
          Complex.I * ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ t : Fin n, sysH c θ i k t * v k * w t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
      rw [← Complex.re_sum, heq, Complex.mul_re, Complex.I_re, Complex.I_im] at hi
      simpa using hi
  have hl := hsum_eq (EuclideanSpace.single l 1)
  have hsimp : ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ t : Fin n,
      sysH c θ i k t * v k * (EuclideanSpace.single l (1 : ℂ)) t =
      ∑ k : Fin n, (∑ i : Fin n, starRingEnd ℂ (sys c θ i) * sysH c θ i k l) * v k := by
    calc _ = ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, sysH c θ i k l * v k := by
            refine Finset.sum_congr rfl fun i _ => ?_; congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single l]
            · simp
            · intro t _ hne; simp [EuclideanSpace.single_apply, hne]
            · intro h; simp at h
      _ = ∑ i : Fin n, ∑ k : Fin n, starRingEnd ℂ (sys c θ i) * sysH c θ i k l * v k := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin n, ∑ i : Fin n, starRingEnd ℂ (sys c θ i) * sysH c θ i k l * v k := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  rwa [hsimp] at hl

/-- Measure-zero lemma for the `d = 1` case: almost every system has invertible linear part. -/
private lemma ae_det_ne_zero_d1 {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ c : Coeff n 1 ∂volume, Matrix.det (fun i k : Fin n => c i (mon1 le_rfl k)) ≠ 0 := by
  let bad : Set (Coeff n 1) := {c | Matrix.det (fun i k : Fin n => c i (mon1 le_rfl k)) = 0}
  suffices hbad : volume bad = 0 by
    rw [ae_iff]; exact measure_mono_null (fun c hc => by simpa [bad] using hc) hbad
  have hcover : bad ⊆ ⋃ j₀ : Fin n,
      let S : Set (Coeff n 1) := {x | x j₀ (mon1 le_rfl j₀) = 0}
      let Φ : Coeff n 1 → Coeff n 1 := fun x i m =>
        if m = mon1 le_rfl j₀ then
          -∑ k ∈ Finset.univ.erase j₀, x i (mon1 le_rfl k) * (if k = j₀ then 1 else x k (mon1 le_rfl j₀))
        else x i m
      Φ '' S := by
    intro c hc
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hc
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, w j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    refine Set.mem_iUnion.mpr ⟨j₀, ?_⟩
    let v : Fin n → ℂ := fun k => w k / w j₀
    have hvj₀ : v j₀ = 1 := div_self hj₀
    have hMv : ∀ i : Fin n, ∑ k : Fin n, c i (mon1 le_rfl k) * v k = 0 := by
      intro i
      have hi : ∑ k : Fin n, c i (mon1 le_rfl k) * w k = 0 := congrFun hw_ker i
      calc ∑ k : Fin n, c i (mon1 le_rfl k) * (w k / w j₀)
          = (∑ k : Fin n, c i (mon1 le_rfl k) * w k) / w j₀ := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hi, zero_div]
    let x : Coeff n 1 := fun i m =>
      if m = mon1 le_rfl j₀ then
        if i = j₀ then 0 else v i
      else c i m
    refine ⟨x, by simp [x], ?_⟩
    funext i m
    by_cases hm : m = mon1 le_rfl j₀
    · subst hm
      simp only [↓reduceIte]
      have hsum := hMv i
      rw [show (Finset.univ : Finset (Fin n)) = insert j₀ (Finset.univ.erase j₀) by ext k; simp [em],
        Finset.sum_insert (Finset.notMem_erase j₀ _), hvj₀, mul_one] at hsum
      have hterm : ∑ k ∈ Finset.univ.erase j₀, x i (mon1 le_rfl k) * (if k = j₀ then 1 else x k (mon1 le_rfl j₀)) =
          ∑ k ∈ Finset.univ.erase j₀, c i (mon1 le_rfl k) * v k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        have hne_m : mon1 (n := n) le_rfl k ≠ mon1 le_rfl j₀ := fun h => hkj (mon1_inj le_rfl h)
        simp [x, hkj, hne_m]
      rw [hterm]; linear_combination -hsum
    · simp [x, hm]
  refine measure_mono_null hcover (measure_iUnion_null fun j₀ => ?_)
  dsimp only
  let S : Set (Coeff n 1) := {x | x j₀ (mon1 le_rfl j₀) = 0}
  have hS_zero : volume S = 0 := by
    have := isAddHaarMeasure_volume_coeff n 1
    let p : Coeff n 1 →ₗ[ℝ] ℂ :=
      { toFun := fun x => x j₀ (mon1 le_rfl j₀)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hS_eq : S = (LinearMap.ker p : Set (Coeff n 1)) := rfl
    rw [hS_eq]
    refine Measure.addHaar_submodule volume (LinearMap.ker p) ?_
    intro htop
    let x0 : Coeff n 1 := fun _ _ => 1
    have : x0 ∈ LinearMap.ker p := htop ▸ Submodule.mem_top
    have : (1 : ℂ) = 0 := this
    exact one_ne_zero this
  have hdiff : Differentiable ℝ (fun x : Coeff n 1 => fun i m =>
      if m = mon1 le_rfl j₀ then
        -∑ k ∈ Finset.univ.erase j₀, x i (mon1 le_rfl k) * (if k = j₀ then 1 else x k (mon1 le_rfl j₀))
      else x i m) := by
    have hcoord : ∀ a b, Differentiable ℝ (fun x : Coeff n 1 => x a b) := fun a b x =>
      differentiableAt_pi.mp (differentiableAt_pi.mp differentiableAt_id a) b
    refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun m => ?_
    by_cases hm : m = mon1 le_rfl j₀
    · simp only [hm, ↓reduceIte]
      refine Differentiable.neg (Differentiable.fun_sum fun k _ => ?_)
      have h2 : Differentiable ℝ (fun x : Coeff n 1 => if k = j₀ then (1 : ℂ) else x k (mon1 le_rfl j₀)) := by
        split_ifs
        · exact differentiable_const 1
        · exact hcoord k (mon1 le_rfl j₀)
      exact (hcoord i (mon1 le_rfl k)).mul h2
    · simp only [hm, ↓reduceIte]
      exact hcoord i m
  have := isAddHaarMeasure_volume_coeff n 1
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff.differentiableOn hS_zero

/-- Measure-zero lemma for `d ≥ 2`: almost every system has no nonzero critical local minimum. -/
private lemma ae_no_nonzero_localMin_d2 {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) :
    ∀ᵐ c : Coeff n d ∂volume,
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ := by
  have hd1 : 1 ≤ d := by omega
  let bad : Set (Coeff n d) :=
    {c | ∃ θ, sys c θ ≠ 0 ∧ fderiv ℝ (normSqSys c) θ = 0 ∧ IsLocalMin (normSqSys c) θ}
  suffices hbad : volume bad = 0 by
    rw [ae_iff]; exact measure_mono_null (fun c hc => by push Not at hc; exact hc) hbad
  -- For each pair (i₀, j₀), construct an explicit ℝ-differentiable map Φ : U → Coeff n d with volume U = 0!
  let isFixed (i₀ j₀ : Fin n) (i : Fin n) (m : Mon n d) : Prop :=
    m = mon0 n d ∨ m = mon1 hd1 j₀ ∨
      (i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon1 hd1 k) ∨
      (i = i₀ ∧ ∃ k : Fin n, m = mon2 hd j₀ k)
  classical
  let cRestFn (i₀ j₀ : Fin n) (x : Coeff n d) : Coeff n d := fun i m =>
    if isFixed i₀ j₀ i m then 0 else x i m
  let step2 (i₀ j₀ : Fin n) (θ : EuclideanSpace ℂ (Fin n)) (u v : Fin n → ℂ) (cRest : Coeff n d) : Coeff n d :=
    let ub : ℂ := starRingEnd ℂ (u i₀)
    let c2_off : Fin n → ℂ := fun k =>
      -(∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t k * v t) / ub
    let c2_diag : ℂ :=
      -((∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t j₀ * v t) +
        ub * ∑ k ∈ Finset.univ.erase j₀, c2_off k * v k) / (2 * ub)
    fun i m =>
      if i = i₀ ∧ m = mon2 hd j₀ j₀ then c2_diag
      else if h : i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon2 hd j₀ k then
        c2_off (Classical.choose h.2)
      else cRest i m
  let step1r (i₀ j₀ : Fin n) (θ : EuclideanSpace ℂ (Fin n)) (u : Fin n → ℂ) (cM : Coeff n d) : Coeff n d :=
    let ub : ℂ := starRingEnd ℂ (u i₀)
    fun i m =>
      if h : i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon1 hd1 k then
        -(∑ a : Fin n, starRingEnd ℂ (u a) * sysJ cM θ a (Classical.choose h.2)) / ub
      else cM i m
  let step1 (j₀ : Fin n) (θ : EuclideanSpace ℂ (Fin n)) (v : Fin n → ℂ) (cM : Coeff n d) : Coeff n d :=
    fun i m =>
      if m = mon1 hd1 j₀ then -(∑ k : Fin n, sysJ cM θ i k * v k) else cM i m
  let step0 (θ : EuclideanSpace ℂ (Fin n)) (u : Fin n → ℂ) (cM : Coeff n d) : Coeff n d :=
    fun i m =>
      if m = mon0 n d then u i - sys cM θ i else cM i m
  let Φ (i₀ j₀ : Fin n) (x : Coeff n d) : Coeff n d :=
    let θ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k => x k (mon0 n d)
    let u : Fin n → ℂ := fun i => x i (mon1 hd1 j₀)
    let v : Fin n → ℂ := fun k => if k = j₀ then 1 else x i₀ (mon1 hd1 k)
    step0 θ u (step1 j₀ θ v (step1r i₀ j₀ θ u (step2 i₀ j₀ θ u v (cRestFn i₀ j₀ x))))
  let U (i₀ j₀ : Fin n) : Set (Coeff n d) :=
    {x | x i₀ (mon2 hd j₀ j₀) = 0 ∧ x i₀ (mon1 hd1 j₀) ≠ 0}
  have hcover : bad ⊆ ⋃ p : Fin n × Fin n, Φ p.1 p.2 '' U p.1 p.2 := by
    intro c ⟨θ, hθ_ne, hcrit, hmin⟩
    obtain ⟨hJtu, v, hv_ne, hJv, hHv⟩ := crit_min_conditions c θ hθ_ne hcrit hmin
    let u : Fin n → ℂ := fun i => sys c θ i
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hθ_ne (by ext i; exact h i)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (by ext k; exact h k)
    let v' : Fin n → ℂ := fun k => v k / v j₀
    have hv'j₀ : v' j₀ = 1 := div_self hj₀
    have hJv' : ∀ i : Fin n, ∑ k : Fin n, sysJ c θ i k * v' k = 0 := fun i => by
      calc ∑ k : Fin n, sysJ c θ i k * (v k / v j₀)
          = (∑ k : Fin n, sysJ c θ i k * v k) / v j₀ := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hJv i, zero_div]
    have hHv' : ∀ l : Fin n, ∑ k : Fin n, (∑ i : Fin n, starRingEnd ℂ (u i) * sysH c θ i k l) * v' k = 0 := fun l => by
      calc _ = (∑ k : Fin n, (∑ i : Fin n, starRingEnd ℂ (u i) * sysH c θ i k l) * v k) / v j₀ := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hHv l, zero_div]
    let x : Coeff n d := fun i m =>
      if m = mon0 n d then θ i
      else if m = mon1 hd1 j₀ then u i
      else if h : i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon1 hd1 k then
        v' (Classical.choose h.2)
      else if i = i₀ ∧ m = mon2 hd j₀ j₀ then 0
      else if i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon2 hd j₀ k then 0
      else c i m
    refine Set.mem_iUnion.mpr ⟨(i₀, j₀), x, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hne0 : mon2 (n := n) hd j₀ j₀ ≠ mon0 n d := (mon0_ne_mon2 hd j₀ j₀).symm
        have hne1 : mon2 (n := n) hd j₀ j₀ ≠ mon1 hd1 j₀ := (mon1_ne_mon2 hd j₀ j₀ j₀).symm
        have hne1r : ¬(i₀ = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, mon2 (n := n) hd j₀ j₀ = mon1 hd1 k) := by
          rintro ⟨_, k, _, heq⟩; exact mon1_ne_mon2 hd k j₀ j₀ heq.symm
        simp only [x, hne0, hne1, ↓reduceIte]
        rw [dif_neg (by rintro ⟨_, k, _, heq⟩; exact mon1_ne_mon2 hd k j₀ j₀ heq.symm)]
        simp
      · simp [x, (mon0_ne_mon1 hd1 j₀).symm, hi₀]
    · have hub_ne : starRingEnd ℂ (u i₀) ≠ 0 := by simpa using hi₀
      have hθ_eq : (WithLp.toLp 2 fun k => x k (mon0 n d)) = θ := by ext k; simp [x]
      have hu_eq : (fun i => x i (mon1 hd1 j₀)) = u := by ext i; simp [x, (mon0_ne_mon1 hd1 j₀).symm]
      have hv_eq : (fun k => if k = j₀ then (1 : ℂ) else x i₀ (mon1 hd1 k)) = v' := by
        ext k; by_cases hk : k = j₀
        · subst hk; simp [hv'j₀]
        · have hne0 : mon1 (n := n) hd1 k ≠ mon0 n d := (mon0_ne_mon1 hd1 k).symm
          have hne1 : mon1 (n := n) hd1 k ≠ mon1 hd1 j₀ := fun h => hk (mon1_inj hd1 h)
          have hex : ∃ k' ∈ Finset.univ.erase j₀, mon1 (n := n) hd1 k = mon1 hd1 k' :=
            ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩
          simp only [hk, ↓reduceIte, x, hne0, hne1, true_and, hex, ↓reduceDIte]
          congr 1; exact (mon1_inj hd1 (Classical.choose_spec hex).2).symm
      let cRest : Coeff n d := cRestFn i₀ j₀ x
      have hcRest_eq : ∀ i m, cRest i m = if isFixed i₀ j₀ i m then 0 else c i m := by
        intro i m
        change (if isFixed i₀ j₀ i m then 0 else x i m) = if isFixed i₀ j₀ i m then 0 else c i m
        by_cases hf : isFixed i₀ j₀ i m
        · rw [if_pos hf, if_pos hf]
        · rw [if_neg hf, if_neg hf]
          simp only [isFixed, not_or, not_and, not_exists] at hf
          obtain ⟨h0, h1, h1r, h2r⟩ := hf
          simp only [x, h0, h1, ↓reduceIte]
          rw [dif_neg (by rintro ⟨hi, k, hk, hm⟩; exact h1r hi k hk hm),
            if_neg (by rintro ⟨hi, hm⟩; exact h2r hi j₀ hm),
            if_neg (by rintro ⟨hi, k, _, hm⟩; exact h2r hi k hm)]
      have hH_diff : ∀ l : Fin n,
          ∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, (sysH c θ i t l - sysH cRest θ i t l) * v' t =
          if l = j₀ then
            starRingEnd ℂ (u i₀) * (2 * c i₀ (mon2 hd j₀ j₀) +
              ∑ k ∈ Finset.univ.erase j₀, c i₀ (mon2 hd j₀ k) * v' k)
          else starRingEnd ℂ (u i₀) * c i₀ (mon2 hd j₀ l) := by
        intro l
        calc _ = ∑ i : Fin n, starRingEnd ℂ (u i) *
              ∑ m : Mon n d, (c i m - cRest i m) * ∑ t : Fin n, monD2 m t l θ * v' t := by
              refine Finset.sum_congr rfl fun i _ => ?_; congr 1
              dsimp [sysH]; simp_rw [← Finset.sum_sub_distrib, ← sub_mul, Finset.sum_mul]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
          _ = starRingEnd ℂ (u i₀) *
              ∑ k : Fin n, c i₀ (mon2 hd j₀ k) * ∑ t : Fin n, monD2 (mon2 hd j₀ k) t l θ * v' t := by
              rw [Finset.sum_eq_single i₀]
              · congr 1
                have hsub : ∀ m : Mon n d, (c i₀ m - cRest i₀ m) * ∑ t : Fin n, monD2 m t l θ * v' t =
                    if ∃ k : Fin n, m = mon2 hd j₀ k then
                      c i₀ m * ∑ t : Fin n, monD2 m t l θ * v' t
                    else 0 := by
                  intro m
                  rw [hcRest_eq i₀ m]
                  by_cases hm2 : ∃ k : Fin n, m = mon2 hd j₀ k
                  · rw [if_pos hm2, if_pos (Or.inr (Or.inr (Or.inr ⟨rfl, hm2⟩))), sub_zero]
                  · rw [if_neg hm2]
                    by_cases hm0 : m = mon0 n d
                    · subst hm0; simp [monD2_mon0]
                    · by_cases hm1 : m = mon1 hd1 j₀
                      · subst hm1; simp [monD2_mon1]
                      · by_cases hm1r : ∃ k ∈ Finset.univ.erase j₀, m = mon1 hd1 k
                        · obtain ⟨k, _, rfl⟩ := hm1r; simp [monD2_mon1]
                        · have hnf : ¬ isFixed i₀ j₀ i₀ m := by
                            simp only [isFixed, not_or]; exact ⟨hm0, hm1, fun h => hm1r h.2, fun h => hm2 h.2⟩
                          rw [if_neg hnf, sub_self, zero_mul]
                simp_rw [hsub]
                rw [← Finset.sum_filter]
                refine (Finset.sum_bij (fun k _ => mon2 hd j₀ k)
                  (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, rfl⟩)
                  (fun _ _ _ _ h => mon2_inj_left hd h)
                  (fun m hm => by obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hm).2; exact ⟨k, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)).symm
              · intro i _ hne; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
                rw [hcRest_eq i m]
                by_cases h01 : m = mon0 n d ∨ m = mon1 hd1 j₀
                · rcases h01 with rfl | rfl <;> simp [monD2_mon0, monD2_mon1]
                · have hnf : ¬ isFixed i₀ j₀ i m := by
                    simp only [isFixed, not_or]; exact ⟨fun h => h01 (Or.inl h), fun h => h01 (Or.inr h), fun h => hne h.1, fun h => hne h.1⟩
                  rw [if_neg hnf, sub_self, zero_mul]
              · intro h; simp at h
          _ = _ := by
              congr 1
              have hval : ∀ k : Fin n, ∑ t : Fin n, monD2 (mon2 hd j₀ k) t l θ * v' t =
                  (if l = k then 1 else 0) + (if l = j₀ then v' k else 0) := fun k => by
                simp_rw [monD2_mon2, add_mul, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.sum_eq_single j₀]
                  · simp [hv'j₀]
                  · intro t _ hne; simp [hne]
                  · intro h; simp at h
                · rw [Finset.sum_eq_single k]
                  · simp
                  · intro t _ hne; simp [hne]
                  · intro h; simp at h
              simp_rw [hval]
              by_cases hlj : l = j₀
              · rw [if_pos hlj, hlj]
                have hsp : ∑ k : Fin n, c i₀ (mon2 hd j₀ k) * ((if j₀ = k then 1 else 0) + (if j₀ = j₀ then v' k else 0)) =
                    c i₀ (mon2 hd j₀ j₀) * (1 + v' j₀) +
                    ∑ k ∈ Finset.univ.erase j₀, c i₀ (mon2 hd j₀ k) * (0 + v' k) := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
                  congr 1
                  · simp
                  · exact Finset.sum_congr rfl fun k hk => by simp [Ne.symm (Finset.mem_erase.mp hk).1]
                rw [hsp, hv'j₀]; simp only [mul_zero, zero_add, add_zero]; ring
              · rw [if_neg hlj, Finset.sum_eq_single l]
                · simp [hlj]
                · intro k _ hne; simp [hlj, Ne.symm hne]
                · intro h; simp at h
      have hHv_sum : ∀ l : Fin n,
          ∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH c θ i t l * v' t = 0 := fun l => by
        have h := hHv' l
        calc _ = ∑ i : Fin n, ∑ t : Fin n, starRingEnd ℂ (u i) * sysH c θ i t l * v' t :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ t : Fin n, ∑ i : Fin n, starRingEnd ℂ (u i) * sysH c θ i t l * v' t := Finset.sum_comm
          _ = ∑ t : Fin n, (∑ i : Fin n, starRingEnd ℂ (u i) * sysH c θ i t l) * v' t :=
              Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
          _ = 0 := h
      have hc2_off_eq : ∀ k ∈ Finset.univ.erase j₀,
          -(∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t k * v' t) / starRingEnd ℂ (u i₀) =
          c i₀ (mon2 hd j₀ k) := by
        intro k hk
        have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        have hd' := hH_diff k; rw [if_neg hkj] at hd'
        have hsub : ∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, (sysH c θ i t k - sysH cRest θ i t k) * v' t =
            (∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH c θ i t k * v' t) -
            (∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t k * v' t) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hsub, hHv_sum k, zero_sub] at hd'
        exact (div_eq_iff hub_ne).mpr (by linear_combination hd')
      have hc2_diag_eq :
          -((∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t j₀ * v' t) +
            starRingEnd ℂ (u i₀) * ∑ k ∈ Finset.univ.erase j₀, c i₀ (mon2 hd j₀ k) * v' k) /
          (2 * starRingEnd ℂ (u i₀)) = c i₀ (mon2 hd j₀ j₀) := by
        have hd' := hH_diff j₀; rw [if_pos rfl] at hd'
        have hsub : ∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, (sysH c θ i t j₀ - sysH cRest θ i t j₀) * v' t =
            (∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH c θ i t j₀ * v' t) -
            (∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t j₀ * v' t) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hsub, hHv_sum j₀, zero_sub] at hd'
        exact (div_eq_iff (mul_ne_zero (by norm_num) hub_ne)).mpr (by linear_combination hd')
      -- Unfold Φ and match coordinates directly!
      dsimp only [Φ]
      simp only [hθ_eq, hu_eq, hv_eq]
      -- Verify cWith2 matches c except on mon0, mon1 j₀, and (i₀, mon1 (k ≠ j₀))
      have hcW2 : ∀ i m,
          (if i = i₀ ∧ m = mon2 hd j₀ j₀ then
              -((∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t j₀ * v' t) +
                starRingEnd ℂ (u i₀) * ∑ k ∈ Finset.univ.erase j₀,
                  (-(∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t k * v' t) /
                    starRingEnd ℂ (u i₀)) * v' k) / (2 * starRingEnd ℂ (u i₀))
            else if h : i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon2 hd j₀ k then
              -(∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t (Classical.choose h.2) * v' t) /
                starRingEnd ℂ (u i₀)
            else cRest i m) =
          if m = mon0 n d ∨ m = mon1 hd1 j₀ ∨ (i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon1 hd1 k)
          then 0 else c i m := by
        intro i m
        by_cases hd_m : i = i₀ ∧ m = mon2 hd j₀ j₀
        · rcases hd_m with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, if_neg (by
            rintro (h0 | h1 | ⟨_, k, _, hk⟩)
            · exact mon0_ne_mon2 hd j₀ j₀ h0.symm
            · exact mon1_ne_mon2 hd j₀ j₀ j₀ h1.symm
            · exact mon1_ne_mon2 hd k j₀ j₀ hk.symm)]
          rw [show (∑ k ∈ Finset.univ.erase j₀,
              (-(∑ i : Fin n, starRingEnd ℂ (u i) * ∑ t : Fin n, sysH cRest θ i t k * v' t) /
                starRingEnd ℂ (u i)) * v' k) =
            ∑ k ∈ Finset.univ.erase j₀, c i (mon2 hd j₀ k) * v' k from
            Finset.sum_congr rfl fun k hk => by rw [hc2_off_eq k hk], hc2_diag_eq]
        · rw [if_neg hd_m]
          by_cases ho_m : i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon2 hd j₀ k
          · rw [dif_pos ho_m]
            have hspec := Classical.choose_spec ho_m.2
            rcases ho_m with ⟨rfl, _⟩
            rw [if_neg (by
              rintro (h0 | h1 | ⟨_, k', _, hk'⟩)
              · exact mon0_ne_mon2 hd j₀ _ (h0.symm.trans hspec.2)
              · exact mon1_ne_mon2 hd j₀ j₀ _ (h1.symm.trans hspec.2)
              · exact mon1_ne_mon2 hd k' j₀ _ (hk'.symm.trans hspec.2)),
              hc2_off_eq _ hspec.1]
            exact congrArg (c i) hspec.2.symm
          · rw [dif_neg ho_m, hcRest_eq i m]
            have hnot2 : ¬(i = i₀ ∧ ∃ k : Fin n, m = mon2 hd j₀ k) := by
              rintro ⟨hi, k, rfl⟩
              by_cases hk : k = j₀
              · subst hk; exact hd_m ⟨hi, rfl⟩
              · exact ho_m ⟨hi, k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩
            have hiff : isFixed i₀ j₀ i m ↔
                m = mon0 n d ∨ m = mon1 hd1 j₀ ∨ (i = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, m = mon1 hd1 k) := by
              simp [isFixed, hnot2]
            exact if_congr hiff rfl rfl
      -- Rewrite step2, step1r, step1, step0 cleanly in O(1)!
      let cW2 : Coeff n d := fun a b =>
        if b = mon0 n d ∨ b = mon1 hd1 j₀ ∨ (a = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, b = mon1 hd1 k)
        then 0 else c a b
      have hcW2_eq : step2 i₀ j₀ θ u v' cRest = cW2 := by
        funext i m
        dsimp only [step2]
        exact hcW2 i m
      have hcW1r_eq : step1r i₀ j₀ θ u cW2 =
          (fun a b => if b = mon0 n d ∨ b = mon1 hd1 j₀ then 0 else c a b) := by
        funext a b
        dsimp only [step1r]
        by_cases hr : a = i₀ ∧ ∃ k ∈ Finset.univ.erase j₀, b = mon1 hd1 k
        · rw [dif_pos hr]
          have hs := Classical.choose_spec hr.2
          set kc := Classical.choose hr.2
          obtain ⟨rfl, _⟩ := hr
          have hne0 : b ≠ mon0 n d := by rw [hs.2]; exact (mon0_ne_mon1 hd1 _).symm
          have hne1 : b ≠ mon1 hd1 j₀ := by
            rw [hs.2]; exact fun h => (Finset.mem_erase.mp hs.1).1 (mon1_inj hd1 h)
          rw [if_neg (by simp [hne0, hne1])]
          have hrow : -(∑ a' : Fin n, starRingEnd ℂ (u a') * sysJ cW2 θ a' kc) /
              starRingEnd ℂ (u a) = c a (mon1 hd1 kc) := by
            have hk := hs.1
            have hkj : kc ≠ j₀ := (Finset.mem_erase.mp hk).1
            have hdiff : ∑ a' : Fin n, starRingEnd ℂ (u a') *
                (sysJ c θ a' kc - sysJ cW2 θ a' kc) =
                starRingEnd ℂ (u a) * c a (mon1 hd1 kc) := by
              rw [Finset.sum_eq_single a]
              · congr 1; dsimp [sysJ]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (mon1 hd1 kc)]
                · simp [cW2, (mon0_ne_mon1 hd1 _).symm,
                    show mon1 (n := n) hd1 kc ≠ mon1 hd1 j₀ from fun h => hkj (mon1_inj hd1 h),
                    monD1_mon1]
                  intro h; exact absurd rfl (h kc hkj)
                · intro m _ hne
                  by_cases h0 : m = mon0 n d
                  · subst h0; simp [monD1_mon0]
                  · by_cases h1 : m = mon1 hd1 j₀
                    · subst h1; simp [monD1_mon1, hkj]
                    · by_cases h1r : ∃ k' ∈ Finset.univ.erase j₀, m = mon1 hd1 k'
                      · obtain ⟨k', _, rfl⟩ := h1r
                        have : kc ≠ k' := fun h => hne (by rw [h])
                        simp [monD1_mon1, this]
                      · have hnr : ¬∃ k' : Fin n, ¬k' = j₀ ∧ m = mon1 hd1 k' := by
                          rintro ⟨k', hk', hm'⟩; exact h1r ⟨k', Finset.mem_erase.mpr ⟨hk', Finset.mem_univ _⟩, hm'⟩
                        simp [cW2, h0, h1, hnr]
                · intro h; simp at h
              · intro a' _ hne; refine mul_eq_zero_of_right _ ?_
                dsimp [sysJ]; rw [← Finset.sum_sub_distrib]
                refine Finset.sum_eq_zero fun m _ => ?_
                by_cases h0 : m = mon0 n d
                · subst h0; simp [monD1_mon0]
                · by_cases h1 : m = mon1 hd1 j₀
                  · subst h1; simp [monD1_mon1, hkj]
                  · simp [cW2, h0, h1, hne]
              · intro h; simp at h
            have hsub : ∑ a' : Fin n, starRingEnd ℂ (u a') *
                (sysJ c θ a' kc - sysJ cW2 θ a' kc) =
                (∑ a' : Fin n, starRingEnd ℂ (u a') * sysJ c θ a' kc) -
                (∑ a' : Fin n, starRingEnd ℂ (u a') * sysJ cW2 θ a' kc) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a' _ => mul_sub _ _ _
            rw [hsub, hJtu _, zero_sub] at hdiff
            exact (div_eq_iff hub_ne).mpr (by linear_combination hdiff)
          rw [hrow, hs.2]
        · rw [dif_neg hr]; dsimp only [cW2]
          by_cases h0 : b = mon0 n d
          · simp [h0]
          · by_cases h1 : b = mon1 hd1 j₀
            · simp [h1]
            · simp only [h0, h1, false_or, if_false]
              exact if_neg hr
      have hstep1_eq : ∀ cW1r : Coeff n d,
          (∀ a b, cW1r a b = if b = mon0 n d ∨ b = mon1 hd1 j₀ then 0 else c a b) →
          step1 j₀ θ v' cW1r = (fun a b => if b = mon0 n d then 0 else c a b) := by
        intro cW1r hcW1r
        funext a b
        dsimp only [step1]
        by_cases h1 : b = mon1 hd1 j₀
        · subst h1; rw [if_pos rfl, if_neg (mon0_ne_mon1 hd1 j₀).symm]
          have hdiff : ∑ k : Fin n, (sysJ c θ a k - sysJ cW1r θ a k) * v' k = c a (mon1 hd1 j₀) := by
            rw [Finset.sum_eq_single j₀]
            · rw [hv'j₀, mul_one]; dsimp [sysJ]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (mon1 hd1 j₀)]
              · simp [hcW1r, (mon0_ne_mon1 hd1 j₀).symm, monD1_mon1]
              · intro m' _ hne
                by_cases h0 : m' = mon0 n d
                · subst h0; simp [monD1_mon0]
                · simp [hcW1r, h0, hne]
              · intro h; simp at h
            · intro k _ hne; refine mul_eq_zero_of_left ?_ _
              dsimp [sysJ]; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_eq_zero fun m' _ => ?_
              by_cases h0 : m' = mon0 n d
              · subst h0; simp [monD1_mon0]
              · by_cases h1' : m' = mon1 hd1 j₀
                · subst h1'; simp [monD1_mon1, hne]
                · simp [hcW1r, h0, h1']
            · intro h; simp at h
          have hsub : ∑ k : Fin n, (sysJ c θ a k - sysJ cW1r θ a k) * v' k =
              (∑ k : Fin n, sysJ c θ a k * v' k) - (∑ k : Fin n, sysJ cW1r θ a k * v' k) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => sub_mul _ _ _
          rw [hsub, hJv' a, zero_sub] at hdiff
          exact hdiff
        · rw [if_neg h1, hcW1r a b]; simp [h1]
      change step0 θ u (step1 j₀ θ v' (step1r i₀ j₀ θ u (step2 i₀ j₀ θ u v' cRest))) = c
      rw [hcW2_eq, hcW1r_eq, hstep1_eq _ (fun _ _ => rfl)]
      funext i m
      dsimp only [step0]
      by_cases hm0 : m = mon0 n d
      · subst hm0; rw [if_pos rfl]; dsimp [u, sys]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (mon0 n d)]
        · simp [mon0]
        · intro m' _ hne; simp [hne]
        · intro h; simp at h
      · rw [if_neg hm0, if_neg hm0]
  refine measure_mono_null hcover (measure_iUnion_null fun ⟨i₀, j₀⟩ => ?_)
  have hU_zero : volume (U i₀ j₀) = 0 := by
    have := isAddHaarMeasure_volume_coeff n d
    let p : Coeff n d →ₗ[ℝ] ℂ :=
      { toFun := fun x => x i₀ (mon2 hd j₀ j₀)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine measure_mono_null (fun x hx => hx.1) ?_
    change volume (LinearMap.ker p : Set (Coeff n d)) = 0
    refine Measure.addHaar_submodule volume (LinearMap.ker p) fun htop => ?_
    let x0 : Coeff n d := fun _ _ => 1
    have : x0 ∈ LinearMap.ker p := htop ▸ Submodule.mem_top
    have : (1 : ℂ) = 0 := this
    exact one_ne_zero this
  -- Φ i₀ j₀ is ℝ-differentiable at every x ∈ U i₀ j₀ (since only division is by conj (x i₀ (mon1 hd1 j₀)) ≠ 0)
  have hdiff_on : DifferentiableOn ℝ (Φ i₀ j₀) (U i₀ j₀) := by
    intro x hx
    have hub_ne : starRingEnd ℂ (x i₀ (mon1 hd1 j₀)) ≠ 0 := by simpa using hx.2
    have hcoord : ∀ a b, DifferentiableAt ℝ (fun y : Coeff n d => y a b) x := fun a b =>
      differentiableAt_pi.mp (differentiableAt_pi.mp differentiableAt_id a) b
    have hconj : DifferentiableAt ℝ (fun y : Coeff n d => starRingEnd ℂ (y i₀ (mon1 hd1 j₀))) x :=
      Complex.conjCLE.differentiableAt.comp x (hcoord i₀ (mon1 hd1 j₀))
    have hconj_a : ∀ a, DifferentiableAt ℝ (fun y : Coeff n d => starRingEnd ℂ (y a (mon1 hd1 j₀))) x := fun a =>
      Complex.conjCLE.differentiableAt.comp x (hcoord a (mon1 hd1 j₀))
    have hθ_d : ∀ k, DifferentiableAt ℝ (fun y : Coeff n d => (WithLp.toLp 2 fun t => y t (mon0 n d) : EuclideanSpace ℂ (Fin n)) k) x :=
      fun k => hcoord k (mon0 n d)
    have hv_d : ∀ k, DifferentiableAt ℝ (fun y : Coeff n d => if k = j₀ then (1 : ℂ) else y i₀ (mon1 hd1 k)) x := fun k => by
      split_ifs; · exact differentiableAt_const 1
      · exact hcoord i₀ (mon1 hd1 k)
    have hpow_d : ∀ (k : Fin n) (e : ℕ),
        DifferentiableAt ℝ (fun y : Coeff n d => y k (mon0 n d) ^ e) x := fun k e => (hcoord k (mon0 n d)).pow e
    have hprod_d : ∀ (s : Finset (Fin n)) (f : Fin n → Coeff n d → ℂ),
        (∀ j ∈ s, DifferentiableAt ℝ (f j) x) → DifferentiableAt ℝ (fun y => ∏ j ∈ s, f j y) x := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simpa using differentiableAt_const (1 : ℂ)
      | cons a s ha ih =>
        have hstep : DifferentiableAt ℝ (fun y => f a y * ∏ j ∈ s, f j y) x :=
          (hf a (Finset.mem_cons_self a s)).mul (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))
        simpa [Finset.prod_insert ha] using hstep
    have hmonVal_d : ∀ m : Mon n d,
        DifferentiableAt ℝ (fun y : Coeff n d => monVal m (WithLp.toLp 2 fun t => y t (mon0 n d))) x := fun m => by
      unfold monVal; exact hprod_d Finset.univ (fun k y => y k (mon0 n d) ^ (m.1 k : ℕ)) fun k _ => hpow_d k _
    have hmonD1_d : ∀ (m : Mon n d) (k : Fin n),
        DifferentiableAt ℝ (fun y : Coeff n d => monD1 m k (WithLp.toLp 2 fun t => y t (mon0 n d))) x := fun m k => by
      unfold monD1; split_ifs
      · exact differentiableAt_const 0
      · exact ((differentiableAt_const _).mul (hpow_d k _)).mul
          (hprod_d (Finset.univ.erase k) (fun j y => y j (mon0 n d) ^ (m.1 j : ℕ)) fun j _ => hpow_d j _)
    have hmonD2_d : ∀ (m : Mon n d) (k l : Fin n),
        DifferentiableAt ℝ (fun y : Coeff n d => monD2 m k l (WithLp.toLp 2 fun t => y t (mon0 n d))) x := fun m k l => by
      unfold monD2; split_ifs
      · exact differentiableAt_const 0
      · exact (((differentiableAt_const _).mul (differentiableAt_const _)).mul (hpow_d k _)).mul
          (hprod_d (Finset.univ.erase k) (fun j y => y j (mon0 n d) ^ (m.1 j : ℕ)) fun j _ => hpow_d j _)
      · exact differentiableAt_const 0
      · exact ((((differentiableAt_const _).mul (differentiableAt_const _)).mul (hpow_d k _)).mul (hpow_d l _)).mul
          (hprod_d ((Finset.univ.erase k).erase l) (fun j y => y j (mon0 n d) ^ (m.1 j : ℕ)) fun j _ => hpow_d j _)
    have hdiv_conj : ∀ {f : Coeff n d → ℂ}, DifferentiableAt ℝ f x →
        DifferentiableAt ℝ (fun y => f y / starRingEnd ℂ (y i₀ (mon1 hd1 j₀))) x := fun hf => by
      simp_rw [div_eq_mul_inv]
      have hinv : DifferentiableAt ℝ (fun z : ℂ => z⁻¹) (starRingEnd ℂ (x i₀ (mon1 hd1 j₀))) :=
        (hasDerivAt_inv hub_ne).differentiableAt.restrictScalars ℝ
      exact hf.mul (hinv.comp x hconj)
    have hrest_d : ∀ a b, DifferentiableAt ℝ (fun y : Coeff n d => cRestFn i₀ j₀ y a b) x := fun a b => by
      dsimp only [cRestFn]; split_ifs
      · exact differentiableAt_const 0
      · exact hcoord a b
    have hsysH_d : ∀ (f : Coeff n d → Coeff n d),
        (∀ a b, DifferentiableAt ℝ (fun y => f y a b) x) →
        ∀ a k l, DifferentiableAt ℝ (fun y => sysH (f y) (WithLp.toLp 2 fun t => y t (mon0 n d)) a k l) x :=
      fun f hf a k l => DifferentiableAt.fun_sum fun m _ => (hf a m).mul (hmonD2_d m k l)
    have hsysJ_d : ∀ (f : Coeff n d → Coeff n d),
        (∀ a b, DifferentiableAt ℝ (fun y => f y a b) x) →
        ∀ a k, DifferentiableAt ℝ (fun y => sysJ (f y) (WithLp.toLp 2 fun t => y t (mon0 n d)) a k) x :=
      fun f hf a k => DifferentiableAt.fun_sum fun m _ => (hf a m).mul (hmonD1_d m k)
    have hc2off_d : ∀ k, DifferentiableAt ℝ (fun y : Coeff n d =>
        -(∑ a : Fin n, starRingEnd ℂ (y a (mon1 hd1 j₀)) *
          ∑ t : Fin n, sysH (cRestFn i₀ j₀ y) (WithLp.toLp 2 fun s => y s (mon0 n d)) a t k *
            (if t = j₀ then 1 else y i₀ (mon1 hd1 t))) / starRingEnd ℂ (y i₀ (mon1 hd1 j₀))) x := fun k =>
      hdiv_conj ((DifferentiableAt.fun_sum fun a _ => (hconj_a a).mul
        (DifferentiableAt.fun_sum fun t _ => (hsysH_d _ hrest_d a t k).mul (hv_d t))).neg)
    have hc2diag_d : DifferentiableAt ℝ (fun y : Coeff n d =>
        -((∑ a : Fin n, starRingEnd ℂ (y a (mon1 hd1 j₀)) *
          ∑ t : Fin n, sysH (cRestFn i₀ j₀ y) (WithLp.toLp 2 fun s => y s (mon0 n d)) a t j₀ *
            (if t = j₀ then 1 else y i₀ (mon1 hd1 t))) +
          starRingEnd ℂ (y i₀ (mon1 hd1 j₀)) * ∑ k ∈ Finset.univ.erase j₀,
            (-(∑ a : Fin n, starRingEnd ℂ (y a (mon1 hd1 j₀)) *
              ∑ t : Fin n, sysH (cRestFn i₀ j₀ y) (WithLp.toLp 2 fun s => y s (mon0 n d)) a t k *
                (if t = j₀ then 1 else y i₀ (mon1 hd1 t))) / starRingEnd ℂ (y i₀ (mon1 hd1 j₀))) *
              (if k = j₀ then 1 else y i₀ (mon1 hd1 k))) / (2 * starRingEnd ℂ (y i₀ (mon1 hd1 j₀)))) x := by
      have hnum : DifferentiableAt ℝ (fun y : Coeff n d =>
          -((∑ a : Fin n, starRingEnd ℂ (y a (mon1 hd1 j₀)) *
            ∑ t : Fin n, sysH (cRestFn i₀ j₀ y) (WithLp.toLp 2 fun s => y s (mon0 n d)) a t j₀ *
              (if t = j₀ then 1 else y i₀ (mon1 hd1 t))) +
            starRingEnd ℂ (y i₀ (mon1 hd1 j₀)) * ∑ k ∈ Finset.univ.erase j₀,
              (-(∑ a : Fin n, starRingEnd ℂ (y a (mon1 hd1 j₀)) *
                ∑ t : Fin n, sysH (cRestFn i₀ j₀ y) (WithLp.toLp 2 fun s => y s (mon0 n d)) a t k *
                  (if t = j₀ then 1 else y i₀ (mon1 hd1 t))) / starRingEnd ℂ (y i₀ (mon1 hd1 j₀))) *
                (if k = j₀ then 1 else y i₀ (mon1 hd1 k)))) x :=
        ((DifferentiableAt.fun_sum fun a _ => (hconj_a a).mul
          (DifferentiableAt.fun_sum fun t _ => (hsysH_d _ hrest_d a t j₀).mul (hv_d t))).add
          (hconj.mul (DifferentiableAt.fun_sum fun k _ => (hc2off_d k).mul (hv_d k)))).neg
      have hinv : DifferentiableAt ℝ (fun z : ℂ => z⁻¹) (2 * starRingEnd ℂ (x i₀ (mon1 hd1 j₀))) :=
        (hasDerivAt_inv (mul_ne_zero (by norm_num) hub_ne)).differentiableAt.restrictScalars ℝ
      simp_rw [div_eq_mul_inv]
      exact hnum.mul (hinv.comp x ((differentiableAt_const (2 : ℂ)).mul hconj))
    have hstep2_d : ∀ a b, DifferentiableAt ℝ (fun y : Coeff n d =>
        step2 i₀ j₀ (WithLp.toLp 2 fun t => y t (mon0 n d)) (fun i => y i (mon1 hd1 j₀))
          (fun k => if k = j₀ then 1 else y i₀ (mon1 hd1 k)) (cRestFn i₀ j₀ y) a b) x := by
      intro a b; dsimp only [step2]; split_ifs
      · exact hc2diag_d
      · exact hc2off_d _
      · exact hrest_d a b
    have hstep1r_d : ∀ (f : Coeff n d → Coeff n d), (∀ a b, DifferentiableAt ℝ (fun y => f y a b) x) →
        ∀ a b, DifferentiableAt ℝ (fun y : Coeff n d =>
          step1r i₀ j₀ (WithLp.toLp 2 fun t => y t (mon0 n d)) (fun i => y i (mon1 hd1 j₀)) (f y) a b) x := by
      intro f hf a b; dsimp only [step1r]; split_ifs
      · exact hdiv_conj ((DifferentiableAt.fun_sum fun a' _ => (hconj_a a').mul (hsysJ_d f hf a' _)).neg)
      · exact hf a b
    have hstep1_d : ∀ (f : Coeff n d → Coeff n d), (∀ a b, DifferentiableAt ℝ (fun y => f y a b) x) →
        ∀ a b, DifferentiableAt ℝ (fun y : Coeff n d =>
          step1 j₀ (WithLp.toLp 2 fun t => y t (mon0 n d))
            (fun k => if k = j₀ then 1 else y i₀ (mon1 hd1 k)) (f y) a b) x := by
      intro f hf a b; dsimp only [step1]; split_ifs
      · exact (DifferentiableAt.fun_sum fun k _ => (hsysJ_d f hf a k).mul (hv_d k)).neg
      · exact hf a b
    have hstep0_d : ∀ (f : Coeff n d → Coeff n d), (∀ a b, DifferentiableAt ℝ (fun y => f y a b) x) →
        ∀ a b, DifferentiableAt ℝ (fun y : Coeff n d =>
          step0 (WithLp.toLp 2 fun t => y t (mon0 n d)) (fun i => y i (mon1 hd1 j₀)) (f y) a b) x := by
      intro f hf a b; dsimp only [step0]; split_ifs
      · exact (hcoord a (mon1 hd1 j₀)).sub (DifferentiableAt.fun_sum fun m _ => (hf a m).mul (hmonVal_d m))
      · exact hf a b
    refine (differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b => ?_).differentiableWithinAt
    exact hstep0_d _ (hstep1_d _ (hstep1r_d _ hstep2_d)) a b
  have := isAddHaarMeasure_volume_coeff n d
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_on hU_zero

end OMA.Mo431986C2

open OMA.S_mo_431986_c2 OMA.Mo431986C2

theorem OMA.solution : type_of% @OMA.S_mo_431986_c2.main := by
  intro n d hd
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun _ _ θ hne _ _ => hne (by ext i; exact i.elim0),
      Filter.Eventually.of_forall fun _ θ hne _ _ => hne (by ext i; exact i.elim0)⟩
  have hn : 1 ≤ n := by omega
  constructor
  · -- Part 1: Morse implies no nonzero critical local minimum
    intro c hMorse θ hθ_ne hcrit hmin
    have hcd := contDiff_normSqSys c
    obtain ⟨_, v, hv_ne, hJv, _⟩ := crit_min_conditions c θ hθ_ne hcrit hmin
    let B := fderiv ℝ (fderiv ℝ (normSqSys c)) θ
    have hsym : ∀ x y, B x y = B y x := fun x y =>
      (hcd.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq x y
    have hpsd : ∀ w, 0 ≤ B w w := fun w => hess_nonneg_of_isLocalMin hcd hmin w
    have hBvv_eq : B v v = 2 * ∑ i : Fin n,
        (starRingEnd ℂ (sys c θ i) * ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * v l).re := by
      rw [← second_deriv_line hcd θ v]
      have h := (normSqSys_line_derivs c θ v).2
      simpa [hJv, Complex.real_smul] using h
    have hBivv : B (Complex.I • v) (Complex.I • v) = -B v v := by
      rw [← second_deriv_line hcd θ (Complex.I • v)]
      have h := (normSqSys_line_derivs c θ (Complex.I • v)).2
      have hJiv : ∀ i : Fin n, ∑ k : Fin n, sysJ c θ i k * (Complex.I • v) k = 0 := fun i => by
        simp_rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
        calc ∑ k : Fin n, sysJ c θ i k * Complex.I * v k
            = Complex.I * ∑ k : Fin n, sysJ c θ i k * v k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hJv i, mul_zero]
      rw [hBvv_eq]
      have hneg : ∑ i : Fin n, (starRingEnd ℂ (sys c θ i) *
          ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * (Complex.I • v) k * (Complex.I • v) l).re =
          -∑ i : Fin n, (starRingEnd ℂ (sys c θ i) *
          ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * v l).re := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hII : ∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * (Complex.I • v) k * (Complex.I • v) l =
            -∑ k : Fin n, ∑ l : Fin n, sysH c θ i k l * v k * v l := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
          simp only [PiLp.smul_apply, smul_eq_mul]
          calc sysH c θ i k l * (Complex.I * v k) * (Complex.I * v l)
              = (Complex.I * Complex.I) * (sysH c θ i k l * v k * v l) := by ring
            _ = -(sysH c θ i k l * v k * v l) := by rw [Complex.I_mul_I]; ring
        rw [hII, mul_neg, Complex.neg_re]
      simp only [hJiv, norm_zero, sq, mul_zero, zero_add] at h
      rw [show (fun s : ℝ => normSqSys c (θ + s • (Complex.I • v))) =
          fun s : ℝ => normSqSys c (θ + (s : ℂ) • (Complex.I • v)) from rfl, h, hneg]; ring
    have hBvv : B v v = 0 := by linarith [hpsd v, hpsd (Complex.I • v), hBivv]
    exact hv_ne (hMorse θ hcrit v (bil_eq_zero_of_psd_diag_zero B hsym hpsd hBvv))
  · -- Part 2: almost every system has no nonzero critical local minimum
    by_cases hd2 : 2 ≤ d
    · exact ae_no_nonzero_localMin_d2 hn hd2
    · have hd1 : d = 1 := by omega
      subst hd1
      filter_upwards [ae_det_ne_zero_d1 hn] with c hdet θ hθ_ne hcrit hmin
      obtain ⟨_, v, hv_ne, hJv, _⟩ := crit_min_conditions c θ hθ_ne hcrit hmin
      have hJeq : sysJ c θ = fun i k : Fin n => c i (mon1 le_rfl k) := by
        ext i k; dsimp [sysJ]
        rw [Finset.sum_eq_single (mon1 le_rfl k)]
        · simp [monD1_mon1]
        · intro m _ hne
          have h01 : m = mon0 n 1 ∨ ∃ k' : Fin n, m = mon1 le_rfl k' := by
            have hle : ∑ j : Fin n, (m.1 j : ℕ) ≤ 1 := m.2
            by_cases hall : ∀ j : Fin n, (m.1 j : ℕ) = 0
            · left; ext j; exact hall j
            · right; push Not at hall; obtain ⟨k', hk'⟩ := hall
              have hk1 : (m.1 k' : ℕ) = 1 := by
                have := Finset.single_le_sum (f := fun j => (m.1 j : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k')
                omega
              refine ⟨k', ?_⟩; ext j
              by_cases hjk : j = k'
              · subst hjk; simp [mon1, hk1]
              · have := Finset.add_le_sum (f := fun t => (m.1 t : ℕ)) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ j) (Finset.mem_univ k') hjk
                simp [mon1, hjk]; omega
          rcases h01 with rfl | ⟨k', rfl⟩
          · simp [monD1_mon0]
          · have : k ≠ k' := fun h => hne (by rw [h])
            simp [monD1_mon1, this]
        · intro h; simp at h
      rw [hJeq] at hJv
      have hmul : Matrix.mulVec (fun i k : Fin n => c i (mon1 le_rfl k)) (fun k => v k) = 0 := funext hJv
      by_cases hv0 : (fun k => v k) = 0
      · exact hv_ne (by ext k; exact congrFun hv0 k)
      · exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => v k, hv0, hmul⟩)

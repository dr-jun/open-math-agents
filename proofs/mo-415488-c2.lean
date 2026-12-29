import OMAStatements.S_mo_415488_c2

namespace OMA.P_mo_415488_c2

open Filter Asymptotics
open scoped Matrix Matrix.Norms.Frobenius

def partner (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

lemma partner_involutive (i : ℕ) : partner (partner i) = i := by
  unfold partner; split_ifs <;> omega

lemma partner_ne (i : ℕ) : partner i ≠ i := by
  unfold partner; split_ifs <;> omega

lemma partner_lt_iff {i m : ℕ} (hm : m % 2 = 0) : partner i < m ↔ i < m := by
  unfold partner; split_ifs <;> omega

lemma partner_eq_iff (i j : ℕ) : j = partner i ↔ i = partner j := by
  unfold partner; split_ifs <;> omega

lemma partner_mod_two (i : ℕ) : (partner i % 2 = 1) ↔ (i % 2 = 0) := by
  unfold partner; split_ifs <;> omega

def matA (n N : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if i.val < 2 * N then (if j.val = partner i.val then 1 else 0)
  else (if i = j then 1 else 0)

def diagB (n N : ℕ) (i : Fin n) : ℂ :=
  if i.val < 2 * N ∧ i.val % 2 = 1 then -1 else 1

def matB (n N : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (diagB n N)

lemma matA_conjTranspose (n N : ℕ) : (matA n N)ᴴ = matA n N := by
  ext i j
  simp only [Matrix.conjTranspose_apply, matA]
  by_cases hi : i.val < 2 * N <;> by_cases hj : j.val < 2 * N
  · simp only [hi, hj, ↓reduceIte]
    have h := partner_eq_iff j.val i.val
    by_cases h1 : i.val = partner j.val
    · rw [if_pos h1, if_pos (h.mp h1)]; simp
    · rw [if_neg h1, if_neg (mt h.mpr h1)]; simp
  · simp only [hi, hj, ↓reduceIte]
    have hne : j ≠ i := fun heq => hj (heq ▸ hi)
    have hnp : j.val ≠ partner i.val := fun heq =>
      hj (heq ▸ (partner_lt_iff (by omega : (2 * N) % 2 = 0)).mpr hi)
    simp [hne, hnp]
  · simp only [hi, hj, ↓reduceIte]
    have hne : i ≠ j := fun heq => hi (heq ▸ hj)
    have hnp : i.val ≠ partner j.val := fun heq =>
      hi (heq ▸ (partner_lt_iff (by omega : (2 * N) % 2 = 0)).mpr hj)
    simp [hne, hnp]
  · simp only [hi, hj, ↓reduceIte]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

lemma matA_mul_self {n N : ℕ} (hN : 2 * N ≤ n) : matA n N * matA n N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < 2 * N
  · have hk_lt : partner i.val < n :=
      lt_of_lt_of_le ((partner_lt_iff (by omega : (2 * N) % 2 = 0)).mpr hi) hN
    let k0 : Fin n := ⟨partner i.val, hk_lt⟩
    rw [Finset.sum_eq_single k0]
    · have hk0 : k0.val < 2 * N := (partner_lt_iff (by omega : (2 * N) % 2 = 0)).mpr hi
      simp only [matA, hi, hk0, k0, ↓reduceIte, one_mul, partner_involutive]
      by_cases h : i = j
      · subst h; simp
      · have : j.val ≠ i.val := fun heq => h (Fin.ext heq.symm)
        simp [h, this]
    · intro k _ hk
      have : k.val ≠ partner i.val := fun heq => hk (Fin.ext heq)
      simp [matA, hi, this]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · rw [Finset.sum_eq_single i]
    · simp [matA, hi]
    · intro k _ hk
      simp [matA, hi, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h

lemma matA_mem_unitary {n N : ℕ} (hN : 2 * N ≤ n) :
    matA n N ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change matA n N * (matA n N)ᴴ = 1
  rw [matA_conjTranspose, matA_mul_self hN]

lemma matB_mem_unitary (n N : ℕ) :
    matB n N ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change matB n N * (matB n N)ᴴ = 1
  simp only [matB, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  unfold diagB
  by_cases h : i.val < 2 * N ∧ i.val % 2 = 1 <;> simp [h]

def unitA {n N : ℕ} (hN : 2 * N ≤ n) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨matA n N, matA_mem_unitary hN⟩

def unitB (n N : ℕ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨matB n N, matB_mem_unitary n N⟩

lemma frob_norm_eq_sqrt (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M‖ = √(∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [one_div, Real.rpow_two]

lemma sum_ite_lt_range {n m : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ i : Fin n, (if i.val < m then c else 0) = (m : ℝ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then c else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range n).filter (· < m) = Finset.range m := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma card_odd_lt (N : ℕ) :
    ((Finset.range (2 * N)).filter (fun i => i % 2 = 1)).card = N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.range_add_one,
      Finset.filter_insert, Finset.range_add_one, Finset.filter_insert]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ¬ ((2 * k) % 2 = 1) := by omega
    rw [if_pos h1, if_neg h2, Finset.card_insert_of_notMem]
    · omega
    · simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma sum_ite_lt_odd {n N : ℕ} (hN : 2 * N ≤ n) (c : ℝ) :
    ∑ i : Fin n, (if i.val < 2 * N ∧ i.val % 2 = 1 then c else 0) = (N : ℝ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 * N ∧ i % 2 = 1 then c else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range n).filter (fun i => i < 2 * N ∧ i % 2 = 1) =
      (Finset.range (2 * N)).filter (fun i => i % 2 = 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, Finset.sum_const, card_odd_lt, nsmul_eq_mul]

lemma dist1_unitA {n N : ℕ} (hN : 2 * N ≤ n) :
    OMA.S_mo_415488_c2.dist1 (unitA hN) = √(4 * (N : ℝ)) := by
  unfold OMA.S_mo_415488_c2.dist1 unitA
  change ‖matA n N - 1‖ = √(4 * (N : ℝ))
  rw [frob_norm_eq_sqrt]
  congr 1
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, ‖(matA n N - 1) i j‖ ^ 2 = if i.val < 2 * N then 2 else 0 := by
    intro i
    by_cases hi : i.val < 2 * N
    · simp only [hi, ↓reduceIte]
      have hk_lt : partner i.val < n :=
        lt_of_lt_of_le ((partner_lt_iff (by omega : (2 * N) % 2 = 0)).mpr hi) hN
      let k0 : Fin n := ⟨partner i.val, hk_lt⟩
      have hne : i ≠ k0 := fun heq => partner_ne i.val (congrArg Fin.val heq).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k0⟩)]
      have hzero : ∑ x ∈ (Finset.univ.erase i).erase k0, ‖(matA n N - 1) i x‖ ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjk : j ≠ k0 := (Finset.mem_erase.mp hj).1
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjp : j.val ≠ partner i.val := fun heq => hjk (Fin.ext heq)
        simp [Matrix.sub_apply, matA, hi, hjp, hji.symm]
      rw [hzero, add_zero]
      have hip : i.val ≠ partner i.val := (partner_ne i.val).symm
      simp [Matrix.sub_apply, matA, hi, hip, hne, k0]
      norm_num
    · simp only [hi, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      simp [Matrix.sub_apply, matA, Matrix.one_apply, hi]
  simp_rw [hrow]
  rw [sum_ite_lt_range hN (2 : ℝ)]
  push_cast
  ring

lemma dist1_unitB {n N : ℕ} (hN : 2 * N ≤ n) :
    OMA.S_mo_415488_c2.dist1 (unitB n N) = √(4 * (N : ℝ)) := by
  unfold OMA.S_mo_415488_c2.dist1 unitB
  change ‖matB n N - 1‖ = √(4 * (N : ℝ))
  rw [frob_norm_eq_sqrt]
  congr 1
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, ‖(matB n N - 1) i j‖ ^ 2 =
        if i.val < 2 * N ∧ i.val % 2 = 1 then 4 else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.sub_apply, matB, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, diagB]
      split_ifs <;> norm_num
    · intro j _ hj
      simp [Matrix.sub_apply, matB, Matrix.diagonal_apply_ne _ hj.symm,
        Matrix.one_apply_ne hj.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  rw [sum_ite_lt_odd hN (4 : ℝ)]
  ring

lemma comm_unitA_unitB {n N : ℕ} (hN : 2 * N ≤ n) :
    OMA.S_mo_415488_c2.comm (unitA hN) (unitB n N) = √2 * √(4 * (N : ℝ)) := by
  unfold OMA.S_mo_415488_c2.comm unitA unitB
  change ‖matA n N * matB n N - matB n N * matA n N‖ = √2 * √(4 * (N : ℝ))
  rw [frob_norm_eq_sqrt, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, ‖(matA n N * matB n N - matB n N * matA n N) i j‖ ^ 2 =
        if i.val < 2 * N then 4 else 0 := by
    intro i
    by_cases hi : i.val < 2 * N
    · simp only [hi, ↓reduceIte]
      have hk_lt : partner i.val < n :=
        lt_of_lt_of_le ((partner_lt_iff (by omega : (2 * N) % 2 = 0)).mpr hi) hN
      let k0 : Fin n := ⟨partner i.val, hk_lt⟩
      rw [Finset.sum_eq_single k0]
      · have hk0_lt : partner i.val < 2 * N := (partner_lt_iff (by omega : (2 * N) % 2 = 0)).mpr hi
        have hmod := partner_mod_two i.val
        simp only [Matrix.sub_apply, matB, Matrix.mul_diagonal, Matrix.diagonal_mul,
          matA, hi, k0, ↓reduceIte, one_mul, mul_one, diagB]
        by_cases hp : i.val % 2 = 1
        · have hk_even : ¬ (partner i.val % 2 = 1) := by intro h; have := hmod.mp h; omega
          simp only [hk0_lt, hp, hk_even, and_false, ↓reduceIte]
          norm_num
        · have hk_odd : partner i.val % 2 = 1 := hmod.mpr (by omega)
          simp only [hk0_lt, hp, hk_odd, and_self, and_false, ↓reduceIte]
          norm_num
      · intro j _ hj
        have hjp : j.val ≠ partner i.val := fun heq => hj (Fin.ext heq)
        simp [Matrix.sub_apply, matB, Matrix.mul_diagonal, Matrix.diagonal_mul, matA, hi, hjp]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · simp only [hi, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      simp only [Matrix.sub_apply, matB, Matrix.mul_diagonal, Matrix.diagonal_mul, matA, hi,
        ↓reduceIte]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
  simp_rw [hrow]
  rw [sum_ite_lt_range hN (4 : ℝ)]
  push_cast
  ring

lemma part2 (r : ℕ → ℝ) (hr_top : Tendsto r atTop atTop)
    (hr_o : r =o[atTop] (fun n : ℕ => √(n : ℝ))) :
    ∃ A B : (n : ℕ) → Matrix.unitaryGroup (Fin n) ℂ,
      (fun n => OMA.S_mo_415488_c2.dist1 (A n)) =Θ[atTop] r ∧
      (fun n => OMA.S_mo_415488_c2.dist1 (B n)) =Θ[atTop] r ∧
      ∀ n, OMA.S_mo_415488_c2.comm (A n) (B n) = √2 * OMA.S_mo_415488_c2.dist1 (A n) ∧
           OMA.S_mo_415488_c2.comm (A n) (B n) = √2 * OMA.S_mo_415488_c2.dist1 (B n) := by
  let N : ℕ → ℕ := fun n => min (n / 2) ⌊(r n) ^ 2 / 4⌋₊
  have hN : ∀ n, 2 * N n ≤ n := fun n => by
    dsimp [N]
    have := Nat.min_le_left (n / 2) ⌊(r n) ^ 2 / 4⌋₊
    omega
  let A : (n : ℕ) → Matrix.unitaryGroup (Fin n) ℂ := fun n => unitA (hN n)
  let B : (n : ℕ) → Matrix.unitaryGroup (Fin n) ℂ := fun n => unitB n (N n)
  have htheta : (fun n => √(4 * (N n : ℝ))) =Θ[atTop] r := by
    have hbound := hr_o.bound (by norm_num : (0 : ℝ) < 1)
    have hlarge := hr_top.eventually_ge_atTop (4 : ℝ)
    have hev_eq : ∀ᶠ n in atTop, N n = ⌊(r n) ^ 2 / 4⌋₊ := by
      filter_upwards [hbound, eventually_ge_atTop 2] with n hn hn2
      apply Nat.min_eq_right
      rw [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
      have hsq : (r n) ^ 2 ≤ (n : ℝ) := by
        calc (r n) ^ 2 = |r n| ^ 2 := (sq_abs _).symm
          _ ≤ (√(n : ℝ)) ^ 2 := by nlinarith [abs_nonneg (r n), Real.sqrt_nonneg (n : ℝ)]
          _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      apply Nat.floor_le_of_le
      have hdiv : ((n : ℝ) / 4) ≤ ((n / 2 : ℕ) : ℝ) := by
        have h1 : n ≤ 2 * (n / 2) + 1 := by omega
        have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have h3 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      linarith
    have hO1 : (fun n => √(4 * (N n : ℝ))) =O[atTop] r := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hlarge] with n hr4
      rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by linarith)]
      have hle : (N n : ℝ) ≤ (r n) ^ 2 / 4 := by
        calc (N n : ℝ) ≤ (⌊(r n) ^ 2 / 4⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          _ ≤ (r n) ^ 2 / 4 := Nat.floor_le (by positivity)
      calc √(4 * (N n : ℝ)) ≤ √((r n) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = r n := Real.sqrt_sq (by linarith)
    have hO2 : r =O[atTop] (fun n => √(4 * (N n : ℝ))) := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [hev_eq, hlarge] with n hNeq hr4
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hgt : (r n) ^ 2 / 4 - 1 < (N n : ℝ) := by
        rw [hNeq]; exact Nat.sub_one_lt_floor _
      have hge : (r n) ^ 2 / 4 ≤ 4 * (N n : ℝ) := by nlinarith
      have hsq : r n / 2 ≤ √(4 * (N n : ℝ)) := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ r n / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    exact ⟨hO1, hO2⟩
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rwa [show (fun n => OMA.S_mo_415488_c2.dist1 (A n)) = (fun n => √(4 * (N n : ℝ))) from
      funext fun n => dist1_unitA (hN n)]
  · rwa [show (fun n => OMA.S_mo_415488_c2.dist1 (B n)) = (fun n => √(4 * (N n : ℝ))) from
      funext fun n => dist1_unitB (hN n)]
  · intro n
    exact ⟨by rw [comm_unitA_unitB (hN n), dist1_unitA (hN n)],
           by rw [comm_unitA_unitB (hN n), dist1_unitB (hN n)]⟩

lemma main_proof :
    ¬ OMA.S_mo_415488_c2.CommutatorShrinks ∧
    ∀ r : ℕ → ℝ, Tendsto r atTop atTop → r =o[atTop] (fun n : ℕ => √(n : ℝ)) →
      ∃ A B : (n : ℕ) → Matrix.unitaryGroup (Fin n) ℂ,
        (fun n => OMA.S_mo_415488_c2.dist1 (A n)) =Θ[atTop] r ∧
        (fun n => OMA.S_mo_415488_c2.dist1 (B n)) =Θ[atTop] r ∧
        ∀ n, OMA.S_mo_415488_c2.comm (A n) (B n) = √2 * OMA.S_mo_415488_c2.dist1 (A n) ∧
             OMA.S_mo_415488_c2.comm (A n) (B n) = √2 * OMA.S_mo_415488_c2.dist1 (B n) := by
  refine ⟨?_, part2⟩
  intro hcs
  let r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 4 : ℝ)
  have hr_top : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hr_o : r =o[atTop] (fun n : ℕ => √(n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds hc), eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
    have heq : (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hpos]; norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg hpos.le _)
  obtain ⟨A, B, hA, hB, hcomm⟩ := part2 r hr_top hr_o
  have hAo : (fun n => OMA.S_mo_415488_c2.dist1 (A n)) =o[atTop] (fun n : ℕ => √(n : ℝ)) :=
    hA.1.trans_isLittleO hr_o
  have hBo : (fun n => OMA.S_mo_415488_c2.dist1 (B n)) =o[atTop] (fun n : ℕ => √(n : ℝ)) :=
    hB.1.trans_isLittleO hr_o
  have hco := (hcs A B hAo hBo).1
  have hbd := hco.bound (by norm_num : (0 : ℝ) < 1)
  have hr_pos : ∀ᶠ n in atTop, 0 < r n := hr_top.eventually_gt_atTop 0
  have hA_pos : ∀ᶠ n in atTop, 0 < OMA.S_mo_415488_c2.dist1 (A n) := by
    obtain ⟨c, hc_pos, hc⟩ := hA.2.exists_pos
    filter_upwards [hc.bound, hr_pos] with n hn hrp
    have hnn : 0 ≤ OMA.S_mo_415488_c2.dist1 (A n) := norm_nonneg _
    rw [Real.norm_of_nonneg hrp.le, Real.norm_of_nonneg hnn] at hn
    by_contra hle
    push Not at hle
    have : OMA.S_mo_415488_c2.dist1 (A n) = 0 := le_antisymm hle hnn
    rw [this, mul_zero] at hn
    linarith
  obtain ⟨n, hn, hpos⟩ := (hbd.and hA_pos).exists
  rw [(hcomm n).1, one_mul,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (le_of_lt hpos)),
    Real.norm_of_nonneg (le_of_lt hpos)] at hn
  have hgt : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

end OMA.P_mo_415488_c2

theorem OMA.solution : type_of% @OMA.S_mo_415488_c2.main :=
  OMA.P_mo_415488_c2.main_proof

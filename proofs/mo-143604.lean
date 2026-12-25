import OMAStatements.S_mo_143604

open OMA.S_mo_143604 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_143604.main := by
  intro G H f hsurj
  have hnat_δ : ∀ {n : ℕ} (i : Fin (n + 2)) (z : G.obj (Opposite.op (SimplexCategory.mk (n + 1)))),
      f.app _ (G.δ i z) = H.δ i (f.app _ z) := by
    intro n i z
    have h := congrArg (fun φ => φ z) (f.naturality (SimplexCategory.δ i).op)
    exact h
  have hnat_σ : ∀ {n : ℕ} (i : Fin (n + 1)) (z : G.obj (Opposite.op (SimplexCategory.mk n))),
      f.app _ (G.σ i z) = H.σ i (f.app _ z) := by
    intro n i z
    have h := congrArg (fun φ => φ z) (f.naturality (SimplexCategory.σ i).op)
    exact h
  have hδσ_self : ∀ {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)} (h : j = i.castSucc)
      (z : G.obj (Opposite.op (SimplexCategory.mk n))), G.δ j (G.σ i z) = z := by
    intro n j i h z
    exact congrArg (fun φ => φ z) (G.δ_comp_σ_self' h)
  have hδσ_succ : ∀ {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)} (h : j = i.succ)
      (z : G.obj (Opposite.op (SimplexCategory.mk n))), G.δ j (G.σ i z) = z := by
    intro n j i h z
    exact congrArg (fun φ => φ z) (G.δ_comp_σ_succ' h)
  have hδσ_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (h : i ≤ j.castSucc)
      (z : G.obj (Opposite.op (SimplexCategory.mk (n + 1)))),
      G.δ i.castSucc (G.σ j.succ z) = G.σ j (G.δ i z) := by
    intro n i j h z
    exact congrArg (fun φ => φ z) (G.δ_comp_σ_of_le h)
  have hδσ_gt : ∀ {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)} (h : j.succ < i)
      (z : G.obj (Opposite.op (SimplexCategory.mk (n + 1)))),
      G.δ i (G.σ j z) =
        G.σ (j.castLT ((add_lt_add_iff_right 1).mp (lt_of_lt_of_le h i.is_le)))
          (G.δ (i.pred h.ne_zero) z) := by
    intro n i j h z
    exact congrArg (fun φ => φ z) (G.δ_comp_σ_of_gt' h)
  have hδδ : ∀ {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
      (z : G.obj (Opposite.op (SimplexCategory.mk (n + 2)))),
      G.δ i (G.δ j.succ z) = G.δ j (G.δ i.castSucc z) := by
    intro n i j h z
    exact congrArg (fun φ => φ z) (G.δ_comp_δ h)
  constructor
  · intro k i _ x b hfb
    obtain ⟨y0, hy0⟩ := hsurj (Opposite.op (SimplexCategory.mk 1)) b
    let u := x * (G.δ i y0)⁻¹
    have hu : f.app _ u = 1 := by
      simp only [u, map_mul, map_inv, hnat_δ, hy0, hfb, mul_inv_cancel]
    refine ⟨G.σ (0 : Fin 1) u * y0, ?_, ?_⟩
    · simp only [map_mul, hnat_σ, hu, map_one, one_mul, hy0]
    · rw [map_mul]
      have hfix : G.δ i (G.σ (0 : Fin 1) u) = u := by
        fin_cases i
        · exact hδσ_self (i := (0 : Fin 1)) rfl u
        · exact hδσ_succ (i := (0 : Fin 1)) rfl u
      rw [hfix]
      simp [u]
  · intro m k x b hfb hcompat
    -- Step A: match faces 0, 1, ..., k.val - 1
    have hstepA : ∀ r : ℕ, r ≤ k.val →
        ∃ y : G.obj (Opposite.op (SimplexCategory.mk (m + 2))),
          f.app _ y = b ∧ ∀ i : Fin (m + 3), i.val < r → G.δ i y = x i := by
      intro r hr
      induction r with
      | zero =>
        obtain ⟨y0, hy0⟩ := hsurj (Opposite.op (SimplexCategory.mk (m + 2))) b
        exact ⟨y0, hy0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ r ih =>
        obtain ⟨y, hyf, hyd⟩ := ih (by omega)
        let rv : Fin (m + 3) := ⟨r, by omega⟩
        let r' : Fin (m + 2) := ⟨r, by omega⟩
        let u := x rv * (G.δ rv y)⁻¹
        have hrv_ne : rv ≠ k := fun h => by have := congrArg Fin.val h; simp [rv] at this; omega
        have hu : f.app _ u = 1 := by
          simp only [u, map_mul, map_inv, hnat_δ, hyf, hfb rv hrv_ne, mul_inv_cancel]
        refine ⟨G.σ r' u * y, ?_, ?_⟩
        · simp only [map_mul, hnat_σ, hu, map_one, one_mul, hyf]
        · intro i hi
          rw [map_mul]
          by_cases hir : i.val = r
          · have hix : i = rv := Fin.ext hir
            have hirc : i = r'.castSucc := Fin.ext hir
            rw [hδσ_self hirc u, hix]
            simp [u]
          · have hi_lt : i.val < r := by omega
            cases r with
            | zero => omega
            | succ s =>
              let s' : Fin (m + 1) := ⟨s, by omega⟩
              let i' : Fin (m + 2) := ⟨i.val, by omega⟩
              have hle : i' ≤ s'.castSucc := by show i.val ≤ s; omega
              have hr'_eq : r' = s'.succ := Fin.ext rfl
              have hi_eq : i = i'.castSucc := Fin.ext rfl
              rw [hr'_eq, hi_eq, hδσ_le hle u]
              have hδu : G.δ i' u = 1 := by
                simp only [u, map_mul, map_inv]
                let sl : Fin (m + 2) := ⟨s, by omega⟩
                have hrv_sl : rv = sl.succ := Fin.ext rfl
                have hle_sl : i' ≤ sl := by show i.val ≤ s; omega
                have h1 := hcompat i' sl hle_sl
                  (fun h => by have := congrArg Fin.val h; simp [i'] at this; omega) hrv_ne
                have h2 := hδδ hle_sl y
                rw [hrv_sl, h1, h2, hyd i'.castSucc (by show i.val < s + 1; omega), mul_inv_cancel]
              rw [hδu, map_one, one_mul, ← hi_eq, hyd i hi_lt]
    -- Step B: match faces m + 2, m + 1, ..., k.val + 1 while keeping 0..k.val-1
    have hstepB : ∀ t : ℕ, t ≤ m + 2 - k.val →
        ∃ y : G.obj (Opposite.op (SimplexCategory.mk (m + 2))),
          f.app _ y = b ∧
          (∀ i : Fin (m + 3), i.val < k.val → G.δ i y = x i) ∧
          (∀ j : Fin (m + 3), m + 2 - t < j.val → G.δ j y = x j) := by
      intro t ht
      induction t with
      | zero =>
        obtain ⟨y, hyf, hyd⟩ := hstepA k.val le_rfl
        exact ⟨y, hyf, hyd, fun j hj => by omega⟩
      | succ t ih =>
        obtain ⟨y, hyf, hy_lo, hy_hi⟩ := ih (by omega)
        let rv : Fin (m + 3) := ⟨m + 2 - t, by omega⟩
        let r' : Fin (m + 2) := ⟨m + 1 - t, by omega⟩
        have hrv_ne : rv ≠ k := fun h => by have := congrArg Fin.val h; simp [rv] at this; omega
        have hrv_succ : rv = r'.succ := Fin.ext (by simp [rv, r']; omega)
        let u := x rv * (G.δ rv y)⁻¹
        have hu : f.app _ u = 1 := by
          simp only [u, map_mul, map_inv, hnat_δ, hyf, hfb rv hrv_ne, mul_inv_cancel]
        refine ⟨G.σ r' u * y, ?_, ?_, ?_⟩
        · simp only [map_mul, hnat_σ, hu, map_one, one_mul, hyf]
        · intro i hi
          rw [map_mul]
          let i' : Fin (m + 2) := ⟨i.val, by omega⟩
          let s' : Fin (m + 1) := ⟨m - t, by omega⟩
          have hr'_eq : r' = s'.succ := Fin.ext (by simp [r', s']; omega)
          have hle : i' ≤ s'.castSucc := by show i.val ≤ m - t; omega
          have hi_eq : i = i'.castSucc := Fin.ext rfl
          rw [hr'_eq, hi_eq, hδσ_le hle u]
          have hδu : G.δ i' u = 1 := by
            simp only [u, map_mul, map_inv]
            have hle_r' : i' ≤ r' := by show i.val ≤ m + 1 - t; omega
            have h1 := hcompat i' r' hle_r'
              (fun h => by have := congrArg Fin.val h; simp [i'] at this; omega)
              (by rwa [← hrv_succ])
            have h2 := hδδ hle_r' y
            rw [hrv_succ, h1, h2, hy_lo i'.castSucc hi, mul_inv_cancel]
          rw [hδu, map_one, one_mul, ← hi_eq, hy_lo i hi]
        · intro j hj
          rw [map_mul]
          by_cases hjr : j.val = m + 2 - t
          · have hjeq : j = rv := Fin.ext hjr
            rw [hjeq, hδσ_succ hrv_succ u]
            simp [u]
          · have hgt : r'.succ < j := by
              show m + 1 - t + 1 < j.val; omega
            rw [hδσ_gt hgt u]
            have hδu : G.δ (j.pred hgt.ne_zero) u = 1 := by
              simp only [u, map_mul, map_inv]
              let rl : Fin (m + 2) := ⟨m + 2 - t, by omega⟩
              let jp : Fin (m + 2) := j.pred hgt.ne_zero
              have hle_jp : rl ≤ jp := by
                show m + 2 - t ≤ j.val - 1; omega
              have hrl_cast : rl.castSucc = rv := Fin.ext rfl
              have hjp_succ : jp.succ = j := Fin.succ_pred j hgt.ne_zero
              have hj_ne : j ≠ k := fun h => by have := congrArg Fin.val h; omega
              have h1 := hcompat rl jp hle_jp (by rwa [hrl_cast]) (by rwa [hjp_succ])
              have h2 := hδδ hle_jp y
              rw [hrl_cast, hjp_succ] at h1 h2
              rw [← h1, ← h2, hy_hi j (by omega), mul_inv_cancel]
            rw [hδu, map_one, one_mul, hy_hi j (by omega)]
    obtain ⟨y, hyf, hy_lo, hy_hi⟩ := hstepB (m + 2 - k.val) le_rfl
    refine ⟨y, hyf, fun i hik => ?_⟩
    by_cases hlt : i.val < k.val
    · exact hy_lo i hlt
    · have hgt : k.val < i.val := by
        have : i.val ≠ k.val := fun h => hik (Fin.ext h)
        omega
      exact hy_hi i (by omega)

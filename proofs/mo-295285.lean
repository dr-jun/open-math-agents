import OMAStatements.S_mo_295285

namespace OMA.P_mo_295285

open OMA.S_mo_295285 Equiv

private abbrev P5 := ℕ × ℕ × ℕ × ℕ × ℕ

private def pApp (p : P5) (i : ℕ) : ℕ :=
  match i with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | _ => p.2.2.2.2

private def pComp (p q : P5) : P5 :=
  (pApp p (pApp q 0), pApp p (pApp q 1), pApp p (pApp q 2), pApp p (pApp q 3), pApp p (pApp q 4))

private def findIdx (p : P5) (y : ℕ) : ℕ :=
  if p.1 = y then 0 else if p.2.1 = y then 1 else if p.2.2.1 = y then 2 else if p.2.2.2.1 = y then 3 else 4

private def pInv (p : P5) : P5 :=
  (findIdx p 0, findIdx p 1, findIdx p 2, findIdx p 3, findIdx p 4)

private def toP5 (p : Perm (Fin 5)) : P5 :=
  ((p 0).val, (p 1).val, (p 2).val, (p 3).val, (p 4).val)

private lemma pApp_toP5 (p : Perm (Fin 5)) (i : Fin 5) : pApp (toP5 p) i.val = (p i).val := by
  fin_cases i <;> rfl

private lemma toP5_mul (p q : Perm (Fin 5)) : toP5 (p * q) = pComp (toP5 p) (toP5 q) := by
  have h := fun i : Fin 5 => pApp_toP5 p (q i)
  simp only [toP5, pComp, Equiv.Perm.mul_apply, pApp]
  exact Prod.ext (h 0).symm (Prod.ext (h 1).symm (Prod.ext (h 2).symm (Prod.ext (h 3).symm (h 4).symm)))

private lemma findIdx_toP5 (p : Perm (Fin 5)) (y : Fin 5) : findIdx (toP5 p) y.val = (p⁻¹ y).val := by
  unfold findIdx toP5
  have inv_eq : ∀ x : Fin 5, p x = y → p⁻¹ y = x := fun x hx => by
    change p.symm y = x; exact (p.eq_symm_apply.mpr hx).symm
  by_cases h0 : p 0 = y
  · have hv : (p 0).val = y.val := congrArg Fin.val h0
    have hi : p⁻¹ y = 0 := inv_eq 0 h0
    simp [hv, hi]
  · have hn0 : (p 0).val ≠ y.val := fun e => h0 (Fin.ext e)
    by_cases h1 : p 1 = y
    · have hv : (p 1).val = y.val := congrArg Fin.val h1
      have hi : p⁻¹ y = 1 := inv_eq 1 h1
      simp [hn0, hv, hi]
    · have hn1 : (p 1).val ≠ y.val := fun e => h1 (Fin.ext e)
      by_cases h2 : p 2 = y
      · have hv : (p 2).val = y.val := congrArg Fin.val h2
        have hi : p⁻¹ y = 2 := inv_eq 2 h2
        simp [hn0, hn1, hv, hi]
      · have hn2 : (p 2).val ≠ y.val := fun e => h2 (Fin.ext e)
        by_cases h3 : p 3 = y
        · have hv : (p 3).val = y.val := congrArg Fin.val h3
          have hi : p⁻¹ y = 3 := inv_eq 3 h3
          simp [hn0, hn1, hn2, hv, hi]
        · have hn3 : (p 3).val ≠ y.val := fun e => h3 (Fin.ext e)
          have h4 : p 4 = y := by
            obtain ⟨x, hx⟩ := p.surjective y
            fin_cases x
            · exact absurd hx h0
            · exact absurd hx h1
            · exact absurd hx h2
            · exact absurd hx h3
            · exact hx
          have hi : p⁻¹ y = 4 := inv_eq 4 h4
          simp [hn0, hn1, hn2, hn3, hi]

private lemma toP5_inv (p : Perm (Fin 5)) : toP5 p⁻¹ = pInv (toP5 p) := by
  exact Prod.ext (findIdx_toP5 p 0).symm (Prod.ext (findIdx_toP5 p 1).symm
    (Prod.ext (findIdx_toP5 p 2).symm (Prod.ext (findIdx_toP5 p 3).symm (findIdx_toP5 p 4).symm)))

private def maskOf (S : Finset (Fin 5)) : ℕ :=
  (if (0 : Fin 5) ∈ S then 1 else 0) +
  (if (1 : Fin 5) ∈ S then 2 else 0) +
  (if (2 : Fin 5) ∈ S then 4 else 0) +
  (if (3 : Fin 5) ∈ S then 8 else 0) +
  (if (4 : Fin 5) ∈ S then 16 else 0)

private lemma testBit_maskOf (S : Finset (Fin 5)) (i : Fin 5) :
    (maskOf S).testBit i.val = decide (i ∈ S) := by
  unfold maskOf
  by_cases h0 : (0 : Fin 5) ∈ S <;> by_cases h1 : (1 : Fin 5) ∈ S <;>
  by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
  by_cases h4 : (4 : Fin 5) ∈ S <;> fin_cases i <;> simp [h0, h1, h2, h3, h4] <;> decide

private lemma maskOf_inj {S T : Finset (Fin 5)} (h : maskOf S = maskOf T) : S = T := by
  ext i
  have := congrArg (fun m => m.testBit i.val) h
  simpa [testBit_maskOf] using this

private def fStep (a b : P5) (m : ℕ) : ℕ :=
  m |||
  (if m.testBit 0 then (1 <<< pApp a 0) ||| (1 <<< pApp b 0) else 0) |||
  (if m.testBit 1 then (1 <<< pApp a 1) ||| (1 <<< pApp b 1) else 0) |||
  (if m.testBit 2 then (1 <<< pApp a 2) ||| (1 <<< pApp b 2) else 0) |||
  (if m.testBit 3 then (1 <<< pApp a 3) ||| (1 <<< pApp b 3) else 0) |||
  (if m.testBit 4 then (1 <<< pApp a 4) ||| (1 <<< pApp b 4) else 0)

private lemma testBit_shiftLeft_one (j i : ℕ) : (1 <<< j).testBit i = decide (j = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : j ≤ i
  · have hge : (i ≥ j) := h
    simp only [hge, decide_true, Bool.true_and]
    by_cases e : j = i
    · subst e; simp
    · obtain ⟨d, hd⟩ : ∃ d, i - j = d + 1 := ⟨i - j - 1, by omega⟩
      rw [hd, show (1 : ℕ).testBit (d + 1) = false by simp [Nat.testBit_succ]]
      simp [e]
  · have hnge : ¬ (i ≥ j) := h
    have hne : j ≠ i := by omega
    simp [hnge, hne]

private lemma testBit_branch (P : Prop) [Decidable P] (u v j : ℕ) :
    (if P then (1 <<< u) ||| (1 <<< v) else 0).testBit j = decide (P ∧ (u = j ∨ v = j)) := by
  by_cases hp : P
  · simp only [hp, if_true, Nat.testBit_or, testBit_shiftLeft_one, true_and]
    by_cases hu : u = j <;> by_cases hv : v = j <;> simp [hu, hv]
  · simp [hp]

private lemma maskOf_step (a b : Perm (Fin 5)) (S : Finset (Fin 5)) :
    maskOf (step a b S) = fStep (toP5 a) (toP5 b) (maskOf S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · let j : Fin 5 := ⟨i, hi⟩
    change (maskOf (step a b S)).testBit j.val = (fStep (toP5 a) (toP5 b) (maskOf S)).testBit j.val
    rw [testBit_maskOf]
    unfold fStep
    simp only [Nat.testBit_or]
    rw [show pApp (toP5 a) 0 = (a 0).val from pApp_toP5 a 0,
        show pApp (toP5 b) 0 = (b 0).val from pApp_toP5 b 0,
        show pApp (toP5 a) 1 = (a 1).val from pApp_toP5 a 1,
        show pApp (toP5 b) 1 = (b 1).val from pApp_toP5 b 1,
        show pApp (toP5 a) 2 = (a 2).val from pApp_toP5 a 2,
        show pApp (toP5 b) 2 = (b 2).val from pApp_toP5 b 2,
        show pApp (toP5 a) 3 = (a 3).val from pApp_toP5 a 3,
        show pApp (toP5 b) 3 = (b 3).val from pApp_toP5 b 3,
        show pApp (toP5 a) 4 = (a 4).val from pApp_toP5 a 4,
        show pApp (toP5 b) 4 = (b 4).val from pApp_toP5 b 4]
    rw [testBit_maskOf S j,
        show (maskOf S).testBit 0 = decide ((0 : Fin 5) ∈ S) from testBit_maskOf S 0,
        show (maskOf S).testBit 1 = decide ((1 : Fin 5) ∈ S) from testBit_maskOf S 1,
        show (maskOf S).testBit 2 = decide ((2 : Fin 5) ∈ S) from testBit_maskOf S 2,
        show (maskOf S).testBit 3 = decide ((3 : Fin 5) ∈ S) from testBit_maskOf S 3,
        show (maskOf S).testBit 4 = decide ((4 : Fin 5) ∈ S) from testBit_maskOf S 4]
    simp only [decide_eq_true_eq, testBit_branch]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, step, Finset.mem_union, Finset.mem_image, Fin.ext_iff]
    constructor
    · rintro ((hj | ⟨x, hx, ha⟩) | ⟨x, hx, hb⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hj))))
      · fin_cases x <;> first
          | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, Or.inl ha⟩))))
          | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, Or.inl ha⟩)))
          | exact Or.inl (Or.inl (Or.inr ⟨hx, Or.inl ha⟩))
          | exact Or.inl (Or.inr ⟨hx, Or.inl ha⟩)
          | exact Or.inr ⟨hx, Or.inl ha⟩
      · fin_cases x <;> first
          | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, Or.inr hb⟩))))
          | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, Or.inr hb⟩)))
          | exact Or.inl (Or.inl (Or.inr ⟨hx, Or.inr hb⟩))
          | exact Or.inl (Or.inr ⟨hx, Or.inr hb⟩)
          | exact Or.inr ⟨hx, Or.inr hb⟩
    · intro h
      rcases h with (((((hj | ⟨h0, h0e⟩) | ⟨h1, h1e⟩) | ⟨h2, h2e⟩) | ⟨h3, h3e⟩) | ⟨h4, h4e⟩)
      · exact Or.inl (Or.inl hj)
      · rcases h0e with e | e
        · exact Or.inl (Or.inr ⟨0, h0, e⟩)
        · exact Or.inr ⟨0, h0, e⟩
      · rcases h1e with e | e
        · exact Or.inl (Or.inr ⟨1, h1, e⟩)
        · exact Or.inr ⟨1, h1, e⟩
      · rcases h2e with e | e
        · exact Or.inl (Or.inr ⟨2, h2, e⟩)
        · exact Or.inr ⟨2, h2, e⟩
      · rcases h3e with e | e
        · exact Or.inl (Or.inr ⟨3, h3, e⟩)
        · exact Or.inr ⟨3, h3, e⟩
      · rcases h4e with e | e
        · exact Or.inl (Or.inr ⟨4, h4, e⟩)
        · exact Or.inr ⟨4, h4, e⟩
  · have hlt : maskOf (step a b S) < 2 ^ i :=
      lt_of_lt_of_le (by unfold maskOf; split_ifs <;> omega)
        (le_trans (show 32 ≤ 2 ^ 5 by norm_num) (Nat.pow_le_pow_right (by omega) (by omega)))
    have h1 : (maskOf (step a b S)).testBit i = false := Nat.testBit_lt_two_pow hlt
    have hlt2_32 : fStep (toP5 a) (toP5 b) (maskOf S) < 32 := by
      have hm : maskOf S < 32 := by unfold maskOf; split_ifs <;> omega
      have hs : ∀ (x : Fin 5), 1 <<< x.val < 32 := by decide
      have hor : ∀ u v : ℕ, u < 32 → v < 32 → u ||| v < 32 := fun u v hu hv => by
        exact Nat.or_lt_two_pow (n := 5) (by omega) (by omega)
      have hbr : ∀ (c : Bool) (x y : Fin 5), (if c then (1 <<< x.val) ||| (1 <<< y.val) else 0) < 32 := by
        intro c x y; cases c <;> simp only [Bool.false_eq_true, if_false, if_true]
        · omega
        · exact hor _ _ (hs x) (hs y)
      unfold fStep
      rw [show pApp (toP5 a) 0 = (a 0).val from pApp_toP5 a 0,
          show pApp (toP5 b) 0 = (b 0).val from pApp_toP5 b 0,
          show pApp (toP5 a) 1 = (a 1).val from pApp_toP5 a 1,
          show pApp (toP5 b) 1 = (b 1).val from pApp_toP5 b 1,
          show pApp (toP5 a) 2 = (a 2).val from pApp_toP5 a 2,
          show pApp (toP5 b) 2 = (b 2).val from pApp_toP5 b 2,
          show pApp (toP5 a) 3 = (a 3).val from pApp_toP5 a 3,
          show pApp (toP5 b) 3 = (b 3).val from pApp_toP5 b 3,
          show pApp (toP5 a) 4 = (a 4).val from pApp_toP5 a 4,
          show pApp (toP5 b) 4 = (b 4).val from pApp_toP5 b 4]
      exact hor _ _ (hor _ _ (hor _ _ (hor _ _ (hor _ _ hm (hbr _ (a 0) (b 0))) (hbr _ (a 1) (b 1)))
        (hbr _ (a 2) (b 2))) (hbr _ (a 3) (b 3))) (hbr _ (a 4) (b 4))
    have h2 : (fStep (toP5 a) (toP5 b) (maskOf S)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2_32
        (le_trans (show 32 ≤ 2 ^ 5 by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))))
    rw [h1, h2]

private def fReach (a b : P5) (i : ℕ) : ℕ :=
  fStep a b (fStep a b (fStep a b (fStep a b (1 <<< i))))

private lemma maskOf_reach (a b : Perm (Fin 5)) (i : Fin 5) :
    maskOf (reach a b i) = fReach (toP5 a) (toP5 b) i.val := by
  have hm : maskOf ({i} : Finset (Fin 5)) = 1 <<< i.val := by fin_cases i <;> decide
  simp only [reach, Function.iterate_succ_apply', Function.iterate_zero_apply, fReach,
    maskOf_step, hm]

private def fOrbits (a b : P5) : ℕ :=
  let r0 := fReach a b 0; let r1 := fReach a b 1; let r2 := fReach a b 2
  let r3 := fReach a b 3; let r4 := fReach a b 4
  1 + (if r1 == r0 then 0 else 1) +
  (if r2 == r0 || r2 == r1 then 0 else 1) +
  (if r3 == r0 || r3 == r1 || r3 == r2 then 0 else 1) +
  (if r4 == r0 || r4 == r1 || r4 == r2 || r4 == r3 then 0 else 1)

private lemma card_five (r0 r1 r2 r3 r4 : ℕ) :
    ({r0, r1, r2, r3, r4} : Finset ℕ).card =
      1 + (if r1 == r0 then 0 else 1) +
      (if r2 == r0 || r2 == r1 then 0 else 1) +
      (if r3 == r0 || r3 == r1 || r3 == r2 then 0 else 1) +
      (if r4 == r0 || r4 == r1 || r4 == r2 || r4 == r3 then 0 else 1) := by
  have c4 : ({r0, r1, r2, r3, r4} : Finset ℕ).card =
      ({r0, r1, r2, r3} : Finset ℕ).card + (if r4 == r0 || r4 == r1 || r4 == r2 || r4 == r3 then 0 else 1) := by
    rw [show ({r0, r1, r2, r3, r4} : Finset ℕ) = insert r4 {r0, r1, r2, r3} by ext x; simp; tauto]
    by_cases h : r4 ∈ ({r0, r1, r2, r3} : Finset ℕ)
    · rw [Finset.insert_eq_of_mem h]; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp
    · rw [Finset.card_insert_of_notMem h]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have c3 : ({r0, r1, r2, r3} : Finset ℕ).card =
      ({r0, r1, r2} : Finset ℕ).card + (if r3 == r0 || r3 == r1 || r3 == r2 then 0 else 1) := by
    rw [show ({r0, r1, r2, r3} : Finset ℕ) = insert r3 {r0, r1, r2} by ext x; simp; tauto]
    by_cases h : r3 ∈ ({r0, r1, r2} : Finset ℕ)
    · rw [Finset.insert_eq_of_mem h]; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> simp
    · rw [Finset.card_insert_of_notMem h]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [h.1, h.2.1, h.2.2]
  have c2 : ({r0, r1, r2} : Finset ℕ).card =
      ({r0, r1} : Finset ℕ).card + (if r2 == r0 || r2 == r1 then 0 else 1) := by
    rw [show ({r0, r1, r2} : Finset ℕ) = insert r2 {r0, r1} by ext x; simp; tauto]
    by_cases h : r2 ∈ ({r0, r1} : Finset ℕ)
    · rw [Finset.insert_eq_of_mem h]; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp
    · rw [Finset.card_insert_of_notMem h]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [h.1, h.2]
  have c1 : ({r0, r1} : Finset ℕ).card = 1 + (if r1 == r0 then 0 else 1) := by
    rw [show ({r0, r1} : Finset ℕ) = insert r1 {r0} by ext x; simp; tauto]
    by_cases h : r1 = r0
    · subst h; simp
    · rw [Finset.card_insert_of_notMem (by simp [h])]; simp [h]
  omega

private lemma numOrbits_eq_fOrbits (a b : Perm (Fin 5)) :
    numOrbits a b = fOrbits (toP5 a) (toP5 b) := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  have hinj : ((Finset.univ.image (reach a b)).image maskOf).card = (Finset.univ.image (reach a b)).card :=
    Finset.card_image_of_injective _ (fun _ _ h => maskOf_inj h)
  rw [numOrbits, ← hinj, Finset.image_image, huniv]
  simp only [Finset.image_insert, Finset.image_singleton, Function.comp_apply, maskOf_reach]
  exact card_five _ _ _ _ _

private lemma toP5_inj : Function.Injective toP5 := by
  intro p q h
  simp only [toP5, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

private def c0 : List P5 := [(0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 2, 4), (0, 1, 3, 4, 2), (0, 1, 4, 2, 3), (0, 1, 4, 3, 2), (0, 2, 1, 3, 4), (0, 2, 1, 4, 3), (0, 2, 3, 1, 4), (0, 2, 3, 4, 1), (0, 2, 4, 1, 3), (0, 2, 4, 3, 1), (0, 3, 1, 2, 4), (0, 3, 1, 4, 2), (0, 3, 2, 1, 4), (0, 3, 2, 4, 1), (0, 3, 4, 1, 2), (0, 3, 4, 2, 1), (0, 4, 1, 2, 3), (0, 4, 1, 3, 2), (0, 4, 2, 1, 3), (0, 4, 2, 3, 1), (0, 4, 3, 1, 2), (0, 4, 3, 2, 1)]
private def c1 : List P5 := [(1, 0, 2, 3, 4), (1, 0, 2, 4, 3), (1, 0, 3, 2, 4), (1, 0, 3, 4, 2), (1, 0, 4, 2, 3), (1, 0, 4, 3, 2), (1, 2, 0, 3, 4), (1, 2, 0, 4, 3), (1, 2, 3, 0, 4), (1, 2, 3, 4, 0), (1, 2, 4, 0, 3), (1, 2, 4, 3, 0), (1, 3, 0, 2, 4), (1, 3, 0, 4, 2), (1, 3, 2, 0, 4), (1, 3, 2, 4, 0), (1, 3, 4, 0, 2), (1, 3, 4, 2, 0), (1, 4, 0, 2, 3), (1, 4, 0, 3, 2), (1, 4, 2, 0, 3), (1, 4, 2, 3, 0), (1, 4, 3, 0, 2), (1, 4, 3, 2, 0)]
private def c2 : List P5 := [(2, 0, 1, 3, 4), (2, 0, 1, 4, 3), (2, 0, 3, 1, 4), (2, 0, 3, 4, 1), (2, 0, 4, 1, 3), (2, 0, 4, 3, 1), (2, 1, 0, 3, 4), (2, 1, 0, 4, 3), (2, 1, 3, 0, 4), (2, 1, 3, 4, 0), (2, 1, 4, 0, 3), (2, 1, 4, 3, 0), (2, 3, 0, 1, 4), (2, 3, 0, 4, 1), (2, 3, 1, 0, 4), (2, 3, 1, 4, 0), (2, 3, 4, 0, 1), (2, 3, 4, 1, 0), (2, 4, 0, 1, 3), (2, 4, 0, 3, 1), (2, 4, 1, 0, 3), (2, 4, 1, 3, 0), (2, 4, 3, 0, 1), (2, 4, 3, 1, 0)]
private def c3 : List P5 := [(3, 0, 1, 2, 4), (3, 0, 1, 4, 2), (3, 0, 2, 1, 4), (3, 0, 2, 4, 1), (3, 0, 4, 1, 2), (3, 0, 4, 2, 1), (3, 1, 0, 2, 4), (3, 1, 0, 4, 2), (3, 1, 2, 0, 4), (3, 1, 2, 4, 0), (3, 1, 4, 0, 2), (3, 1, 4, 2, 0), (3, 2, 0, 1, 4), (3, 2, 0, 4, 1), (3, 2, 1, 0, 4), (3, 2, 1, 4, 0), (3, 2, 4, 0, 1), (3, 2, 4, 1, 0), (3, 4, 0, 1, 2), (3, 4, 0, 2, 1), (3, 4, 1, 0, 2), (3, 4, 1, 2, 0), (3, 4, 2, 0, 1), (3, 4, 2, 1, 0)]
private def c4 : List P5 := [(4, 0, 1, 2, 3), (4, 0, 1, 3, 2), (4, 0, 2, 1, 3), (4, 0, 2, 3, 1), (4, 0, 3, 1, 2), (4, 0, 3, 2, 1), (4, 1, 0, 2, 3), (4, 1, 0, 3, 2), (4, 1, 2, 0, 3), (4, 1, 2, 3, 0), (4, 1, 3, 0, 2), (4, 1, 3, 2, 0), (4, 2, 0, 1, 3), (4, 2, 0, 3, 1), (4, 2, 1, 0, 3), (4, 2, 1, 3, 0), (4, 2, 3, 0, 1), (4, 2, 3, 1, 0), (4, 3, 0, 1, 2), (4, 3, 0, 2, 1), (4, 3, 1, 0, 2), (4, 3, 1, 2, 0), (4, 3, 2, 0, 1), (4, 3, 2, 1, 0)]
private def allP5 : List P5 := c0 ++ c1 ++ c2 ++ c3 ++ c4
private lemma nodup_allP5 : allP5.Nodup := by decide
private def isPerm5 (q : P5) : Bool :=
  q.1 < 5 && q.2.1 < 5 && q.2.2.1 < 5 && q.2.2.2.1 < 5 && q.2.2.2.2 < 5 &&
  q.1 != q.2.1 && q.1 != q.2.2.1 && q.1 != q.2.2.2.1 && q.1 != q.2.2.2.2 &&
  q.2.1 != q.2.2.1 && q.2.1 != q.2.2.2.1 && q.2.1 != q.2.2.2.2 &&
  q.2.2.1 != q.2.2.2.1 && q.2.2.1 != q.2.2.2.2 && q.2.2.2.1 != q.2.2.2.2
private lemma valid_allP5 : allP5.all isPerm5 = true := by decide
private lemma eq_univ_image_toP5 : allP5.toFinset = Finset.univ.image toP5 := by
  have hsub : allP5.toFinset ⊆ Finset.univ.image toP5 := by
    intro q hq
    have hok := List.all_eq_true.mp valid_allP5 q (List.mem_toFinset.mp hq)
    simp only [isPerm5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hab⟩, hac⟩, had⟩, hae⟩, hbc⟩, hbd⟩, hbe⟩, hcd⟩, hce⟩, hde⟩
    let f : Fin 5 → Fin 5 | 0 => ⟨q.1, ha⟩ | 1 => ⟨q.2.1, hb⟩ | 2 => ⟨q.2.2.1, hc⟩ | 3 => ⟨q.2.2.2.1, hd⟩ | 4 => ⟨q.2.2.2.2, he⟩
    have hfinj : Function.Injective f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f, Fin.ext_iff]
    refine Finset.mem_image.mpr ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), Finset.mem_univ _, ?_⟩
    simp [toP5, f]
  have hc1 : allP5.toFinset.card = 120 := by rw [List.toFinset_card_of_nodup nodup_allP5]; decide
  have hc2 : (Finset.univ.image toP5).card = 120 := by
    rw [Finset.card_image_of_injective _ toP5_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
private def fCount (π : P5) (k : ℕ) : ℕ :=
  (allP5.filter fun s => fOrbits s (pComp (pInv s) π) == k).length
private lemma factCount_eq_fCount (π : Perm (Fin 5)) (k : ℕ) :
    factCount π k = fCount (toP5 π) k := by
  unfold factCount fCount
  have himg : ((Finset.univ.filter fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * π) = k).image toP5) =
      (allP5.filter fun s => fOrbits s (pComp (pInv s) (toP5 π)) == k).toFinset := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, ?_⟩
      · have : toP5 s ∈ Finset.univ.image toP5 := Finset.mem_image_of_mem toP5 (Finset.mem_univ s)
        rwa [← eq_univ_image_toP5, List.mem_toFinset] at this
      · rw [← toP5_inv, ← toP5_mul, ← numOrbits_eq_fOrbits]; exact hs
    · rintro ⟨hq, hfo⟩
      have hmem : q ∈ Finset.univ.image toP5 := by rw [← eq_univ_image_toP5]; exact List.mem_toFinset.mpr hq
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hmem
      refine ⟨s, ?_, rfl⟩
      rw [numOrbits_eq_fOrbits, toP5_mul, toP5_inv]; exact hfo
  have hndf := nodup_allP5.filter (fun s => fOrbits s (pComp (pInv s) (toP5 π)) == k)
  rw [← Finset.card_image_of_injective _ toP5_inj, himg, List.toFinset_card_of_nodup hndf]
private def fCountChunk (ch : List P5) (π : P5) (k : ℕ) : ℕ :=
  (ch.filter fun s => fOrbits s (pComp (pInv s) π) == k).length
private lemma fCount_split (π : P5) (k : ℕ) :
    fCount π k = fCountChunk c0 π k + fCountChunk c1 π k + fCountChunk c2 π k + fCountChunk c3 π k + fCountChunk c4 π k := by
  simp [fCount, allP5, fCountChunk, List.filter_append, List.length_append]
  omega
private def chunkCounts (ch : List P5) (π : P5) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (fCountChunk ch π 1, fCountChunk ch π 2, fCountChunk ch π 3, fCountChunk ch π 4, fCountChunk ch π 5)
private lemma r0_c0 : chunkCounts c0 (0, 1, 2, 3, 4) = (0, 6, 11, 6, 1) := by decide
private lemma r0_c1 : chunkCounts c1 (0, 1, 2, 3, 4) = (6, 11, 6, 1, 0) := by decide
private lemma r0_c2 : chunkCounts c2 (0, 1, 2, 3, 4) = (6, 11, 6, 1, 0) := by decide
private lemma r0_c3 : chunkCounts c3 (0, 1, 2, 3, 4) = (6, 11, 6, 1, 0) := by decide
private lemma r0_c4 : chunkCounts c4 (0, 1, 2, 3, 4) = (6, 11, 6, 1, 0) := by decide
private lemma r1_c0 : chunkCounts c0 (1, 0, 2, 3, 4) = (6, 11, 6, 1, 0) := by decide
private lemma r1_c1 : chunkCounts c1 (1, 0, 2, 3, 4) = (6, 11, 6, 1, 0) := by decide
private lemma r1_c2 : chunkCounts c2 (1, 0, 2, 3, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r1_c3 : chunkCounts c3 (1, 0, 2, 3, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r1_c4 : chunkCounts c4 (1, 0, 2, 3, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r2_c0 : chunkCounts c0 (1, 0, 3, 2, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r2_c1 : chunkCounts c1 (1, 0, 3, 2, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r2_c2 : chunkCounts c2 (1, 0, 3, 2, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r2_c3 : chunkCounts c3 (1, 0, 3, 2, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r2_c4 : chunkCounts c4 (1, 0, 3, 2, 4) = (20, 4, 0, 0, 0) := by decide
private lemma r3_c0 : chunkCounts c0 (1, 2, 0, 3, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r3_c1 : chunkCounts c1 (1, 2, 0, 3, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r3_c2 : chunkCounts c2 (1, 2, 0, 3, 4) = (12, 10, 2, 0, 0) := by decide
private lemma r3_c3 : chunkCounts c3 (1, 2, 0, 3, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r3_c4 : chunkCounts c4 (1, 2, 0, 3, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r4_c0 : chunkCounts c0 (1, 2, 0, 4, 3) = (20, 4, 0, 0, 0) := by decide
private lemma r4_c1 : chunkCounts c1 (1, 2, 0, 4, 3) = (20, 4, 0, 0, 0) := by decide
private lemma r4_c2 : chunkCounts c2 (1, 2, 0, 4, 3) = (20, 4, 0, 0, 0) := by decide
private lemma r4_c3 : chunkCounts c3 (1, 2, 0, 4, 3) = (24, 0, 0, 0, 0) := by decide
private lemma r4_c4 : chunkCounts c4 (1, 2, 0, 4, 3) = (24, 0, 0, 0, 0) := by decide
private lemma r5_c0 : chunkCounts c0 (1, 2, 3, 0, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r5_c1 : chunkCounts c1 (1, 2, 3, 0, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r5_c2 : chunkCounts c2 (1, 2, 3, 0, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r5_c3 : chunkCounts c3 (1, 2, 3, 0, 4) = (18, 6, 0, 0, 0) := by decide
private lemma r5_c4 : chunkCounts c4 (1, 2, 3, 0, 4) = (24, 0, 0, 0, 0) := by decide
private lemma r6_c0 : chunkCounts c0 (1, 2, 3, 4, 0) = (24, 0, 0, 0, 0) := by decide
private lemma r6_c1 : chunkCounts c1 (1, 2, 3, 4, 0) = (24, 0, 0, 0, 0) := by decide
private lemma r6_c2 : chunkCounts c2 (1, 2, 3, 4, 0) = (24, 0, 0, 0, 0) := by decide
private lemma r6_c3 : chunkCounts c3 (1, 2, 3, 4, 0) = (24, 0, 0, 0, 0) := by decide
private lemma r6_c4 : chunkCounts c4 (1, 2, 3, 4, 0) = (24, 0, 0, 0, 0) := by decide
private lemma toP5_rep (r : Fin 7) : toP5 (rep r) = match r with
  | 0 => (0, 1, 2, 3, 4)
  | 1 => (1, 0, 2, 3, 4)
  | 2 => (1, 0, 3, 2, 4)
  | 3 => (1, 2, 0, 3, 4)
  | 4 => (1, 2, 0, 4, 3)
  | 5 => (1, 2, 3, 0, 4)
  | 6 => (1, 2, 3, 4, 0) := by
  fin_cases r <;> decide
private lemma proof : ∀ (r : Fin 7) (k : Fin 5), factCount (rep r) (k.val + 1) = table r k := by
  intro r k
  rw [factCount_eq_fCount, toP5_rep, fCount_split]
  fin_cases r
  · have h0 := r0_c0; have h1 := r0_c1; have h2 := r0_c2; have h3 := r0_c3; have h4 := r0_c4
    unfold chunkCounts at h0 h1 h2 h3 h4
    simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4
    fin_cases k <;> simp [table, h0, h1, h2, h3, h4]
  · have h0 := r1_c0; have h1 := r1_c1; have h2 := r1_c2; have h3 := r1_c3; have h4 := r1_c4
    unfold chunkCounts at h0 h1 h2 h3 h4
    simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4
    fin_cases k <;> simp [table, h0, h1, h2, h3, h4]
  · have h0 := r2_c0; have h1 := r2_c1; have h2 := r2_c2; have h3 := r2_c3; have h4 := r2_c4
    unfold chunkCounts at h0 h1 h2 h3 h4
    simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4
    fin_cases k <;> simp [table, h0, h1, h2, h3, h4]
  · have h0 := r3_c0; have h1 := r3_c1; have h2 := r3_c2; have h3 := r3_c3; have h4 := r3_c4
    unfold chunkCounts at h0 h1 h2 h3 h4
    simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4
    fin_cases k <;> simp [table, h0, h1, h2, h3, h4]
  · have h0 := r4_c0; have h1 := r4_c1; have h2 := r4_c2; have h3 := r4_c3; have h4 := r4_c4
    unfold chunkCounts at h0 h1 h2 h3 h4
    simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4
    fin_cases k <;> simp [table, h0, h1, h2, h3, h4]
  · have h0 := r5_c0; have h1 := r5_c1; have h2 := r5_c2; have h3 := r5_c3; have h4 := r5_c4
    unfold chunkCounts at h0 h1 h2 h3 h4
    simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4
    fin_cases k <;> simp [table, h0, h1, h2, h3, h4]
  · have h0 := r6_c0; have h1 := r6_c1; have h2 := r6_c2; have h3 := r6_c3; have h4 := r6_c4
    unfold chunkCounts at h0 h1 h2 h3 h4
    simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4
    fin_cases k <;> simp [table, h0, h1, h2, h3, h4]

end OMA.P_mo_295285

theorem OMA.solution : type_of% @OMA.S_mo_295285.main :=
  OMA.P_mo_295285.proof

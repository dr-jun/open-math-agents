import OMAStatements.S_mo_430398

open OMA.S_mo_430398

theorem OMA.solution : type_of% @OMA.S_mo_430398.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X A B _ _ c hsym hzero hassoc
    have hzero_r : ∀ b, c b 0 = 0 := fun b => (hsym b 0).trans (hzero b)
    let addG : (X → A) × (X → B) → (X → A) × (X → B) → (X → A) × (X → B) :=
      fun p q => (fun x => p.1 x + q.1 x + c (p.2 x) (q.2 x), fun x => p.2 x + q.2 x)
    let negG : (X → A) × (X → B) → (X → A) × (X → B) :=
      fun p => (fun x => -p.1 x - c (p.2 x) (-p.2 x), fun x => -p.2 x)
    let zeroG : (X → A) × (X → B) := (0, 0)
    let G : AddCommGroup ((X → A) × (X → B)) :=
      { add := addG
        zero := zeroG
        neg := negG
        sub := fun p q => addG p (negG q)
        nsmul := @nsmulRec _ ⟨zeroG⟩ ⟨addG⟩
        zsmul := @zsmulRec _ ⟨zeroG⟩ ⟨addG⟩ ⟨negG⟩ (@nsmulRec _ ⟨zeroG⟩ ⟨addG⟩)
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        sub_eq_add_neg := fun _ _ => rfl
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl
        add_assoc := fun p q r => by
          apply Prod.ext
          · funext x
            change p.1 x + q.1 x + c (p.2 x) (q.2 x) + r.1 x + c (p.2 x + q.2 x) (r.2 x) =
              p.1 x + (q.1 x + r.1 x + c (q.2 x) (r.2 x)) + c (p.2 x) (q.2 x + r.2 x)
            have h := hassoc (p.2 x) (q.2 x) (r.2 x)
            rw [show p.1 x + q.1 x + c (p.2 x) (q.2 x) + r.1 x + c (p.2 x + q.2 x) (r.2 x) =
                p.1 x + q.1 x + r.1 x + (c (p.2 x) (q.2 x) + c (p.2 x + q.2 x) (r.2 x)) by abel, h]
            abel
          · funext x; exact add_assoc _ _ _
        zero_add := fun p => by
          apply Prod.ext
          · funext x; change 0 + p.1 x + c 0 (p.2 x) = p.1 x; rw [zero_add, hzero, add_zero]
          · funext x; exact zero_add _
        add_zero := fun p => by
          apply Prod.ext
          · funext x; change p.1 x + 0 + c (p.2 x) 0 = p.1 x; rw [add_zero, hzero_r, add_zero]
          · funext x; exact add_zero _
        neg_add_cancel := fun p => by
          apply Prod.ext
          · funext x
            change -p.1 x - c (p.2 x) (-p.2 x) + p.1 x + c (-p.2 x) (p.2 x) = 0
            rw [hsym (-p.2 x) (p.2 x)]
            abel
          · funext x; exact neg_add_cancel _
        add_comm := fun p q => by
          apply Prod.ext
          · funext x
            change p.1 x + q.1 x + c (p.2 x) (q.2 x) = q.1 x + p.1 x + c (q.2 x) (p.2 x)
            rw [hsym (p.2 x) (q.2 x)]
            abel
          · funext x; exact add_comm _ _ }
    refine ⟨G, fun _ _ => rfl, ?_⟩
    rintro ⟨s, hs⟩
    let e : (X → A) × (X → B) ≃ (X → A) × (X → B) :=
      { toFun := fun p => (fun x => p.1 x - s (p.2 x), p.2)
        invFun := fun p => (fun x => p.1 x + s (p.2 x), p.2)
        left_inv := fun p => by apply Prod.ext <;> funext x <;> dsimp <;> abel
        right_inv := fun p => by apply Prod.ext <;> funext x <;> dsimp <;> abel }
    refine ⟨e, fun p q => ?_⟩
    apply Prod.ext
    · funext x
      change p.1 x + q.1 x + c (p.2 x) (q.2 x) - s (p.2 x + q.2 x) =
        (p.1 x - s (p.2 x)) + (q.1 x - s (q.2 x))
      rw [hs (p.2 x) (q.2 x)]
      abel
    · rfl
  · let e : ZMod 2 × ZMod 2 ≃ ZMod 4 :=
      { toFun := fun p =>
          match p with
          | (0, 0) => 0
          | (0, 1) => 1
          | (1, 0) => 2
          | (1, 1) => 3
        invFun := fun z =>
          match z with
          | 0 => (0, 0)
          | 1 => (0, 1)
          | 2 => (1, 0)
          | 3 => (1, 1)
        left_inv := by decide
        right_inv := by decide }
    refine ⟨e, ?_⟩
    decide
  · refine ⟨fun e => ?_⟩
    have h2 : e 2 = 0 := by
      have h := map_add e 1 1
      rw [show (1 : ZMod 4) + 1 = 2 by decide] at h
      rw [h]
      have hpair : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
      exact hpair (e 1)
    have h0 : (2 : ZMod 4) = 0 := e.injective (h2.trans (map_zero e).symm)
    exact absurd h0 (by decide)

import OMAStatements.S_mo_31174

namespace OMA.P_mo_31174

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  have : Nonempty (ℕ → Bool) := ⟨fun _ => false⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have := congrFun hn n
  cases hfn : f n n <;> simp [hfn] at this

private def mkOp {α : Type} [DecidableEq α] (z : α) (P : α → Prop) [DecidablePred P]
    (a b : α) : α :=
  if a = b ∧ P a then a else z

private lemma mkOp_assoc {α : Type} [DecidableEq α] (z : α) (P : α → Prop) [DecidablePred P]
    (hPz : ¬ P z) (a b c : α) :
    mkOp z P (mkOp z P a b) c = mkOp z P a (mkOp z P b c) := by
  have hzl : ∀ x, mkOp z P z x = z := fun x => if_neg (fun h => hPz h.2)
  have hzr : ∀ x, mkOp z P x z = z := fun x => if_neg (fun ⟨heq, hPx⟩ => hPz (heq ▸ hPx))
  by_cases h1 : a = b ∧ P a
  · rcases h1 with ⟨rfl, hPa⟩
    have hL : mkOp z P a a = a := if_pos ⟨rfl, hPa⟩
    rw [hL]
    by_cases h2 : a = c
    · subst h2; rw [hL]; exact hL.symm
    · have hne : mkOp z P a c = z := if_neg (fun h => h2 h.1)
      rw [hne, hzr]
  · have hL : mkOp z P a b = z := if_neg h1
    rw [hL, hzl]
    by_cases h2 : b = c ∧ P b
    · rcases h2 with ⟨rfl, hPb⟩
      have hR : mkOp z P b b = b := if_pos ⟨rfl, hPb⟩
      rw [hR, hL]
    · have hR : mkOp z P b c = z := if_neg h2
      rw [hR, hzr]

private lemma proof :
    ¬ Set.Countable {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} ∧
    ¬ Set.Countable {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} := by
  constructor
  · let mk (f : ℕ → Bool) : ℕ → ℕ → ℕ :=
      mkOp 0 (fun a => 0 < a ∧ f (a - 1) = true)
    have hmem : ∀ f, mk f ∈ {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      fun f => mkOp_assoc 0 _ (by simp)
    have hinj : Function.Injective mk := by
      intro f g h; ext n
      have he := congrFun (congrFun h (n + 1)) (n + 1)
      have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [mk, mkOp, true_and, Nat.add_sub_cancel, show 0 < n + 1 by omega] at he
      cases hf : f n <;> cases hg : g n <;> simp [hf, hg, hne, hne.symm] at he ⊢
    intro hc
    have hsub : Set.Countable (Set.range mk) := hc.mono (by rintro _ ⟨f, rfl⟩; exact hmem f)
    have : Countable (Set.range mk) := hsub.to_subtype
    exact not_countable_nat_bool (Function.Injective.countable
      (f := fun f => (⟨mk f, ⟨f, rfl⟩⟩ : Set.range mk))
      (fun _ _ h => hinj (congrArg Subtype.val h)))
  · let mk (f : ℕ → Bool) : ℕ+ → ℕ+ → ℕ+ :=
      mkOp 1 (fun a => 2 ≤ a.val ∧ f (a.val - 2) = true)
    have hmem : ∀ f, mk f ∈ {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      fun f => mkOp_assoc 1 _ (by simp)
    have hinj : Function.Injective mk := by
      intro f g h; ext n
      let x : ℕ+ := ⟨n + 2, by omega⟩
      have he := congrFun (congrFun h x) x
      have hx2 : 2 ≤ x.val := Nat.le_add_left 2 n
      have hxs : x.val - 2 = n := Nat.add_sub_cancel n 2
      have hne : x ≠ 1 := fun e => by have : n + 2 = 1 := congrArg PNat.val e; omega
      simp only [mk, mkOp, true_and, hx2, hxs] at he
      cases hf : f n <;> cases hg : g n <;> simp [hf, hg, hne, hne.symm] at he ⊢
    intro hc
    have hsub : Set.Countable (Set.range mk) := hc.mono (by rintro _ ⟨f, rfl⟩; exact hmem f)
    have : Countable (Set.range mk) := hsub.to_subtype
    exact not_countable_nat_bool (Function.Injective.countable
      (f := fun f => (⟨mk f, ⟨f, rfl⟩⟩ : Set.range mk))
      (fun _ _ h => hinj (congrArg Subtype.val h)))

end OMA.P_mo_31174

theorem OMA.solution : type_of% @OMA.S_mo_31174.main :=
  OMA.P_mo_31174.proof

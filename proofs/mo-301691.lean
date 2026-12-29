import OMAStatements.S_mo_301691

namespace OMA.P_mo_301691

private lemma backward_iter {R : Type} (n : ℕ) (x : ℕ → R) (k : ℕ) :
    (OMA.S_mo_301691.backward^[n]) x k = x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    change x (k + m + 1) = x (k + (m + 1))
    rfl

private lemma proof (R : Type) [Zero R] (s : Finset ℕ) :
    (∀ x : ℕ → R, OMA.S_mo_301691.backward (OMA.S_mo_301691.forward x) = x) ∧
    (∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : ℕ → R,
        (OMA.S_mo_301691.backward^[n]) (OMA.S_mo_301691.projection s x) = 0) := by
  refine ⟨fun x => funext fun k => rfl, s.sup id + 1, by omega, fun n hn x => funext fun k => ?_⟩
  rw [backward_iter]
  unfold OMA.S_mo_301691.projection
  have hnot : k + n ∉ s := fun hm => by
    have hle : k + n ≤ s.sup id := Finset.le_sup (f := id) hm
    omega
  simp [hnot]

end OMA.P_mo_301691

theorem OMA.solution : type_of% @OMA.S_mo_301691.main :=
  OMA.P_mo_301691.proof

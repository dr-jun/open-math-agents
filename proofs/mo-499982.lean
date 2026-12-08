import OMAStatements.S_mo_499982
import Mathlib

-- Problem: Captured Killer numbers of a graph (MathOverflow 499982)
-- Target: OMA.S_mo_499982.main (statements/mo-499982.lean)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
--
-- Proof. Upper bound: in a connected graph on N nodes, a sample W with at least N - 1 nodes
-- always leaves the killer x as the only suspect. If another node w were a suspect, then one of
-- x, w lies in W (W misses at most one node), and the distance to that sampled node is 0 for
-- exactly one of the two.
-- Lower bound: the tree tw N is the path 2 - 3 - ... - (N - 1) with two extra leaves 0 and 1
-- attached to node 2. It is connected and every degree is at most 3. The leaves 0 and 1 are at
-- the same distance from every other node, so the sample of the N - 2 other nodes cannot tell
-- killer 0 from node 1. Hence the CapturedKiller number of tw N is exactly N - 1.

namespace OMA.P_mo_499982


open OMA.S_mo_499982

/-- In a connected graph on `N ≥ 2` nodes, every sample missing at most one node leaves the
killer as the only suspect. -/
lemma upper {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) (hG : G.Connected)
    (W : Finset (Fin N)) (hW : N - 1 ≤ W.card) (x : Fin N) : suspects G x W = {x} := by
  ext w
  simp only [suspects, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    by_cases hx : x ∈ W
    · have h0 := h x hx
      rw [SimpleGraph.dist_self] at h0
      exact hne (hG.dist_eq_zero_iff.1 h0)
    · by_cases hw : w ∈ W
      · have h0 := h w hw
        rw [SimpleGraph.dist_self] at h0
        exact hne (hG.dist_eq_zero_iff.1 h0.symm).symm
      · have hsub : W ⊆ Finset.univ \ {x, w} := by
          intro v hv
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hx hv
          · exact hw hv
        have hcard := Finset.card_le_card hsub
        have h2 : (Finset.univ \ ({x, w} : Finset (Fin N))).card + 2 = N := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x, w} : Finset (Fin N)))
          rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair (Ne.symm hne)] at this
          exact this
        omega
  · rintro rfl v _
    rfl

/-- A path `2 - 3 - ... - (N - 1)` with the two extra leaves `0` and `1` attached to `2`. -/
def tw (N : ℕ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun a b : Fin N => b.val = max (a.val + 1) 2)

lemma tw_adj {N : ℕ} (a b : Fin N) : (tw N).Adj a b ↔
    a ≠ b ∧ (b.val = max (a.val + 1) 2 ∨ a.val = max (b.val + 1) 2) := by
  simp [tw, SimpleGraph.fromRel_adj]

lemma tw_deg {N : ℕ} (v : Fin N) : ((tw N).neighborSet v).ncard ≤ 3 := by
  classical
  have h1 : ((tw N).neighborSet v).ncard ≤
      ((({max (v.val + 1) 2, v.val - 1, v.val - 2} : Finset ℕ) : Set ℕ)).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun b : Fin N => b.val)
    · intro b hb
      rw [SimpleGraph.mem_neighborSet, tw_adj] at hb
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega
    · intro a _ b _ h
      exact Fin.ext h
  rw [Set.ncard_coe_finset] at h1
  exact h1.trans Finset.card_le_three

lemma tw_reach {N : ℕ} (hN : 3 ≤ N) : ∀ k : ℕ, ∀ a : Fin N, N - 1 - a.val = k →
    (tw N).Reachable a ⟨N - 1, by omega⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    by_cases h : a.val = N - 1
    · have e : a = ⟨N - 1, by omega⟩ := Fin.ext h
      rw [e]
    · have ha' := a.isLt
      have hlt : max (a.val + 1) 2 < N := by omega
      have hab : (tw N).Adj a ⟨max (a.val + 1) 2, hlt⟩ := by
        rw [tw_adj]
        refine ⟨?_, Or.inl rfl⟩
        intro e
        have e' := congrArg Fin.val e
        simp only at e'
        omega
      exact hab.reachable.trans (ih (N - 1 - max (a.val + 1) 2) (by omega) ⟨_, hlt⟩ rfl)

lemma tw_conn {N : ℕ} (hN : 3 ≤ N) : (tw N).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨⟨N - 1, by omega⟩, fun w => (tw_reach hN _ w rfl).symm⟩

/-- If the only neighbour of `u` is `c` and `v` is adjacent to `c`, then `v` is at least as close
as `u` to every node other than `u`. -/
lemma twin_le {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (u v c w : V)
    (hu : ∀ z, G.Adj u z → z = c) (hv : G.Adj v c) (hw : w ≠ u) : G.dist v w ≤ G.dist u w := by
  obtain ⟨p, hp⟩ := (hG.preconnected u w).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hw
  | cons h q =>
    have hz := hu _ h
    subst hz
    rw [← hp]
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons hv q)).trans (by simp)

end OMA.P_mo_499982

open OMA.S_mo_499982 OMA.P_mo_499982 in
theorem OMA.solution : type_of% @OMA.S_mo_499982.main := by
  intro N K hN hK
  constructor
  · refine ⟨tw N, tw_conn hN, fun v => (tw_deg v).trans hK, ?_⟩
    have hin : ∀ W : Finset (Fin N), N - 1 ≤ W.card → ∀ x : Fin N, suspects (tw N) x W = {x} :=
      fun W hW x => upper (by omega) _ (tw_conn hN) W hW x
    unfold capturedKiller
    apply le_antisymm
    · exact Nat.sInf_le hin
    · apply le_csInf (⟨N - 1, hin⟩ : Set.Nonempty {k : ℕ | ∀ W : Finset (Fin N), k ≤ W.card →
        ∀ x : Fin N, suspects (tw N) x W = {x}})
      intro k hk
      by_contra hlt
      have h01 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
        intro e
        have e' := congrArg Fin.val e
        simp at e'
      have hc : (Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N))).card + 2 = N := by
        have := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)))
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair (Ne.symm h01)] at this
        exact this
      have hs := hk (Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N))) (by omega)
        ⟨0, by omega⟩
      have a0 : ∀ z, (tw N).Adj ⟨0, by omega⟩ z → z = ⟨2, by omega⟩ := by
        intro z hz
        rw [tw_adj] at hz
        apply Fin.ext
        simp only at hz ⊢
        omega
      have a1 : ∀ z, (tw N).Adj ⟨1, by omega⟩ z → z = ⟨2, by omega⟩ := by
        intro z hz
        rw [tw_adj] at hz
        apply Fin.ext
        simp only at hz ⊢
        omega
      have b0 : (tw N).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
        rw [tw_adj]
        refine ⟨?_, Or.inl (by simp)⟩
        intro e
        have e' := congrArg Fin.val e
        simp at e'
      have b1 : (tw N).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        rw [tw_adj]
        refine ⟨?_, Or.inl (by simp)⟩
        intro e
        have e' := congrArg Fin.val e
        simp at e'
      have hmem : (⟨1, by omega⟩ : Fin N) ∈ suspects (tw N) ⟨0, by omega⟩
          (Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N))) := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hv
        apply le_antisymm
        · exact twin_le _ (tw_conn hN) _ _ _ v a0 b1 hv.1
        · exact twin_le _ (tw_conn hN) _ _ _ v a1 b0 hv.2
      rw [hs] at hmem
      exact h01 hmem
  · rintro c ⟨G, hG, -, rfl⟩
    exact Nat.sInf_le (fun W hW x => upper (by omega) G hG W hW x)

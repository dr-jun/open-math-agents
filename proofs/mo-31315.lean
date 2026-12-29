import OMAStatements.S_mo_31315

namespace OMA.P_mo_31315

open OMA.S_mo_31315

private lemma proof :
    (∀ S : Set Point, (∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1) →
      ∃ a b : ℝ, S ⊆ box a b) ∧
    (∀ a b : ℝ, ∀ x ∈ box a b, ∀ y ∈ box a b, sqDist x y ≤ 2) := by
  constructor
  · intro S hS
    by_cases hne : S.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      let X : Set ℝ := Prod.fst '' S
      let Y : Set ℝ := Prod.snd '' S
      have hXb : BddBelow X := ⟨p0.1 - 1, by
        rintro _ ⟨q, hq, rfl⟩
        have h := hS q hq p0 hp0
        unfold sqDist at h; nlinarith [sq_nonneg (q.2 - p0.2)]⟩
      have hYb : BddBelow Y := ⟨p0.2 - 1, by
        rintro _ ⟨q, hq, rfl⟩
        have h := hS q hq p0 hp0
        unfold sqDist at h; nlinarith [sq_nonneg (q.1 - p0.1)]⟩
      refine ⟨sInf X, sInf Y, fun q hq => ?_⟩
      refine ⟨csInf_le hXb ⟨q, hq, rfl⟩, ?_, csInf_le hYb ⟨q, hq, rfl⟩, ?_⟩
      · have hle : q.1 - 1 ≤ sInf X := le_csInf ⟨p0.1, ⟨p0, hp0, rfl⟩⟩ fun _ hr => by
          obtain ⟨r, hrm, rfl⟩ := hr
          have h := hS r hrm q hq
          unfold sqDist at h; nlinarith [sq_nonneg (r.2 - q.2)]
        linarith
      · have hle : q.2 - 1 ≤ sInf Y := le_csInf ⟨p0.2, ⟨p0, hp0, rfl⟩⟩ fun _ hr => by
          obtain ⟨r, hrm, rfl⟩ := hr
          have h := hS r hrm q hq
          unfold sqDist at h; nlinarith [sq_nonneg (r.1 - q.1)]
        linarith
    · refine ⟨0, 0, fun q hq => absurd ⟨q, hq⟩ hne⟩
  · intro a b x hx y hy
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    unfold sqDist
    nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]

end OMA.P_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main :=
  OMA.P_mo_31315.proof

import OMAStatements.S_mo_452101

namespace OMA.P_mo_452101

private lemma summable_norm_aux (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) (hlt : ‖y‖ < ‖x‖) :
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hratio_nn : 0 ≤ ‖y‖ / ‖x‖ := by positivity
  have hratio_lt : ‖y‖ / ‖x‖ < 1 := (div_lt_one hx0).mpr hlt
  have htend : Filter.Tendsto (fun i : ℕ => (‖y‖ / ‖x‖) ^ (i + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).comp (Filter.tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ i : ℕ in Filter.cofinite, (‖y‖ / ‖x‖) ^ (i + 1) ≤ 1 / 2 := by
    rw [Nat.cofinite_eq_atTop]
    exact htend.eventually (ge_mem_nhds (by norm_num))
  have hinv_lt : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hgeom : Summable (fun i : ℕ => 2 * (‖x‖⁻¹) ^ (i + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) hinv_lt).comp_injective Nat.succ_injective).mul_left 2
  refine Summable.of_norm_bounded_eventually hgeom ?_
  filter_upwards [hev] with i hi
  have hrx : 0 < ‖x‖ ^ (i + 1) := pow_pos hx0 _
  have hy_le : ‖y‖ ^ (i + 1) ≤ (1 / 2 : ℝ) * ‖x‖ ^ (i + 1) := by
    rw [div_pow, div_le_iff₀ hrx] at hi
    linarith
  have hsub_ge : (1 / 2 : ℝ) * ‖x‖ ^ (i + 1) ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ := by
    have htri := norm_sub_norm_le (x ^ (i + 1)) (y ^ (i + 1))
    rw [norm_pow, norm_pow] at htri
    linarith
  have hpos_d : 0 < (1 / 2 : ℝ) * ‖x‖ ^ (i + 1) := by positivity
  rw [norm_norm, one_div, norm_inv]
  calc ‖x ^ (i + 1) - y ^ (i + 1)‖⁻¹
      ≤ ((1 / 2 : ℝ) * ‖x‖ ^ (i + 1))⁻¹ := inv_anti₀ hpos_d hsub_ge
    _ = 2 * (‖x‖⁻¹) ^ (i + 1) := by rw [mul_inv, inv_pow]; norm_num

private lemma proof (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) (hne : ‖x‖ ≠ ‖y‖) :
    Summable (fun i : ℕ => 1 / (x ^ (i + 1) - y ^ (i + 1))) ∧
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  have hsn : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := summable_norm_aux y x hy hx hlt
      refine this.congr fun i => ?_
      have heq : 1 / (y ^ (i + 1) - x ^ (i + 1)) = -(1 / (x ^ (i + 1) - y ^ (i + 1))) := by
        rw [← div_neg, neg_sub]
      rw [heq, norm_neg]
    · exact summable_norm_aux x y hx hy hgt
  exact ⟨Summable.of_norm hsn, hsn⟩

end OMA.P_mo_452101

theorem OMA.solution : type_of% @OMA.S_mo_452101.main :=
  OMA.P_mo_452101.proof

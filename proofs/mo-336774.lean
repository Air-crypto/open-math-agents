import OMAStatements.S_mo_336774
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hU h0 hc hb
  have hn : U ∈ nhds (0 : E) := hU.mem_nhds h0
  have habs : Absorbent ℝ U := absorbent_nhds_zero hn
  have hbd : Bornology.IsVonNBounded ℝ U := by
    rw [NormedSpace.isVonNBounded_iff]; exact hb
  refine ⟨continuous_gauge hc hn, fun x => ⟨gauge_nonneg x, ?_⟩, fun r x hr => gauge_smul_of_nonneg hr x,
    fun x y => gauge_add_le hc habs x y, gauge_lt_one_eq_self_of_isOpen hc h0 hU⟩
  exact gauge_eq_zero habs hbd

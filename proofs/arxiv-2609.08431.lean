import OMAStatements.S_arxiv_2609_08431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := by
  intro R _ A B h0 h1
  have hd : Finset.HasAntidiagonal.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [PowerSeries.coeff_mul, hd]
  simp [h0, h1]

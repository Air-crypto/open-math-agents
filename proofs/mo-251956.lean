import OMAStatements.S_mo_251956
import Mathlib

namespace HU9
open Module Matrix

abbrev V (n : ℕ) := Fin n → ℂ

lemma common {n : ℕ} (hn : 0 < n) (S : Finset (Matrix (Fin n) (Fin n) ℂ))
    (hc : ∀ f ∈ S, ∀ g ∈ S, f * g = g * f) :
    ∃ c : Matrix (Fin n) (Fin n) ℂ → ℂ,
      (⨅ f ∈ S, LinearMap.ker (f.mulVecLin - c f • LinearMap.id)) ≠ ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp
  | insert g S hg ih =>
    obtain ⟨c, hW⟩ := ih (fun f hf f' hf' => hc f (Finset.mem_insert_of_mem hf) f' (Finset.mem_insert_of_mem hf'))
    set W : Submodule ℂ (V n) := ⨅ f ∈ S, LinearMap.ker (f.mulVecLin - c f • LinearMap.id) with hWdef
    have hmem : ∀ w, w ∈ W ↔ ∀ f ∈ S, f *ᵥ w = c f • w := by
      intro w
      simp only [hWdef, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
        Matrix.mulVecLin_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    have hmaps : ∀ w ∈ W, g.mulVecLin w ∈ W := by
      intro w hw
      rw [hmem] at hw ⊢
      intro f hf
      have hfg := hc f (Finset.mem_insert_of_mem hf) g (Finset.mem_insert_self g S)
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hfg, ← Matrix.mulVec_mulVec, hw f hf, Matrix.mulVec_smul]
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    let gW : Module.End ℂ W := (g.mulVecLin).restrict hmaps
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue gW
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    refine ⟨Function.update c g μ, ?_⟩
    intro hbot
    have hxW : (x : V n) ∈ W := x.2
    have hxne : (x : V n) ≠ 0 := fun h => hx.2 (Subtype.ext h)
    have hgx : g *ᵥ (x : V n) = μ • (x : V n) := by
      have := hx.apply_eq_smul
      have := congrArg Subtype.val this
      simpa [gW, LinearMap.restrict_apply] using this
    have : (x : V n) ∈ (⨅ f ∈ insert g S, LinearMap.ker (f.mulVecLin - Function.update c g μ f • LinearMap.id)) := by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
        LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simpa using hgx
      · have hne : f ≠ g := fun h => hg (h ▸ hf')
        rw [Function.update_of_ne hne]
        exact (hmem _).mp hxW f hf'
    rw [hbot] at this
    exact hxne (by simpa using this)

end HU9

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  classical
  haveI : Fintype G := Fintype.ofFinite G
  let Mt : G → Matrix (Fin n) (Fin n) ℂ := fun a => (Units.val (a.1 : Matrix.GeneralLinearGroup (Fin n) ℂ))
  have hMmul : ∀ a b : G, Mt (a * b) = Mt a * Mt b := fun a b => rfl
  have hMone : Mt 1 = 1 := rfl
  let S : Finset (Matrix (Fin n) (Fin n) ℂ) := (Finset.univ : Finset G).image Mt
  have hS : ∀ f ∈ S, ∀ g ∈ S, f * g = g * f := by
    intro f hf g hg
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hf hg
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    have := hcomm a.1 a.2 b.1 b.2
    exact congrArg Units.val this
  obtain ⟨c, hW⟩ := HU9.common hn S hS
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hev : ∀ a : G, Mt a *ᵥ v = c (Mt a) • v := by
    intro a
    have hmem : Mt a ∈ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨a, rfl⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hvW
    exact hvW _ hmem
  let e : G → ℂ := fun a => c (Mt a)
  have hsm : ∀ x y : ℂ, x • v = y • v → x = y := by
    intro x y h
    by_contra hne
    apply hv0
    have : (x - y) • v = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  have hone : e 1 = 1 := by
    apply hsm
    rw [one_smul]
    have := hev 1
    rw [hMone, Matrix.one_mulVec] at this
    exact this.symm
  have hmul : ∀ a b : G, e (a * b) = e a * e b := by
    intro a b
    apply hsm
    have h1 := hev (a * b)
    rw [hMmul, ← Matrix.mulVec_mulVec, hev b, Matrix.mulVec_smul, hev a, smul_smul] at h1
    rw [mul_comm]
    exact h1.symm
  let χ : G →* ℂ := ⟨⟨e, hone⟩, hmul⟩
  have hinj : Function.Injective χ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    by_contra hne
    have hne' : a.1 ≠ 1 := fun h => hne (Subtype.ext h)
    have hu := hfree a.1 a.2 hne'
    have h0 : (Mt a - 1) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, hev a, Matrix.one_mulVec]
      have : c (Mt a) = 1 := ha
      rw [this, one_smul, sub_self]
    obtain ⟨u, hu⟩ := hu
    apply hv0
    have := congrArg (fun x => (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) h0
    have hh : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (Mt a - 1) = 1 := by
      have h' : Mt a - 1 = ↑u := hu.symm
      rw [h']; exact u.inv_mul
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, hh, Matrix.one_mulVec] at this
    exact this
  exact isCyclic_of_injective_ringHom χ hinj

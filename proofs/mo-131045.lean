import OMAStatements.S_mo_131045
import Mathlib

open scoped commutatorElement

namespace OMA.S_mo_131045

private abbrev K := ZMod 5

/-- Coordinates in degrees one, two, and three of the free class-three Lie algebra
on two generators. The scaled BCH multiplication below is integral. -/
private structure G where
  a : K
  b : K
  c : K
  d : K
  e : K
deriving DecidableEq, Fintype

private def mul (x y : G) : G :=
  let w := x.a * y.b - x.b * y.a
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + 6*w,
    x.d + y.d + 6*(x.a*y.c - x.c*y.a) + 12*(x.a-y.a)*w,
    x.e + y.e + 6*(x.b*y.c - x.c*y.b) + 12*(x.b-y.b)*w⟩

private instance : Mul G := ⟨mul⟩
private instance : One G := ⟨⟨0, 0, 0, 0, 0⟩⟩
private instance : Inv G := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d, -x.e⟩⟩

private theorem ext_coord {x y : G} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hd : x.d = y.d) (he : x.e = y.e) : x = y := by
  cases x
  cases y
  simp_all

private instance : Group G := Group.ofLeftAxioms
  (fun x y z => by
    change mul (mul x y) z = mul x (mul y z)
    apply ext_coord <;> dsimp only [mul] <;> ring)
  (fun x => by
    change mul ⟨0,0,0,0,0⟩ x = x
    apply ext_coord <;> simp [mul])
  (fun x => by
    change mul ⟨-x.a,-x.b,-x.c,-x.d,-x.e⟩ x = ⟨0,0,0,0,0⟩
    apply ext_coord <;> dsimp only [mul] <;> ring)

private theorem mul_eq (x y : G) : x * y = mul x y := rfl
private theorem one_eq : (1 : G) = ⟨0,0,0,0,0⟩ := rfl
private theorem inv_eq (x : G) : x⁻¹ = ⟨-x.a,-x.b,-x.c,-x.d,-x.e⟩ := rfl

private def fromCoords : G ≃ (K × K × K × K × K) where
  toFun x := (x.a, x.b, x.c, x.d, x.e)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨_,_,_,_,_⟩; rfl

private theorem prime5 : Nat.Prime 5 := by decide
private instance : Fact (Nat.Prime 5) := ⟨prime5⟩
private theorem unit_nonzero : (1 : K) ≠ 0 := by decide

private theorem pgroup : IsPGroup 5 G := by
  apply IsPGroup.iff_card.mpr
  refine ⟨5, ?_⟩
  rw [Nat.card_congr fromCoords]
  simp [K]

private def X : G := ⟨1, 0, 0, 0, 0⟩
private def Y : G := ⟨0, 1, 0, 0, 0⟩

private def commutatorXY : G := ⁅X, Y⁆

private theorem commutatorXY_coords : commutatorXY = ⟨0, 0, 2, 2, 2⟩ := by decide

private theorem sixth : (6 : K) = 1 := by decide
private theorem twice : (2 : K) ≠ 0 := by decide


private theorem four_nonzero : (4 : K) ≠ 0 := by decide

private theorem commXY_detects (x : G) (h : commutatorXY * x = x * commutatorXY) :
    x.a = 0 ∧ x.b = 0 := by
  have ha := congrArg G.d h
  have hb := congrArg G.e h
  simp [mul_eq, mul, commutatorXY_coords, sixth] at ha hb
  have h4a : 4 * x.a = 0 := by linear_combination -ha
  have h4b : 4 * x.b = 0 := by linear_combination -hb
  exact ⟨(mul_eq_zero.mp h4a).resolve_left four_nonzero,
    (mul_eq_zero.mp h4b).resolve_left four_nonzero⟩

private theorem degree_two_detects (x y : G) (ha : x.a = 0) (hb : x.b = 0) (hc : x.c ≠ 0)
    (h : y * x = x * y) : y.a = 0 ∧ y.b = 0 := by
  have hda := congrArg G.d h
  have hdb := congrArg G.e h
  simp [mul_eq, mul, ha, hb, sixth] at hda hdb
  have h2a : (2*x.c) * y.a = 0 := by linear_combination hda
  have h2b : (2*x.c) * y.b = 0 := by linear_combination hdb
  exact ⟨(mul_eq_zero.mp h2a).resolve_left (mul_ne_zero twice hc),
    (mul_eq_zero.mp h2b).resolve_left (mul_ne_zero twice hc)⟩

private theorem center_coordinates (x : G) :
    x ∈ Subgroup.center G ↔ x.a = 0 ∧ x.b = 0 ∧ x.c = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    obtain ⟨ha,hb⟩ := commXY_detects x (hx commutatorXY)
    refine ⟨ha,hb,?_⟩
    by_contra! hc
    have he := (degree_two_detects x X ha hb hc (hx X)).1
    exact unit_nonzero he
  · rintro ⟨ha,hb,hc⟩ y
    apply ext_coord <;> simp [mul_eq, mul, ha, hb, hc, add_comm]

private theorem class_gt_two : Subgroup.upperCentralSeries G 2 ≠ ⊤ := by
  intro h
  have hx : X ∈ Subgroup.upperCentralSeries G (1 + 1) := by rw [h]; trivial
  have hc : commutatorXY ∈ Subgroup.upperCentralSeries G 1 :=
    Subgroup.mem_upperCentralSeries_succ_iff.mp hx Y
  rw [Subgroup.upperCentralSeries_one, center_coordinates, commutatorXY_coords] at hc
  exact twice hc.2.2

private theorem all_commutators_mem (M : Subgroup G) (hM : IsCoatom M) (x y : G) :
    ⁅x,y⁆ ∈ M := by
  let _ : Group.IsNilpotent G := pgroup.isNilpotent
  let _ : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  let π := QuotientGroup.mk' M
  have hk : π.ker = M := QuotientGroup.ker_mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hnon : Nontrivial (G ⧸ M) := by
    obtain ⟨z,hz⟩ : ∃ z : G, z ∉ M := by
      by_contra! hh
      exact hM.1 (top_unique fun x _ => hh x)
    refine ⟨⟨π z,1,?_⟩⟩
    intro he
    exact hz (hk ▸ (show z ∈ π.ker from he))
  let _ := hnon
  let C := Subgroup.center (G ⧸ M)
  have hcb : C ≠ ⊥ := Group.IsNilpotent.center_ne_bot _
  have hMc : M < C.comap π := by
    apply lt_of_le_of_ne
    · intro g hg
      exact C.ker_le_comap π ((congrArg (fun S : Subgroup G => g ∈ S) hk).mpr hg)
    · intro he
      apply hcb
      apply Subgroup.comap_injective hπ
      change C.comap π = π.ker
      exact he.symm.trans hk.symm
  have hct : C = ⊤ := by
    apply Subgroup.comap_injective hπ
    rw [Subgroup.comap_top]
    exact hM.2 _ hMc
  have hc : π ⁅x,y⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have hy : π y ∈ C := by rw [hct]; trivial
    exact Subgroup.mem_center_iff.mp hy (π x)
  have hm : ⁅x,y⁆ ∈ π.ker := hc
  rwa [hk] at hm

private theorem class_at_most_three : Subgroup.upperCentralSeries G 3 = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ Subgroup.upperCentralSeries G (2 + 1)
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  let z := ⁅x,y⁆
  have ha : z.a = 0 := by
    dsimp only [z]
    rw [commutatorElement_def]
    simp [mul_eq, inv_eq, mul]
  have hb : z.b = 0 := by
    dsimp only [z]
    rw [commutatorElement_def]
    simp [mul_eq, inv_eq, mul]
  change z ∈ Subgroup.upperCentralSeries G (1 + 1)
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro w
  rw [Subgroup.upperCentralSeries_one, center_coordinates]
  constructor
  · rw [commutatorElement_def]
    simp [mul_eq, inv_eq, mul, ha]
  constructor
  · rw [commutatorElement_def]
    simp [mul_eq, inv_eq, mul, hb]
  · rw [commutatorElement_def]
    simp [mul_eq, inv_eq, mul, ha, hb, mul_comm]

private theorem tail_as_commutator (d e : K) :
    ⁅(⟨4*d,4*e,0,0,0⟩ : G),commutatorXY⁆ = ⟨0,0,0,d,e⟩ := by
  rw [commutatorElement_def, commutatorXY_coords]
  have h16 : (16 : K) = 1 := by decide
  apply ext_coord <;> simp [mul_eq, inv_eq, mul, sixth]
  all_goals ring_nf <;> simp [h16]

private def firstZero : Subgroup G where
  carrier := {x | x.a = 0}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    show x.a + y.a = 0
    change x.a = 0 at hx
    change y.a = 0 at hy
    rw [hx,hy,add_zero]
  inv_mem' := by
    intro x hx
    show -x.a = 0
    change x.a = 0 at hx
    rw [hx,neg_zero]

private theorem max_has_first_coordinate (M : Subgroup G) (hM : IsCoatom M) :
    ∃ x ∈ M, ¬ (x.a = 0 ∧ x.b = 0) := by
  by_contra! h
  have hproper : firstZero ≠ ⊤ := by
    intro ht
    have hx : X ∈ firstZero := ht ▸ Subgroup.mem_top X
    exact unit_nonzero (show (1 : K) = 0 from hx)
  have hle : M ≤ firstZero := fun x hx => (h x hx).1
  have heq : M = firstZero := by
    by_contra! hne
    exact hproper (hM.2 _ (lt_of_le_of_ne hle hne))
  have hy : Y ∈ M := heq ▸ (show Y ∈ firstZero from rfl)
  exact unit_nonzero (show (1 : K) = 0 from (h Y hy).2)

private theorem maximal_center (M : Subgroup G) (hM : IsCoatom M) :
    (Subgroup.center M).map M.subtype = Subgroup.center G := by
  have hcomm : commutatorXY ∈ M := all_commutators_mem M hM X Y
  ext x
  rw [Subgroup.mem_map, center_coordinates]
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hc : ∀ z ∈ M, z * (y : G) = (y : G) * z := by
      intro z hz
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨z,hz⟩)
    obtain ⟨ha,hb⟩ := commXY_detects (y : G) (hc commutatorXY hcomm)
    refine ⟨ha,hb,?_⟩
    by_contra! hneg
    obtain ⟨z,hz,hzn⟩ := max_has_first_coordinate M hM
    exact hzn (degree_two_detects (y : G) z ha hb hneg (hc z hz))
  · rintro ⟨ha,hb,hc⟩
    have heq : x = ⟨0,0,0,x.d,x.e⟩ := ext_coord ha hb hc rfl rfl
    have hx : x ∈ M := by
      rw [heq, ← tail_as_commutator]
      exact all_commutators_mem M hM _ _
    refine ⟨⟨x,hx⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro y
    exact Subtype.ext ((Subgroup.mem_center_iff.mp ((center_coordinates x).mpr ⟨ha,hb,hc⟩)) y)

end OMA.S_mo_131045

/-- A group of order `5^5` and class three has the same center as each maximal subgroup. -/
theorem OMA.solution : type_of% @OMA.S_mo_131045.main := by
  open OMA.S_mo_131045 in
  exact ⟨5, G, inferInstance, inferInstance, prime5, pgroup, class_gt_two, maximal_center⟩

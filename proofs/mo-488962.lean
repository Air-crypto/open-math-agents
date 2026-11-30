import OMAStatements.S_mo_488962
import Mathlib

namespace MO488962

open OMA.S_mo_488962

abbrev Cube := Fin 3 → Bool

def inner (u : Cube) : Voxel := fun i => if u i then 2 else 1

def cap (u : Cube) (i : Fin 3) : Voxel :=
  Function.update (inner u) i (if u i then 3 else 0)

def flip (u : Cube) (i : Fin 3) : Cube :=
  Function.update u i (!(u i))

lemma inner_coord (u : Cube) (i : Fin 3) :
    inner u i = 1 ∨ inner u i = 2 := by cases h : u i <;> simp [inner,h]

lemma inner_inj : Function.Injective inner := by
  intro u v h
  funext i
  have hi := congrFun h i
  cases hu : u i <;> cases hv : v i <;> simp_all [inner]

lemma cap_self (u : Cube) (i : Fin 3) :
    cap u i i = if u i then 3 else 0 := by simp [cap]

lemma cap_other (u : Cube) {i j : Fin 3} (h : j ≠ i) :
    cap u i j = inner u j := by simp [cap, Function.update_of_ne h]

lemma cap_inj : Function.Injective (fun p : Cube × Fin 3 => cap p.1 p.2) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  dsimp only at h
  have hij : i = j := by
    by_contra hn
    have ha := congrFun h i
    rw [cap_self, cap_other v hn] at ha
    rcases inner_coord v i with hh | hh <;>
      cases hu : u i <;> simp_all
  subst j
  refine Prod.ext ?_ rfl
  funext a
  have ha := congrFun h a
  by_cases h' : a = i
  · subst a
    rw [cap_self, cap_self] at ha
    cases hu : u i <;> cases hv : v i <;> simp_all
  · rw [cap_other u h', cap_other v h'] at ha
    cases hu : u a <;> cases hv : v a <;> simp_all [inner]

lemma inner_ne_cap (u v : Cube) (i : Fin 3) : inner u ≠ cap v i := by
  intro h
  have hi := congrFun h i
  rw [cap_self] at hi
  rcases inner_coord u i with hu | hu <;> cases hv : v i <;> simp_all

lemma flip_flip (u : Cube) (i : Fin 3) : flip (flip u i) i = u := by
  funext a
  by_cases h : a = i
  · subst a
    simp [flip]
  · simp [flip, Function.update_of_ne h]

lemma update_cap (u : Cube) (i : Fin 3) :
    Function.update (inner u) i (if u i then 3 else 0) = cap u i := rfl

lemma update_inner_flip (u : Cube) (i : Fin 3) :
    Function.update (inner u) i (if u i then 1 else 2) = inner (flip u i) := by
  funext a
  by_cases h : a = i
  · subst a
    cases hu : u i <;> simp [inner,flip,hu]
  · simp [inner,flip,Function.update_of_ne h]

lemma update_cap_flip (u : Cube) (i : Fin 3) :
    Function.update (inner u) i (if u i then 0 else 3) = cap (flip u i) i := by
  funext a
  by_cases h : a = i
  · subst a
    cases hu : u i <;> simp [cap,flip,hu]
  · simp [cap,inner,flip,Function.update_of_ne h]

lemma axis_blocked (f : Filling) (u : Cube) (i : Fin 3) :
    (¬ ∃ high, Clear f (inner u) i high) ↔
      f (cap u i) = true ∧ (f (inner (flip u i)) = true ∨ f (cap (flip u i) i) = true) := by
  have hcap := update_cap u i
  have hinner := update_inner_flip u i
  have hfar := update_cap_flip u i
  simp only [Clear, Bool.exists_bool, not_or, not_forall]
  cases hu : u i <;>
    simp [hu, inner, Fin.exists_fin_succ] at hcap hinner hfar ⊢ <;>
    rw [hcap,hinner,hfar]; simp [and_comm, or_comm]

lemma exterior_visible (f : Filling) (x : Voxel) (h : x ∉ Set.range inner) :
    ∃ i high, Clear f x i high := by
  by_contra hx
  apply h
  refine ⟨fun i => decide (x i = 2), ?_⟩
  funext i
  have h0 : x i ≠ 0 := by
    intro hh
    exact hx ⟨i,false, fun a ha => by change a < x i at ha; omega⟩
  have h3 : x i ≠ 3 := by
    intro hh
    exact hx ⟨i,true, fun a ha => by change x i < a at ha; omega⟩
  generalize hi : x i = a
  fin_cases a <;> simp_all [inner]

def Valid (f : Filling) : Prop :=
  ∀ x, f x = true → ∃ i high, Clear f x i high

lemma surface_apply_true (f : Filling) (x : Voxel) :
    surface f x = true ↔ f x = true ∧ ∃ i high, Clear f x i high := by
  unfold surface
  simp

lemma surface_valid (f : Filling) : Valid (surface f) := by
  intro x hx
  obtain ⟨_, i, high, hc⟩ := (surface_apply_true f x).mp hx
  refine ⟨i, high, fun a ha => ?_⟩
  by_contra hbad
  have hb := (surface_apply_true f _).mp (Bool.eq_true_of_not_eq_false hbad)
  simp [hc a ha] at hb

lemma surface_eq_self (f : Filling) (hf : Valid f) : surface f = f := by
  funext x
  cases h : f x
  · by_contra hs
    have ht := ((surface_apply_true f x).mp (Bool.eq_true_of_not_eq_false hs)).1
    exact Bool.false_ne_true (h.symm.trans ht)
  · exact (surface_apply_true f x).mpr ⟨h, hf x h⟩

lemma mem_range_iff_valid (f : Filling) : f ∈ Set.range surface ↔ Valid f := by
  constructor
  · rintro ⟨g,rfl⟩
    exact surface_valid g
  · intro h
    exact ⟨f,surface_eq_self f h⟩


abbrev Boundary := {v : Voxel // v ∉ Set.range inner}

private noncomputable def joinBits (t : Cube → Bool) (b : Boundary → Bool) : Filling :=
  fun x => if h : x ∈ Set.range inner then t h.choose else b ⟨x,h⟩

private lemma join_inner (t : Cube → Bool) (b : Boundary → Bool) (u : Cube) :
    joinBits t b (inner u) = t u := by
  unfold joinBits
  rw [dif_pos ⟨u,rfl⟩]
  congr 1
  exact inner_inj (Exists.choose_spec (show inner u ∈ Set.range inner from ⟨u,rfl⟩))

private lemma join_boundary (t : Cube → Bool) (b : Boundary → Bool) (x : Boundary) :
    joinBits t b x = b x := by simp [joinBits, x.property]

private noncomputable def fillingEquiv : Filling ≃ (Cube → Bool) × (Boundary → Bool) where
  toFun f := (fun u => f (inner u), fun x => f x)
  invFun p := joinBits p.1 p.2
  left_inv f := by
    funext x
    by_cases h : x ∈ Set.range inner
    · obtain ⟨u,rfl⟩ := h
      exact join_inner _ _ u
    · exact join_boundary _ _ ⟨x,h⟩
  right_inv p := Prod.ext (funext (join_inner p.1 p.2)) (funext (join_boundary p.1 p.2))

def capB (u : Cube) (i : Fin 3) : Boundary :=
  ⟨cap u i, by rintro ⟨v,h⟩; exact inner_ne_cap v u i h⟩

def Uses (t : Cube → Bool) (u : Cube) (x : Boundary) : Prop :=
  t u = true ∧ ∃ i, x = capB u i ∨ (t (flip u i) = false ∧ x = capB (flip u i) i)

private lemma capB_inj {u v : Cube} {i j : Fin 3} (h : capB u i = capB v j) :
    (u,i) = (v,j) := cap_inj (congrArg Subtype.val h)

private lemma uses_unique {t : Cube → Bool} {u v : Cube} {x : Boundary}
    (hu : Uses t u x) (hv : Uses t v x) : u = v := by
  obtain ⟨htu,i,hi | ⟨hi,he⟩⟩ := hu
  all_goals obtain ⟨htv,j,hj | ⟨hj,hf⟩⟩ := hv
  · exact congrArg Prod.fst (capB_inj (hi.symm.trans hj))
  · have h := congrArg Prod.fst (capB_inj (hi.symm.trans hf))
    change u = flip v j at h
    rw [← h, htu] at hj
    contradiction
  · have h := congrArg Prod.fst (capB_inj (he.symm.trans hj))
    change flip u i = v at h
    rw [h,htv] at hi
    contradiction
  · have h := capB_inj (he.symm.trans hf)
    have h' : i = j := congrArg Prod.snd h
    subst j
    have h'' := congrArg (fun p : Cube × Fin 3 => flip p.1 i) h
    simpa only [flip_flip] using h''

private noncomputable def owner (t : Cube → Bool) (x : Boundary) : Option Cube := by
  classical
  exact if h : ∃ u, Uses t u x then some h.choose else none

private lemma owner_spec (t : Cube → Bool) (u : Cube) (x : Boundary) :
    owner t x = some u ↔ Uses t u x := by
  classical
  unfold owner
  split_ifs with h
  · exact ⟨fun h' => (Option.some.inj h') ▸ h.choose_spec,
      fun h' => congrArg some (uses_unique h.choose_spec h')⟩
  · simp [show ¬Uses t u x from fun hu => h ⟨u,hu⟩]

private lemma valid_join (t : Cube → Bool) (b : Boundary → Bool) :
    Valid (joinBits t b) ↔ ∀ u, t u = true → ¬ ∀ x, Uses t u x → b x = true := by
  classical
  constructor
  · intro hv u hu hb
    obtain ⟨i,high,hclear⟩ := hv (inner u) (by rwa [join_inner])
    have hblocked : ¬ ∃ h, Clear (joinBits t b) (inner u) i h := by
      apply (axis_blocked _ _ _).mpr
      refine ⟨?_, ?_⟩
      · rw [show cap u i = (capB u i).val by rfl, join_boundary]
        exact hb _ ⟨hu,i,Or.inl rfl⟩
      · rw [join_inner, show cap (flip u i) i = (capB (flip u i) i).val by rfl, join_boundary]
        cases hf : t (flip u i)
        · exact Or.inr (hb _ ⟨hu,i,Or.inr ⟨hf,rfl⟩⟩)
        · exact Or.inl rfl
    exact hblocked ⟨high,hclear⟩
  · intro hv x hx
    by_cases hh : x ∈ Set.range inner
    · obtain ⟨u,rfl⟩ := hh
      rw [join_inner] at hx
      by_contra hn
      apply hv u hx
      intro w hw
      obtain ⟨_,i,hw⟩ := hw
      have hb := (axis_blocked (joinBits t b) u i).mp (fun hc => hn (by
        obtain ⟨high,hclear⟩ := hc
        exact ⟨i,high,hclear⟩))
      rcases hw with hw | ⟨hf,hw⟩
      · subst w
        exact (join_boundary t b (capB u i)).symm.trans hb.1
      · subst w
        rcases hb.2 with h | h
        · simp [join_inner,hf] at h
        · exact (join_boundary t b (capB (flip u i) i)).symm.trans h
    · exact exterior_visible _ _ hh


def r (t : Cube → Bool) (u : Cube) : ℕ :=
  if t u then 3 + (Finset.univ.filter fun i => t (flip u i) = false).card else 0

def countAt (t : Cube → Bool) : ℕ :=
  2^(56 - ∑ u, r t u) * ∏ u : Cube, if t u then 2^(r t u)-1 else 1

abbrev Bucket (t : Cube → Bool) (y : Option Cube) := {x : Boundary // owner t x = y}

private lemma boundary_card [Fintype Boundary] : Fintype.card Boundary = 56 := by
  classical
  let e := Equiv.ofInjective inner inner_inj
  have he : Fintype.card (↥(Set.range inner)) = 8 := by
    rw [← Fintype.card_congr e]
    decide
  rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range inner), he]
  decide

private lemma card_uses (t : Cube → Bool) (u : Cube) [Fintype {x // Uses t u x}] :
    Fintype.card {x // Uses t u x} = r t u := by
  classical
  cases hu : t u
  · have : IsEmpty {x // Uses t u x} := ⟨fun x => by
      have h := x.property.1
      simp [hu] at h⟩
    simp [r, hu]
  · let f : Fin 3 ⊕ {i : Fin 3 // t (flip u i) = false} → {x // Uses t u x}
      | Sum.inl i => ⟨capB u i, hu, i, Or.inl rfl⟩
      | Sum.inr i => ⟨capB (flip u i) i, hu, i, Or.inr ⟨i.property,rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        cases x with
        | inl i =>
          cases y with
          | inl j =>
            exact congrArg Sum.inl (congrArg Prod.snd (capB_inj (congrArg Subtype.val h)))
          | inr j =>
            have hh := congrArg Prod.fst (capB_inj (congrArg Subtype.val h))
            change u = flip u j at hh
            exact False.elim (by have h0 := j.property; rw [← hh,hu] at h0; contradiction)
        | inr i =>
          cases y with
          | inl j =>
            have hh := congrArg Prod.fst (capB_inj (congrArg Subtype.val h))
            change flip u i = u at hh
            exact False.elim (by have h0 := i.property; rw [hh,hu] at h0; contradiction)
          | inr j =>
            exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd
              (capB_inj (congrArg Subtype.val h))))
      · rintro ⟨x,_,i,hi | ⟨hi,he⟩⟩
        · exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
        · exact ⟨Sum.inr ⟨i,hi⟩, Subtype.ext he.symm⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f hf)]
    simp [r,hu,Fintype.card_subtype]

private lemma bucket_card (t : Cube → Bool) (u : Cube) [Fintype (Bucket t (some u))] :
    Fintype.card (Bucket t (some u)) = r t u := by
  classical
  let := Fintype.ofFinite {x // Uses t u x}
  rw [Fintype.card_congr ((Equiv.refl Boundary).subtypeEquiv (owner_spec t u))]
  exact card_uses t u

private lemma bucket_none (t : Cube → Bool) [Fintype Boundary]
    [∀ y, Fintype (Bucket t y)] :
    Fintype.card (Bucket t none) = 56 - ∑ u, r t u := by
  have h : Fintype.card (Σ y, Bucket t y) = Fintype.card Boundary :=
    Fintype.card_congr (Equiv.sigmaFiberEquiv (owner t))
  rw [Fintype.card_sigma, Fintype.sum_option, boundary_card] at h
  simp_rw [bucket_card] at h
  exact Nat.eq_sub_of_add_eq h

private def bucketGood (t : Cube → Bool) (y : Option Cube) (g : Bucket t y → Bool) : Prop :=
  ∀ u, y = some u → t u = true → g ≠ fun _ => true

private noncomputable def bucketEquiv (t : Cube → Bool) :
    (Boundary → Bool) ≃ (∀ y, Bucket t y → Bool) where
  toFun b _ x := b x
  invFun g x := g (owner t x) ⟨x,rfl⟩
  left_inv b := rfl
  right_inv g := by
    funext y x
    obtain ⟨x,rfl⟩ := x
    rfl

private lemma bucket_valid (t : Cube → Bool) (b : Boundary → Bool) :
    Valid (joinBits t b) ↔ ∀ y, bucketGood t y (bucketEquiv t b y) := by
  rw [valid_join]
  constructor
  · intro h y u hu ht hall
    subst y
    apply h u ht
    intro x hx
    exact congrFun hall ⟨x,(owner_spec t u x).mpr hx⟩
  · intro h u hu hall
    apply h (some u) u rfl hu
    funext x
    exact hall x ((owner_spec t u x).mp x.property)

private lemma count_bucket (t : Cube → Bool) (y : Option Cube)
    [Fintype (Bucket t y)] [Fintype {g // bucketGood t y g}] :
    Fintype.card {g // bucketGood t y g} =
      match y with
      | none => 2 ^ Fintype.card (Bucket t none)
      | some u => if t u then 2 ^ r t u - 1 else 1 := by
  classical
  cases y with
  | none =>
    have h : ∀ g, bucketGood t none g ↔ True := by simp [bucketGood]
    rw [Fintype.card_congr ((Equiv.refl _).subtypeEquiv (q := fun _ => True) h)]
    simp
    exact congrArg (fun h : Fintype (Bucket t none) => @Fintype.card _ h) (Subsingleton.elim _ _)
  | some u =>
    cases hu : t u
    · have h : ∀ g, bucketGood t (some u) g ↔ True := by simp [bucketGood,hu]
      rw [Fintype.card_congr ((Equiv.refl _).subtypeEquiv (q := fun _ => True) h)]
      simp [bucket_card, r,hu]
    · have h : ∀ g, bucketGood t (some u) g ↔ g ≠ fun _ => true := by simp [bucketGood,hu]
      rw [Fintype.card_congr ((Equiv.refl _).subtypeEquiv (q := fun g => g ≠ fun _ => true) h)]
      rw [Fintype.card_subtype_compl (fun g : Bucket t (some u) → Bool => g = fun _ => true)]
      simp [bucket_card, hu]

private lemma count_fiber (t : Cube → Bool) [Fintype {b // Valid (joinBits t b)}] :
    Fintype.card {b // Valid (joinBits t b)} = countAt t := by
  classical
  let := Fintype.ofFinite Boundary
  let (y : Option Cube) := Fintype.ofFinite (Bucket t y)
  let (y : Option Cube) := Fintype.ofFinite {g // bucketGood t y g}
  let e := (bucketEquiv t).subtypeEquiv (p := fun b => Valid (joinBits t b))
    (q := fun g => ∀ y, bucketGood t y (g y)) (bucket_valid t)
  rw [Fintype.card_congr (e.trans Equiv.subtypePiEquivPi), Fintype.card_pi, Fintype.prod_option]
  simp_rw [count_bucket]
  simp [countAt]
  left
  have h := bucket_none t
  exact (congrArg (fun h : Fintype (Bucket t none) => @Fintype.card _ h)
    (Subsingleton.elim _ _)).trans h

private lemma total_count :
    Nat.card (Set.range surface) = ∑ t, countAt t := by
  classical
  let := Fintype.ofFinite (Set.range surface)
  let := Fintype.ofFinite {f // Valid f}
  let (t : Cube → Bool) := Fintype.ofFinite {b // Valid (joinBits t b)}
  let e : (Set.range surface) ≃ {f // Valid f} :=
    (Equiv.refl Filling).subtypeEquiv mem_range_iff_valid
  let e' : (Σ t : Cube → Bool, {b // Valid (joinBits t b)}) ≃ {f // Valid f} := {
    toFun p := ⟨joinBits p.1 p.2, p.2.property⟩
    invFun f := ⟨(fillingEquiv f).1, (fillingEquiv f).2, by
      change Valid (fillingEquiv.symm (fillingEquiv f))
      simpa only [Equiv.symm_apply_apply] using f.property⟩
    left_inv p := by
      obtain ⟨t,b,hb⟩ := p
      change (⟨(fillingEquiv (joinBits t b)).1, (fillingEquiv (joinBits t b)).2, _⟩ :
        Σ t : Cube → Bool, {b // Valid (joinBits t b)}) = _
      have h := fillingEquiv.right_inv (t,b)
      exact Sigma.subtype_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    right_inv f := Subtype.ext (fillingEquiv.left_inv f) }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (e.trans e'.symm), Fintype.card_sigma]
  simp_rw [count_fiber]

def cubeCode : Cube ≃ Fin 8 := (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv

def tupleCode : (Cube → Bool) ≃ Fin 256 :=
  ((Equiv.arrowCongr cubeCode finTwoEquiv.symm).trans finFunctionFinEquiv)

def byIndex (t : ℕ) : ℕ := countAt (tupleCode.symm (Fin.ofNat 256 t))

def chunk (t : ℕ) : ℕ := ∑ j ∈ Finset.range 16, byIndex (t * 16 + j)
private lemma chunk_0 : chunk 0 = 1075182733988200448 := by decide +kernel
private lemma chunk_1 : chunk 1 = 1032186331784019968 := by decide +kernel
private lemma chunk_2 : chunk 2 = 1032186331784019968 := by decide +kernel
private lemma chunk_3 : chunk 3 = 945082797293305856 := by decide +kernel
private lemma chunk_4 : chunk 4 = 1032186331784019968 := by decide +kernel
private lemma chunk_5 : chunk 5 = 945082797293305856 := by decide +kernel
private lemma chunk_6 : chunk 6 = 990974883628318720 := by decide +kernel
private lemma chunk_7 : chunk 7 = 843597414488080384 := by decide +kernel
private lemma chunk_8 : chunk 8 = 1032186331784019968 := by decide +kernel
private lemma chunk_9 : chunk 9 = 990974883628318720 := by decide +kernel
private lemma chunk_10 : chunk 10 = 945082797293305856 := by decide +kernel
private lemma chunk_11 : chunk 11 = 843597414488080384 := by decide +kernel
private lemma chunk_12 : chunk 12 = 945082797293305856 := by decide +kernel
private lemma chunk_13 : chunk 13 = 843597414488080384 := by decide +kernel
private lemma chunk_14 : chunk 14 = 843597414488080384 := by decide +kernel
private lemma chunk_15 : chunk 15 = 682428861194960896 := by decide +kernel

private lemma sum_chunks (q : ℕ) :
    (∑ t ∈ Finset.range (q * 16), byIndex t) = ∑ i ∈ Finset.range q, chunk i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    exact (Finset.sum_range_succ chunk q).symm

private lemma total_numeric :
    (∑ t, countAt t) = 15023027536701423616 := by
  rw [← tupleCode.symm.sum_comp]
  have hh : (∑ t : Fin 256, countAt (tupleCode.symm t)) =
      ∑ t ∈ Finset.range 256, byIndex t := by
    simpa only [byIndex, Fin.ofNat_val_eq_self] using
      (Fin.sum_univ_eq_sum_range (fun t : ℕ => byIndex t) 256)
  rw [hh, show (256 : ℕ) = 16 * 16 by rfl, sum_chunks]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, chunk_0, chunk_1, chunk_2, chunk_3, chunk_4, chunk_5, chunk_6, chunk_7, chunk_8, chunk_9, chunk_10, chunk_11, chunk_12, chunk_13, chunk_14, chunk_15]

end MO488962

theorem OMA.solution : type_of% @OMA.S_mo_488962.main :=
  MO488962.total_count.trans MO488962.total_numeric

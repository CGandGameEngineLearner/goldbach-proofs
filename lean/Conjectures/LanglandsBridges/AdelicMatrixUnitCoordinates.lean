import Mathlib

open Filter

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.AdelicMatrixUnitCoordinates : (by
  classical
  exact
    ∀ (I : Type) (F : I → Type) [∀ i, Field (F i)] (R : ∀ i, Subring (F i)) (n : ℕ),
      let A := RestrictedProduct F (fun i => (R i : Set (F i))) Filter.cofinite
      let M := fun i => Matrix (Fin n) (Fin n) (F i)
      let integral := fun i (g : M i) => ∀ j k, g j k ∈ R i
      ∃ K : ∀ i, Subgroup (M i)ˣ, (∀ i g, Iff (g ∈ K i) (integral i g.val ∧ integral i g.inv)) ∧
      ∃ e : (Matrix (Fin n) (Fin n) A)ˣ ≃*
        RestrictedProduct (fun i => (M i)ˣ) (fun i => (K i : Set (M i)ˣ)) Filter.cofinite,
        ∀ (x : (Matrix (Fin n) (Fin n) A)ˣ) i j k, (e x i).val j k = (x.val j k) i ∧
          (e x i).inv j k = (x.inv j k) i) := by
  classical
  intro I F hF R n A M integral
  have h1 (i : I) : integral i 1 := by
    intro j k
    rw [Matrix.one_apply]
    split
    · exact (R i).one_mem
    · exact (R i).zero_mem
  have hmul (i : I) (g h : M i) (hg : integral i g) (hh : integral i h) :
      integral i (g * h) := by
    intro j k
    rw [Matrix.mul_apply]
    exact (R i).sum_mem fun r _ => (R i).mul_mem (hg j r) (hh r k)
  let K : ∀ i, Subgroup (M i)ˣ := fun i => {
    carrier := {g | integral i g.val ∧ integral i g.inv}
    one_mem' := ⟨h1 i, h1 i⟩
    mul_mem' := fun {a b} ha hb =>
      ⟨hmul i a.val b.val ha.1 hb.1, hmul i b.inv a.inv hb.2 ha.2⟩
    inv_mem' := fun {_} ha => ⟨ha.2, ha.1⟩ }
  refine ⟨K, fun _ _ => Iff.rfl, ?_⟩
  let B := Matrix (Fin n) (Fin n) A
  let D := RestrictedProduct (fun i => (M i)ˣ) (fun i => (K i : Set (M i)ˣ)) cofinite
  let r (i : I) : A →+* F i := RestrictedProduct.evalRingHom (B := R) F i
  let E (i : I) : B →* M i := {
    toFun := fun b => b.map (r i)
    map_one' := Matrix.map_one _ (map_zero (r i)) (map_one (r i))
    map_mul' := fun _ _ => Matrix.map_mul }
  have hE (b c : B) (h : ∀ i, E i b = E i c) : b = c := by
    apply Matrix.ext
    intro j k
    apply RestrictedProduct.ext _ _
    intro i
    exact congrArg (fun z : M i => z j k) (h i)
  have hev (b : B) : ∀ᶠ i in cofinite, integral i (E i b) := by
    change ∀ᶠ i in cofinite, ∀ j k, (b j k) i ∈ R i
    exact eventually_all.mpr fun j => eventually_all.mpr fun k => (b j k).property
  let f : Bˣ → D := fun x =>
    ⟨fun i => Units.map (E i) x, (hev x.val).and (hev x.inv)⟩
  let u (y : D) : B := Matrix.of fun j k =>
    ⟨fun i => (y i).val j k, y.property.mono fun _ hi => hi.1 j k⟩
  let v (y : D) : B := Matrix.of fun j k =>
    ⟨fun i => (y i).inv j k, y.property.mono fun _ hi => hi.2 j k⟩
  have hu (y : D) (i : I) : E i (u y) = (y i).val := rfl
  have hv (y : D) (i : I) : E i (v y) = (y i).inv := rfl
  let g : D → Bˣ := fun y => {
    val := u y
    inv := v y
    val_inv := hE _ _ fun i => by
      rw [map_mul, map_one, hu, hv]
      exact (y i).val_inv
    inv_val := hE _ _ fun i => by
      rw [map_mul, map_one, hu, hv]
      exact (y i).inv_val }
  let e : Bˣ ≃* D := {
    toFun := f
    invFun := g
    left_inv := fun x => Units.ext (hE _ _ fun _ => rfl)
    right_inv := fun y => RestrictedProduct.ext _ _ fun i => Units.ext (hu y i)
    map_mul' := fun x y => RestrictedProduct.ext _ _ fun i =>
      map_mul (Units.map (E i)) x y }
  exact ⟨e, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

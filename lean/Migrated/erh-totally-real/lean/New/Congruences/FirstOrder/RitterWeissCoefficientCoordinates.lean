import New.Congruences.FirstOrder.RitterWeissRayUnitKernel

/-! # Exceptional-place coordinates of the full coefficient idèles

Every exceptional place contributes one completion. Removing precisely
those components from a full idèle leaves the residual finite idèle.
The class kernel in these coordinates therefore consists of diagonal
smoothed S-units.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped NumberField.AdeleRing BigOperators Classical

variable {K : Type} [Field K] [NumberField K] (B : Finset (FinPlace K)) (U : Subgroup (𝔸f K)ˣ)
local notation "arch" => (Finset.univ : Finset (InfinitePlace K))
local notation "pl" => indexedPlace B arch
abbrev exceptionalFactors := (i : B ⊕ arch) → localFactor (pl i)
local notation "coords" => exceptionalFactors B
local notation "full" => IdeleGroup (𝓞 K) K

abbrev residualIdele : residualUnits B U →* full :=
  (Units.map (MonoidHom.inr (InfiniteAdeleRing K) (𝔸f K))).comp (residualUnits B U).subtype

private def pack : residualUnits B U × coords →* full :=
  (residualIdele B U).comp (MonoidHom.fst _ _) *
    (∏ i : B ⊕ arch, (placeIdele (pl i)).comp
      ((Pi.evalMonoidHom (fun j ↦ localFactor (pl j)) i).comp (MonoidHom.snd _ _)))

private theorem pack_apply (r : residualUnits B U) (x : coords) :
    pack B U (r,x) = residualIdele B U r * ∏ i, placeIdele (pl i) (x i) := by
  simp [pack, MonoidHom.finsetProd_apply]

private theorem read_pack (r : residualUnits B U) (x : coords) (i : B ⊕ arch) :
    placeAt (pl i) (pack B U (r,x)) = x i := by
  have hr : placeAt (pl i) (residualIdele B U r) = 1 := by
    cases i with
    | inl w => exact Subgroup.mem_iInf.mp r.property.2 w
    | inr w => rfl
  rw [pack_apply, map_mul, hr, one_mul, map_prod, Finset.prod_eq_single i]
  · exact placeAt_self _ _
  · exact fun j _ hj ↦ placeAt_other (fun e ↦ hj ((indexedPlace_injective B arch e).symm)) _
  · simp

variable (hU : ∀ w ∈ B, (locIdele w).range ≤ U)

include hU in
private theorem finitePart_single_mem (i : B ⊕ arch) (a : localFactor (pl i)) :
    finitePart K (placeIdele (pl i) a) ∈ U := by
  cases i with
  | inl v => exact hU v.val v.property ⟨a,rfl⟩
  | inr w => exact U.one_mem

/-- Pack the residual idèle and all exceptional completions, in the coordinates
used to construct the local-to-global comparison. -/
def coefficientCoordinates : residualUnits B U × coords ≃* U.comap (finitePart K) := by
  let f := (pack B U).codRestrict (U.comap (finitePart K)) fun ⟨r,x⟩ ↦ by
    change finitePart K (pack B U (r,x)) ∈ U
    rw [pack_apply, map_mul, map_prod]
    exact U.mul_mem r.property.1 (U.prod_mem fun i _ ↦ finitePart_single_mem B U hU i (x i))
  apply MulEquiv.ofBijective f
  constructor
  · rintro ⟨r,x⟩ ⟨s,y⟩ h
    have hfull : pack B U (r,x) = pack B U (s,y) := congrArg Subtype.val h
    have hxy : x = y := funext fun i ↦ (read_pack B U r x i).symm.trans <|
      (congrArg (placeAt (pl i)) hfull).trans (read_pack B U s y i)
    subst y
    rw [pack_apply, pack_apply, mul_right_cancel_iff] at hfull
    exact Prod.ext (Subtype.ext (congrArg (finitePart K) hfull)) rfl
  · intro y
    let x : coords := fun i ↦ placeAt (pl i) y.val
    let a := pack B U (1,x)
    have ha : finitePart K a ∈ U := (f (1,x)).property
    have hr : finitePart K (y.val / a) ∈ residualUnits B U := by
      refine ⟨?_, Subgroup.mem_iInf.mpr fun w ↦ ?_⟩
      · rw [map_div]
        exact U.div_mem y.property ha
      · change placeAt (pl (Sum.inl w)) (y.val / a) = 1
        rw [map_div, read_pack B U 1 x, div_eq_one]
    let r : residualUnits B U := ⟨finitePart K (y.val / a),hr⟩
    have hfull : residualIdele B U r = y.val / a := by
      apply fullIdele_ext
      rintro (w | w)
      · rfl
      · let i : B ⊕ arch := Sum.inr ⟨w,Finset.mem_univ w⟩
        change 1 = placeAt (pl i) (y.val / a)
        rw [map_div, read_pack B U 1 x, show placeAt (pl i) y.val = x i from rfl, div_self']
    refine ⟨(r,x), Subtype.ext ?_⟩
    change pack B U (r,x) = y.val
    have ha' : a = ∏ i, placeIdele (pl i) (x i) := by
      simpa only [map_one, one_mul] using pack_apply B U 1 x
    rw [pack_apply, hfull, ← ha', div_mul_cancel]

theorem coefficientCoordinates_apply (r : residualUnits B U) (x : coords) :
    (coefficientCoordinates B U hU (r,x)).val = residualIdele B U r * ∏ i, placeIdele (pl i) (x i) :=
  pack_apply B U r x

/-- The exceptional coordinate in the inverse factorization is its actual completion value. -/
theorem coefficientCoordinates_symm_at (y : U.comap (finitePart K)) (i : B ⊕ arch) :
    ((coefficientCoordinates B U hU).symm y).2 i = placeAt (pl i) y.val := by
  let e := coefficientCoordinates B U hU
  let t := e.symm y
  exact (read_pack B U t.1 t.2 i).symm.trans
    (congrArg (fun a : U.comap (finitePart K) ↦ placeAt (pl i) a.val) (e.apply_symm_apply y))

variable (T : Set (FinPlace K)) (hBT : Disjoint (B : Set (FinPlace K)) T)

include hBT in
theorem ray_contains_places (w : FinPlace K) (hw : w ∈ B) :
    (locIdele w).range ≤ rayIdeleSubgroup K B T := by
  rintro _ ⟨a,rfl⟩
  exact locIdele_mem_rayIdeleSubgroup_of_mem_left hBT hw a

/-- The product of the residual and exceptional coefficient maps to full
idèle classes, with every local coordinate retained. -/
abbrev coordinateClass := (rayCoefficientClass B T).comp
  (coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)).toMonoidHom

/-- Diagonal identification on the product of the actual local coordinates. -/
def sUnitCoordinateEquiv : New.BrumerStark.sUnits K B T ≃ₗ[ℤ] Additive (coordinateClass B T hBT).ker := by
  let e := coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
  let k : (coordinateClass B T hBT).ker ≃* (rayCoefficientClass B T).ker :=
    { toFun := fun x ↦ ⟨e x.val, x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        change rayCoefficientClass B T (e (e.symm y.val)) = 1
        rw [e.apply_symm_apply]
        exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.val y.val) }
  exact (sUnitDiagonalEquiv B T).trans k.symm.toAdditive.toIntLinearEquiv

/-- In full idèles the coordinate of an S-unit is its principal diagonal. -/
theorem coefficientCoordinates_sUnit (x : New.BrumerStark.sUnits K B T) :
    (coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
      ((sUnitCoordinateEquiv B T hBT x).toMul.val)).val =
    IdeleGroup.unitEmbedding (𝓞 K) K x.val.toMul.val := by
  exact congrArg Subtype.val ((coefficientCoordinates B (rayIdeleSubgroup K B T)
    (ray_contains_places B T hBT)).apply_symm_apply _)

end New.OddPart.RitterWeiss.Tate

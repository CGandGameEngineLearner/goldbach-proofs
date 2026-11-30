import Lib.General.Geometry.FlatCocycle

/-! # Descending the trivial line with a multiplicative cocycle -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.PointFn
open scoped Classical
namespace New.FlatCocycle

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f]

/-- Glue ratios of local units along the cover. The result uses the receiver's
line bundle and has the specified frame on the covering scheme. -/
theorem exists_line_of_local_units {ι : Type} (U : ι → Y.Opens) (cover : TopologicalSpace.IsOpenCover U)
    (r : ∀ i, Γ(X, f ⁻¹ᵁ U i)ˣ)
    (invariant : ∀ (i j : ι) (T : CommRingCat) (x y : Spec T ⟶ X), x ≫ f = y ≫ f →
      LandsIn (x ≫ f) (U i) → LandsIn (x ≫ f) (U j) →
      ofSection (r i).val T x * ofSection ((r j)⁻¹).val T x =
      ofSection (r i).val T y * ofSection ((r j)⁻¹).val T y) :
    ∃ L : LineBundle Y ι, L.opens = U ∧ (L.pull f).IsFrame (fun i ↦ ofSection (r i).val) := by
  let p i := ofSection (r i).val
  let n i := ofSection ((r i)⁻¹).val
  have cancel (i) (T : CommRingCat) (x : Spec T ⟶ X) (hx : LandsIn (x ≫ f) (U i)) :
      p i T x * n i T x = 1 := by
    have h : LandsIn x (f ⁻¹ᵁ U i) := hx
    simp only [p, n, ofSection_eq h, ← map_mul, Units.mul_inv, map_one]
  have descend (i j : ι) : ∃ s : Γ(Y, U i ⊓ U j), ∀ (T : CommRingCat) (x : Spec T ⟶ X),
      LandsIn (x ≫ f) (U i) → LandsIn (x ≫ f) (U j) →
        ofSection s T (x ≫ f) = p i T x * n j T x := by
    have reg := (isRegularOn_ofSection (r i).val).mul (isRegularOn_ofSection ((r j)⁻¹).val)
    obtain ⟨s,hs⟩ := exists_ofSection_glue f (U := U i ⊓ U j) isOpenCover_top
      (fun _ : Unit ↦ p i * n j) (fun _ ↦ reg.mono (by rw [Scheme.Hom.preimage_inf]; exact inf_le_left)) (by
        intro _ _ T x y hxy hx _ _
        exact invariant i j T x y hxy (landsIn_inf.mp hx).1 (landsIn_inf.mp hx).2)
    exact ⟨s,fun T x hi hj ↦ hs () T x (landsIn_inf.mpr ⟨hi,hj⟩) landsIn_top⟩
  choose g hg using descend
  let L : LineBundle Y ι := {
    opens := U
    transition := fun i j ↦ ofSection (g i j)
    cover := cover
    regular := fun i j ↦ isRegularOn_ofSection _
    transition_self := by
      intro i T t ht
      have reg := (isRegularOn_ofSection (g i i)).mono (show U i ≤ U i ⊓ U i from le_inf le_rfl le_rfl)
      have one : (1 : PointFn Y).IsRegularOn (U i) := fun _ _ φ _ _ ↦ (map_one φ.hom).symm
      exact reg.ext_of_dominant_of_isOpenCover f one isOpenCover_top (fun _ S x hx _ ↦
        (hg i i S x hx hx).trans (cancel i S x hx)) T t ht
    transition_trans := by
      intro i j k T t hi hj hk
      have reg := (isRegularOn_ofSection (g i j)).mul (isRegularOn_ofSection (g j k))
      have perm : ((U i ⊓ U j) ⊓ (U j ⊓ U k)) ≤ (U i ⊓ U k) :=
        le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
      apply reg.ext_of_dominant_of_isOpenCover f ((isRegularOn_ofSection _).mono perm) isOpenCover_top _ T t
        (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hi,hj⟩,landsIn_inf.mpr ⟨hj,hk⟩⟩)
      intro _ S x hx _
      obtain ⟨hij,hjk⟩ := landsIn_inf.mp hx
      obtain ⟨hx₁,hx₂⟩ := landsIn_inf.mp hij
      have hx₃ := (landsIn_inf.mp hjk).2
      change ofSection (g i j) S (x ≫ f) * ofSection (g j k) S (x ≫ f) = _
      rw [hg i j S x hx₁ hx₂, hg j k S x hx₂ hx₃, hg i k S x hx₁ hx₃]
      linear_combination p i S x * n k S x * (cancel j S x hx₂) }
  refine ⟨L,rfl,⟨fun i ↦ isRegularOn_ofSection _,?_⟩,?_⟩
  · intro i j T x hi hj
    change p i T x = ofSection (g i j) T (x ≫ f) * p j T x
    rw [hg i j T x hi hj]
    linear_combination -p i T x * (cancel j T x hj)
  · intro i T x hi
    exact isUnit_iff_exists_inv.mpr ⟨_,cancel i T x hi⟩

/-- Realize a unit cocycle on the kernel pair as the translation ratio of a frame
of the pullback of a line bundle on the base. The pointwise identity fixes its orientation. -/
theorem exists_line_of_cocycle [LocallyOfFinitePresentation f] (c : Γ(pullback f f, ⊤)) (hc : IsUnit c)
    (cocycle : ∀ (W : Scheme.{0}) (x y z : W ⟶ X) (e : x ≫ f = y ≫ f) (d : y ≫ f = z ≫ f),
      (pullback.lift x z (e.trans d)).appTop c =
        (pullback.lift x y e).appTop c * (pullback.lift y z d).appTop c) :
    ∃ (ι : Type) (L : LineBundle Y ι) (u : ι → PointFn X), (L.pull f).IsFrame u ∧
      ∀ (T : CommRingCat) (x y : Spec T ⟶ X) (e : x ≫ f = y ≫ f) (i : ι),
        LandsIn (x ≫ f) (L.opens i) →
        u i T x = ofSection c T (pullback.lift x y e) * u i T y := by
  choose U mem t ht law using exists_local_trivialization X Y f inferInstance inferInstance inferInstance c hc cocycle
  let r (i : Y) : Γ(X, f ⁻¹ᵁ U i)ˣ := Units.map (f ⁻¹ᵁ U i).topIso.hom.hom (ht i).unit
  have read (T : CommRingCat) (x y : Spec T ⟶ X) (e : x ≫ f = y ≫ f) (i : Y) (hi : LandsIn (x ≫ f) (U i)) :
      ofSection (r i).val T x = ofSection c T (pullback.lift x y e) * ofSection (r i).val T y := by
    let V := f ⁻¹ᵁ U i
    have lift (z : Spec T ⟶ X) (hz : LandsIn z V) : ∃ v : Spec T ⟶ V.toScheme, v ≫ V.ι = z :=
      ⟨_,IsOpenImmersion.lift_fac V.ι z (by simpa [Set.range_subset_iff] using fun w ↦ hz (show w ∈ (⊤ : (Spec T).Opens) from trivial))⟩
    have hy : LandsIn (y ≫ f) (U i) := e ▸ hi
    obtain ⟨a,ha⟩ := lift x hi
    obtain ⟨b,hb⟩ := lift y hy
    subst x y
    have eq := law i (Spec T) a b e
    have feq := congrArg (fun s : Γ(Spec T, ⊤) ↦ ofSection s T (𝟙 _)) eq
    change ofSection (V.topIso.hom (t i)) T (a ≫ V.ι) = _ * ofSection (V.topIso.hom (t i)) T (b ≫ V.ι)
    rw [ofSection_topIso_hom, ofSection_topIso_hom]
    simpa only [map_mul, Pi.mul_apply, ofSection_appTop, Category.id_comp] using feq
  have cancel (T : CommRingCat) (z : Spec T ⟶ X) (i : Y) (hz : LandsIn (z ≫ f) (U i)) :
      ofSection (r i).val T z * ofSection ((r i)⁻¹).val T z = 1 := by
    have h : LandsIn z (f ⁻¹ᵁ U i) := hz
    simp only [ofSection_eq h, ← map_mul, Units.mul_inv, map_one]
  have cover : TopologicalSpace.IsOpenCover U := eq_top_iff.mpr fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y,mem y⟩
  obtain ⟨L,opens,frame⟩ := exists_line_of_local_units f U cover r (by
    intro i j T x y e hi hj
    have hy : LandsIn (y ≫ f) (U j) := e ▸ hj
    have cx := cancel T x j hj
    have cy := cancel T y j hy
    have ux := isUnit_iff_exists_inv.mpr ⟨_,cx⟩
    have uy := isUnit_iff_exists_inv.mpr ⟨_,cy⟩
    apply (ux.mul uy).mul_left_inj.mp
    calc
      _ = ofSection (r i).val T x * ofSection (r j).val T y := by
        linear_combination ofSection (r i).val T x * ofSection (r j).val T y * cx
      _ = ofSection (r i).val T y * ofSection (r j).val T x := by rw [read T x y e i hi, read T x y e j hj]; ring
      _ = _ := by linear_combination -(ofSection (r i).val T y * ofSection (r j).val T x) * cy)
  exact ⟨Y,L,_,frame,fun T x y e i hi ↦ read T x y e i (opens ▸ hi)⟩

end New.FlatCocycle

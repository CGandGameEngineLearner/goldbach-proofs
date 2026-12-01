import Lib.Shimura.WeakNeron.TorsionPolarization.CartierComplement
import Lib.General.Geometry.LineBundleExtension

/-! A prescribed nonempty affine open is the nonvanishing locus of a section of a line bundle.
The section is normalized in the ring-valued point convention of `New.LineBundle.H0`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace New.WeakNeron.TorsionPolarization
open PointFn RationalUnits

variable {X : Scheme.{0}} [IsIntegral X] [X.IsSeparated]

private theorem exists_overlap_unit (I : X.IdealSheafData)
    (U V : X.affineOpens) (x : X) (hx : x ∈ U.1 ⊓ V.1)
    (a : Γ(X,U.1)) (b : Γ(X,V.1)) (ha : I.ideal U = Ideal.span {a})
    (hb : I.ideal V = Ideal.span {b}) :
    ∃ u : Γ(X,U.1 ⊓ V.1)ˣ,
      X.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ V.1 ≤ U.1)).op a =
        u.val * X.presheaf.map (homOfLE (inf_le_right : U.1 ⊓ V.1 ≤ V.1)).op b := by
  let W : X.affineOpens := ⟨_, U.2.inf V.2⟩
  have : IsDomain Γ(X,W.1) := @IsIntegral.component_integral X _ W.1 ⟨⟨x, hx⟩⟩
  have h (V : X.affineOpens) (i : W ≤ V) (c : Γ(X,V.1)) (h : I.ideal V = Ideal.span {c}) :
      Ideal.span {X.presheaf.map (homOfLE i).op c} = I.ideal W := by
    rw [← I.map_ideal i, h, Ideal.map_span, Set.image_singleton]
  have hass := Ideal.span_singleton_eq_span_singleton.mp
    ((h V (show W.1 ≤ V.1 from inf_le_right) b hb).trans
      (h U (show W.1 ≤ U.1 from inf_le_left) a ha).symm)
  obtain ⟨u, hu⟩ := hass
  exact ⟨u, (mul_comm _ _).trans hu |>.symm⟩

/-- The same unit test is used for every affine test point, including nonreduced test rings. -/
def NonvanishingOn {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (s : ι → PointFn X)
    (U : X.Opens) : Prop :=
  ∀ i (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
    (LandsIn t U ↔ IsUnit (s i A t))

omit [IsIntegral X] [X.IsSeparated] in
private theorem basicOpen_generator {U : X.Opens} (V : X.affineOpens) (a : Γ(X,V.1))
    (ha : (Scheme.IdealSheafData.vanishingIdeal U.compl).ideal V = Ideal.span {a}) :
    X.basicOpen a = V.1 ⊓ U := by
  ext x
  by_cases hx : x ∈ V.1
  · have h := (Scheme.IdealSheafData.vanishingIdeal U.compl).mem_support_iff_of_mem (U := V) hx
    rw [ha, X.zeroLocus_span, X.zeroLocus_singleton] at h
    change x ∉ U ↔ x ∉ X.basicOpen a at h
    exact ⟨fun hxa ↦ ⟨hx, (not_congr h).mpr (not_not.mpr hxa) |> not_not.mp⟩,
      fun hxU ↦ not_not.mp ((not_congr h).mp (not_not.mpr hxU.2))⟩
  · exact iff_of_false (fun h ↦ hx (X.basicOpen_le a h)) (fun h ↦ hx h.1)

/-- Construct a line bundle directly from the reduced complement of an affine open. -/
theorem exists_affine_section (R : Type) [CommRing R] [X.Over (Spec ⟨R⟩)]
    [IsLocallyNoetherian X] (U : X.Opens) (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty)
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    ∃ (L : LineBundle X X) (s : L.H0 R), NonvanishingOn L s.1 U ∧
      ∀ i, IsAffineOpen (L.opens i) := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal U.compl
  choose V a hx ha hI using locallyPrincipal_complement X U hU hne hufd
  let η := genericPoint X
  have hη (i : X) : η ∈ (V i).1 := genericPoint_mem (hx i)
  let f (i : X) : X.functionField := X.presheaf.germ _ η (hη i) (a i)
  have hf (i : X) : f i ≠ 0 := by
    have : Nonempty (V i).1 := ⟨⟨i, hx i⟩⟩
    exact (map_ne_zero_iff _ (germ_injective_of_isIntegral X η (hη i))).mpr
      (nonZeroDivisors.ne_zero (ha i))
  choose g hg using fun i j : X ↦ exists_overlap_unit I (V i) (V j) η ⟨hη i, hη j⟩
    (a i) (a j) (hI i) (hI j)
  have hval (i j : X) : ((unitVal ((V i).1 ⊓ (V j).1) (g i j)).val : X.functionField) =
      f i / f j := by
    have hij : η ∈ (V i).1 ⊓ (V j).1 := ⟨hη i, hη j⟩
    have e := congrArg (X.presheaf.germ _ η hij) (hg i j)
    rw [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at e
    exact (eq_div_iff (hf j)).mpr ((val_unitVal hij (g i j)) ▸ e.symm)
  have hself (i : X) :
      res (le_inf le_rfl le_rfl : (V i).1 ≤ (V i).1 ⊓ (V i).1) (g i i) = 1 :=
    unit_ext fun h ↦ by
      rw [unitVal_res _ h, map_one]
      exact Units.ext ((hval i i).trans (div_self (hf i)))
  have hcomp (i j k : X) :
      res (inf_le_left : (V i).1 ⊓ (V j).1 ⊓ (V k).1 ≤ (V i).1 ⊓ (V j).1) (g i j) *
      res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (V i).1 ⊓ (V j).1 ⊓ (V k).1 ≤ (V j).1 ⊓ (V k).1) (g j k) =
      res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (V i).1 ⊓ (V j).1 ⊓ (V k).1 ≤ (V i).1 ⊓ (V k).1) (g i k) :=
    unit_ext fun h ↦ by
      rw [map_mul, unitVal_res _ h, unitVal_res _ h, unitVal_res _ h]
      apply Units.ext
      rw [Units.val_mul, hval, hval, hval]
      field_simp [hf]
  let L : LineBundle X X := {
    opens := fun i ↦ (V i).1
    transition := fun i j ↦ ofSection (g i j : Γ(X,(V i).1 ⊓ (V j).1))
    cover := top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨x, hx x⟩
    regular := fun _ _ ↦ isRegularOn_ofSection _
    transition_self := fun i A t ht ↦ by
      have hit := landsIn_inf.2 ⟨ht, ht⟩
      have e := congrArg (fun u ↦ ((unitAt t ht u : A))) (hself i)
      simp only [unitAt_res, map_one, Units.val_one] at e
      exact (coe_unitAt hit _).symm.trans e
    transition_trans := fun i j k A t hi hj hk ↦ by
      have h3 := landsIn_inf.2 ⟨landsIn_inf.2 ⟨hi, hj⟩, hk⟩
      have e := congrArg (fun u ↦ ((unitAt t h3 u : A))) (hcomp i j k)
      simp only [map_mul, unitAt_res, Units.val_mul] at e
      rw [← coe_unitAt (landsIn_inf.2 ⟨hi, hj⟩), ← coe_unitAt (landsIn_inf.2 ⟨hj, hk⟩),
        ← coe_unitAt (landsIn_inf.2 ⟨hi, hk⟩)]
      exact e }
  let s (i : X) : PointFn X := ofSection (a i)
  have hs : s ∈ L.H0 R := by
    refine ⟨⟨fun i ↦ isRegularOn_ofSection _, fun i j A t hi hj ↦ ?_⟩,
      fun i A t ht ↦ ofSection_eq_zero ht _⟩
    have hij := landsIn_inf.2 ⟨hi, hj⟩
    change ofSection (a i) A t = _ * ofSection (a j) A t
    rw [← ofSection_map (a i) (homOfLE inf_le_left).op hij,
      ← ofSection_map (a j) (homOfLE inf_le_right).op hij, hg i j, map_mul]
    rfl
  refine ⟨L, ⟨s, hs⟩, (fun i A t hi ↦ ?_), fun i ↦ (V i).2⟩
  change LandsIn t U ↔ IsUnit (ofSection (a i) A t)
  rw [← landsIn_basicOpen hi (a i), basicOpen_generator (V i) _ (hI i), landsIn_inf]
  exact (and_iff_right hi).symm

end New.WeakNeron.TorsionPolarization

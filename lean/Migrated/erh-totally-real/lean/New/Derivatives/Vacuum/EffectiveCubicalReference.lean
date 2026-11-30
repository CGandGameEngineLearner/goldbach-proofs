import New.Derivatives.Vacuum.ReferenceFrameCoordinates
import Lib.Shimura.WeakNeron.Group.LocalPoints

/-! # Generating the square of an effective cubical line by translates

Mumford's two opposite translates of a section have product in the square
of the original line bundle. Irreducibility gives a translate whose two
factors are nonzero at any specified point. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Variety MonoidalCategory
  CartesianMonoidalCategory Set AddGrpObj PointFn
open TopologicalSpace (IsOpenCover)

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [IsAlgClosed k] {A : Over (Spec (CommRingCat.of k))}
    [IsAbelianScheme A] {I : Type} {L : LineBundle A.left I}

private theorem exists_nonvanishing_open (s : L.H0 k) (hs : s ≠ 0) :
    ∃ (i : I) (U : A.left.Opens), (U : Set A.left).Nonempty ∧ U ≤ L.opens i ∧
      ∀ (B : CommRingCat) (t : Spec B ⟶ A.left), LandsIn t U → IsUnit (s.val i B t) := by
  choose r hr using fun i ↦ (s.prop.1.1 i).exists_ofSection
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! hall
    apply hs
    apply H0_ext
    intro i _ _ B t ht
    rw [← hr i B t ht, PointFn.ofSection_eq ht, hall, map_zero]
    rfl
  refine ⟨i, A.left.basicOpen (r i), ?_, A.left.basicOpen_le _, fun B t ht ↦ ?_⟩
  · by_contra empty
    exact hi (AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot _ ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp empty))
  · have h := ht.mono (A.left.basicOpen_le _)
    rw [← hr i B t h]
    exact (landsIn_basicOpen h _).mp ht

/-- Over an algebraically closed field, finitely many pairs of weighted
opposite translates of a nonempty open cover the abelian variety. -/
theorem exists_weighted_translate_cover {m : ℕ} (hm : m ≠ 0) {U : A.left.Opens} (hU : (U : Set A.left).Nonempty) :
    let Pt := 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A
    ∃ t : Finset Pt, IsOpenCover fun j : t ↦
      (translation j.val).left ⁻¹ᵁ U ⊓ (translation (-(m • j.val))).left ⁻¹ᵁ U := by
  classical
  let Pt := 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A
  let W (j : Pt) := (translation j).left ⁻¹ᵁ U ⊓ (translation (-(m • j))).left ⁻¹ᵁ U
  let all := ⨆ a, W a
  have mem (x : Pt) : x.left (default : Spec (CommRingCat.of k)) ∈ all := by
    let f := translation x
    let g := (m • 𝟙 A) ≫ (-𝟙 A) ≫ f
    have : IsIso (-𝟙 A) := ⟨-𝟙 A, by simp [comp_neg], by simp [comp_neg]⟩
    have : Surjective (m • 𝟙 A).left := IsAbelianScheme.nsmul_surjective m hm
    have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget _).map (translation x)))
    have : IsIso (-𝟙 A).left := inferInstanceAs (IsIso ((Over.forget _).map (-𝟙 A)))
    have onto : Function.Surjective g.left :=
      f.left.surjective.comp ((-𝟙 A).left.surjective.comp (m • 𝟙 A).left.surjective)
    obtain ⟨a, ha, hb⟩ := exists_point_mem A
      ((f.left ⁻¹ᵁ U).isOpen.inter (g.left ⁻¹ᵁ U).isOpen).isLocallyClosed
      (nonempty_preirreducible_inter (f.left ⁻¹ᵁ U).isOpen (g.left ⁻¹ᵁ U).isOpen
        (hU.preimage f.left.surjective) (hU.preimage onto))
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ?_⟩
    have first : x ≫ translation a = a ≫ f := by simp [f, translation, comp_add, add_comm]
    have last : x ≫ translation (-(m • a)) = a ≫ g := by
      simp [g, f, translation, comp_add, comp_neg, comp_nsmul, add_comm]
    change (x ≫ translation a).left (default : Spec (CommRingCat.of k)) ∈ U ∧
      (x ≫ translation (-(m • a))).left (default : Spec (CommRingCat.of k)) ∈ U
    rw [first,last]
    exact ⟨ha,hb⟩
  have top : ∀ p : A.left, p ∈ all := by
    intro p
    by_contra h
    obtain ⟨x,hx⟩ := exists_point_mem A all.isOpen.isClosed_compl.isLocallyClosed ⟨p,h⟩
    exact hx (mem x)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a ↦ (W a : Set A.left)) (fun a ↦ (W a).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp (top x)))
  refine ⟨t, top_unique fun x _ ↦ ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hj',hx⟩ := Set.mem_iUnion.mp hj
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j,hj'⟩,hx⟩

/-- Over a Henselian local ring with algebraically closed residue field,
the weighted translates covering the closed fibre lift to sections of the
abelian scheme. Properness extends the cover to the whole scheme. -/
theorem exists_weighted_translate_cover_local {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] (X : Over (Spec (CommRingCat.of R))) [IsAbelianScheme X]
    {m : ℕ} (hm : m ≠ 0) (U : X.left.Opens)
    (hit : ∃ x, x ∈ (Limits.pullback.fst X.hom (specMap (IsLocalRing.residue R))) ⁻¹ᵁ U) :
    ∃ (T : Type) (_ : Finite T) (a : T → (𝟙_ _ ⟶ X)), IsOpenCover fun i ↦
      (translation (a i)).left ⁻¹ᵁ U ⊓ (translation (-(m • a i))).left ⁻¹ᵁ U := by
  let r := specMap (IsLocalRing.residue R)
  let Z := (Over.pullback r).obj X
  let π := Limits.pullback.fst X.hom r
  let base := isGroupBaseChange_counit (O := ℤ) (A := X) r
  obtain ⟨T, hT⟩ := exists_weighted_translate_cover (A := Z) hm hit
  have lift (z : 𝟙_ _ ⟶ Z) : ∃ a : 𝟙_ _ ⟶ X, base.pullSection a = z := by
    have hz : z.left ≫ Limits.pullback.snd X.hom r = 𝟙 (Spec (CommRingCat.of (IsLocalRing.ResidueField R))) := Over.w z
    obtain ⟨⟨w, hw⟩, eqn⟩ := WeakNeron.LocalPoints.reducePoint_residue_surjective X.hom R (𝟙 _)
      ⟨z.left ≫ π, by rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hz, Category.id_comp, Category.comp_id]⟩
    let a : 𝟙_ _ ⟶ X := Over.homMk w hw
    refine ⟨a, Over.OverMorphism.ext (base.isPullback.hom_ext ?_ ?_)⟩
    · exact (base.pullSection_comp a).trans (congrArg Subtype.val eqn)
    · rw [Over.w, Over.w]
  choose a ha using fun i : T ↦ lift i.val
  let W (i : T) := (translation (a i)).left ⁻¹ᵁ U ⊓ (translation (-(m • a i))).left ⁻¹ᵁ U
  have comm (x : 𝟙_ _ ⟶ X) : π ⁻¹ᵁ ((translation x).left ⁻¹ᵁ U) =
      (translation (base.pullSection x)).left ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    exact congrArg (fun f : Z.left ⟶ X.left ↦ f ⁻¹ᵁ U) (base.translation_comp x).symm
  have onFibre : IsOpenCover fun i ↦ π ⁻¹ᵁ W i := by
    simpa only [W, Scheme.Hom.preimage_inf, comm, map_neg, map_nsmul, ha] using hT
  refine ⟨T, inferInstance, a, top_unique fun x _ ↦ ?_⟩
  by_contra missed
  let C := ((⨆ i, W i : X.left.Opens) : Set X.left)ᶜ
  have closed : IsClosed (X.hom '' C) := X.hom.isClosedMap _ (⨆ i, W i : X.left.Opens).isOpen.isClosed_compl
  obtain ⟨y, hy, ey⟩ := (IsLocalRing.specializes_closedPoint (X.hom x)).mem_closed closed
    (Set.mem_image_of_mem X.hom missed)
  have range : y ∈ Set.range π := by
    rw [show Set.range π = _ from WeakNeron.LocalPoints.range_fst_residue X.hom]
    exact ey
  obtain ⟨z,rfl⟩ := range
  obtain ⟨i, hi⟩ := onFibre.exists_mem z
  exact hy (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩)

private theorem exists_balanced_translate_cover {U : A.left.Opens} (hU : (U : Set A.left).Nonempty) :
    let Pt := 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A
    ∃ t : Finset Pt, IsOpenCover fun j : t ↦
      (translation j.val).left ⁻¹ᵁ U ⊓ (translation (-j.val)).left ⁻¹ᵁ U := by
  simpa only [one_smul] using exists_weighted_translate_cover (A := A) one_ne_zero hU

private theorem generators_square_of_balanced_translates
    (balanced : ∀ a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A,
      (L.pow 2).picClass = ((L.pull (translation a).left).mul (L.pull (translation (-a)).left)).picClass) (s : L.H0 k) (hs : s ≠ 0) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → (Fin 2 → I) → PointFn A.left), (∀ j, (L.pow 2).IsSection (v j)) ∧
      ∀ i (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        LandsIn t ((L.pow 2).opens i) → ∃ j, v j i _ t ≠ 0 := by
  obtain ⟨i, U, nonempty, le, unit⟩ := exists_nonvanishing_open s hs
  obtain ⟨J, cover⟩ := exists_balanced_translate_cover nonempty
  let D (a : J) := (L.pull (translation a.val).left).mul (L.pull (translation (-a.val)).left)
  have cls (a : J) : (L.pow 2).picClass = (D a).picClass := balanced a.val
  let σ (a : J) (p : I × I) :=
    ((s.val p.1).pull (translation a.val).left) * ((s.val p.2).pull (translation (-a.val)).left)
  have sectionσ (a : J) : (D a).IsSection (σ a) := by
    have p := s.prop.1.pull (translation a.val).left
    have q := s.prop.1.pull (translation (-a.val)).left
    refine ⟨fun j ↦ (p.1 j.1).mul (q.1 j.2), fun j h B t hj hh ↦ ?_⟩
    rcases j with ⟨j₁,j₂⟩
    rcases h with ⟨h₁,h₂⟩
    obtain ⟨hj₁,hj₂⟩ := landsIn_inf.mp hj
    obtain ⟨hh₁,hh₂⟩ := landsIn_inf.mp hh
    have hp := p.2 j₁ h₁ B t hj₁ hh₁
    have hq := q.2 j₂ h₂ B t hj₂ hh₂
    exact (congrArg₂ (· * ·) hp hq).trans (mul_mul_mul_comm ..)
  choose w hw using fun a ↦ LineBundle.picClass_eq_iff.mp (cls a)
  choose v hv _ read using fun a ↦ LineBundle.exists_isSection_eq_mul (𝟙 A.left) (hw a).1
    (sectionσ a) (h_fibre := by simp)
  refine ⟨J, inferInstance, v, hv, fun j K _ t hj ↦ ?_⟩
  obtain ⟨a,ha⟩ := exists_landsIn_of_isOpenCover cover t
  obtain ⟨ha₁,ha₂⟩ := landsIn_inf.mp ha
  have g₁ := landsIn_preimage.mp ha₁
  have g₂ := landsIn_preimage.mp ha₂
  have occupied : LandsIn t ((D a).opens (i,i)) :=
    landsIn_inf.mpr ⟨landsIn_preimage.mpr (g₁.mono le), landsIn_preimage.mpr (g₂.mono le)⟩
  have ev := read a j (i,i) _ t (by simpa using hj) (by simpa using occupied)
  simp only [Category.comp_id] at ev
  refine ⟨a, ?_⟩
  rw [ev]
  exact mul_ne_zero ((hw a).2 (j,(i,i)) _ t (landsIn_inf.mpr ⟨hj,occupied⟩)).ne_zero
    (mul_ne_zero (unit _ _ g₁).ne_zero (unit _ _ g₂).ne_zero)


/-- Opposite translations of any effective cubical line form a finite
generating system for its square, over any algebraically closed field. -/
theorem exists_generators_square_of_effective (cube : L.picClass.CubeLaw) (s : L.H0 k) (hs : s ≠ 0) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → (Fin 2 → I) → PointFn A.left), (∀ j, (L.pow 2).IsSection (v j)) ∧
      ∀ i (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        LandsIn t ((L.pow 2).opens i) → ∃ j, v j i _ t ≠ 0 := by
  apply generators_square_of_balanced_translates _ s hs
  intro a
  let q := toUnit A ≫ a
  have eqn := cube (𝟙 A) q (-q)
  have neg : -q = toUnit A ≫ (-a) := by simp [q, comp_neg]
  rw [add_neg_cancel_right, add_neg_cancel, neg] at eqn
  dsimp only [q] at eqn
  simp only [atPoint_toUnit_comp_eq_zero, atPoint_zero, add_zero] at eqn
  rw [LineBundle.picClass_pow, two_smul]
  simpa [translation, Pic.atPoint, q] using eqn

/-- The same opposite translates generate on a parallelogram line. Applying
the parallelogram identity to the identity and a constant point suffices. -/
theorem generators_square_of_parallelogram (par : L.picClass.ParallelogramLaw) (s : L.H0 k) (hs : s ≠ 0) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → (Fin 2 → I) → PointFn A.left), (∀ j, (L.pow 2).IsSection (v j)) ∧
      ∀ i (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        LandsIn t ((L.pow 2).opens i) → ∃ j, v j i _ t ≠ 0 := by
  apply generators_square_of_balanced_translates _ s hs
  intro a
  let q := toUnit A ≫ a
  have eqn := par (𝟙 A) q
  have neg : -q = toUnit A ≫ (-a) := by simp [q, comp_neg]
  rw [sub_eq_add_neg, neg] at eqn
  dsimp only [q] at eqn
  simp only [atPoint_toUnit_comp_eq_zero, atPoint_zero, add_zero, nsmul_zero] at eqn
  simpa [LineBundle.picClass_pow, Pic.atPoint, translation] using eqn.symm


variable {E : Type} [Field E] [CMType E] [WeilData E] {X : Over (Spec (CommRingCat.of ℂ))}
    [IsAbelianScheme X] {J K : Type} {R : LineBundle X.left J} {N : LineBundle X.left K}

local notation "W" => InfinitePlace E × Unit → ℂ
local notation "H" => fockForm (InfinitePlace E × Unit)

/-- One nonzero section of any reference power, in its marked normalized
frame, gives the required projective power in twice that degree. -/
theorem HasPolarizedProjectivePower.of_effectivePower (cube : R.picClass.CubeLaw)
    (u : Uniformisation X W) (lat : u.lattice = realLattice E Unit)
    (F : AnalyticPowerFrame R (atGeneric (O := ℂ) u.expMap) 1) {χ : W → ℂ}
    (unitχ : ∀ l ∈ realLattice E Unit, ‖χ l‖ = 1)
    (shift : ∀ l ∈ realLattice E Unit, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (R.opens i) →
      F.value (z+l) i = χ l * Complex.exp (H l z + H l l / 2) * F.value z i)
    {d : ℕ} (cls : N.picClass = d • R.picClass) (s : N.H0 ℂ) (hs : s ≠ 0) :
    HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) (2*d) := by
  have cubeN : N.picClass.CubeLaw := by
    intro T x y z
    have eqn := congrArg (d • ·) (cube x y z)
    simpa only [cls, Pic.atPoint, map_nsmul, smul_add] using eqn
  obtain ⟨ι, _, t, ht, gen⟩ := exists_generators_square_of_effective cubeN s hs
  obtain ⟨f, rep, _⟩ := LineBundle.exists_picClass_eq_pull_hyperplane (𝟙 X.left) ht
    (fun i K _ v hv ↦ gen i K v (by simpa using hv))
  apply HasPolarizedProjectivePower.of_referenceFrame u lat F unitχ shift
    (N := (ProjSpace.hyperplaneBundle ι).pull f) _ (ProjSpace.isLinearSystem_hyperplaneBundle.pull f)
  rw [← rep, LineBundle.picClass_pow, cls, smul_smul]

end ERH.VacuumDescent.CubicalFibreModel

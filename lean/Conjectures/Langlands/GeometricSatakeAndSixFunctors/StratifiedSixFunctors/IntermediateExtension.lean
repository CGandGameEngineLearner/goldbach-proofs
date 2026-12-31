import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.RecollementGluing


noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Category ZeroObject
open LFInfra.StratifiedSixFunctors.SixFunctors
namespace LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC

section Images
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- Restriction detects every map out of K, respectively into K. -/
def NoQuot (F : B ⥤ A) (K : B) : Prop :=
  ∀ ⦃Y : B⦄ (f : K ⟶ Y), F.map f = 0 → f = 0
def NoSub (F : B ⥤ A) (K : B) : Prop :=
  ∀ ⦃Y : B⦄ (f : Y ⟶ K), F.map f = 0 → f = 0

variable {F : B ⥤ A} {L R : A ⥤ B} (a : L ⊣ F) (b : F ⊣ R)
  [F.PreservesZeroMorphisms] {K Y : B}

lemma epiLift (h : NoQuot F K) (f : Y ⟶ K) [Epi (F.map f)] : Epi f := by
  refine Preadditive.epi_of_cancel_zero f fun g hg => h g ?_
  rw [← cancel_epi (F.map f), ← F.map_comp, hg, F.map_zero, comp_zero]

lemma monoLift (h : NoSub F K) (f : K ⟶ Y) [Mono (F.map f)] : Mono f := by
  refine Preadditive.mono_of_cancel_zero f fun g hg => h g ?_
  rw [← cancel_mono (F.map f), ← F.map_comp, hg, F.map_zero, zero_comp]

omit [F.PreservesZeroMorphisms] in
lemma transportQ (e : K ≅ Y) (h : NoQuot F Y) : NoQuot F K := by
  intro Z f hf
  exact (cancel_epi e.inv).mp ((h (e.inv ≫ f) (by rw [F.map_comp, hf, comp_zero])).trans
    (comp_zero.symm))
omit [F.PreservesZeroMorphisms] in
lemma transportS (e : K ≅ Y) (h : NoSub F Y) : NoSub F K := by
  intro Z f hf
  exact (cancel_mono e.hom).mp ((h (f ≫ e.hom) (by rw [F.map_comp, hf, zero_comp])).trans
    (zero_comp.symm))

variable [∀ M, IsIso (a.unit.app M)] [∀ M, IsIso (b.counit.app M)]

/-- The comparison corresponds to the inverse of the right counit. -/
def cmp (M : A) : L.obj M ⟶ R.obj M := (a.homEquiv _ _).symm (inv (b.counit.app M))
abbrev middle (M : A) := image (cmp a b M)

omit [Abelian A] [Abelian B] [F.PreservesZeroMorphisms] in
lemma mapLeft (M : A) (f : M ⟶ F.obj K) : F.map ((a.homEquiv M K).symm f) =
    inv (a.unit.app M) ≫ f := by
  rw [IsIso.eq_inv_comp]
  exact (a.homEquiv M K).apply_symm_apply f

omit [Abelian A] [Abelian B] [F.PreservesZeroMorphisms] in
lemma mapRight (M : A) (f : F.obj K ⟶ M) : F.map (b.homEquiv K M f) =
    f ≫ inv (b.counit.app M) := by
  rw [IsIso.eq_comp_inv]
  exact (b.homEquiv K M).symm_apply_apply f

variable [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]

def restrictMiddle (M : A) : F.obj (middle a b M) ≅ M := by
  have h : IsIso (F.map (cmp a b M)) := by
    rw [cmp, mapLeft]
    infer_instance
  have : Epi (F.map (image.ι (cmp a b M))) :=
    epi_of_epi_fac ((F.map_comp _ _).symm.trans (congrArg F.map (image.fac _)))
  have := isIso_of_mono_of_epi (F.map (image.ι (cmp a b M)))
  let e := asIso (F.map (image.ι (cmp a b M)))
  exact e ≪≫ asIso (b.counit.app M)

omit [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] [∀ M, IsIso (a.unit.app M)] in
lemma middleQ (M : A) : NoQuot F (middle a b M) := by
  intro Z f hf
  apply (cancel_epi (factorThruImage (cmp a b M))).mp
  apply (a.homEquiv M Z).injective
  simp only [Adjunction.homEquiv_apply, F.map_comp, hf, F.map_zero, comp_zero]

omit [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] [∀ M, IsIso (a.unit.app M)] in
lemma middleS (M : A) : NoSub F (middle a b M) := by
  intro Z f hf
  apply (cancel_mono (image.ι (cmp a b M))).mp
  apply (b.homEquiv Z M).symm.injective
  simp only [Adjunction.homEquiv_symm_apply, F.map_comp, hf, F.map_zero, zero_comp]

omit [F.PreservesEpimorphisms] in
lemma middleIff (M : A) : Nonempty (K ≅ middle a b M) ↔
    Nonempty (F.obj K ≅ M) ∧ NoQuot F K ∧ NoSub F K := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨F.mapIso e ≪≫ restrictMiddle a b M⟩, transportQ e (middleQ a b M),
      transportS e (middleS a b M)⟩
  · rintro ⟨⟨e⟩, q, s⟩
    let f := (a.homEquiv M K).symm e.inv
    let g := b.homEquiv K M e.hom
    have hf : IsIso (F.map f) := by unfold f; rw [mapLeft]; infer_instance
    have hg : IsIso (F.map g) := by unfold g; rw [mapRight]; infer_instance
    have := epiLift q f
    have := monoLift s g
    have := strongEpi_of_epi f
    refine ⟨image.isoStrongEpiMono f g ?_⟩
    apply (a.homEquiv M (R.obj M)).injective
    unfold cmp f g
    rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mapRight, Iso.inv_hom_id_assoc]

omit [F.PreservesEpimorphisms] in
lemma simpleOfRestriction (q : NoQuot F K) (s : NoSub F K) [Simple (F.obj K)] :
    Simple K where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro h hf
      have := F.map_isIso f
      exact (Simple.mono_isIso_iff_nonzero (F.map f)).mp this (by rw [hf, F.map_zero])
    · intro h
      have := isIso_of_mono_of_ne_zero (show F.map f ≠ 0 from fun e => h (s f e))
      have := epiLift q f
      exact isIso_of_mono_of_epi f

omit [F.PreservesEpimorphisms] in
lemma simpleMiddle (M : A) [Simple M] : Simple (middle a b M) :=
  have := Simple.of_iso (restrictMiddle a b M)
  simpleOfRestriction (middleQ a b M) (middleS a b M)

include a in
omit [F.PreservesMonomorphisms] in
lemma simpleRestriction [Simple K] (h : ¬ IsZero (F.obj K)) : Simple (F.obj K) where
  mono_isIso_iff_nonzero {N} f _ := by
    constructor
    · exact fun _ hf => h (IsZero.of_epi_eq_zero f hf)
    · intro hf
      let g := (a.homEquiv N K).symm f
      have e : a.unit.app N ≫ F.map g = f := (a.homEquiv N K).apply_symm_apply f
      have : g ≠ 0 := fun hg => hf (by rw [← e, hg, F.map_zero, comp_zero])
      have := epi_of_ne_zero_to_simple this
      have : Epi f := by rw [← e]; infer_instance
      exact isIso_of_mono_of_epi f

lemma simpleOpen [Simple K] (h : ¬ IsZero (F.obj K)) :
    Simple (F.obj K) ∧ Nonempty (K ≅ middle a b (F.obj K)) := by
  refine ⟨simpleRestriction a h, (middleIff a b _).mpr ⟨⟨Iso.refl _⟩, ?_, ?_⟩⟩
  · intro Z f hf
    by_contra ne
    have := mono_of_ne_zero_from_simple ne
    exact h (IsZero.of_mono_eq_zero (F.map f) hf)
  · intro Z f hf
    by_contra ne
    have := epi_of_ne_zero_to_simple ne
    exact h (IsZero.of_epi_eq_zero (F.map f) hf)
end Images

variable {U X Z : Type*} [Category* U] [Category* X] [Category* Z]
  [Preadditive U] [Preadditive X] [Preadditive Z]
  [HasZeroObject U] [HasZeroObject X] [HasZeroObject Z]
  [HasShift U ℤ] [HasShift X ℤ] [HasShift Z ℤ]
  [∀ n : ℤ, (shiftFunctor U n).Additive] [∀ n : ℤ, (shiftFunctor X n).Additive]
  [∀ n : ℤ, (shiftFunctor Z n).Additive]
  [Pretriangulated U] [Pretriangulated X] [Pretriangulated Z]
  [IsTriangulated U] [IsTriangulated X] [IsTriangulated Z]
  (r : Recollement U X Z) (u : TStructure U) (z : TStructure Z)
  [r.jStar.CommShift ℤ] [r.jStar.IsTriangulated] [r.iStar.CommShift ℤ]
  [r.iStar.IsTriangulated] [r.iBang.CommShift ℤ] [r.iBang.IsTriangulated]
  [r.iPush.CommShift ℤ] [r.iPush.IsTriangulated]


lemma jiHeart (B : H z) : IsZero ((J r u z).obj ((I r u z).obj B)) := by
  rw [IsZero.iff_id_eq_zero]
  exact u.heart.ι.map_injective ((IsZero.iff_id_eq_zero _).mp (r.ji B.obj))

lemma noQuot_iff [r.jBang.CommShift ℤ] [r.jBang.IsTriangulated] (K : H (glue r u z)) : NoQuot (J r u z) K ↔ z.IsLE (r.iStar.obj K.obj) (-1) := by
  constructor
  · intro q
    let a := adjL (glue r u z) z r.il
    let B := leftObj (glue r u z) z r.iStar K
    have e : a.unit.app K = 0 := q _ ((jiHeart r u z B).eq_of_tgt _ _)
    have h : IsZero B := by
      rw [IsZero.iff_id_eq_zero]
      apply (a.homEquiv K B).injective
      change a.unit.app K ≫ (I r u z).map (𝟙 B) = a.unit.app K ≫ (I r u z).map (0 : B ⟶ B)
      rw [e, zero_comp, zero_comp]
    exact (z.isLE_iff_isZero_truncGE_obj (-1) 0 (by lia) _).mpr (z.heart.ι.map_isZero h)
  · intro h Y f hf
    have e : r.jStar.map f.hom = 0 := congrArg (fun g => u.heart.ι.map g) hf
    have v : r.jl.counit.app K.obj ≫ f.hom = 0 := by
      exact (r.jl.counit.naturality f.hom).symm.trans (by
        change r.jBang.map (r.jStar.map f.hom) ≫ _ = 0
        rw [e, r.jBang.map_zero, zero_comp])
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (r.left K.obj) f.hom v
    have l := r.iBang.isGE_obj (glue r u z) z Y.obj 0
    have eg : g = 0 := by
      apply (r.ir.homEquiv (r.iStar.obj K.obj) Y.obj).injective
      exact (z.zero _ (-1) 0).trans (z.zero _ (-1) 0).symm
    apply ((glue r u z)).heart.ι.map_injective
    exact hg.trans (by rw [eg, comp_zero]; rfl)

lemma noSub_iff [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated] (K : H (glue r u z)) : NoSub (J r u z) K ↔ z.IsGE (r.iBang.obj K.obj) 1 := by
  constructor
  · intro s
    let a := adjR (glue r u z) z r.ir
    let B := rightObj (glue r u z) z r.iBang K
    have e : a.counit.app K = 0 := s _ ((jiHeart r u z B).eq_of_src _ _)
    have h : IsZero B := by
      rw [IsZero.iff_id_eq_zero]
      apply (a.homEquiv B K).symm.injective
      change (I r u z).map (𝟙 B) ≫ a.counit.app K = (I r u z).map (0 : B ⟶ B) ≫ a.counit.app K
      erw [e, comp_zero, comp_zero]
    exact (z.isGE_iff_isZero_truncLE_obj 0 1 rfl _).mpr (z.heart.ι.map_isZero h)
  · intro h Y f hf
    have e : r.jStar.map f.hom = 0 := congrArg (fun g => u.heart.ι.map g) hf
    have v : f.hom ≫ r.jr.unit.app K.obj = 0 := by
      exact (r.jr.unit.naturality f.hom).trans (by
        change _ ≫ r.jPush.map (r.jStar.map f.hom) = 0
        rw [e, r.jPush.map_zero, comp_zero])
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (r.right K.obj) f.hom v
    have l := r.iStar.isLE_obj (glue r u z) z Y.obj 0
    have eg : g = 0 := by
      apply (r.il.homEquiv Y.obj (r.iBang.obj K.obj)).symm.injective
      exact (z.zero _ 0 1).trans (z.zero _ 0 1).symm
    apply ((glue r u z)).heart.ι.map_injective
    exact hg.trans (by rw [eg, zero_comp]; rfl)

variable [r.jBang.CommShift ℤ] [r.jBang.IsTriangulated] [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated]

/-- BBD intermediate extension in the canonical abelian heart. -/
def IC (M : H u) : H (glue r u z) := middle (jl r u z) (jr r u z) M

def restrictIC (M : H u) : (J r u z).obj (IC r u z M) ≅ M :=
  restrictMiddle (jl r u z) (jr r u z) M

omit [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated] in
theorem bangHeartBoundary (M : H u) :
    z.IsLE (r.iStar.obj ((pLeft u (glue r u z) r.jl).obj M).obj) (-1) := by
  apply (noQuot_iff r u z _).mp
  intro Y f hf
  apply ((jl r u z).homEquiv M Y).injective
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, hf, Functor.map_zero]

theorem ic_iff (K : H (glue r u z)) (M : H u) : Nonempty (K ≅ IC r u z M) ↔
    Nonempty ((J r u z).obj K ≅ M) ∧ z.IsLE (r.iStar.obj K.obj) (-1) ∧
      z.IsGE (r.iBang.obj K.obj) 1 := by
  rw [← noQuot_iff r u z, ← noSub_iff r u z]
  exact middleIff (jl r u z) (jr r u z) M

omit [r.iPush.CommShift ℤ] [r.iPush.IsTriangulated] in
theorem simpleIC (M : H u) [Simple M] : Simple (IC r u z M) :=
  simpleMiddle (jl r u z) (jr r u z) M

omit [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated] in
lemma closedSupport (K : H (glue r u z)) (h : IsZero ((J r u z).obj K)) :
    ∃ B : H z, Nonempty (K ≅ (I r u z).obj B) := by
  have h' : IsZero (r.jStar.obj K.obj) := u.heart.ι.map_isZero h
  have : IsIso (r.il.unit.app K.obj) :=
    (Triangle.isZero₁_iff_isIso₂ _ (r.left K.obj)).mp (r.jBang.map_isZero h')
  let e := asIso (r.il.unit.app K.obj)
  have l := r.iBang.isGE_obj (glue r u z) z K.obj 0
  have hg : z.IsGE (r.iStar.obj K.obj) 0 :=
    geIso z (r.iBang.mapIso e ≪≫ r.iRight.app _) l
  let B : H z := ⟨r.iStar.obj K.obj, (z.mem_heart_iff _).mpr
    ⟨r.iStar.isLE_obj (glue r u z) z K.obj 0, hg⟩⟩
  exact ⟨B, ⟨((glue r u z)).heart.isoMk e⟩⟩

theorem simpleDichotomy (K : H (glue r u z)) [Simple K] :
    (∃ B : H z, Simple B ∧ Nonempty (K ≅ (I r u z).obj B)) ∨
    (∃ A : H u, Simple A ∧ Nonempty (K ≅ IC r u z A)) := by
  by_cases h : IsZero ((J r u z).obj K)
  · obtain ⟨B, ⟨e⟩⟩ := closedSupport r u z K h
    have := Simple.of_iso e.symm
    exact .inl ⟨B, (I r u z).simple_of_simple_obj B, ⟨e⟩⟩
  · exact .inr ⟨_, simpleOpen (jl r u z) (jr r u z) h⟩

omit [Preadditive U] [HasShift U ℤ] [HasZeroObject U] [∀ n : ℤ, (shiftFunctor U n).Additive] [Pretriangulated U]
  [IsTriangulated Z] [IsTriangulated U] [r.jStar.CommShift ℤ] [r.jStar.IsTriangulated]
  [r.iStar.CommShift ℤ] [r.iStar.IsTriangulated] [r.iBang.CommShift ℤ] [r.iBang.IsTriangulated]
  [r.iPush.CommShift ℤ] [r.iPush.IsTriangulated] [r.jBang.CommShift ℤ] [r.jBang.IsTriangulated]
  [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated] in
/-- The star bound for lower shriek holds in all degrees. -/
theorem bangBoundary (L : U) (n : ℤ) : z.IsLE (r.iStar.obj (r.jBang.obj L)) n :=
  z.isLE_of_isZero (r.ij L) n

omit [r.iPush.CommShift ℤ] [r.iPush.IsTriangulated] [r.jBang.CommShift ℤ]
  [r.jBang.IsTriangulated] [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated]
  [IsTriangulated Z] [IsTriangulated U] [r.jStar.CommShift ℤ] [r.jStar.IsTriangulated] in
/-- With the curve bounds, both swapped conditions imply the correct ones. -/
theorem swappedOrthogonal
    (up : ∀ L, u.IsLE L 0 → z.IsLE (r.iStar.obj (r.jPush.obj L)) 0)
    (lo : ∀ L, u.IsGE L 1 → z.IsGE (r.iBang.obj (r.jBang.obj L)) 1)
    {A B : X} (f : A ⟶ B)
    (ha : u.IsLE (r.jStar.obj A) 0 ∧ z.IsLE (r.iBang.obj A) 0)
    (hb : u.IsGE (r.jStar.obj B) 1 ∧ z.IsGE (r.iStar.obj B) 1) : f = 0 :=
  orth r u z f ⟨ha.1, z.isLE₂ _ (r.iStar.map_distinguished _ (r.right A)) 0
    (leIso z (r.iLeft.app _).symm ha.2) (up _ ha.1)⟩
    ⟨hb.1, z.isGE₂ _ (r.iBang.map_distinguished _ (r.left B)) 1
      (lo _ hb.1) (geIso z (r.iRight.app _).symm hb.2)⟩

/-- The three tests imply membership in the heart as well as uniqueness there. -/
theorem recognize (K : X) (M : H u) (e : r.jStar.obj K ≅ M.obj)
    (l : z.IsLE (r.iStar.obj K) (-1)) (h : z.IsGE (r.iBang.obj K) 1) :
    Nonempty (K ≅ (IC r u z M).obj) := by
  let A : H (glue r u z) := ⟨K, ⟨⟨leIso u e.symm (heartLE u M), z.isLE_of_le _ (-1) 0⟩,
    ⟨geIso u e.symm (heartGE u M), z.isGE_of_ge _ 0 1⟩⟩⟩
  obtain ⟨f⟩ := (ic_iff r u z A M).mpr ⟨⟨u.heart.isoMk e⟩, l, h⟩
  exact ⟨((glue r u z)).heart.ι.mapIso f⟩

end LFInfra.StratifiedSixFunctors.PerverseIC

import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw
import Lib.General.Geometry.EffectiveProjectiveTwist

/-! # Affine coordinates of a finite projective embedding
The coordinates on a chart are actual sections on the defining opens of the embedding.
Their invertibility loci and change of denominator describe the double intersections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New.CubePerf New.PointFn

namespace New.WeakNeron.TorsionPolarization

variable {X : Scheme.{0}} {ι R : Type} [CommRing R] {L : LineBundle X ι}

/-- The dehomogenized coordinate `X_j / X_i` as a section of the entire chart `i`. -/
def projectiveRatio (hL : L.IsLinearSystem) (i j : ι) : Γ(X, L.opens i) :=
  (hL.isRegularOn_transition i j).exists_ofSection.choose

theorem ofSection_projectiveRatio (hL : L.IsLinearSystem) (i j : ι) {A : CommRingCat}
    {t : Spec A ⟶ X} (ht : LandsIn t (L.opens i)) :
    ofSection (projectiveRatio hL i j) A t = L.transition i j A t :=
  (hL.isRegularOn_transition i j).exists_ofSection.choose_spec _ _ ht

theorem projectiveRatio_self (hL : L.IsLinearSystem) (i : ι) : projectiveRatio hL i i = 1 := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  rw [ofSection_projectiveRatio hL i i ht, L.transition_self _ _ _ ht, ofSection_eq ht, map_one]

/-- Passing to the overlap with chart `j` is precisely inversion of `X_j / X_i`. -/
theorem basicOpen_projectiveRatio (hL : L.IsLinearSystem) (i j : ι) :
    X.basicOpen (projectiveRatio hL i j) = L.opens i ⊓ L.opens j := by
  ext x
  by_cases hi : x ∈ L.opens i
  · have ht := landsIn_fromSpecStalk hi
    have h := (landsIn_basicOpen ht (projectiveRatio hL i j)).trans
      ((ofSection_projectiveRatio hL i j ht) ▸ (hL.isHomogeneousCoords_transition ht).landsIn_iff_isUnit j).symm
    simpa [landsIn_iff_mem, hi] using h
  · exact iff_of_false (fun hx ↦ hi (X.basicOpen_le _ hx)) (fun hx ↦ hi hx.1)

theorem rs_projectiveRatio (hL : L.IsLinearSystem) (i j : ι) :
    rs X inf_le_left (projectiveRatio hL i j) = (transUnit L i j).val := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  rw [rs, ofSection_map _ _ ht, ofSection_transUnit L i j ht]
  exact ofSection_projectiveRatio hL i j (landsIn_inf.1 ht).1

/-- Change of denominator on a double overlap, without restricting to the third chart. -/
theorem projectiveRatio_mul (hL : L.IsLinearSystem) (i j l : ι) :
    rs X (inf_le_left : L.opens i ⊓ L.opens j ≤ _) (projectiveRatio hL i j) *
        rs X inf_le_right (projectiveRatio hL j l) = rs X inf_le_left (projectiveRatio hL i l) := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  obtain ⟨hi,hj⟩ := landsIn_inf.1 ht
  simp only [map_mul, Pi.mul_apply, rs, ofSection_map _ _ ht,
    ofSection_projectiveRatio hL _ _ hi, ofSection_projectiveRatio hL _ _ hj]
  exact ((hL.isSection l).2 i j A t hi hj).symm

/-- Scalar sections evaluate by the structure morphism at each point of their domain. -/
theorem ofSection_cst {s : X ⟶ Spec (.of R)} {U : X.Opens} {A : CommRingCat} {t : Spec A ⟶ X}
    (ht : LandsIn t U) (r : R) :
    ofSection (cst s U r) A t = (Spec.preimage (t ≫ s)).hom r := by
  change ofSection (rs X le_top (s.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) A t = _
  rw [rs, ofSection_map _ _ ht, ofSection_appTop, ← Spec.map_preimage (t ≫ s),
    ofSection_ΓSpecIso_inv, Spec.map_preimage]

/-- On every projective chart the polynomial evaluation for the actual scalar map `cst`
and the dehomogenized coordinate sections is onto. -/
theorem projectiveRatio_eval₂_surjective [Finite ι] {s : X ⟶ Spec (.of R)} (h : L.IsProjEmbedding s)
    (i : ι) : Function.Surjective
      (MvPolynomial.eval₂Hom (cst s (L.opens i)) (projectiveRatio h.isLinearSystem i)) := by
  obtain ⟨_,φ,surj,_,ev⟩ := h.exists_affine_chart i
  suffices MvPolynomial.eval₂Hom (cst s (L.opens i)) (projectiveRatio h.isLinearSystem i) = φ by
    rwa [this]
  apply MvPolynomial.ringHom_ext
  · intro r
    refine eq_of_ofSection_eq fun A t ht ↦ ?_
    rw [MvPolynomial.eval₂Hom_C, ofSection_cst ht, ev ht, MvPolynomial.eval₂Hom_C]
  · intro j
    refine eq_of_ofSection_eq fun A t ht ↦ ?_
    rw [MvPolynomial.eval₂Hom_X', ofSection_projectiveRatio _ _ _ ht, ev ht, MvPolynomial.eval₂Hom_X']

/-- The chart intersection has the localization algebra given by actual restriction. -/
theorem projectiveRatio_isLocalization [Finite ι] {s : X ⟶ Spec (.of R)} (h : L.IsProjEmbedding s)
    (i j : ι) : letI := (rs X (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i)).toAlgebra
    IsLocalization.Away (projectiveRatio h.isLinearSystem i j) Γ(X, L.opens i ⊓ L.opens j) := by
  obtain ⟨hU, _⟩ := h.exists_affine_chart i
  exact hU.isLocalization_of_eq_basicOpen _ _ (basicOpen_projectiveRatio h.isLinearSystem i j).symm

/-- Inverting the product of the ratios from chart `i` cuts out its intersection
with every chart indexed by `I`, including the empty family. -/
theorem basicOpen_prod_projectiveRatio (hL : L.IsLinearSystem) (i : ι) (I : Finset ι) :
    X.basicOpen (∏ j ∈ I, projectiveRatio hL i j) = L.opens i ⊓ I.inf L.opens := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, Finset.inf_insert, X.basicOpen_mul, basicOpen_projectiveRatio, ih]
    simp [inf_assoc, inf_left_comm]

/-- Every nonempty Čech intersection is a principal localization of any of its charts,
for the genuine section rings and restriction maps. -/
theorem projectiveRatio_isLocalization_finset [Finite ι] {s : X ⟶ Spec (.of R)}
    (h : L.IsProjEmbedding s) (I : Finset ι) {i : ι} (hi : i ∈ I) :
    letI := (rs X (I.inf_le hi : I.inf L.opens ≤ L.opens i)).toAlgebra
    IsLocalization.Away (∏ j ∈ I, projectiveRatio h.isLinearSystem i j) Γ(X, I.inf L.opens) := by
  obtain ⟨hU, _⟩ := h.exists_affine_chart i
  apply hU.isLocalization_of_eq_basicOpen
  rw [basicOpen_prod_projectiveRatio, inf_eq_right.mpr (I.inf_le hi)]

/-- Use the given trivializing opens also for the tensor power. -/
private def chartPower (L : LineBundle X ι) (m : ℕ) : LineBundle X ι where
  opens := L.opens
  transition i j A x := (L.transition i j A x)^m
  cover := L.cover
  regular i j A B φ t ht := by
    change (L.transition i j B (Spec.map φ ≫ t))^m = φ ((L.transition i j A t)^m)
    rw [L.regular i j φ t ht, map_pow]
  transition_self i A t ht := by rw [L.transition_self _ _ _ ht, one_pow]
  transition_trans i j k A t hi hj hk := by rw [← mul_pow, L.transition_trans _ _ _ _ _ hi hj hk]

private theorem chartPower_picClass (L : LineBundle X ι) (m : ℕ) :
    (chartPower L m).picClass = m • L.picClass := by
  rw [← LineBundle.picClass_pow]
  symm
  apply LineBundle.picClass_eq_of_le (fun (i : ι) (_ : Fin m) ↦ i)
  · intro i
    exact le_iInf fun _ ↦ le_rfl
  · intro i j A t _
    simp only [chartPower, Variety.pow_transition_apply, Fin.prod_const]

open Variety in
/-- If a finite linear system has affine coordinate charts, a regular function
on one of them, multiplied by a sufficiently high power of its coordinate,
extends to a global section. All larger exponents work as well. -/
private theorem extendOnAffineChart [IsIntegral X] [Finite ι] [X.Over (Spec (.of R))]
    (L : LineBundle X ι) (lin : L.IsLinearSystem) (aff : ∀ i, IsAffineOpen (L.opens i))
    (j : ι) (hj : (L.opens j : Set X).Nonempty) (s : Γ(X,L.opens j)) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ u : (chartPower L m).H0 R, ∀ (B : CommRingCat) (y : Spec B ⟶ X),
      LandsIn y (L.opens j) → u.val j B y = ofSection s B y := by
  classical
  let := Fintype.ofFinite ι
  let q (i : ι) := projectiveRatio lin i j
  have clear (i : ι) : ∃ (n : ℕ) (z : Γ(X,L.opens i)),
      rs X (inf_le_left : L.opens i ⊓ L.opens j ≤ _) z =
        rs X inf_le_right s * (rs X inf_le_left (q i))^n := by
    let := (rs X (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i)).toAlgebra
    have : IsLocalization.Away (q i) Γ(X,L.opens i ⊓ L.opens j) :=
      (aff i).isLocalization_of_eq_basicOpen _ _ (basicOpen_projectiveRatio lin i j).symm
    obtain ⟨n,z,h⟩ := IsLocalization.Away.surj (q i) (rs X (inf_le_right : L.opens i ⊓ L.opens j ≤ _) s)
    exact ⟨n,z,h.symm⟩
  choose n z hz using clear
  refine ⟨Finset.univ.sup n, fun m hm ↦ ?_⟩
  let c (i) := z i * (q i)^(m-n i)
  have val (i) (B : CommRingCat) (t : Spec B ⟶ X) (hit : LandsIn t (L.opens i ⊓ L.opens j)) :
      ofSection (c i) B t = ofSection s B t * (L.transition i j B t)^m := by
    have hi := (landsIn_inf.mp hit).1
    have l := congrArg (fun y ↦ ofSection y B t) (hz i)
    simp only [rs, ofSection_map _ _ hit, map_mul, ofSection_eq hit, map_pow] at l
    have l' : ofSection (z i) B t = ofSection s B t * (ofSection (q i) B t)^(n i) := by
      simpa only [← ofSection_eq hit, ofSection_map _ _ hit] using l
    change ofSection (z i * (q i)^(m-n i)) B t = _
    rw [ofSection_eq hi, map_mul, map_pow, ← ofSection_eq hi, ← ofSection_eq hi, l', mul_assoc, ← pow_add,
      Nat.add_sub_of_le ((Finset.le_sup (f := n) (Finset.mem_univ i)).trans hm), ofSection_projectiveRatio lin i j hi]
  let u (i) := ofSection (c i)
  have sec : (chartPower L m).IsSection u := by
    refine ⟨fun _ ↦ isRegularOn_ofSection _, fun i l B t hi hl ↦ ?_⟩
    let W := L.opens i ⊓ L.opens l
    have hr : ((chartPower L m).transition i l * u l).IsRegularOn W :=
      (((chartPower L m).regular i l).mul (isRegularOn_ofSection (c l))).mono (le_inf le_rfl inf_le_right)
    apply Variety.eq_of_agree_at_generic ((isRegularOn_ofSection (c i)).mono inf_le_left) hr _ (landsIn_inf.mpr ⟨hi,hl⟩)
    intro ht
    let g := X.fromSpecStalk (genericPoint X)
    have gj : LandsIn g (L.opens j) := landsIn_fromSpecStalk
      (((genericPoint_spec X).mem_open_set_iff (L.opens j).isOpen).mpr (by simpa using hj))
    obtain ⟨gi,gl⟩ := landsIn_inf.mp ht
    change ofSection (c i) _ g = (L.transition i l _ g)^m * ofSection (c l) _ g
    rw [val _ _ _ (landsIn_inf.mpr ⟨gi,gj⟩), val _ _ _ (landsIn_inf.mpr ⟨gl,gj⟩),
      ← L.transition_trans i l j _ g gi gl gj, mul_pow]
    ring
  refine ⟨⟨u,sec,fun _ _ _ h ↦ ofSection_eq_zero h _⟩, fun B y hit ↦ ?_⟩
  change ofSection (c j) B y = _
  rw [val j B y (landsIn_inf.mpr ⟨hit,hit⟩), L.transition_self _ _ _ hit, one_pow, mul_one]

private theorem affine_separating_functions (s : X ⟶ Spec (.of R)) [LocallyOfFiniteType s]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ T : Finset Γ(X,U), ∀ (C : CommRingCat) (x y : Spec C ⟶ X),
      LandsIn x U → LandsIn y U → x ≫ s = y ≫ s →
      (∀ a ∈ T, ofSection a C x = ofSection a C y) → x = y := by
  let := (cst s U).toAlgebra
  have finite : (cst s U).FiniteType := (s.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
    (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
  obtain ⟨T, gen⟩ := (show Algebra.FiniteType R Γ(X,U) from finite).1
  refine ⟨T, fun C x y hx hy base eqn ↦ point_eq_of_ofSection_eq hU hx hy fun a ↦ ?_⟩
  rw [ofSection_eq hx, ofSection_eq hy]
  have mem : a ∈ Algebra.adjoin R (T : Set Γ(X,U)) := gen ▸ trivial
  induction mem using Algebra.adjoin_induction with
  | mem a ha => simpa only [← ofSection_eq hx, ← ofSection_eq hy] using eqn a ha
  | algebraMap r =>
    change (evalSection x hx) (cst s U r) = (evalSection y hy) (cst s U r)
    rw [← ofSection_eq hx, ← ofSection_eq hy, ofSection_cst hx, ofSection_cst hy, base]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

/-- A proper integral scheme over an affine base, covered by affine coordinate
charts of one finite linear system, is embedded by every sufficiently large
power of that system. On chart i add the homogenizations of finitely many
algebra generators, alongside the powers of the original coordinates. -/
theorem exists_projective_powers_of_affine_system [Finite ι]
    (Y : Over (Spec (.of R))) [IsProper Y.hom] (L : LineBundle Y.left ι)
    (lin : L.IsLinearSystem) (aff : ∀ i, IsAffineOpen (L.opens i)) [IsIntegral Y.left] :
    ∃ n : ℕ, ∀ m ≥ n, ∃ (T : Type) (_ : Finite T) (H : LineBundle Y.left T),
      H.picClass = m • L.picClass ∧ H.IsProjEmbedding Y.hom := by
  classical
  choose gen separate using fun i ↦ affine_separating_functions Y.hom (L.opens i) (aff i)
  let J := {i : ι // (L.opens i : Set Y.left).Nonempty}
  let E := (j : J) × ↥(gen j.val)
  let : Fintype E := Fintype.ofFinite E
  choose n lift using fun e : E ↦ extendOnAffineChart (R := R) L lin aff e.1.val e.1.property e.2.val
  refine ⟨1 + Finset.univ.sup n, fun m hm ↦ ?_⟩
  have hm' : m ≠ 0 := by omega
  let D := chartPower L m
  choose u hu using fun e : E ↦ lift e m (by have := Finset.le_sup (f := n) (Finset.mem_univ e); omega)
  let T := ι ⊕ E
  let v : T → ι → PointFn Y.left := Sum.elim (fun j i C z ↦ (L.transition i j C z)^m) (fun e ↦ (u e).val)
  have sec (a : T) : D.IsSection (v a) := by
    cases a with
    | inl a =>
      refine ⟨fun i B C φ t ht ↦ ?_, fun i j C t hi hj ↦ ?_⟩
      · change (L.transition i a C (Spec.map φ ≫ t))^m = φ ((L.transition i a B t)^m)
        rw [lin.isRegularOn_transition _ _ φ t ht, map_pow]
      · change (L.transition i a C t)^m = (L.transition i j C t)^m * (L.transition j a C t)^m
        have h : L.transition i a C t = L.transition i j C t * L.transition j a C t :=
          (lin.isSection a).2 i j C t hi hj
        rw [h, mul_pow]
    | inr a => exact (u a).prop.1
  obtain ⟨g, cls, read⟩ := D.exists_picClass_eq_pull_hyperplane (𝟙 Y.left) sec (by
    intro i K _ z hz
    exact ⟨Sum.inl i, by change (L.transition i i _ (z ≫ 𝟙 _))^m ≠ 0; rw [L.transition_self _ _ _ hz, one_pow]; exact one_ne_zero⟩)
  let f := Limits.prod.lift g Y.hom
  let H := (ProjSpace.hyperplaneBundle T).pull g
  have read' (i : ι) (C : CommRingCat) (z : Spec C ⟶ Y.left) (hz : LandsIn z (L.opens i)) :
      H.IsHomogeneousCoords z (fun j ↦ v j i C z) := by
    have hD : LandsIn z (D.opens i) := hz
    simpa using read i C z (by simpa using hD)
  have one (i : ι) (C : CommRingCat) (z : Spec C ⟶ Y.left) (hz : LandsIn z (L.opens i)) :
      v (Sum.inl i) i C z = 1 := by change (L.transition i i C z)^m = 1; rw [L.transition_self _ _ _ hz, one_pow]
  have mono : Mono f := by
    constructor
    intro Z a b h
    have eqG : a ≫ g = b ≫ g := by simpa [f, Category.assoc] using congrArg (· ≫ Limits.prod.fst) h
    have eqB : a ≫ Y.hom = b ≫ Y.hom := by simpa [f, Category.assoc] using congrArg (· ≫ Limits.prod.snd) h
    apply hom_ext_of_isOpenCover (isOpenCover_inf (L.pull a).isOpenCover (L.pull b).isOpenCover)
    rintro ⟨i,l⟩ C t hit
    let x := t ≫ a
    let y := t ≫ b
    obtain ⟨xa,yb⟩ := landsIn_inf.mp hit
    have hx : LandsIn x (L.opens i) := landsIn_preimage.mp xa
    have hl : LandsIn y (L.opens l) := landsIn_preimage.mp yb
    have eq : x ≫ g = y ≫ g := by simp [x,y,Category.assoc,eqG]
    have hb : x ≫ Y.hom = y ≫ Y.hom := by simp [x,y,Category.assoc,eqB]
    have inX : LandsIn x (H.opens (Sum.inl i)) := ((read' i C x hx).landsIn_iff_isUnit _).mpr
      (by rw [one i C x hx]; exact isUnit_one)
    have inY : LandsIn y (H.opens (Sum.inl i)) := landsIn_preimage.mpr (eq ▸ landsIn_preimage.mp inX)
    have ui : IsUnit ((L.transition l i C y)^m) := ((read' l C y hl).landsIn_iff_isUnit _).mp inY
    have hy := ((lin.isHomogeneousCoords_transition hl).landsIn_iff_isUnit i).mpr ((isUnit_pow_iff hm').mp ui)
    apply separate i C x y hx hy hb
    intro z hz
    by_cases empty : IsEmpty (Spec C)
    · have : Subsingleton C := (PrimeSpectrum.isEmpty_iff_subsingleton (R := C)).mp empty
      exact Subsingleton.elim ..
    obtain ⟨o⟩ := not_isEmpty_iff.mp empty
    let e : E := ⟨⟨i, ⟨x o,hx (Set.mem_univ o)⟩⟩,z,hz⟩
    have readCoord (w : Spec C ⟶ Y.left) (hw : LandsIn w (L.opens i)) :
        (ProjSpace.hyperplaneBundle T).transition (Sum.inl i) (Sum.inr e) C (w ≫ g) = ofSection z C w := by
      have hu₀ : IsUnit (v (Sum.inl i) i C w) := (one i C w hw).symm ▸ isUnit_one
      have value := (read' i C w hw).transition_eq_mul_inverse (k := Sum.inr e) hu₀
      change H.transition _ _ C w = _ at value
      calc
        _ = (u e).val i C w := by simpa [H, one i C w hw, v] using value
        _ = _ := hu e C w hw
    exact (readCoord x hx).symm.trans (eq ▸ readCoord y hy)
  have sndProper : IsProper (Limits.prod.snd : ProjSpace T ⨯ Spec (.of R) ⟶ _) :=
    isProjEmbedding_projSpace.isProper
  have : IsProper (f ≫ Limits.prod.snd) := by simpa [f] using (inferInstance : IsProper Y.hom)
  have : IsClosedImmersion f := (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨IsProper.of_comp f Limits.prod.snd,mono⟩
  have pr := isProjEmbedding_projSpace.comp f
  refine ⟨T,inferInstance,H,cls.symm.trans (chartPower_picClass L m),?_⟩
  simpa only [← LineBundle.pull_comp, f, Limits.prod.lift_fst, Limits.prod.lift_snd] using pr

end New.WeakNeron.TorsionPolarization

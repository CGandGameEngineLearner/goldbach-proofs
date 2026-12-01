import Lib.Shimura.OrbitLineDescent
import New.Derivatives.Sharpness.PhysicalLevelJetImage
import New.Derivatives.Sharpness.ProjectiveSectionJets

/-!
# The descended level line at an étale split quotient

The wild part of the power determines a line on the quotient. Its residual
power pulls back to the special fibre of the integral level line. The same
kernel translations act on sections of this integral line after reduction.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Over Variety
open scoped MonoidalCategory
open IsLocalRing (ResidueField residue)

/-- The integral level line and its tensor-power descent through a special-fibre
quotient, together with the action on its actual reduced sections. -/
structure DescendedLevelLine (R P : Type) [CommRing R] [IsLocalRing R] [CommGroup P] (n : ℕ) where
  A : Over (Spec (CommRingCat.of R))
  fiber : Over (Spec (CommRingCat.of (ResidueField R)))
  Q : Over (Spec (CommRingCat.of (ResidueField R)))
  inclusion : fiber.left ⟶ A.left
  cart : IsPullback inclusion fiber.hom A.hom (specMap (residue R))
  q : fiber ⟶ Q
  I : Type
  J : Type
  L : LineBundle A.left I
  M : LineBundle Q.left J
  descent : (L.pull inclusion).picClass = ((M.pow n).pull q.left).picClass
  fiberAdd : AddObj fiber
  constants : HasConstFunctions fiber.hom
  deck : P → (fiber ⟶ fiber)
  deck_one : deck 1 = 𝟙 fiber
  deck_mul : ∀ a b, deck (a*b) = deck a ≫ deck b
  overQuotient : ∀ a, deck a ≫ q = q
  action : P →* Module.End (ResidueField R) ((L.pull inclusion).H0 (ResidueField R))
  lift : ∀ a, IsSectionLift (L.pull inclusion) (L.pull inclusion) (deck a).left (action a)

/-- Descent compares the actual reduced sections to pullback from the quotient
equivariantly. Pullback of sections downstairs is faithful and its image lies
in the fixed space of the marked deck action. -/
def DescendedLevelLine.HasEquivariantSectionDescent {R P : Type} [CommRing R] [IsLocalRing R]
    [CommGroup P] {n : ℕ} (S : DescendedLevelLine R P n) : Prop :=
  let κ := ResidueField R
  let L := S.L.pull S.inclusion
  let N := S.M.pow n
  ∃ E : (N.pull S.q.left).H0 κ ≃ₗ[κ] L.H0 κ,
    IsSectionLift L (N.pull S.q.left) (𝟙 S.fiber.left) E ∧
    (∀ h s, E (quotientDeck N S.q (S.deck h) (S.overQuotient h) s) = S.action h (E s)) ∧
    ∃ F : N.H0 κ →ₗ[κ] L.H0 κ, IsSectionLift L N S.q.left F ∧ Function.Injective F ∧
      ∀ v, v ∈ LinearMap.range F ↔ ∀ h, S.action h v = v

/-- If integral weights are permuted through a unit reindexing of the wild
deck group, every linear combination of their orbit sums descends uniquely
through one and the same geometric pullback of sections. -/
theorem DescendedLevelLine.orbitSumSpan_sectionDescent
    {R W : Type} [CommRing R] [IsLocalRing R] [CommRing W] [Fintype W] {n : ℕ}
    (S : DescendedLevelLine R (Multiplicative W) n) (hD : S.HasEquivariantSectionDescent)
    (ν : Wˣ) {T : Type*} {B : Type*}
    (bw : (Multiplicative W × T) × B → (S.L.pull S.inclusion).H0 (ResidueField R))
    (perm : ∀ (h a : Multiplicative W) (x : T) (z : B),
      S.action (Multiplicative.ofAdd ((ν : W) * h.toAdd)) (bw ((a, x), z)) = bw ((h * a, x), z)) :
    let κ := ResidueField R
    let V := Submodule.span κ (Set.range (fun i : T × B ↦ ∑ a : Multiplicative W, bw ((a, i.1), i.2)))
    ∃ F : (S.M.pow n).H0 κ →ₗ[κ] (S.L.pull S.inclusion).H0 κ,
      IsSectionLift (S.L.pull S.inclusion) (S.M.pow n) S.q.left F ∧ Function.Injective F ∧
      (∀ v, v ∈ LinearMap.range F ↔ ∀ h, S.action h v = v) ∧
      V ≤ LinearMap.range F ∧ ∀ v ∈ V, ∃! w, F w = v := by
  intro κ V
  obtain ⟨_, _, _, F, lift, inj, fixed⟩ := hD
  have onto (g : Multiplicative W) : ∃ h : Multiplicative W,
      Multiplicative.ofAdd ((ν : W) * h.toAdd) = g := by
    refine ⟨Multiplicative.ofAdd ((↑ν⁻¹ : W) * g.toAdd), Multiplicative.toAdd.injective ?_⟩
    change (ν : W) * ((↑ν⁻¹ : W) * g.toAdd) = g.toAdd
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have span : V ≤ LinearMap.range F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, z⟩, rfl⟩
    apply (fixed _).mpr
    intro g
    obtain ⟨h, rfl⟩ := onto g
    rw [map_sum]
    simp_rw [perm]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
  refine ⟨F, lift, inj, fixed, span, fun v hv ↦ ?_⟩
  obtain ⟨w, hw⟩ := span hv
  exact ⟨w, hw, fun w' hw' ↦ inj (hw'.trans hw.symm)⟩

/-- With a basis upstairs the image of quotient pullback is exactly the span
of the orbit sums. A fixed section has constant coefficients on each wild orbit. -/
theorem DescendedLevelLine.orbitSumBasis_sectionDescent
    {R W : Type} [CommRing R] [IsLocalRing R] [CommRing W] [Fintype W] {n : ℕ}
    (S : DescendedLevelLine R (Multiplicative W) n) (hD : S.HasEquivariantSectionDescent)
    (ν : Wˣ) {T B : Type*} [Fintype T] [Fintype B]
    (bw : Module.Basis ((Multiplicative W × T) × B) (ResidueField R) ((S.L.pull S.inclusion).H0 (ResidueField R)))
    (perm : ∀ (h a : Multiplicative W) (x : T) (z : B),
      S.action (Multiplicative.ofAdd ((ν : W) * h.toAdd)) (bw ((a,x),z)) = bw ((h*a,x),z)) :
    let κ := ResidueField R
    let V := Submodule.span κ (Set.range fun i : T × B ↦ ∑ a : Multiplicative W, bw ((a,i.1),i.2))
    ∃ F : (S.M.pow n).H0 κ →ₗ[κ] (S.L.pull S.inclusion).H0 κ,
      IsSectionLift (S.L.pull S.inclusion) (S.M.pow n) S.q.left F ∧ Function.Injective F ∧
      LinearMap.range F = V := by
  classical
  intro κ V
  obtain ⟨F,lift,inj,fixed,le,_⟩ := S.orbitSumSpan_sectionDescent hD ν bw perm
  refine ⟨F,lift,inj,le_antisymm (fun v hv ↦ ?_) le⟩
  have invariant := (fixed v).mp hv
  let c (y : T × B) := bw.equivFun v ((1,y.1),y.2)
  have coeff (a : Multiplicative W) (x : T) (z : B) : bw.equivFun v ((a,x),z) = c (x,z) := by
    let g := Multiplicative.ofAdd ((ν : W) * a.toAdd)
    have equiv : (bw.coord ((a,x),z)).comp (S.action g) = bw.coord ((1,x),z) := by
      apply bw.ext
      rintro ⟨⟨a',x'⟩,z'⟩
      simp [g,perm,Module.Basis.coord_apply,Finsupp.single_apply]
    have hv' := LinearMap.congr_fun equiv v
    simpa only [LinearMap.comp_apply,invariant,Module.Basis.coord_apply,Module.Basis.equivFun_apply,c] using hv'
  let reindex : ((Multiplicative W × T) × B) ≃ (T × B) × Multiplicative W :=
    ⟨fun i ↦ ((i.1.2,i.2),i.1.1),fun i ↦ ((i.2,i.1.1),i.1.2),fun _ ↦ rfl,fun _ ↦ rfl⟩
  have expansion : v = ∑ y : T × B, c y • (∑ a : Multiplicative W, bw ((a,y.1),y.2)) := calc
    v = ∑ i, bw.equivFun v i • bw i := (bw.sum_equivFun v).symm
    _ = ∑ i : (T × B) × Multiplicative W, c i.1 • bw ((i.2,i.1.1),i.1.2) := by
      apply Fintype.sum_equiv reindex
      rintro ⟨⟨a,x⟩,z⟩
      exact congrArg (· • bw ((a,x),z)) (coeff a x z)
    _ = _ := by simp only [Fintype.sum_prod_type,Finset.smul_sum]
  rw [expansion]
  exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)

theorem DescendedLevelLine.equivariantSectionDescent {R P : Type} [CommRing R] [IsLocalRing R]
    [CommGroup P] {n : ℕ} (S : DescendedLevelLine R P n) [QuasiCompact S.q.left]
    [Flat S.q.left] [Surjective S.q.left] (p : ℕ) [ExpChar (ResidueField R) p]
    (hP : ∀ a : P, ∃ m : ℕ, a^(p^m) = 1)
    (fibres : ∀ (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ S.fiber.left),
      x ≫ S.q.left = y ≫ S.q.left → ∃ h, x ≫ (S.deck h).left = y) : S.HasEquivariantSectionDescent := by
  let κ := ResidueField R
  let L := S.L.pull S.inclusion
  let N := S.M.pow n
  let := S.fiberAdd
  obtain ⟨E, hE⟩ := picClass_sectionEquiv_of_constFunctions L N S.q S.constants S.descent
  have equivariant := picClass_sectionEquiv_intertwines L N S.q S.deck S.deck_one S.deck_mul
    S.overQuotient S.constants p hP E hE S.action S.lift
  let F := pullFromQuotient N S.q
  have hF : IsSectionLift (N.pull S.q.left) N S.q.left F := isSectionLift_pullSections _ _ _
  refine ⟨E, hE, equivariant, E.toLinearMap.comp F, ?_, E.injective.comp hF.injective, ?_⟩
  · simpa using hE.comp hF
  · intro v
    obtain ⟨s, rfl⟩ := E.surjective v
    have mem : E s ∈ LinearMap.range (E.toLinearMap.comp F) ↔ s ∈ LinearMap.range F := by
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨t, E.injective ht⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, rfl⟩
    rw [mem, mem_range_pullFromQuotient_iff_deck_fixed N S.q S.deck S.overQuotient fibres]
    exact forall_congr' fun h ↦ by rw [← equivariant, E.injective.eq_iff]


variable {R P I J J₀ : Type} [CommRing R] [IsLocalRing R] [CommGroup P] [Fintype P] [Finite J]
  {A : Over (Spec (CommRingCat.of R))}
  {F Q : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj F] [AddObj Q]
  (ι : F.left ⟶ A.left) (cart : IsPullback ι F.hom A.hom (specMap (residue R)))
  (q : F ⟶ Q) [IsAdditive q] [Etale q.left] [Surjective q.left] [QuasiCompact q.left]
  (L : LineBundle A.left I) (L₀ : LineBundle F.left J₀) (V : LineBundle F.left J)
  (z : Additive P →+ (𝟙_ (Over (Spec (CommRingCat.of (ResidueField R)))) ⟶ F))
  (p m n : ℕ) [ExpChar (ResidueField R) p] [PerfectRing (ResidueField R) p]

/-- Assemble the deck transformations on the given quotient and their translation
action on the actual sections of a descended wild power. -/
private noncomputable def descendedLevelLineOfWildPower
    (hF : HasConstFunctions F.hom) (hsym : L₀.picClass.ParallelogramLaw (A := F))
    (lines : ∃ (I : Type) (N : LineBundle Q.left I), (L₀.pow (p^m)).picClass = (N.pull q.left).picClass ∧
      ∀ j : ℕ, (L₀.pow (p^m*j)).picClass = ((N.pow j).pull q.left).picClass)
    (hlevel : (L.pull ι).picClass = (L₀.pow (p^m*n)).picClass)
    [Nontrivial ((L.pull ι).H0 (ResidueField R))] (expP : ∀ a : P, a^(p^m) = 1)
    (killed : ∀ a, z a ≫ q = 0) : DescendedLevelLine R P n := by
  let N := lines.choose_spec.choose
  have descent := lines.choose_spec.choose_spec.2 n
  have kernel (a : P) : (L.pull ι).picClass.pairing (toUnit F ≫ z (Additive.ofMul a)) (𝟙 F) = 0 := by
    rw [hlevel, LineBundle.picClass_pow, hsym.nsmul_pairing_eq_pairing_nsmul,
      ← comp_nsmul, ← map_nsmul, ← ofMul_pow, pow_mul, expP, one_pow, ofMul_one, map_zero]
    simp [Pic.pairing]
  let lifts := existsUnique_wildTranslationAction p m hF z expP kernel
  exact {
    A := A, fiber := F, Q := Q, inclusion := ι, cart := cart, q := q
    I := I, J := lines.choose, L := L, M := N, descent := hlevel.trans descent
    fiberAdd := inferInstance, constants := hF
    deck := fun a ↦ translation (z (Additive.ofMul a))
    deck_one := by simp [translation]
    deck_mul := fun a b ↦ by simp [translation, comp_add, add_assoc]
    overQuotient := fun a ↦ by simp [translation, add_comp, Category.assoc, killed]
    action := lifts.exists.choose, lift := lifts.exists.choose_spec }

/-- Construct the quotient-line and deck-action fields of the physical level
chart from the geometric kernel of the chosen étale isogeny. The polarization
class, the wild subgroup and the level line all belong to its given fibre. -/
noncomputable def DescendedLevelLine.ofEtaleKernel
    (hF : HasConstFunctions F.hom) (hsym : L₀.picClass.ParallelogramLaw (A := F))
    (emb : V.IsProjEmbedding F.hom) (hwild : V.picClass = (L₀.pow (p^m)).picClass)
    (hlevel : (L.pull ι).picClass = (L₀.pow (p^m*n)).picClass)
    [Nontrivial ((L.pull ι).H0 (ResidueField R))]
    (expP : ∀ a : P, a^(p^m) = 1) (hz : Function.Injective z) (killed : ∀ a, z a ≫ q = 0)
    (kerPoints : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (ResidueField R)))
      (x : Over.mk b ⟶ F), x ≫ q = 0 → ∃ a, x = toUnit _ ≫ z a) :
    DescendedLevelLine R P n :=
  descendedLevelLineOfWildPower ι cart q L L₀ z p m n hF hsym
    (exists_descendedLine_of_etale_kernel V emb z q L₀ p m hF hsym hwild expP hz killed kerPoints)
    hlevel expP killed

/-- Construct the level line from a quotient with the prescribed wild kernel
whenever all sufficiently high powers of the wild class give embeddings. -/
noncomputable def DescendedLevelLine.ofEtaleKernelPowers
    (hF : HasConstFunctions F.hom) (hsym : L₀.picClass.ParallelogramLaw (A := F))
    (project : ∃ b : ℕ, ∀ d ≥ b, ∃ (I : Type) (_ : Finite I) (W : LineBundle F.left I),
      W.IsProjEmbedding F.hom ∧ W.picClass = d • (L₀.pow (p^m)).picClass)
    (hlevel : (L.pull ι).picClass = (L₀.pow (p^m*n)).picClass)
    [Nontrivial ((L.pull ι).H0 (ResidueField R))]
    (expP : ∀ a : P, a^(p^m) = 1) (hz : Function.Injective z) (killed : ∀ a, z a ≫ q = 0)
    (kerPoints : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (ResidueField R)))
      (x : Over.mk b ⟶ F), x ≫ q = 0 → ∃ a, x = toUnit _ ≫ z a) :
    DescendedLevelLine R P n :=
  descendedLevelLineOfWildPower ι cart q L L₀ z p m n hF hsym
    (exists_descendedLine_of_etale_kernel_powers z q L₀ p m hF hsym project expP hz killed kerPoints)
    hlevel expP killed

/-- With trivial wild group, the quotient and its action are identities. -/
noncomputable def DescendedLevelLine.ofTrivialKernel {R I J : Type} [CommRing R] [IsLocalRing R]
    {A : Over (Spec (CommRingCat.of R))} {F : Over (Spec (CommRingCat.of (ResidueField R)))}
    [AddObj F] (ι : F.left ⟶ A.left) (cart : IsPullback ι F.hom A.hom (specMap (residue R)))
    (L : LineBundle A.left I) (M : LineBundle F.left J) (n : ℕ)
    (hF : HasConstFunctions F.hom) (pow : (L.pull ι).picClass = (M.pow n).picClass) :
    DescendedLevelLine R Unit n where
  A := A
  fiber := F
  Q := F
  inclusion := ι
  cart := cart
  q := 𝟙 F
  I := I
  J := J
  L := L
  M := M
  descent := by simpa only [Over.id_left, ← Pic.pull_picClass, Pic.pull_id] using pow
  fiberAdd := inferInstance
  constants := hF
  deck := fun _ ↦ 𝟙 F
  deck_one := rfl
  deck_mul := fun _ _ ↦ (Category.id_comp _).symm
  overQuotient := fun _ ↦ Category.id_comp _
  action := 1
  lift := by
    intro h
    let N := L.pull ι
    have idRead : ⇑(pullSections (f := 𝟙 F.left) (RingHom.id (ResidueField R)) (by simp) (.refl N) :
        N.H0 (ResidueField R) →ₗ[ResidueField R] N.H0 (ResidueField R)) =
        ⇑(1 : Module.End (ResidueField R) (N.H0 (ResidueField R))) := by
      ext s i B t
      exact congrArg (s.val i B) (Category.comp_id t)
    change IsSectionLift N N (𝟙 F.left) (1 : Module.End (ResidueField R) (N.H0 (ResidueField R)))
    simpa only [← idRead] using
      isSectionLift_pullSections (f := 𝟙 F.left) (RingHom.id (ResidueField R)) (by simp) (.refl N)

open IntegralSectionJets Module

/-- Construct the marked level chart using the projective cube and a
globally generated residual power on the actual quotient. -/
noncomputable def LevelSectionChart.ofProjectiveQuotient {R σ P C B : Type}
    [CommRing R] [IsLocalRing R] [Fintype σ] [DecidableEq σ] [CommGroup P] [Fintype P]
    [CommGroup C] [Fintype C] [Fintype B] {n D : ℕ} (G : DescendedLevelLine R P n)
    [Etale G.q.left] (i : G.I) (j : G.J)
    (tower : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ G.A)
    (step : ∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d+1)) ≫
      (tower (d+1)).left = (tower d).left)
    (embedded : Mono (tower 1).left) (atL : LandsIn (tower 0).left (G.L.opens i))
    (atQ : LandsIn (quotientJetTower G.inclusion G.cart G.q tower 0).left (G.M.opens j))
    (w : ((P × C) × B) → G.L.H0 R)
    (b : Basis ((P × C) × B) (ResidueField R) ((G.L.pull G.inclusion).H0 (ResidueField R)))
    (red : ∀ z, b z = pullSections (residue R) G.cart.w rfl (w z))
    (perm : ∀ h a x v, G.action h (b ((a,x),v)) = b ((h*a,x),v))
    {I₃ Iᵣ : Type} (V₃ : LineBundle G.Q.left I₃) (Vᵣ : LineBundle G.Q.left Iᵣ)
    (h₃ : (G.M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding G.Q.hom)
    (hᵣ : (G.M.pow (n-3*D)).picClass = Vᵣ.picClass) (eᵣ : Vᵣ.IsLinearSystem) :
    LevelSectionChart R σ P C B n D := by
  classical
  let t := quotientJetTower G.inclusion G.cart G.q tower
  have trans := quotientJetTower_step G.inclusion G.cart G.q tower step
  have inside := landsIn_jetTower (fun d ↦ (t d).left) trans _ atQ
  have insidePow (a d : ℕ) : LandsIn (t d).left ((G.M.pow a).opens fun _ ↦ j) :=
    (landsIn_iInf _).2 fun _ ↦ inside d
  have surj (d : ℕ) : Function.Surjective (changeBase (σ := σ) (residue R) d) := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective (residue R) IsLocalRing.residue_surjective p
    exact ⟨Ideal.Quotient.mk _ f, rfl⟩
  let redMap := CommRingCat.ofHom (changeBase (σ := σ) (residue R) 1)
  letI : IsClosedImmersion (Spec.map redMap) := IsClosedImmersion.spec_of_surjective redMap (surj 1)
  letI : Mono (specMap (changeBase (σ := σ) (residue R) 1) ≫ (tower 1).left) :=
    inferInstanceAs (Mono (Spec.map redMap ≫ (tower 1).left))
  letI : Mono (specialFiberJetPoint (tower 1) G.inclusion G.cart).left := by
    apply mono_of_mono_fac (specialFiberJetPoint_comp (tower 1) G.inclusion G.cart)
  letI : Mono (t 1).left := mono_firstJet_comp_etale _ G.q
  let cube := exists_marked_sections_of_veryAmpleClass (G.M.pow 3) V₃ h₃ e₃
    (fun _ ↦ j) t (insidePow 3) trans
  let rest := exists_nonvanishing_section_of_linearSystem (G.M.pow (n-3*D)) Vᵣ hᵣ eᵣ
    (fun _ ↦ j) t (insidePow _ 0)
  exact { G with
    i := i, j := j, tower := tower, step := step
    atLevel := atL, atQuotient := atQ, weight := w, basis := b, reduction := red, perm := perm
    cubeUnit := cube.choose, cube := cube.choose_spec.choose, rest := rest.choose
    cubeCoords := ⟨cube.choose_spec.choose_spec.1, cube.choose_spec.choose_spec.2.1,
      cube.choose_spec.choose_spec.2.2, rest.choose_spec⟩ }

/-- The étale coordinates lift the marked integral origin to a compatible
embedded tower. Choose a quotient chart at its residue point and construct
the cube and residual sections on that very tower. -/
noncomputable def LevelSectionChart.ofEtaleParameters {R σ P C B : Type}
    [CommRing R] [IsLocalRing R] [Fintype σ] [DecidableEq σ] [CommGroup P] [Fintype P]
    [CommGroup C] [Fintype C] [Fintype B] {n D : ℕ} (G : DescendedLevelLine R P n)
    [Etale G.q.left] (i : G.I)
    (V : G.A.left.Opens) (z : σ → Γ(G.A.left,V))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ G.A)
    (chart : IsEtaleChart G.A.hom V z) (atV : LandsIn o.left V) (atL : LandsIn o.left (G.L.opens i))
    (w : ((P × C) × B) → G.L.H0 R)
    (b : Basis ((P × C) × B) (ResidueField R) ((G.L.pull G.inclusion).H0 (ResidueField R)))
    (red : ∀ z, b z = pullSections (residue R) G.cart.w rfl (w z))
    (perm : ∀ h a x v, G.action h (b ((a,x),v)) = b ((h*a,x),v))
    {I₃ Iᵣ : Type} (V₃ : LineBundle G.Q.left I₃) (Vᵣ : LineBundle G.Q.left Iᵣ)
    (h₃ : (G.M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding G.Q.hom)
    (hᵣ : (G.M.pow (n-3*D)).picClass = Vᵣ.picClass) (eᵣ : Vᵣ.IsLinearSystem) :
    LevelSectionChart R σ P C B n D := by
  classical
  let tower := IntegralSectionJets.exists_jetTower V (G.L.opens i) z o chart atV atL
  let t := tower.choose
  have ht := tower.choose_spec.1
  have embedded := mono_jetPoint_of_coordinates V z o (t 1) (ht 1).1 (ht 1).2.2.2
  let κ := ResidueField R
  let t₀ := (quotientJetTower G.inclusion G.cart G.q t 0).left
  let ψ := CommRingCat.ofHom (augment σ κ 0)
  let js := G.M.exists_landsIn (Spec.map ψ ≫ t₀)
  have injective : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).2
    intro a ha
    have eqz := a.degree_eq_zero_iff.mp (Nat.lt_one_iff.mp ha)
    rw [eqz, ← MvPolynomial.constantCoeff_eq]
    exact hx
  have ext : IsSqZeroExt ψ := by
    constructor
    · exact fun x ↦ ⟨algebraMap κ _ x, MvPolynomial.constantCoeff_C _ _⟩
    · intro a b ha _
      rw [injective (ha.trans ψ.hom.map_zero.symm), zero_mul]
  exact LevelSectionChart.ofProjectiveQuotient G i js.choose t tower.choose_spec.2 embedded
    (ht 0).2.1 (ext.landsIn_of_comp js.choose_spec) w b red perm V₃ Vᵣ h₃ e₃ hᵣ eᵣ

/-- Away from the level the tame weights themselves give the reduced basis.
The identity quotient supplies the deck action and its permutation, so only
the reduction of these weights in the actual line is required. -/
noncomputable def LevelSectionChart.ofTameParameters {R σ C B I J : Type}
    [CommRing R] [IsLocalRing R] [Fintype σ] [DecidableEq σ] [CommGroup C] [Fintype C] [Fintype B]
    {A : Over (Spec (CommRingCat.of R))} {F : Over (Spec (CommRingCat.of (ResidueField R)))}
    [AddObj F] (ι : F.left ⟶ A.left) (cart : IsPullback ι F.hom A.hom (specMap (residue R)))
    (L : LineBundle A.left I) (M : LineBundle F.left J) (n D : ℕ)
    (hF : HasConstFunctions F.hom) (pow : (L.pull ι).picClass = (M.pow n).picClass)
    (i : I) (V : A.left.Opens) (z : σ → Γ(A.left,V)) (o : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A)
    (chart : IsEtaleChart A.hom V z) (atV : LandsIn o.left V) (atL : LandsIn o.left (L.opens i))
    (w : C × B → L.H0 R) (b : Basis (C × B) (ResidueField R) ((L.pull ι).H0 (ResidueField R)))
    (red : ∀ t, b t = pullSections (residue R) cart.w rfl (w t))
    {I₃ Iᵣ : Type} (V₃ : LineBundle F.left I₃) (Vᵣ : LineBundle F.left Iᵣ)
    (h₃ : (M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding F.hom)
    (hᵣ : (M.pow (n-3*D)).picClass = Vᵣ.picClass) (eᵣ : Vᵣ.IsLinearSystem) :
    LevelSectionChart R σ Unit C B n D := by
  let G := DescendedLevelLine.ofTrivialKernel ι cart L M n hF pow
  let e : ((Unit × C) × B) ≃ C × B :=
    ⟨fun t ↦ (t.1.2, t.2), fun t ↦ (((),t.1),t.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  letI : Etale G.q.left := inferInstanceAs (Etale (𝟙 F.left))
  exact LevelSectionChart.ofEtaleParameters G i V z o chart atV atL (w ∘ e) (b.reindex e.symm)
    (fun t ↦ (b.reindex_apply e.symm t).trans (red (e t))) (fun _ _ _ _ ↦ rfl) V₃ Vᵣ h₃ e₃ hᵣ eᵣ

end New.LevelPrimeJetImage

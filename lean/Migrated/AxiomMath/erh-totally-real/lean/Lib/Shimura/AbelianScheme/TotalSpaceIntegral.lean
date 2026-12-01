import Lib.Shimura.AbelianScheme.GenericFibreExtension
import Lib.Shimura.AbelianScheme.Pairings

/-!
# The total space of an abelian scheme over a Dedekind domain is integral

An abelian scheme here is a smooth proper commutative group scheme whose multiplications by the
integers `m ≠ 0` are surjective. Over an algebraically closed field this divisibility makes the
group connected; over a Dedekind domain the generic fibre is then connected and dense, so the total
space is connected, and being regular it is integral.

## Main results

* `New.irreducibleSpace_of_isDomain_stalk`: a connected Noetherian scheme whose local rings are
  domains is irreducible.
* `New.connectedSpace_of_divisible`: a commutative group scheme, locally of finite type and
  quasi-compact over an algebraically closed field, whose group of rational points is divisible is
  connected.
* `New.isIntegral_left_of_isAbelianScheme`: the total space of an abelian scheme over a Dedekind
  domain is integral.
* `New.exists_pic_pull_eq_of_isPullback_dedekind`,
  `New.exists_pic_pull_eq_atPoint_zero_of_isPullback_dedekind`: every class in the Picard group of
  the generic fibre of an abelian scheme over a Dedekind domain is the pull-back of a class on the
  abelian scheme, which can be taken trivial along the zero section.

## Relation to the literature

Known. The connectedness argument (the group of components of a divisible commutative group scheme
over an algebraically closed field is a finite divisible group, hence trivial) is that of the main
development of this project (`connectedSpace_of_divisible`), rewritten for additive group objects.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace

namespace New

universe u

/-! ### Topology -/

/-- In a Noetherian space the connected components are open. -/
theorem isOpen_connectedComponent_of_noetherianSpace {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (x : X) : IsOpen (connectedComponent x) := by
  have h : (connectedComponent x)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents X | ¬ Z ⊆ connectedComponent x}, Z := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hy
      exact ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun h ↦ hy (h mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
    · rintro ⟨Z, ⟨hZ, hZ'⟩, hy⟩ hyx
      apply hZ'
      rw [connectedComponent_eq hyx]
      exact hZ.1.isConnected.subset_connectedComponent hy
  rw [← isClosed_compl_iff, h]
  refine Set.Finite.isClosed_biUnion
    (NoetherianSpace.finite_irreducibleComponents.subset (by exact fun Z hZ ↦ hZ.1)) fun Z hZ ↦ ?_
  exact isClosed_of_mem_irreducibleComponents Z hZ.1

/-- A connected Noetherian scheme whose local rings are domains is irreducible: two irreducible
components through a point `x` have a common generic point, the image of the generic point of the
spectrum of the local ring at `x`. -/
theorem irreducibleSpace_of_isDomain_stalk (X : Scheme.{0}) [NoetherianSpace X] [ConnectedSpace X]
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) : IrreducibleSpace X := by
  have key : ∀ Z₁ ∈ irreducibleComponents X, ∀ Z₂ ∈ irreducibleComponents X, ∀ x : X,
      x ∈ Z₁ → x ∈ Z₂ → Z₁ = Z₂ := by
    intro Z₁ hZ₁ Z₂ hZ₂ x hx₁ hx₂
    have := h x
    let ζ : X := X.fromSpecStalk x (⊥ : PrimeSpectrum (X.presheaf.stalk x))
    have h_gen (Z : Set X) (hZ : Z ∈ irreducibleComponents X) (hx : x ∈ Z) : Z = closure {ζ} := by
      obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
      obtain ⟨𝔭, rfl⟩ : ξ ∈ Set.range (X.fromSpecStalk x) := by
        rw [Scheme.range_fromSpecStalk]
        exact hξ.specializes hx
      have g : ζ ⤳ X.fromSpecStalk x 𝔭 :=
        ((PrimeSpectrum.le_iff_specializes _ _).1 bot_le).map (X.fromSpecStalk x).continuous
      have hsub : Z ⊆ closure {ζ} := by
        rw [← hξ.def]
        exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 g))
          isClosed_closure
      exact hZ.eq_of_subset isIrreducible_singleton.closure hsub
    rw [h_gen Z₁ hZ₁ hx₁, h_gen Z₂ hZ₂ hx₂]
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hopen : IsOpen (irreducibleComponent x) := by
    have hcompl : (irreducibleComponent x)ᶜ =
        ⋃ Z ∈ {Z ∈ irreducibleComponents X | Z ≠ irreducibleComponent x}, Z := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hy
        exact ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
          fun e ↦ hy (e ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
      · rintro ⟨Z, ⟨hZ, hne⟩, hy⟩ hyx
        exact hne (key Z hZ _ (irreducibleComponent_mem_irreducibleComponents x) y hy hyx)
    rw [← isClosed_compl_iff, hcompl]
    exact Set.Finite.isClosed_biUnion
      (NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ ↦ hZ.1)
      fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  have huniv : irreducibleComponent x = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_irreducibleComponent, hopen⟩ ⟨x, mem_irreducibleComponent⟩
  have h_irr : IsIrreducible (Set.univ : Set X) := huniv ▸ isIrreducible_irreducibleComponent
  exact (irreducibleSpace_def X).2 h_irr

/-! ### Divisible groups of points -/

/-- A map from a divisible commutative group to a finite set that is compatible with
translations is constant. -/
theorem eq_of_divisible {P Q : Type*} [AddCommGroup P] [Finite Q] (c : P → Q)
    (hc : ∀ a b t : P, c a = c b → c (a + t) = c (b + t))
    (hd : ∀ n : ℕ, n ≠ 0 → ∀ x : P, ∃ y : P, n • y = x) (x : P) : c x = c 0 := by
  let H : AddSubgroup P :=
    { carrier := {a | c a = c 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        have := hc a 0 b ha
        rw [zero_add] at this
        exact this.trans hb
      neg_mem' := fun {a} ha ↦ by
        have := hc a 0 (-a) ha
        rw [add_neg_cancel, zero_add] at this
        exact this.symm }
  have hinj : Function.Injective (fun q : P ⧸ H ↦ c q.out) := by
    intro q r hqr
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' r, QuotientAddGroup.eq]
    have := hc _ _ (-q.out) hqr
    simp only [add_neg_cancel] at this
    change c _ = c 0
    rw [add_comm, this.symm]
  have : Finite (P ⧸ H) := Finite.of_injective _ hinj
  have hi : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  obtain ⟨y, rfl⟩ := hd _ hi x
  exact AddSubgroup.nsmul_index_mem H y

variable {K : Type} [Field K] [IsAlgClosed K]

/-- A non-empty scheme locally of finite type over an algebraically closed field has a rational
point. -/
theorem exists_section_of_nonempty {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType f] [Nonempty X] : ∃ s : Spec (CommRingCat.of K) ⟶ X, s ≫ f = 𝟙 _ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, -, hc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (K := K) f x hc, pointOfClosedPoint_comp (K := K) f x hc⟩

/-- Over an algebraically closed field, a surjective endomorphism of a scheme locally of finite
type is surjective on rational points. -/
theorem exists_comp_eq_of_surjective (H : Over (Spec (CommRingCat.of K)))
    [LocallyOfFiniteType H.hom] (m : H ⟶ H) [Surjective m.left]
    (x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) :
    ∃ y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H, y ≫ m = x := by
  have h1 : LocallyOfFiniteType (m.left ≫ H.hom) := by rw [Over.w m]; infer_instance
  have h2 : LocallyOfFiniteType m.left := locallyOfFiniteType_of_comp m.left H.hom
  let q : pullback m.left x.left ⟶ Spec (CommRingCat.of K) := pullback.snd m.left x.left
  have h3 : LocallyOfFiniteType q :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd m.left x.left))
  have h4 : Surjective q := inferInstanceAs (Surjective (pullback.snd m.left x.left))
  have h5 : Nonempty ↥(pullback m.left x.left) := by
    obtain ⟨w, -⟩ := q.surjective (default : PrimeSpectrum K)
    exact ⟨w⟩
  obtain ⟨s, hs⟩ := exists_section_of_nonempty q
  refine ⟨Over.homMk (s ≫ pullback.fst m.left x.left) ?_, ?_⟩
  · have hx : x.left ≫ H.hom = 𝟙 _ := Over.w x
    have hm := Over.w m
    calc (s ≫ pullback.fst m.left x.left) ≫ H.hom
        = s ≫ pullback.fst m.left x.left ≫ m.left ≫ H.hom := by rw [hm]; simp
      _ = s ≫ q ≫ x.left ≫ H.hom := by
          rw [← Category.assoc (pullback.fst m.left x.left), pullback.condition]; simp [q]
      _ = 𝟙 _ := by
          rw [hx]
          change s ≫ q ≫ 𝟙 (Spec (CommRingCat.of K)) = _
          rw [Category.comp_id]; exact hs
  · ext1
    change (s ≫ pullback.fst m.left x.left) ≫ m.left = x.left
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (s ≫ q) ≫ x.left = x.left
    rw [hs]
    exact Category.id_comp _

/-- **Divisible group schemes are connected.** A commutative group scheme, locally of finite type
and quasi-compact over an algebraically closed field, whose group of rational points is divisible,
is connected. -/
theorem connectedSpace_of_divisible (G : Over (Spec (CommRingCat.of K))) [AddObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (hd : ∀ n : ℕ, n ≠ 0 → ∀ x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G,
      ∃ y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G, n • y = x) : ConnectedSpace G.left := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := {}
  have := LocallyOfFiniteType.jacobsonSpace G.hom
  let pt : (𝟙_ (Over (Spec (CommRingCat.of K)))).left := IsLocalRing.closedPoint K
  let F : (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) → G.left := fun x ↦ x.left pt
  have hopen : ∀ x : G.left, IsOpen (connectedComponent x) :=
    fun x ↦ isOpen_connectedComponent_of_noetherianSpace x
  have : DiscreteTopology (_root_.ConnectedComponents G.left) :=
    ConnectedComponents.discreteTopology_iff.2 hopen
  have : Finite (_root_.ConnectedComponents G.left) := finite_of_compact_of_discrete
  let c : (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) → _root_.ConnectedComponents G.left :=
    fun x ↦ F x
  have htr : ∀ a t : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G,
      F (a + t) = (translation t).left (F a) := by
    intro a t
    have h : a ≫ translation t = a + t := by
      simp [comp_add]
    simp only [F, ← h, Over.comp_left, Scheme.Hom.comp_apply]
  have hc : ∀ a b t, c a = c b → c (a + t) = c (b + t) := by
    intro a b t hab
    have := congrArg (Continuous.connectedComponentsMap (translation t).left.continuous) hab
    simpa [c, htr] using this
  have hall := eq_of_divisible c hc hd
  have hsurj : ∀ x : G.left, IsClosed {x} → ∃ a, F a = x := by
    intro x hx
    refine ⟨Over.homMk (pointOfClosedPoint G.hom x hx) (pointOfClosedPoint_comp G.hom x hx), ?_⟩
    exact pointOfClosedPoint_apply G.hom x hx _
  have huniv : connectedComponent (F 0) = Set.univ := by
    by_contra hne
    obtain ⟨x, hx, hcl⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.2 hne)
      (IsOpen.isLocallyClosed isClosed_connectedComponent.isOpen_compl)
    obtain ⟨a, rfl⟩ := hsurj x hcl
    apply hx
    have h1 : connectedComponent (F a) = connectedComponent (F 0) :=
      ConnectedComponents.coe_eq_coe.1 (hall a)
    rw [← h1]
    exact mem_connectedComponent
  exact connectedSpace_iff_connectedComponent.2 ⟨F 0, huniv⟩

/-! ### Abelian schemes over a Dedekind domain -/

section Dedekind

variable {R : Type} [CommRing R] [IsDedekindDomain R]
  (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A]

/-- **The total space of an abelian scheme over a Dedekind domain is integral.** -/
theorem isIntegral_left_of_isAbelianScheme : IsIntegral A.left := by
  let L := AlgebraicClosure (FractionRing R)
  let b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R L))
  let A_L : Over (Spec (CommRingCat.of L)) := (Over.pullback b).obj A
  -- the base change to an algebraic closure of the fraction field is connected
  have hconn : ConnectedSpace A_L.left := by
    refine connectedSpace_of_divisible A_L fun n hn x ↦ ?_
    have : Surjective (n • 𝟙 A_L).left := IsAbelianScheme.nsmul_surjective n hn
    obtain ⟨y, hy⟩ := exists_comp_eq_of_surjective A_L (n • 𝟙 A_L) x
    exact ⟨y, by rw [← hy, comp_nsmul, Category.comp_id]⟩
  -- its image in `A` is the fibre over the generic point, which is dense
  let q : A_L.left ⟶ A.left := pullback.fst A.hom b
  have hq : Set.range q = A.hom ⁻¹' Set.range b := Scheme.Pullback.range_fst A.hom b
  have h_inj : Function.Injective (algebraMap R L) :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R (FractionRing R))
  have h_gen (y : Spec (CommRingCat.of R)) :
      b (IsLocalRing.closedPoint L) ⤳ y := by
    refine (PrimeSpectrum.le_iff_specializes _ _).1 fun r hr ↦ ?_
    have hr' : algebraMap R L r ∈ IsLocalRing.maximalIdeal L := hr
    have hz : algebraMap R L r = 0 := by simpa [IsLocalRing.maximalIdeal_eq_bot] using hr'
    rw [(map_eq_zero_iff _ h_inj).1 hz]
    exact zero_mem _
  have h_dense : closure (Set.range q) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨x', hx', hx'b⟩ := (Flat.generalizingMap A.hom) (h_gen (A.hom x))
    have hx'q : x' ∈ Set.range q := by
      rw [hq]
      exact ⟨IsLocalRing.closedPoint L, hx'b.symm⟩
    exact closure_mono (Set.singleton_subset_iff.2 hx'q) (specializes_iff_mem_closure.1 hx')
  have : ConnectedSpace A.left := by
    refine connectedSpace_iff_univ.2 ?_
    rw [← h_dense]
    exact (isConnected_range q.continuous).closure
  -- a connected regular scheme is integral
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsNoetherian A.left := {}
  have h_dom (x : A.left) : IsDomain (A.left.presheaf.stalk x) := by
    have := RegularLocal.isRegularLocalRing_stalk_of_smooth A.hom x
    exact RegularLocal.IsRegularLocalRing.isDomain
  have : ∀ x : A.left, _root_.IsReduced (A.left.presheaf.stalk x) := fun x ↦ by
    have := h_dom x
    infer_instance
  have : IsReduced A.left := isReduced_of_isReduced_stalk A.left
  have : IrreducibleSpace A.left := irreducibleSpace_of_isDomain_stalk A.left h_dom
  exact isIntegral_of_irreducibleSpace_of_isReduced A.left

variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {X' : Scheme.{0}}
  (π : X' ⟶ A.left) (p : X' ⟶ Spec (CommRingCat.of K))

/-- **Line bundles extend from the generic fibre.** Let `A` be an abelian scheme over a Dedekind
domain `R` with fraction field `K`, and `π : X' ⟶ A` its generic fibre. Every class in the Picard
group of `X'` is the pull-back of a class in the Picard group of `A`. -/
theorem exists_pic_pull_eq_of_isPullback_dedekind
    (h : IsPullback π p A.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (c' : Pic X') :
    ∃ c : Pic A.left, Pic.pull π c = c' :=
  have := isIntegral_left_of_isAbelianScheme A
  exists_pic_pull_eq_of_isPullback_of_isIntegral A π p h c'

/-- **Rigidified extension.** Every class in the Picard group of the generic fibre of an abelian
scheme `A` over a Dedekind domain is the pull-back of a class on `A` that is trivial along the zero
section. -/
theorem exists_pic_pull_eq_atPoint_zero_of_isPullback_dedekind
    (h : IsPullback π p A.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (c' : Pic X') :
    ∃ c : Pic A.left, Pic.pull π c = c' ∧
      c.atPoint (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A) = 0 :=
  have := isIntegral_left_of_isAbelianScheme A
  exists_pic_pull_eq_atPoint_zero_of_isPullback_of_isIntegral A π p h c'

end Dedekind

end New

import New.Congruences.FirstOrder.RitterWeissAuxiliary

/-!
# Adjoining local Tate terms at auxiliary places

Let U be the product of the auxiliary local units inside their degree-zero
Tate terms V. Glue V to the old local module along U. The new lower term
is the old one times V/U, the product of the auxiliary W_w. This gives
the local replacement of DKSW Lemma 4.4 and its comparison with the
original cone over the integral group ring.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.AuxiliaryPlaces

open LinearMap
open scoped TensorProduct

section Adjoin

variable {R L₀ L₁ G₀ G₁ V : Type} [Ring R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
  [AddCommGroup V] [Module R V]
  (P : TateSquare R L₀ L₁ G₀ G₁) (U : Submodule R V) (inc : U →ₗ[R] L₀)

/-- Identify the old copy of each unit with its coordinate in the Tate term. -/
abbrev relation := range (inc.prod (-U.subtype))

/-- Use the inverse of an injective unit-coordinate map to send its
actual image in V to the old local terms. -/
def fromUnitImage {T : Type} [AddCommGroup T] [Module R T]
    (e : T →ₗ[R] V) (he : Function.Injective e) (j : T →ₗ[R] L₀) :
    range e →ₗ[R] L₀ :=
  j ∘ₗ (LinearEquiv.ofInjective e he).symm.toLinearMap

theorem fromUnitImage_apply {T : Type} [AddCommGroup T] [Module R T]
    (e : T →ₗ[R] V) (he : Function.Injective e) (j : T →ₗ[R] L₀) (t : T) :
    fromUnitImage e he j ⟨e t, mem_range_self e t⟩ = j t := by
  exact congrArg j ((LinearEquiv.ofInjective e he).symm_apply_apply t)

/-- The enlarged upper local term. -/
abbrev upper := (L₀ × V) ⧸ relation U inc

/-- Natural inclusion of the previous upper local term. -/
def inclusion : L₀ →ₗ[R] upper U inc := (relation U inc).mkQ ∘ₗ inl R L₀ V

private def descend {M : Type} [AddCommGroup M] [Module R M] (f : L₀ →ₗ[R] M)
    (g : V →ₗ[R] M) (h : ∀ u : U, f (inc u) = g u) : upper U inc →ₗ[R] M :=
  (relation U inc).liftQ (f.coprod g) <| by
    rintro _ ⟨u, rfl⟩
    change f (inc u) + g (-u.val) = 0
    rw [map_neg, h, add_neg_cancel]

variable (a : V →ₗ[R] G₀) (hunit : ∀ u, P.loc (inc u) = 0)
  (hcomp : ∀ u : U, a u = P.v (inc u))

private def localD : upper U inc →ₗ[R] (L₁ × (V ⧸ U)) :=
  descend U inc (P.loc.prod 0) ((0 : V →ₗ[R] L₁).prod U.mkQ) fun u ↦ by
    apply Prod.ext (hunit u)
    exact ((Submodule.Quotient.mk_eq_zero _).2 u.property).symm

private def upperMap : upper U inc →ₗ[R] G₀ :=
  descend U inc P.v a fun u ↦ (hcomp u).symm

private def lowerOnQuotient : (V ⧸ U) →ₗ[R] G₁ :=
  U.liftQ (P.glob ∘ₗ a) fun v hv ↦ by
    let u : U := ⟨v, hv⟩
    change P.glob (a u) = 0
    rw [hcomp, ← P.comm, hunit, map_zero]

/-- The enlarged arithmetic square with V in degree zero and V/U in
degree one at the auxiliary places. -/
def square : TateSquare R (upper U inc) (L₁ × (V ⧸ U)) G₀ G₁ where
  loc := localD P U inc hunit
  glob := P.glob
  v := upperMap P U inc a hcomp
  b := P.b.coprod (lowerOnQuotient P U inc a hunit hcomp)
  comm z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := (relation U inc).mkQ_surjective z
    change P.b (P.loc x + 0) + lowerOnQuotient P U inc a hunit hcomp (0 + U.mkQ t) =
      P.glob (P.v x + a t)
    rw [add_zero, zero_add, map_add, P.comm]
    rfl

private theorem square_loc_inclusion (x : L₀) :
    (square P U inc a hunit hcomp).loc (inclusion U inc x) = (P.loc x, 0) := by
  change (P.loc x + 0, 0 + U.mkQ 0) = _
  simp

private theorem square_v_inclusion (x : L₀) :
    (square P U inc a hunit hcomp).v (inclusion U inc x) = P.v x := by
  change P.v x + a 0 = P.v x
  simp

private theorem square_b_inclusion (x : L₁) :
    (square P U inc a hunit hcomp).b (x, 0) = P.b x := by
  change P.b x + lowerOnQuotient P U inc a hunit hcomp 0 = _
  simp

/-- Quotienting the enlarged upper term by the original source leaves the
auxiliary Tate modules modulo local units. -/
def upperProjection : upper U inc →ₗ[R] V ⧸ U :=
  descend U inc 0 U.mkQ fun u ↦ (Submodule.Quotient.mk_eq_zero U).2 u.property |>.symm

theorem upperProjection_surjective : Function.Surjective (upperProjection U inc) := by
  intro z
  obtain ⟨v, rfl⟩ := U.mkQ_surjective z
  refine ⟨(relation U inc).mkQ (0, v), ?_⟩
  change 0 + U.mkQ v = U.mkQ v
  exact zero_add _

theorem upperProjection_exact : Function.Exact (inclusion U inc) (upperProjection U inc) := by
  rintro z
  constructor
  · obtain ⟨⟨x,v⟩,rfl⟩ := (relation U inc).mkQ_surjective z
    intro h
    change 0 + U.mkQ v = 0 at h
    let u : U := ⟨v, (Submodule.Quotient.mk_eq_zero U).1 ((zero_add _).symm.trans h)⟩
    refine ⟨x + inc u, (Submodule.Quotient.eq _).2 ⟨u, Prod.ext ?_ ?_⟩⟩
    · change inc u = x + inc u - x
      abel
    · change -v = 0 - v
      exact (zero_sub _).symm
  · rintro ⟨x,rfl⟩
    change 0 + U.mkQ 0 = 0
    rw [map_zero, zero_add]

private theorem square_loc_snd (z : upper U inc) :
    ((square P U inc a hunit hcomp).loc z).2 = upperProjection U inc z := by
  obtain ⟨⟨x,v⟩,rfl⟩ := (relation U inc).mkQ_surjective z
  rfl

private theorem auxiliary_surjective :
    Function.Surjective fun x ↦ ((square P U inc a hunit hcomp).loc x).2 := by
  simpa only [square_loc_snd] using upperProjection_surjective U inc

private theorem auxiliary_kernel (z : upper U inc)
    (hz : ((square P U inc a hunit hcomp).loc z).2 = 0) : z ∈ range (inclusion U inc) :=
  (upperProjection_exact U inc z).mp ((square_loc_snd P U inc a hunit hcomp z).symm.trans hz)

/-- The original upper local term embeds in the pushout along auxiliary
units. Equality in the pushout forces the auxiliary component of the
identifying relation to vanish. -/
theorem inclusion_injective : Function.Injective (inclusion U inc) := by
  intro x y h
  obtain ⟨t, ht⟩ := (Submodule.Quotient.eq (relation U inc)).1 h
  have h₂ := congrArg Prod.snd ht
  change -(t : V) = (0 : V) - 0 at h₂
  have ht₀ : t = 0 := Subtype.ext (neg_eq_zero.mp (h₂.trans (sub_zero _)))
  subst t
  have h₁ := congrArg Prod.fst ht
  change inc 0 = x - y at h₁
  exact sub_eq_zero.mp (h₁.symm.trans (map_zero inc))

/-- On an arithmetic roster the quotient is free. Any section then splits
the upper source over the group ring, before restriction to a Sylow subgroup. -/
def upperEquivProdOfFree [Module.Free R (V ⧸ U)] : upper U inc ≃ₗ[R] L₀ × (V ⧸ U) :=
  let proj := upperProjection U inc
  let sec := Module.projective_lifting_property proj LinearMap.id (upperProjection_surjective U inc)
  ((upperProjection_exact U inc).splitSurjectiveEquiv (inclusion_injective U inc)
    ⟨sec.choose, sec.choose_spec⟩).val

/-- The two comparison-kernel differentials have the same kernel in degree
zero. The ray-unit identification can therefore be proved on the original
square before adjoining any auxiliary places. -/
def degreeZeroEquiv : ker (kernelDifferential P) ≃ₗ[R] ker (kernelDifferential (square P U inc a hunit hcomp)) :=
  auxiliaryDegreeZeroEquiv P _ (inclusion U inc) (inclusion_injective U inc)
    (square_v_inclusion P U inc a hunit hcomp) (square_loc_inclusion P U inc a hunit hcomp)
    (auxiliary_kernel P U inc a hunit hcomp)


/-- The extra degree-zero image consists exactly of the images of the
auxiliary local Tate terms. This tests surjectivity on the enlarged square. -/
theorem range_upper :
    range (square P U inc a hunit hcomp).v = range P.v ⊔ range a := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨⟨x, t⟩, rfl⟩ := (relation U inc).mkQ_surjective z
    exact Submodule.add_mem_sup (mem_range_self P.v x) (mem_range_self a t)
  · apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact ⟨inclusion U inc x, square_v_inclusion P U inc a hunit hcomp x⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨(relation U inc).mkQ (0, t), ?_⟩
      change P.v 0 + a t = a t
      rw [map_zero, zero_add]

/-- Adjoining the auxiliary resolutions preserves the integral Ritter–Weiss
module, with the comparison given by the old coordinates and auxiliary zero. -/
def nablaEquiv : Nabla P ≃ₗ[R] Nabla (square P U inc a hunit hcomp) :=
  auxiliaryEquiv P _ (inclusion U inc) rfl (square_b_inclusion P U inc a hunit hcomp)
    (square_loc_inclusion P U inc a hunit hcomp) (square_v_inclusion P U inc a hunit hcomp)
    (auxiliary_kernel P U inc a hunit hcomp) (auxiliary_surjective P U inc a hunit hcomp)

variable {T : Type} [AddCommGroup T] [Module R T] (e : T →ₗ[R] V) (he : Function.Injective e)
  (j : T →ₗ[R] L₀) (hz : ∀ t, P.loc (j t) = 0) (hj : ∀ t, a (e t) = P.v (j t))

include hz in
private theorem image_zero (u : range e) : P.loc (fromUnitImage e he j u) = 0 := by
  obtain ⟨t, ht⟩ := u.property
  have h : (⟨e t, mem_range_self e t⟩ : range e) = u := Subtype.ext ht
  rw [← h, fromUnitImage_apply, hz]

include hj in
private theorem image_comparison (u : range e) : a u = P.v (fromUnitImage e he j u) := by
  obtain ⟨t, ht⟩ := u.property
  have h : (⟨e t, mem_range_self e t⟩ : range e) = u := Subtype.ext ht
  rw [← h, fromUnitImage_apply]
  exact hj t

/-- The auxiliary square directly from an injected module of units. -/
abbrev squareOfUnits := square P (range e) (fromUnitImage e he j) a
  (image_zero P e he j hz) (image_comparison P a e he j hj)

/-- The enlarged kernel differential has the same degree-zero homology as
the original one, using the unit maps of the arithmetic comparison. -/
def unitDegreeZeroEquiv : ker (kernelDifferential (squareOfUnits P a e he j hz hj)) ≃ₗ[R] ker (kernelDifferential P) :=
  (degreeZeroEquiv P (range e) (fromUnitImage e he j) a (image_zero P e he j hz)
    (image_comparison P a e he j hj)).symm

/-- The enlarged and original ray cones are isomorphic over the group ring,
before taking a minus quotient or extending scalars. -/
def unitNablaEquiv : Nabla (squareOfUnits P a e he j hz hj) ≃ₗ[R] Nabla P :=
  (nablaEquiv P (range e) (fromUnitImage e he j) a
    (image_zero P e he j hz) (image_comparison P a e he j hj)).symm

/-- Quotienting the enlarged lower kernel by the differential from the
upper kernel presents the original cone whenever the enlarged upper
comparison is surjective. -/
def unitKernelPresentation (hv : Function.Surjective (squareOfUnits P a e he j hz hj).v) :
    (ker (squareOfUnits P a e he j hz hj).b ⧸ range (kernelDifferential (squareOfUnits P a e he j hz hj))) ≃ₗ[R]
      Nabla P :=
  (kernelCokernelEquiv _ hv).trans (nablaEquiv P (range e) (fromUnitImage e he j) a
    (image_zero P e he j hz) (image_comparison P a e he j hj)).symm

/-- The upper comparison on the enlarged square is surjective when the
old and auxiliary upper images together generate the global term. -/
theorem upper_surjective_of_unit_ranges (hcover : range P.v ⊔ range a = ⊤) :
    Function.Surjective (squareOfUnits P a e he j hz hj).v :=
  range_eq_top.mp ((range_upper P (range e) (fromUnitImage e he j) a
    (image_zero P e he j hz) (image_comparison P a e he j hj)).trans hcover)

end Adjoin

section Coefficients

variable {R A L₀ L₁ G₀ G₁ V : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
  [AddCommGroup V] [Module R V]

/-- Fitting membership on the constructed auxiliary square in the form
consumed by the cyclotomic-layer dyadic caller. -/
theorem fitting (P : TateSquare R L₀ L₁ G₀ G₁) (U : Submodule R V) (inc : U →ₗ[R] L₀)
    (a : V →ₗ[R] G₀) (hunit : ∀ u, P.loc (inc u) = 0)
    (hcomp : ∀ u : U, a u = P.v (inc u))
    [Module.Finite A (A ⊗[R] Nabla (square P U inc a hunit hcomp))] {r : A}
    (hr : r ∈ New.Selmer.fitt A (A ⊗[R] Nabla (square P U inc a hunit hcomp))) :
    ∃ hf : Module.Finite A (A ⊗[R] Nabla P), haveI := hf
      r ∈ New.Selmer.fitt A (A ⊗[R] Nabla P) :=
  auxiliary_fitting P _ (inclusion U inc) rfl (square_b_inclusion P U inc a hunit hcomp)
    (square_loc_inclusion P U inc a hunit hcomp) (square_v_inclusion P U inc a hunit hcomp)
    (auxiliary_kernel P U inc a hunit hcomp) (auxiliary_surjective P U inc a hunit hcomp) hr

/-- The determinant on the enlarged presentation supplies membership on the
original cone. The upper-map criterion involves both old and added images. -/
theorem fitting_of_det (P : TateSquare R L₀ L₁ G₀ G₁) (U : Submodule R V) (inc : U →ₗ[R] L₀)
    (a : V →ₗ[R] G₀) (hunit : ∀ u, P.loc (inc u) = 0)
    (hcomp : ∀ u : U, a u = P.v (inc u)) (hcover : range P.v ⊔ range a = ⊤)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Module.Basis ι A (A ⊗[R] ker (square P U inc a hunit hcomp).v))
    (B : Module.Basis ι A (A ⊗[R] ker (square P U inc a hunit hcomp).b))
    {r : A} (hd : (toMatrix C B ((kernelDifferential (square P U inc a hunit hcomp)).baseChange A)).det ∣ r) :
    ∃ hf : Module.Finite A (A ⊗[R] Nabla P), haveI := hf
      r ∈ New.Selmer.fitt A (A ⊗[R] Nabla P) := by
  have hs := LinearMap.range_eq_top.mp ((range_upper P U inc a hunit hcomp).trans hcover)
  obtain ⟨hf, he⟩ := fitting_of_kernel_det _ hs C B
  let := hf
  exact fitting P U inc a hunit hcomp (he.symm ▸ Ideal.mem_span_singleton.mpr hd)

/-- The integral comparison kernels have equal-size bases after coefficient
change, with determinant dividing the specified element of the coefficient ring. -/
def HasKernelDetDividing (Q : TateSquare R L₀ L₁ G₀ G₁) (r : A) : Prop :=
  ∃ (n : ℕ) (C : Module.Basis (Fin n) A (A ⊗[R] ker Q.v))
    (B : Module.Basis (Fin n) A (A ⊗[R] ker Q.b)), (toMatrix C B ((kernelDifferential Q).baseChange A)).det ∣ r

/-- Use the determinant of a presentation constructed from the two actual
unit maps, retaining the coefficient-changed integral kernels. -/
theorem fitting_of_unit_det (P : TateSquare R L₀ L₁ G₀ G₁) (a : V →ₗ[R] G₀)
    {T : Type} [AddCommGroup T] [Module R T] (e : T →ₗ[R] V) (he : Function.Injective e)
    (j : T →ₗ[R] L₀) (hz : ∀ t, P.loc (j t) = 0) (hj : ∀ t, a (e t) = P.v (j t))
    (hcover : range P.v ⊔ range a = ⊤) {r : A} (hd : HasKernelDetDividing (squareOfUnits P a e he j hz hj) r) :
    ∃ hm : Module.Finite A (A ⊗[R] Nabla P), haveI := hm
      r ∈ New.Selmer.fitt A (A ⊗[R] Nabla P) := by
  obtain ⟨n, C, B, hdet⟩ := hd
  exact fitting_of_det P (range e) (fromUnitImage e he j) a (image_zero P e he j hz)
    (image_comparison P a e he j hj) hcover C B hdet

end Coefficients
end New.OddPart.RitterWeiss.AuxiliaryPlaces

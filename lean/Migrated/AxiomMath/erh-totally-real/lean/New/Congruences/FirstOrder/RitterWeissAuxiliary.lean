import New.Congruences.FirstOrder.RitterWeiss
import Lib.General.Algebra.FittingIdealDual
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Auxiliary unramified places in the Ritter–Weiss cone

In DKSW Lemma 4.4 the local unit complex in degree zero is replaced by
`V_w → W_w`. The quotient of the two local complexes has invertible
differential. The comparison below works with a product of auxiliary
coordinates at once, without choosing equivariant sections of the
surjections to the `W_w`.
-/

noncomputable section

namespace New.OddPart.RitterWeiss

open LinearMap
open scoped TensorProduct

section Kernel

variable {R L₀ L₁ G₀ G₁ : Type} [Ring R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
  (P : TateSquare R L₀ L₁ G₀ G₁)

/-- The kernel of the comparison-kernel differential consists of the
elements whose local differential and upper comparison are both zero. -/
def degreeZeroEquiv : ker (kernelDifferential P) ≃ₗ[R] ker (P.v.prod P.loc) where
  toFun x := ⟨x.val.val, Prod.ext x.val.property (congrArg Subtype.val x.property)⟩
  invFun x := ⟨⟨x.val, congrArg Prod.fst x.property⟩, Subtype.ext (congrArg Prod.snd x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X W : Type} [AddCommGroup X] [Module R X] [AddCommGroup W] [Module R W]
  (Q : TateSquare R X (L₁ × W) G₀ G₁) (i : L₀ →ₗ[R] X)

/-- An auxiliary local coordinate whose kernel is the old inclusion
preserves degree-zero homology over the integral coefficient ring. -/
def auxiliaryDegreeZeroEquiv (hi : Function.Injective i)
    (hv : ∀ x, Q.v (i x) = P.v x) (hl : ∀ x, Q.loc (i x) = (P.loc x, 0))
    (hk : ∀ x, (Q.loc x).2 = 0 → x ∈ range i) :
    ker (kernelDifferential P) ≃ₗ[R] ker (kernelDifferential Q) := by
  let f : ker (P.v.prod P.loc) →ₗ[R] ker (Q.v.prod Q.loc) :=
    (i.comp (ker (P.v.prod P.loc)).subtype).codRestrict _ fun x ↦ by
      have h₁ := congrArg Prod.fst x.property
      have h₂ := congrArg Prod.snd x.property
      exact Prod.ext ((hv x.val).trans h₁) ((hl x.val).trans (Prod.ext h₂ rfl))
  have injective : Function.Injective f := fun x y h ↦ Subtype.ext (hi (congrArg Subtype.val h))
  have surjective : Function.Surjective f := by
    intro x
    have h₁ : Q.v x.val = 0 := congrArg Prod.fst x.property
    have h₂ : Q.loc x.val = 0 := congrArg Prod.snd x.property
    obtain ⟨y, hy⟩ := hk x.val (congrArg Prod.snd h₂)
    have h₃ : P.v y = 0 := (hv y).symm.trans ((congrArg Q.v hy).trans h₁)
    have h₄ : P.loc y = 0 := congrArg Prod.fst ((hl y).symm.trans ((congrArg Q.loc hy).trans h₂))
    exact ⟨⟨y, Prod.ext h₃ h₄⟩, Subtype.ext hy⟩
  exact ((degreeZeroEquiv P).trans (LinearEquiv.ofBijective f ⟨injective, surjective⟩)).trans
    (degreeZeroEquiv Q).symm

end Kernel

section Comparison

variable {R L₀ L₁ G₀ G₁ X W : Type} [Ring R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
  [AddCommGroup X] [Module R X] [AddCommGroup W] [Module R W]

variable (P : TateSquare R L₀ L₁ G₀ G₁) (Q : TateSquare R X (L₁ × W) G₀ G₁)
  (i : L₀ →ₗ[R] X) (hglob : P.glob = Q.glob) (hb : ∀ l, Q.b (l, 0) = P.b l)
  (hloc : ∀ x, Q.loc (i x) = (P.loc x, 0)) (hv : ∀ x, Q.v (i x) = P.v x)

private def auxiliaryCycles : cycles P →ₗ[R] cycles Q :=
  (((inl R L₁ W ∘ₗ fst R L₁ G₀).prod (snd R L₁ G₀)) ∘ₗ (cycles P).subtype).codRestrict _
    fun x ↦ (mem_cycles Q _).2 <| by
      change Q.b (x.val.1, 0) = Q.glob x.val.2
      rw [hb, ← hglob]
      exact (mem_cycles P _).1 x.property

include hloc hv in
private theorem auxiliaryCycles_boundary (x : L₀) :
    auxiliaryCycles P Q hglob hb (boundary P x) = boundary Q (i x) := by
  apply Subtype.ext
  exact Prod.ext (hloc x).symm (hv x).symm

/-- Adjoining the auxiliary coordinates maps the old class into the enlarged
cone by inserting zero in each auxiliary degree-one component. -/
def auxiliaryMap : Nabla P →ₗ[R] Nabla Q :=
  (range (boundary P)).mapQ (range (boundary Q)) (auxiliaryCycles P Q hglob hb) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, (auxiliaryCycles_boundary P Q i hglob hb hloc hv x).symm⟩

/-- A boundary with zero auxiliary coordinate comes from the old square,
because local units are the kernel of the auxiliary differentials. -/
theorem auxiliaryMap_injective
    (hker : ∀ x, (Q.loc x).2 = 0 → x ∈ range i) :
    Function.Injective (auxiliaryMap P Q i hglob hb hloc hv) := by
  apply ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro t ht
  obtain ⟨y, rfl⟩ := (range (boundary P)).mkQ_surjective t
  change (range (boundary Q)).mkQ (auxiliaryCycles P Q hglob hb y) = 0 at ht
  obtain ⟨x, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 ht
  have hx : (Q.loc x).2 = 0 := congrArg (fun z : cycles Q ↦ z.val.1.2) he
  obtain ⟨x₀, rfl⟩ := hker x hx
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨x₀, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (congrArg Prod.fst (hloc x₀)).symm.trans (congrArg (fun z : cycles Q ↦ z.val.1.1) he)
  · exact (hv x₀).symm.trans (congrArg (fun z : cycles Q ↦ z.val.2) he)

/-- Each cocycle in the large square has a representative with zero
auxiliary component. Lift its auxiliary coordinate to a local boundary. -/
theorem auxiliaryMap_surjective (hs : Function.Surjective fun x ↦ (Q.loc x).2) :
    Function.Surjective (auxiliaryMap P Q i hglob hb hloc hv) := by
  intro t
  obtain ⟨y, rfl⟩ := (range (boundary Q)).mkQ_surjective t
  obtain ⟨x, hx⟩ := hs y.val.1.2
  let u := y - boundary Q x
  have hz : u.val.1.2 = 0 := by
    change y.val.1.2 - (Q.loc x).2 = 0
    exact sub_eq_zero.mpr hx.symm
  have he : (u.val.1.1, 0) = u.val.1 := Prod.ext rfl hz.symm
  let z : cycles P := ⟨(u.val.1.1, u.val.2), (mem_cycles P _).2 <| by
    change P.b u.val.1.1 = P.glob u.val.2
    rw [← hb, he, hglob]
    exact (mem_cycles Q _).1 u.property⟩
  have hzu : auxiliaryCycles P Q hglob hb z = u := Subtype.ext (Prod.ext he rfl)
  refine ⟨(range (boundary P)).mkQ z, ?_⟩
  change (range (boundary Q)).mkQ (auxiliaryCycles P Q hglob hb z) = _
  have hz' : (range (boundary Q)).mkQ (boundary Q x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (mem_range_self (boundary Q) x)
  rw [hzu, show u = y - boundary Q x from rfl, map_sub, hz', sub_zero]

/-- Degree-one cohomology of the arithmetic comparison is independent of
replacing the units at auxiliary places by their two-term resolutions. -/
def auxiliaryEquiv (hker : ∀ x, (Q.loc x).2 = 0 → x ∈ range i)
    (hs : Function.Surjective fun x ↦ (Q.loc x).2) : Nabla P ≃ₗ[R] Nabla Q :=
  LinearEquiv.ofBijective _ ⟨auxiliaryMap_injective P Q i hglob hb hloc hv hker,
    auxiliaryMap_surjective P Q i hglob hb hloc hv hs⟩

end Comparison

section Coefficients

variable {R A L₀ L₁ G₀ G₁ X W : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
  [AddCommGroup X] [Module R X] [AddCommGroup W] [Module R W]

/-- A square presentation of the coefficient-changed kernel differential
computes the Fitting ideal after arbitrary scalar extension. Only the
extended kernels need bases. -/
theorem fitting_of_kernel_det (P : TateSquare R L₀ L₁ G₀ G₁) (hv : Function.Surjective P.v)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Module.Basis ι A (A ⊗[R] ker P.v)) (B : Module.Basis ι A (A ⊗[R] ker P.b)) :
    ∃ hf : Module.Finite A (A ⊗[R] Nabla P), haveI := hf
      New.Selmer.fitt A (A ⊗[R] Nabla P) =
        Ideal.span {(toMatrix V B ((kernelDifferential P).baseChange A)).det} := by
  let d := kernelDifferential P
  let q := (kernelCokernelEquiv P hv).toLinearMap ∘ₗ (range d).mkQ
  have hq : Function.Surjective q := (kernelCokernelEquiv P hv).surjective.comp (range d).mkQ_surjective
  have he : Function.Exact d q := LinearEquiv.postcomp_exact_iff_exact.2 d.exact_map_mkQ_range
  have heA : Function.Exact (d.baseChange A) (q.baseChange A) := lTensor_exact A he hq
  let M := toMatrix V B (d.baseChange A)
  let π := q.baseChange A ∘ₗ B.equivFun.symm.toLinearMap
  have hπ : Function.Surjective π := (LinearMap.lTensor_surjective A hq).comp B.equivFun.symm.surjective
  have heM : Function.Exact M.toLin' π := by
    apply Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := V.equivFun) (e₂ := B.equivFun)
      (e₃ := LinearEquiv.refl A _) _ _ heA
    · exact LinearMap.ext fun x ↦ (d.baseChange A).toMatrix_mulVec_repr V B x
    · exact LinearMap.ext fun x ↦ congrArg (q.baseChange A) (B.equivFun.symm_apply_apply x)
  let := Module.Finite.of_surjective π hπ
  exact ⟨inferInstance, (New.Selmer.fitt_eq_of_linearEquiv (heM.linearEquivOfSurjective hπ)).symm.trans
    (New.Selmer.fitt_quotient_range_toLin' M)⟩

/-- A relation computed on the enlarged presentation supplies finiteness
and Fitting membership on the original cone, even at a nonflat quotient. -/
theorem auxiliary_fitting (P : TateSquare R L₀ L₁ G₀ G₁)
    (Q : TateSquare R X (L₁ × W) G₀ G₁) (i : L₀ →ₗ[R] X)
    (hglob : P.glob = Q.glob) (hb : ∀ l, Q.b (l, 0) = P.b l)
    (hloc : ∀ x, Q.loc (i x) = (P.loc x, 0)) (hv : ∀ x, Q.v (i x) = P.v x)
    (hker : ∀ x, (Q.loc x).2 = 0 → x ∈ range i)
    (hs : Function.Surjective fun x ↦ (Q.loc x).2)
    [Module.Finite A (A ⊗[R] Nabla Q)] {r : A}
    (hr : r ∈ New.Selmer.fitt A (A ⊗[R] Nabla Q)) :
    ∃ hf : Module.Finite A (A ⊗[R] Nabla P), haveI := hf
      r ∈ New.Selmer.fitt A (A ⊗[R] Nabla P) := by
  let e := LinearEquiv.baseChange R A _ _ (auxiliaryEquiv P Q i hglob hb hloc hv hker hs)
  let := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact ⟨inferInstance, (New.Selmer.fitt_eq_of_linearEquiv e).symm ▸ hr⟩

end Coefficients
end New.OddPart.RitterWeiss

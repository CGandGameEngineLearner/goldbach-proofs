import Conjectures.Liuxiv.WeilGroupDegree
import Conjectures.Liuxiv.LGroupHomomorphism
import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Prod

/-!
# Automorphic parameters from cuspidal support

Jihao Liu, liuxiv:2612.0205v2, Lemma 2.3(3), Proposition 2.4 and
(2.4)–(2.5), pp. 12–15. We work on the common Weil group, recording
unramifiedness by vanishing on inertia. Two explicit inputs describe the
untwisted cuspidal parameter and the choice of cuspidal support. The
arithmetic and analytic constructions underlying these inputs are separate.
-/

open Liuxiv.WeilGroupDegree Liuxiv.LGroupHomomorphism
open Liuxiv.FunctorialityFromReciprocity SemidirectProduct

namespace Liuxiv.AutomorphicParameterReduction

/-- Centrality and invariance under the splitting group are distinct requirements. -/
structure CentralInvariant {G Δ : Type*} [Group G] [Group Δ] (φG : Δ →* MulAut G) where
  val : G
  comm : ∀ g : G, val * g = g * val
  fixed : ∀ δ : Δ, φG δ val = val

section Center

variable {G Δ : Type*} [Group G] [Group Δ] {φG : Δ →* MulAut G}

theorem CentralInvariant.zpow_comm (z : CentralInvariant φG) (n : ℤ) (g : G) :
    z.val ^ n * g = g * z.val ^ n :=
  ((show Commute z.val g from z.comm g).zpow_left n).eq

theorem CentralInvariant.map_zpow (z : CentralInvariant φG) (δ : Δ) (n : ℤ) :
    φG δ (z.val ^ n) = z.val ^ n := by
  simp [z.fixed]

end Center

section Twist

variable {G Δ Γ : Type*} [Group G] [Group Δ] [Group Γ] (φG : Δ →* MulAut G)
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (z : CentralInvariant φG) (σ₀ : weilSubgroup c →* G ⋊[φG] Δ)
  (hσ₀ : ∀ w, (σ₀ w).right = p w)

/-- Positive geometric degree restores the character removed on the cuspidal side. -/
noncomputable def centralTwistParam : weilSubgroup c →* G ⋊[φG] Δ where
  toFun w := ⟨z.val ^ degInt c w * (σ₀ w).left, p w⟩
  map_one' := SemidirectProduct.ext (by simp [degInt_one]) (map_one p)
  map_mul' w t := by
    refine SemidirectProduct.ext ?_ (map_mul p w t)
    simp only [degInt_mul, zpow_add, map_mul, mul_left, hσ₀, z.map_zpow]
    simp only [mul_assoc]
    rw [← mul_assoc (z.val ^ degInt c t), z.zpow_comm _ (σ₀ w).left, mul_assoc]

theorem centralTwistParam_apply (w : weilSubgroup c) :
    centralTwistParam φG c p z σ₀ hσ₀ w =
      ⟨z.val ^ degInt c w * (σ₀ w).left, p w⟩ := rfl

theorem centralTwistParam_right (w : weilSubgroup c) :
    (centralTwistParam φG c p z σ₀ hσ₀ w).right = p w := rfl

theorem centralTwistParam_unramified (I : Subgroup (weilSubgroup c))
    (hI_ker : ∀ w ∈ I, c w.val = 1) (hσ₀_unram : ∀ w ∈ I, σ₀ w = 1) :
    ∀ w ∈ I, centralTwistParam φG c p z σ₀ hσ₀ w = 1 := by
  intro w hw
  have hd := (degInt_eq_zero_iff c w).mpr (hI_ker w hw)
  rw [centralTwistParam_apply, ← hσ₀ w, hσ₀_unram w hw, hd]
  exact SemidirectProduct.ext (by simp) rfl

theorem twistedConj_centralShift (δ : Δ) (d : ℤ) {x y : G}
    (hxy : TwistedConj φG δ x y) :
    TwistedConj φG δ (z.val ^ d * x) (z.val ^ d * y) := by
  obtain ⟨g, rfl⟩ := hxy
  refine ⟨g, ?_⟩
  rw [← mul_assoc, ← mul_assoc, z.zpow_comm d g, mul_assoc g]

/-- Multiplication by the central twist in the fixed Frobenius fibre. -/
def centralShiftClass (δ : Δ) (d : ℤ) :
    Quot (TwistedConj φG δ) → Quot (TwistedConj φG δ) :=
  Quot.lift (fun x => Quot.mk _ (z.val ^ d * x))
    (fun _ _ h => Quot.sound (twistedConj_centralShift φG z δ d h))

theorem centralShiftClass_mk (δ : Δ) (d : ℤ) (x : G) :
    centralShiftClass φG z δ d (Quot.mk _ x) = Quot.mk _ (z.val ^ d * x) := rfl

theorem centralShiftClass_add (δ : Δ) (d₁ d₂ : ℤ) (q : Quot (TwistedConj φG δ)) :
    centralShiftClass φG z δ d₁ (centralShiftClass φG z δ d₂ q) =
      centralShiftClass φG z δ (d₁ + d₂) q := by
  induction q using Quot.inductionOn with
  | _ x => rw [centralShiftClass_mk, centralShiftClass_mk, centralShiftClass_mk, zpow_add, mul_assoc]

theorem centralShiftClass_zero (δ : Δ) (q : Quot (TwistedConj φG δ)) :
    centralShiftClass φG z δ 0 q = q := by
  induction q using Quot.inductionOn with
  | _ x => rw [centralShiftClass_mk, zpow_zero, one_mul]

theorem centralShiftClass_cancel (δ : Δ) (d : ℤ) (q : Quot (TwistedConj φG δ)) :
    centralShiftClass φG z δ d (centralShiftClass φG z δ (-d) q) = q := by
  rw [centralShiftClass_add, add_neg_cancel, centralShiftClass_zero]

/-- Move only the first factor of the commuting product. -/
theorem centralTwistParam_jordan_decomp (w : weilSubgroup c) (s₀ u₀ : G)
    (hdecomp : σ₀ w = (⟨s₀, p w⟩ : G ⋊[φG] Δ) * inl u₀)
    (hcomm : Commute (⟨s₀, p w⟩ : G ⋊[φG] Δ) (inl u₀)) :
    centralTwistParam φG c p z σ₀ hσ₀ w =
      (⟨z.val ^ degInt c w * s₀, p w⟩ : G ⋊[φG] Δ) * inl u₀ ∧
    Commute (⟨z.val ^ degInt c w * s₀, p w⟩ : G ⋊[φG] Δ) (inl u₀) := by
  have h : centralTwistParam φG c p z σ₀ hσ₀ w =
      (⟨z.val ^ degInt c w * s₀, p w⟩ : G ⋊[φG] Δ) * inl u₀ := by
    rw [centralTwistParam_apply, hdecomp]
    exact SemidirectProduct.ext (mul_assoc _ _ _).symm (mul_one _).symm
  refine ⟨h, ?_⟩
  show _ * _ = _ * _
  rw [← h, centralTwistParam_apply, hdecomp, hcomm.eq]
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply]
    rw [← mul_assoc, z.zpow_comm _ u₀, mul_assoc]
  · exact (one_mul _).symm

/-- Formula (2.4) follows by cancelling the two opposite shifts of the Satake class. -/
theorem centralTwistParam_satake_eq (w : weilSubgroup c) (s₀ u₀ : G)
    (IsSemisimpleG IsUnipotentG : (G ⋊[φG] Δ) → Prop)
    (ssG : (G ⋊[φG] Δ) → (G ⋊[φG] Δ))
    (hss_unique : ∀ x s u, x = s * u → Commute s u →
      IsSemisimpleG s → IsUnipotentG u → ssG x = s)
    (hdecomp : σ₀ w = (⟨s₀, p w⟩ : G ⋊[φG] Δ) * inl u₀)
    (hcomm : Commute (⟨s₀, p w⟩ : G ⋊[φG] Δ) (inl u₀))
    (hzs : IsSemisimpleG ⟨z.val ^ degInt c w * s₀, p w⟩)
    (hu : IsUnipotentG (inl u₀))
    (satakeVal : Quot (TwistedConj φG (p w)))
    (hsat : Quot.mk (TwistedConj φG (p w)) s₀ =
      centralShiftClass φG z (p w) (-(degInt c w)) satakeVal) :
    Quot.mk (TwistedConj φG (p w)) (ssG (centralTwistParam φG c p z σ₀ hσ₀ w)).left =
      satakeVal := by
  obtain ⟨hm, hc⟩ :=
    centralTwistParam_jordan_decomp φG c p z σ₀ hσ₀ w s₀ u₀ hdecomp hcomm
  rw [hss_unique _ _ _ hm hc hzs hu]
  exact (congrArg (centralShiftClass φG z (p w) (degInt c w)) hsat).trans
    (centralShiftClass_cancel φG z _ _ _)

end Twist

section Levi

variable {W W₁ Δ M G : Type*} [Group W] [Group W₁] [Group Δ] [Group M] [Group G]
  (p : W →* Δ) (φM : Δ →* MulAut M) (φG : Δ →* MulAut G)
  (iM : M →* G) (heq : ∀ δ m, iM (φM δ m) = φG δ (iM m))

/-- The Levi map has trivial Weil cocycle. -/
def equivariantCocycleData : WeilCocycleData (φM.comp p) (φG.comp p) where
  f := iM
  a := fun _ => 1
  cocycle _ _ := by simp
  intertwine w m := by simp [heq]

def leviLift : (M ⋊[φM] Δ) →* (G ⋊[φG] Δ) where
  toFun x := ⟨iM x.left, x.right⟩
  map_one' := SemidirectProduct.ext (map_one iM) rfl
  map_mul' x y := SemidirectProduct.ext (by simp only [mul_left, map_mul, heq]) rfl

theorem leviLift_apply (m : M) (δ : Δ) :
    leviLift φM φG iM heq ⟨m, δ⟩ = ⟨iM m, δ⟩ := rfl

theorem leviLift_right (x : M ⋊[φM] Δ) :
    (leviLift φM φG iM heq x).right = x.right := rfl

theorem leviLift_comp_eq_transferParam (ρM : W →* M ⋊[φM] Δ)
    (hρM : ∀ w, (ρM w).right = p w) :
    (leviLift φM φG iM heq).comp ρM =
      transferParam p φM φG (equivariantCocycleData p φM φG iM heq) ρM hρM := by
  apply MonoidHom.ext
  intro w
  rw [MonoidHom.comp_apply, transferParam_apply]
  exact SemidirectProduct.ext (mul_one _).symm (hρM w)

/-- The class map in (2.5), with the splitting coordinate unchanged. -/
def leviFrobClass (δ : Δ) :
    Quot (TwistedConj φM δ) → Quot (TwistedConj φG δ) :=
  Quot.lift (fun x => Quot.mk _ (iM x)) (by
    intro x y h
    obtain ⟨g, rfl⟩ := h
    exact Quot.sound ⟨iM g, by rw [map_mul, map_mul, map_inv, heq]⟩)

theorem leviFrobClass_mk (δ : Δ) (m : M) :
    leviFrobClass φM φG iM heq δ (Quot.mk _ m) = Quot.mk _ (iM m) := rfl

theorem leviLift_jordan_decomp (x : M ⋊[φM] Δ) (s₀ u₀ : M) (δ : Δ)
    (hdecomp : x = (⟨s₀, δ⟩ : M ⋊[φM] Δ) * inl u₀)
    (hcomm : Commute (⟨s₀, δ⟩ : M ⋊[φM] Δ) (inl u₀)) :
    leviLift φM φG iM heq x = (⟨iM s₀, δ⟩ : G ⋊[φG] Δ) * inl (iM u₀) ∧
    Commute (⟨iM s₀, δ⟩ : G ⋊[φG] Δ) (inl (iM u₀)) := by
  rw [hdecomp, map_mul]
  exact ⟨rfl, hcomm.map (leviLift φM φG iM heq)⟩

theorem leviLift_res_unramified (res : W₁ →* W) (ρM : W →* M ⋊[φM] Δ)
    (I₁ : Subgroup W₁) (I₂ : Subgroup W)
    (hres_I : ∀ w ∈ I₁, res w ∈ I₂) (hρM_unram : ∀ u ∈ I₂, ρM u = 1) :
    ∀ w ∈ I₁, ((leviLift φM φG iM heq).comp (ρM.comp res)) w = 1 := by
  intro w hw
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hρM_unram _ (hres_I _ hw), map_one]

end Levi

section Assembly

/-- Explicit input of Step 1. The parameter extracted from the untwisted
cuspidal space has the *negative* shift of the given Satake class. The
central semisimplicity condition is local algebra, not a parameter theorem. -/
structure Prop24CuspidalData (Place : Type*) {Γ Δ M : Type*} (CuspRep : Type*)
    [Group Γ] [Group Δ] [Group M]
    (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
    (φM : Δ →* MulAut M) where
  inertia : Place → Subgroup (weilSubgroup c)
  inertia_le_ker : ∀ v, ∀ w ∈ inertia v, c w.val = 1
  frob : Place → weilSubgroup c
  MUnram : Place → Prop
  splitUnram : Place → Prop
  piSph : CuspRep → Place → Prop
  satakeM : CuspRep → (v : Place) → Quot (TwistedConj φM (p (frob v)))
  IsSemisimpleM : (M ⋊[φM] Δ) → Prop
  IsUnipotentM : M → Prop
  ssM : (M ⋊[φM] Δ) → (M ⋊[φM] Δ)
  ssM_unique : ∀ x s (u : M), x = s * inl u → Commute s (inl u) →
    IsSemisimpleM s → IsUnipotentM u → ssM x = s
  lafforgue_cusp : ∀ π, ∃ (z : CentralInvariant φM) (σ₀ : weilSubgroup c →* M ⋊[φM] Δ),
    (∀ w, (σ₀ w).right = p w) ∧
    (∀ v ∈ goodPlacesPi MUnram splitUnram (piSph π), ∀ w ∈ inertia v, σ₀ w = 1) ∧
    (∀ (n : ℤ) (s : M) (δ : Δ), IsSemisimpleM ⟨s, δ⟩ → IsSemisimpleM ⟨z.val ^ n * s, δ⟩) ∧
    ∀ v ∈ goodPlacesPi MUnram splitUnram (piSph π), ∃ s u : M,
      σ₀ (frob v) = (⟨s, p (frob v)⟩ : M ⋊[φM] Δ) * inl u ∧
      Commute (⟨s, p (frob v)⟩ : M ⋊[φM] Δ) (inl u) ∧
      IsSemisimpleM ⟨s, p (frob v)⟩ ∧ IsUnipotentM u ∧
      Quot.mk (TwistedConj φM (p (frob v))) (ssM (σ₀ (frob v))).left =
        centralShiftClass φM z (p (frob v)) (-(degInt c (frob v))) (satakeM π v)

/-- Proposition 2.4(2), the twist and the simultaneous class formula. -/
theorem prop24_cuspidal {Place Γ Δ M CuspRep : Type*} [Group Γ] [Group Δ] [Group M]
    (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
    (φM : Δ →* MulAut M) (ctx : Prop24CuspidalData Place CuspRep c p φM) (π : CuspRep) :
    ∃ (z : CentralInvariant φM) (σ₀ : weilSubgroup c →* M ⋊[φM] Δ)
      (hσ₀ : ∀ w, (σ₀ w).right = p w),
      (∀ w, (centralTwistParam φM c p z σ₀ hσ₀ w).right = p w) ∧
      (∀ v ∈ goodPlacesPi ctx.MUnram ctx.splitUnram (ctx.piSph π), ∀ w ∈ ctx.inertia v,
        centralTwistParam φM c p z σ₀ hσ₀ w = 1) ∧
      ∀ v ∈ goodPlacesPi ctx.MUnram ctx.splitUnram (ctx.piSph π), ∃ s u : M,
        centralTwistParam φM c p z σ₀ hσ₀ (ctx.frob v) =
          (⟨s, p (ctx.frob v)⟩ : M ⋊[φM] Δ) * inl u ∧
        Commute (⟨s, p (ctx.frob v)⟩ : M ⋊[φM] Δ) (inl u) ∧
        ctx.IsSemisimpleM ⟨s, p (ctx.frob v)⟩ ∧ ctx.IsUnipotentM u ∧
        ctx.satakeM π v = Quot.mk (TwistedConj φM (p (ctx.frob v))) s ∧
        Quot.mk (TwistedConj φM (p (ctx.frob v)))
          (ctx.ssM (centralTwistParam φM c p z σ₀ hσ₀ (ctx.frob v))).left = ctx.satakeM π v := by
  obtain ⟨z, σ₀, hσ₀, hI, hcentral, hF⟩ := ctx.lafforgue_cusp π
  refine ⟨z, σ₀, hσ₀, centralTwistParam_right φM c p z σ₀ hσ₀, ?_, ?_⟩
  · intro v hv
    exact centralTwistParam_unramified φM c p z σ₀ hσ₀ _ (ctx.inertia_le_ker v) (hI v hv)
  intro v hv
  obtain ⟨s, u, hd, hc, hs, hu, hsat⟩ := hF v hv
  rw [ctx.ssM_unique _ _ _ hd hc hs hu] at hsat
  obtain ⟨hd', hc'⟩ := centralTwistParam_jordan_decomp φM c p z σ₀ hσ₀ (ctx.frob v) s u hd hc
  have hs' := hcentral (degInt c (ctx.frob v)) _ _ hs
  have ht := centralTwistParam_satake_eq φM c p z σ₀ hσ₀ (ctx.frob v) s u
    ctx.IsSemisimpleM (fun y => ∃ a : M, y = inl a ∧ ctx.IsUnipotentM a) ctx.ssM
    (by
      rintro x b _ hx hcomm hb ⟨a, rfl, ha⟩
      exact ctx.ssM_unique x b a hx hcomm hb ha)
    hd hc hs' ⟨u, rfl, hu⟩ (ctx.satakeM π v) hsat
  refine ⟨_, u, hd', hc', hs', hu, ?_, ht⟩
  rw [ctx.ssM_unique _ _ _ hd' hc' hs' hu] at ht
  exact ht.symm

/-- The support is chosen *once* for π. The inclusion of opens and formula
(2.5) are the local consequences of the support theorem and Lemma 2.3.
The transfer of the two Jordan predicates is a separate algebraic input. -/
structure Prop24SupportData (Place : Type*) {Γ Δ M G : Type*} (CuspRepM RepG : Type*)
    [Group Γ] [Group Δ] [Group M] [Group G] (c : Γ →* Multiplicative ProfiniteInt)
    (p : weilSubgroup c →* Δ) (φM : Δ →* MulAut M) (φG : Δ →* MulAut G)
    (iM : M →* G) (heq : ∀ δ m, iM (φM δ m) = φG δ (iM m)) where
  cusp : Prop24CuspidalData Place CuspRepM c p φM
  GUnram : Place → Prop
  piSphG : RepG → Place → Prop
  satakeG : RepG → (v : Place) → Quot (TwistedConj φG (p (cusp.frob v)))
  IsSemisimpleG : (G ⋊[φG] Δ) → Prop
  IsUnipotentG : G → Prop
  map_semisimple : ∀ x, cusp.IsSemisimpleM x → IsSemisimpleG (leviLift φM φG iM heq x)
  map_unipotent : ∀ u, cusp.IsUnipotentM u → IsUnipotentG (iM u)
  cuspidal_support : ∀ π, ∃ π' : CuspRepM,
    goodPlacesPi GUnram cusp.splitUnram (piSphG π) ⊆
      goodPlacesPi cusp.MUnram cusp.splitUnram (cusp.piSph π') ∧
    ∀ v ∈ goodPlacesPi GUnram cusp.splitUnram (piSphG π),
      satakeG π v = leviFrobClass φM φG iM heq (p (cusp.frob v)) (cusp.satakeM π' v)

/-- Proposition 2.4(3) to (1), on the full set of good input places.
All parameters here are pulled back to the same Weil group. -/
theorem prop24_of_cuspidal_support {Place Γ Δ M G CuspRepM RepG : Type*}
    [Group Γ] [Group Δ] [Group M] [Group G] (c : Γ →* Multiplicative ProfiniteInt)
    (p : weilSubgroup c →* Δ) (φM : Δ →* MulAut M) (φG : Δ →* MulAut G)
    (iM : M →* G) (heq : ∀ δ m, iM (φM δ m) = φG δ (iM m))
    (ctx : Prop24SupportData Place CuspRepM RepG c p φM φG iM heq) (π : RepG) :
    ∃ ρπ : weilSubgroup c →* G ⋊[φG] Δ, (∀ w, (ρπ w).right = p w) ∧
      (∀ v ∈ goodPlacesPi ctx.GUnram ctx.cusp.splitUnram (ctx.piSphG π),
        ∀ w ∈ ctx.cusp.inertia v, ρπ w = 1) ∧
      ∀ v ∈ goodPlacesPi ctx.GUnram ctx.cusp.splitUnram (ctx.piSphG π), ∃ s u : G,
        ρπ (ctx.cusp.frob v) = (⟨s, p (ctx.cusp.frob v)⟩ : G ⋊[φG] Δ) * inl u ∧
        Commute (⟨s, p (ctx.cusp.frob v)⟩ : G ⋊[φG] Δ) (inl u) ∧
        ctx.IsSemisimpleG ⟨s, p (ctx.cusp.frob v)⟩ ∧ ctx.IsUnipotentG u ∧
        ctx.satakeG π v = Quot.mk (TwistedConj φG (p (ctx.cusp.frob v))) s := by
  obtain ⟨π', hsub, he⟩ := ctx.cuspidal_support π
  obtain ⟨z, σ₀, hσ₀, hover, hI, hF⟩ := prop24_cuspidal c p φM ctx.cusp π'
  let ρM := centralTwistParam φM c p z σ₀ hσ₀
  refine ⟨(leviLift φM φG iM heq).comp ρM, hover, ?_, ?_⟩
  · intro v hv
    exact leviLift_res_unramified φM φG iM heq (MonoidHom.id _) ρM _ _
      (fun _ hw => hw) (hI v (hsub hv))
  intro v hv
  obtain ⟨s, u, hd, hc, hs, hu, hsat, _⟩ := hF v (hsub hv)
  obtain ⟨hd', hc'⟩ := leviLift_jordan_decomp φM φG iM heq _ s u _ hd hc
  refine ⟨iM s, iM u, hd', hc', ctx.map_semisimple _ hs, ctx.map_unipotent u hu, ?_⟩
  rw [he v hv, hsat, leviFrobClass_mk]

end Assembly

section Example

open Equiv

/-- The first factor is fixed. On the second factor, even permutations act
trivially and odd ones conjugate by a transposition. -/
def prodSignAction : Perm (Fin 3) →* MulAut (Multiplicative ℤ × Perm (Fin 3)) where
  toFun δ := MulEquiv.prodCongr (MulEquiv.refl _) (signConjAction δ)
  map_one' := by
    apply DFunLike.ext
    intro x
    rw [map_one]
    rfl
  map_mul' a b := by
    apply DFunLike.ext
    intro x
    rw [map_mul]
    rfl

def prodCenterElement : CentralInvariant prodSignAction where
  val := (Multiplicative.ofAdd 1, 1)
  comm g := Prod.ext (mul_comm _ g.1) ((one_mul g.2).trans (mul_one g.2).symm)
  fixed δ := Prod.ext rfl (map_one (signConjAction δ))

theorem prodCenterElement_ne_one : prodCenterElement.val ≠ 1 := by
  intro h
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg (fun x => x.1.toAdd) h)

theorem prodSignAction_nontrivial : ∃ δ : Perm (Fin 3), prodSignAction δ ≠ 1 := by
  obtain ⟨δ, hδ⟩ := signConjAction_nontrivial
  refine ⟨δ, fun h => hδ ?_⟩
  apply DFunLike.ext
  intro t
  exact congrArg Prod.snd (DFunLike.congr_fun h (1, t))

theorem centralShiftClass_nontrivial_deg_one :
    centralShiftClass prodSignAction prodCenterElement 1 1 (Quot.mk _ 1) ≠ Quot.mk _ 1 := by
  let pr : Quot (TwistedConj prodSignAction 1) → Multiplicative ℤ :=
    Quot.lift Prod.fst (by
      intro x y h
      obtain ⟨g, rfl⟩ := h
      simp [mul_comm g.1 x.1])
  rw [centralShiftClass_mk, zpow_one, mul_one]
  intro he
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg (fun q => (pr q).toAdd) he)

end Example

end Liuxiv.AutomorphicParameterReduction

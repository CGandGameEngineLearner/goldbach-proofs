import Conjectures.Liuxiv.LGroupHomomorphism
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Perm.Sign

/-!
# From quasi-split reciprocity to functoriality

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1 (pp. 7–9), Propositions 2.4(1)
and 2.5 (pp. 13–16), and the proof of Theorem 1.2 (p. 391).

Here G and H denote the dual groups, with coefficients already identified
using ι. A Frobenius class is taken under the dual group, not the whole
semidirect product. We keep the arithmetic and Jordan-theoretic inputs
explicit in `FunctorialityReductionData`.
-/

namespace Liuxiv.FunctorialityFromReciprocity

open SemidirectProduct Liuxiv.LGroupHomomorphism

section Splitting

variable {H Δ : Type*} [Group H] [Group Δ] (φH : Δ →* MulAut H)
  {Δ₀ : Subgroup Δ} [Δ₀.Normal] (hΔ₀ : Δ₀ ≤ φH.ker)

/-- Factoring the splitting action through any normal subgroup acting trivially. -/
def descendAction : (Δ ⧸ Δ₀) →* MulAut H :=
  QuotientGroup.lift Δ₀ φH hΔ₀

theorem descendAction_mk (δ : Δ) :
    descendAction φH hΔ₀ (QuotientGroup.mk δ) = φH δ := rfl

/-- Only the splitting coordinate changes. -/
def splittingQuotientHom :
    (H ⋊[φH] Δ) →* (H ⋊[descendAction φH hΔ₀] (Δ ⧸ Δ₀)) :=
  SemidirectProduct.map (MonoidHom.id H) (QuotientGroup.mk' Δ₀)
    (fun _ => MonoidHom.ext fun _ => rfl)

theorem splittingQuotientHom_apply (h : H) (δ : Δ) :
    splittingQuotientHom φH hΔ₀ ⟨h, δ⟩ = ⟨h, QuotientGroup.mk δ⟩ := rfl

theorem splittingQuotientHom_surjective :
    Function.Surjective (splittingQuotientHom φH hΔ₀) := by
  rintro ⟨h, q⟩
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective Δ₀ q
  exact ⟨⟨h, δ⟩, rfl⟩

/-- In a fixed fibre the lift uses the specified δ, with no choice of section. -/
def splittingCosetEquiv (δ : Δ) :
    {x : H ⋊[φH] Δ // x.right = δ} ≃
      {y : H ⋊[descendAction φH hΔ₀] (Δ ⧸ Δ₀) // y.right = QuotientGroup.mk δ} where
  toFun x := ⟨splittingQuotientHom φH hΔ₀ x.val, congrArg (QuotientGroup.mk' Δ₀) x.property⟩
  invFun y := ⟨⟨y.val.left, δ⟩, rfl⟩
  left_inv x := Subtype.ext (SemidirectProduct.ext rfl x.property.symm)
  right_inv y := Subtype.ext (SemidirectProduct.ext rfl y.property.symm)

theorem splittingCosetEquiv_apply (δ : Δ) (x : {x : H ⋊[φH] Δ // x.right = δ}) :
    (splittingCosetEquiv φH hΔ₀ δ x).1 = splittingQuotientHom φH hΔ₀ x.1 := rfl

theorem conjByDual_iff_twistedConj (δ : Δ) (x y : H) :
    (∃ g : H, inl g * (⟨x, δ⟩ : H ⋊[φH] Δ) * (inl g)⁻¹ = ⟨y, δ⟩) ↔
      TwistedConj φH δ x y := by
  have calcConj (g : H) :
      inl g * (⟨x, δ⟩ : H ⋊[φH] Δ) * (inl g)⁻¹ = ⟨g * x * (φH δ g)⁻¹, δ⟩ := by
    rw [← map_inv]
    apply SemidirectProduct.ext <;> simp
  constructor
  · rintro ⟨g, hg⟩
    rw [calcConj] at hg
    exact ⟨g, congrArg SemidirectProduct.left hg.symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, calcConj g⟩

theorem twistedConj_iff_quotient (δ : Δ) (x y : H) :
    TwistedConj φH δ x y ↔
      TwistedConj (descendAction φH hΔ₀) (QuotientGroup.mk δ) x y := Iff.rfl

/-- The relations on the dual coordinates are definitionally equal. -/
def splittingFrobClassEquiv (δ : Δ) :
    Quot (TwistedConj φH δ) ≃
      Quot (TwistedConj (descendAction φH hΔ₀) (QuotientGroup.mk δ)) :=
  Equiv.refl _

theorem splittingFrobClassEquiv_mk (δ : Δ) (x : H) :
    splittingFrobClassEquiv φH hΔ₀ δ (Quot.mk _ x) = Quot.mk _ x := rfl

end Splitting

theorem splittingQuotientHom_trivial_on_subgroup {W H Δ : Type*} [Group W] [Group H] [Group Δ]
    (φH : Δ →* MulAut H) {Δ₀ : Subgroup Δ} [Δ₀.Normal] (hΔ₀ : Δ₀ ≤ φH.ker)
    (ρ : W →* H ⋊[φH] Δ) (I : Subgroup W) (hI : ∀ w ∈ I, ρ w = 1) :
    ∀ w ∈ I, (splittingQuotientHom φH hΔ₀).comp ρ w = 1 := by
  intro w hw
  rw [MonoidHom.comp_apply, hI w hw, map_one]

section Transfer

variable {W Δ G H : Type*} [Group W] [Group Δ] [Group G] [Group H]
  (p : W →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))
  (ρπ : W →* G ⋊[φG] Δ) (hρπ : ∀ w, (ρπ w).right = p w)

/-- Proposition 2.5, Step 1. The cocycle lives on W and need not descend to Δ. -/
def transferParam : W →* H ⋊[φH] Δ where
  toFun w := ⟨cosetMap d w (ρπ w).left, p w⟩
  map_one' := SemidirectProduct.ext (by simp [cosetMap, cocycle_one]) (map_one p)
  map_mul' w t := by
    refine SemidirectProduct.ext ?_ (map_mul p w t)
    simp only [cosetMap, map_mul, mul_left, hρπ, d.cocycle]
    have hf := d.intertwine w (ρπ t).left
    simp only [MonoidHom.comp_apply] at hf
    rw [hf, MonoidHom.comp_apply]
    group

theorem transferParam_apply (w : W) :
    transferParam p φG φH d ρπ hρπ w = ⟨cosetMap d w (ρπ w).left, p w⟩ := rfl

theorem transferParam_right (w : W) :
    (transferParam p φG φH d ρπ hρπ w).right = p w := rfl

theorem transferParam_unramified (I : Subgroup W) (hρ : ∀ w ∈ I, ρπ w = 1)
    (ha : ∀ w ∈ I, d.a w = 1) : ∀ w ∈ I, transferParam p φG φH d ρπ hρπ w = 1 := by
  intro w hw
  rw [transferParam_apply, ← hρπ w, hρ w hw]
  exact SemidirectProduct.ext (by simp [cosetMap, ha w hw]) rfl

/-- The induced map on conjugacy classes in the fibre of the chosen w. -/
def rFrobClass (w : W) :
    Quot (TwistedConj φG (p w)) → Quot (TwistedConj φH (p w)) :=
  Quot.lift (fun x => Quot.mk _ (cosetMap d w x))
    (fun _ _ h => Quot.sound (cosetMap_twistedConj d w h))

theorem rFrobClass_mk (w : W) (x : G) :
    rFrobClass p φG φH d w (Quot.mk _ x) = Quot.mk _ (cosetMap d w x) := rfl

/-- Step 3, before invoking any properties of semisimplicity or unipotence.
The intertwining identity transports multiplication on the right by u₀.
Multiplication on the left uses only that f is a homomorphism. -/
theorem transferParam_jordan_decomp (w : W) (s₀ u₀ : G)
    (hdecomp : ρπ w = (⟨s₀, p w⟩ : G ⋊[φG] Δ) * inl u₀)
    (hcomm : Commute (⟨s₀, p w⟩ : G ⋊[φG] Δ) (inl u₀)) :
    transferParam p φG φH d ρπ hρπ w =
        (⟨cosetMap d w s₀, p w⟩ : H ⋊[φH] Δ) * inl (d.f u₀) ∧
    Commute (⟨cosetMap d w s₀, p w⟩ : H ⋊[φH] Δ) (inl (d.f u₀)) := by
  have hf := d.intertwine w u₀
  simp only [MonoidHom.comp_apply] at hf
  have hright : transferParam p φG φH d ρπ hρπ w =
      (⟨cosetMap d w s₀, p w⟩ : H ⋊[φH] Δ) * inl (d.f u₀) := by
    rw [transferParam_apply, hdecomp]
    refine SemidirectProduct.ext ?_ (by simp)
    simp only [cosetMap, mul_left, left_inl, map_mul, hf]
    group
  refine ⟨hright, ?_⟩
  show _ * _ = _ * _
  rw [← hright, transferParam_apply, hdecomp, hcomm.eq]
  apply SemidirectProduct.ext <;> simp [cosetMap, mul_assoc]

theorem transferParam_ss_eq (w : W) (s₀ u₀ : G)
    (IsSemisimpleH IsUnipotentH : (H ⋊[φH] Δ) → Prop)
    (ssH : (H ⋊[φH] Δ) → (H ⋊[φH] Δ))
    (hss_unique : ∀ x s u, x = s * u → Commute s u →
      IsSemisimpleH s → IsUnipotentH u → ssH x = s)
    (hdecomp : ρπ w = (⟨s₀, p w⟩ : G ⋊[φG] Δ) * inl u₀)
    (hcomm : Commute (⟨s₀, p w⟩ : G ⋊[φG] Δ) (inl u₀))
    (hrs : IsSemisimpleH ⟨cosetMap d w s₀, p w⟩) (hfu : IsUnipotentH (inl (d.f u₀))) :
    ssH (transferParam p φG φH d ρπ hρπ w) = ⟨cosetMap d w s₀, p w⟩ := by
  obtain ⟨hmul, hc⟩ := transferParam_jordan_decomp p φG φH d ρπ hρπ w s₀ u₀ hdecomp hcomm
  exact hss_unique _ _ _ hmul hc hrs hfu

end Transfer

section Places

variable {Place : Type*}

/-- All good input places, with no exceptional subset removed. -/
def goodPlaces12 (GUnram HUnram aUnram piSph : Place → Prop) : Set Place :=
  {v | GUnram v ∧ HUnram v ∧ aUnram v ∧ piSph v}

/-- The open for the chosen hyperspecial subgroups in Proposition 2.4. -/
def goodPlacesPi (GUnram splitUnram piSph : Place → Prop) : Set Place :=
  {v | GUnram v ∧ splitUnram v ∧ piSph v}

/-- The entire open for reciprocity on the target side. -/
def goodPlaces13 (HUnram paramUnram : Place → Prop) : Set Place :=
  {v | HUnram v ∧ paramUnram v}

theorem goodPlaces12_subset_pi (GUnram HUnram aUnram piSph splitUnram : Place → Prop)
    (hsplit : ∀ v, GUnram v → HUnram v → splitUnram v) :
    goodPlaces12 GUnram HUnram aUnram piSph ⊆ goodPlacesPi GUnram splitUnram piSph := by
  rintro v ⟨hG, hH, _, hπ⟩
  exact ⟨hG, hsplit v hG hH, hπ⟩

end Places

theorem goodPlaces12_subset_13 {Place W Δ G H : Type*}
    [Group W] [Group Δ] [Group G] [Group H]
    (p : W →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
    {Δ₀ : Subgroup Δ} [Δ₀.Normal] (hΔ₀ : Δ₀ ≤ φH.ker)
    (d : WeilCocycleData (φG.comp p) (φH.comp p))
    (ρπ : W →* G ⋊[φG] Δ) (hρπ : ∀ w, (ρπ w).right = p w)
    (inertia : Place → Subgroup W) (GUnram HUnram piSph splitUnram : Place → Prop)
    (hsplit : ∀ v, GUnram v → HUnram v → splitUnram v)
    (hρπ_unram : ∀ v ∈ goodPlacesPi GUnram splitUnram piSph, ∀ w ∈ inertia v, ρπ w = 1) :
    goodPlaces12 GUnram HUnram (fun v => ∀ w ∈ inertia v, d.a w = 1) piSph ⊆
      goodPlaces13 HUnram (fun v => ∀ w ∈ inertia v,
        (splittingQuotientHom φH hΔ₀).comp (transferParam p φG φH d ρπ hρπ) w = 1) := by
  intro v hv
  have hvπ := goodPlaces12_subset_pi _ _ _ _ _ hsplit hv
  exact ⟨hv.2.1, splittingQuotientHom_trivial_on_subgroup φH hΔ₀ _ (inertia v)
    (transferParam_unramified p φG φH d ρπ hρπ _ (hρπ_unram v hvπ) hv.2.2.1)⟩

/-- Inputs to the reduction on p. 391. RepG and RepH range over irreducible
automorphic representations. At every input place where a hyperspecial
fixed vector exists we use such a subgroup for π. The target uses H(Oᵥ).
Frobenius is geometric and Satake uses volume one and the positive square
root as in Set-up 2.1. Values outside the spherical loci are immaterial.

The hypotheses on Jordan factors are separated from the global parameter
conditions. In particular `prop24` only speaks about G, `prop25_semisimple`
does not assert the Satake identity, and `theorem13` knows no input π. -/
structure FunctorialityReductionData (Place : Type*) {W Δ G H : Type*} (RepG RepH : Type*)
    [Group W] [Group Δ] [Group G] [Group H]
    (p : W →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
    {Δ₀ : Subgroup Δ} [Δ₀.Normal] (hΔ₀ : Δ₀ ≤ φH.ker)
    (d : WeilCocycleData (φG.comp p) (φH.comp p)) where
  inertia : Place → Subgroup W
  frob : Place → W
  GUnram : Place → Prop
  HUnram : Place → Prop
  splitUnram : Place → Prop
  hsplit : ∀ v, GUnram v → HUnram v → splitUnram v
  piSph : RepG → Place → Prop
  HSph : RepH → Place → Prop
  satakeG : RepG → (v : Place) → Quot (TwistedConj φG (p (frob v)))
  satakeH : RepH → (v : Place) → Quot (TwistedConj φH (p (frob v)))
  IsSemisimpleG : (G ⋊[φG] Δ) → Prop
  IsUnipotentG : G → Prop
  IsSemisimpleH : (H ⋊[φH] Δ) → Prop
  IsUnipotentH : (H ⋊[φH] Δ) → Prop
  ssH : (H ⋊[φH] Δ) → (H ⋊[φH] Δ)
  ssH_unique : ∀ x s u, x = s * u → Commute s u →
    IsSemisimpleH s → IsUnipotentH u → ssH x = s
  ssHQuot : (H ⋊[descendAction φH hΔ₀] (Δ ⧸ Δ₀)) → (H ⋊[descendAction φH hΔ₀] (Δ ⧸ Δ₀))
  ssHQuot_compat : ∀ x, ssHQuot (splittingQuotientHom φH hΔ₀ x) =
    splittingQuotientHom φH hΔ₀ (ssH x)
  /-- Set-up 2.1(5), at precisely the places to which it applies. -/
  map_semisimple : ∀ v, GUnram v → HUnram v → (∀ w ∈ inertia v, d.a w = 1) →
    ∀ s : G, IsSemisimpleG ⟨s, p (frob v)⟩ →
      IsSemisimpleH ⟨cosetMap d (frob v) s, p (frob v)⟩
  map_unipotent : ∀ u : G, IsUnipotentG u → IsUnipotentH (inl (d.f u))
  /-- Analytic and algebraic conditions on the source Weil parameter on its open. -/
  IsWeilG : Set Place → (W →* G ⋊[φG] Δ) → Prop
  IsSemisimpleParamHQuot : (W →* H ⋊[descendAction φH hΔ₀] (Δ ⧸ Δ₀)) → Prop
  /-- Proposition 2.4(1), with (2.4) written using a commuting Jordan decomposition. -/
  prop24 : ∀ π : RepG, ∃ ρπ : W →* G ⋊[φG] Δ,
    (∀ w, (ρπ w).right = p w) ∧
    IsWeilG (goodPlacesPi GUnram splitUnram (piSph π)) ρπ ∧
    (∀ v ∈ goodPlacesPi GUnram splitUnram (piSph π), ∀ w ∈ inertia v, ρπ w = 1) ∧
    ∀ v ∈ goodPlacesPi GUnram splitUnram (piSph π), ∃ s u : G,
      ρπ (frob v) = (⟨s, p (frob v)⟩ : G ⋊[φG] Δ) * inl u ∧
      Commute (⟨s, p (frob v)⟩ : G ⋊[φG] Δ) (inl u) ∧
      IsSemisimpleG ⟨s, p (frob v)⟩ ∧ IsUnipotentG u ∧ satakeG π v = Quot.mk _ s
  /-- Proposition 2.5, global parameter input after projection to the H action. -/
  prop25_semisimple : ∀ (π : RepG) (ρπ : W →* G ⋊[φG] Δ) (hρπ : ∀ w, (ρπ w).right = p w),
    IsWeilG (goodPlacesPi GUnram splitUnram (piSph π)) ρπ →
    (∀ v ∈ goodPlacesPi GUnram splitUnram (piSph π), ∀ w ∈ inertia v, ρπ w = 1) →
    IsSemisimpleParamHQuot
      ((splittingQuotientHom φH hΔ₀).comp (transferParam p φG φH d ρπ hρπ))
  /-- The existence part of Theorem 1.3, in the target splitting quotient. -/
  theorem13 : ∀ ρ : W →* H ⋊[descendAction φH hΔ₀] (Δ ⧸ Δ₀),
    (∀ w, (ρ w).right = QuotientGroup.mk (p w)) → IsSemisimpleParamHQuot ρ →
    ∃ Pi : RepH, ∀ v ∈ goodPlaces13 HUnram (fun v => ∀ w ∈ inertia v, ρ w = 1),
      HSph Pi v ∧ splittingFrobClassEquiv φH hΔ₀ (p (frob v)) (satakeH Pi v) =
        Quot.mk _ (ssHQuot (ρ (frob v))).left

/-- Theorem 1.3 implies Theorem 1.2 under the inputs above.
The witness Pi is chosen once, before v. -/
theorem functoriality_of_reciprocity {Place W Δ G H RepG RepH : Type*}
    [Group W] [Group Δ] [Group G] [Group H]
    (p : W →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
    {Δ₀ : Subgroup Δ} [Δ₀.Normal] (hΔ₀ : Δ₀ ≤ φH.ker)
    (d : WeilCocycleData (φG.comp p) (φH.comp p))
    (ctx : FunctorialityReductionData Place RepG RepH p φG φH hΔ₀ d) (π : RepG) :
    ∃ Pi : RepH, ∀ v ∈ goodPlaces12 ctx.GUnram ctx.HUnram
        (fun v => ∀ w ∈ ctx.inertia v, d.a w = 1) (ctx.piSph π),
      ctx.HSph Pi v ∧
        ctx.satakeH Pi v = rFrobClass p φG φH d (ctx.frob v) (ctx.satakeG π v) := by
  obtain ⟨ρπ, hρπ, hWeil, hI, hlocal⟩ := ctx.prop24 π
  have hss := ctx.prop25_semisimple π ρπ hρπ hWeil hI
  obtain ⟨Pi, hPi⟩ := ctx.theorem13 _ (fun _ => rfl) hss
  refine ⟨Pi, ?_⟩
  intro v hv
  have hvπ := goodPlaces12_subset_pi _ _ _ _ _ ctx.hsplit hv
  have hvH := goodPlaces12_subset_13 p φG φH hΔ₀ d ρπ hρπ ctx.inertia
    ctx.GUnram ctx.HUnram (ctx.piSph π) ctx.splitUnram ctx.hsplit hI hv
  obtain ⟨hsph, heq⟩ := hPi v hvH
  obtain ⟨s, u, hmul, hc, hs, hu, hsat⟩ := hlocal v hvπ
  -- Equation (25.11), before passing to the target splitting field.
  have hj := transferParam_ss_eq p φG φH d ρπ hρπ (ctx.frob v) s u
    ctx.IsSemisimpleH ctx.IsUnipotentH ctx.ssH ctx.ssH_unique hmul hc
    (ctx.map_semisimple v hv.1 hv.2.1 hv.2.2.1 s hs) (ctx.map_unipotent u hu)
  refine ⟨hsph, (splittingFrobClassEquiv φH hΔ₀ (p (ctx.frob v))).injective ?_⟩
  rw [heq, MonoidHom.comp_apply, ctx.ssHQuot_compat, hj, hsat, rFrobClass_mk,
    splittingFrobClassEquiv_mk, splittingQuotientHom_apply]

section SignExample

open Equiv Equiv.Perm

/-- The sign representation into the subgroup generated by (01). -/
private def signSwap : Perm (Fin 3) →* Perm (Fin 3) where
  toFun σ := if sign σ = 1 then 1 else swap 0 1
  map_one' := by simp
  map_mul' σ τ := by
    have hsq : (swap 0 1 : Perm (Fin 3)) * swap 0 1 = 1 := by decide
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [map_mul]
    rcases Int.units_eq_one_or (sign σ) with hσ | hσ <;>
      rcases Int.units_eq_one_or (sign τ) with hτ | hτ <;> simp [hσ, hτ, hne, hsq]

/-- Even permutations act trivially and odd ones conjugate by (01). -/
def signConjAction : Perm (Fin 3) →* MulAut (Perm (Fin 3)) :=
  MulAut.conj.comp signSwap

private theorem conj_swap_ne_one :
    MulAut.conj (swap 0 1 : Perm (Fin 3)) ≠ 1 := by
  intro h
  have bad := DFunLike.congr_fun h (swap 1 2)
  have e := congrArg (fun σ : Perm (Fin 3) => σ 0) bad
  exact (by decide : (2 : Fin 3) ≠ 0) e

/-- The kernel is exactly A₃, the kernel of the sign character. -/
theorem signConjAction_ker_eq : signConjAction.ker = (sign : Perm (Fin 3) →* ℤˣ).ker := by
  ext σ
  change MulAut.conj (if sign σ = 1 then (1 : Perm (Fin 3)) else swap 0 1) = 1 ↔ sign σ = 1
  by_cases h : sign σ = 1 <;> simp [h, conj_swap_ne_one]

theorem signConjAction_ker_nontrivial : ∃ σ : Perm (Fin 3), σ ≠ 1 ∧ σ ∈ signConjAction.ker := by
  refine ⟨swap 0 1 * swap 1 2, by decide, ?_⟩
  rw [signConjAction_ker_eq, MonoidHom.mem_ker, map_mul,
    sign_swap (by decide : (0 : Fin 3) ≠ 1), sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  simp

theorem signConjAction_nontrivial : ∃ σ : Perm (Fin 3), signConjAction σ ≠ 1 := by
  refine ⟨swap 0 1, ?_⟩
  change swap 0 1 ∉ signConjAction.ker
  rw [signConjAction_ker_eq, MonoidHom.mem_ker, sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  decide

/-- The induced action on the quotient still moves an element of S₃. -/
theorem signConjAction_quotient_nontrivial :
    ∃ δ : Perm (Fin 3) ⧸ signConjAction.ker, descendAction signConjAction le_rfl δ ≠ 1 := by
  obtain ⟨σ, hσ⟩ := signConjAction_nontrivial
  exact ⟨QuotientGroup.mk σ, hσ⟩

end SignExample

end Liuxiv.FunctorialityFromReciprocity

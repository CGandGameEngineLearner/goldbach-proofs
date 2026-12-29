import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# Simple-factor orbits and the centralizer of a parameter

Jihao Liu, liuxiv:2612.0205v2, Proposition 2.7(1)–(2), pp. 17–18.

The parameter acts on a fibre by transport followed by inner conjugation.
A section fixed under this action is determined by a stabilizer-fixed value.
The same argument works for the linear fibres on p. 18. No finiteness of
the acting groups, the orbits, or the family of orbits is needed.

These are statements about groups and modules. Identifying the factors
geometrically, controlling Zariski closures, and passing from a zero Lie
algebra to a finite algebraic group are separate steps.
-/

namespace Liuxiv.SimpleFactorOrbitCentralizer

open SemidirectProduct

/-- The automorphism `φ d s` goes from the fibre at `s` to the fibre at `σ d s`. -/
structure FactorPermAction (S G Δ : Type*) [Group G] [Group Δ] where
  σ : Δ →* Equiv.Perm S
  φ : Δ → S → (G ≃* G)
  φ_one : ∀ s x, φ 1 s x = x
  φ_mul : ∀ d e s x, φ (d * e) s x = φ d (σ e s) (φ e s x)

section Action

variable {S G Δ ΓP : Type*} [Group G] [Group Δ] [Group ΓP] (act : FactorPermAction S G Δ)

theorem FactorPermAction.φ_inv_apply (δ : Δ) (s : S) (g : G) :
    act.φ δ (act.σ δ⁻¹ s) (act.φ δ⁻¹ s g) = g := by
  rw [← act.φ_mul, mul_inv_cancel, act.φ_one]

theorem FactorPermAction.φ_apply_inv (δ : Δ) (s : S) (g : G) :
    act.φ δ⁻¹ (act.σ δ s) (act.φ δ s g) = g := by
  rw [← act.φ_mul, inv_mul_cancel, act.φ_one]

private def shift (δ : Δ) (x : S → G) (t : S) : G :=
  act.φ δ (act.σ δ⁻¹ t) (x (act.σ δ⁻¹ t))

private theorem shift_image (δ : Δ) (x : S → G) (s : S) :
    shift act δ x (act.σ δ s) = act.φ δ s (x s) := by
  simp [shift]

private theorem shift_one (x : S → G) : shift act 1 x = x := by
  funext s
  simp [shift, act.φ_one]

private theorem shift_mul (d e : Δ) (x : S → G) :
    shift act (d * e) x = shift act d (shift act e x) := by
  funext t
  obtain ⟨s, rfl⟩ := (act.σ (d * e)).surjective t
  rw [shift_image, act.φ_mul, map_mul, Equiv.Perm.mul_apply, shift_image, shift_image]

/-- Transport a tuple, permuting coordinates and acting on each fibre. -/
def productAction : Δ →* MulAut (S → G) where
  toFun d := {
    toFun := shift act d
    invFun := shift act d⁻¹
    left_inv := fun x => by rw [← shift_mul, inv_mul_cancel, shift_one]
    right_inv := fun x => by rw [← shift_mul, mul_inv_cancel, shift_one]
    map_mul' := fun x y => by funext s; simp [shift] }
  map_one' := MulEquiv.ext (shift_one act)
  map_mul' d e := MulEquiv.ext (shift_mul act d e)

theorem productAction_apply (δ : Δ) (x : S → G) (t : S) :
    productAction act δ x t = act.φ δ (act.σ δ⁻¹ t) (x (act.σ δ⁻¹ t)) := rfl

theorem productAction_apply_image (δ : Δ) (x : S → G) (s : S) :
    productAction act δ x (act.σ δ s) = act.φ δ s (x s) :=
  shift_image act δ x s

private def stabilizerOf {P : Type*} [Group P] (σ : P →* Equiv.Perm S) (s₀ : S) :
    Subgroup P where
  carrier := {d | σ d s₀ = s₀}
  one_mem' := by simp
  mul_mem' := by
    intro d e hd he
    change σ d s₀ = s₀ at hd
    change σ e s₀ = s₀ at he
    change σ (d * e) s₀ = s₀
    rw [map_mul, Equiv.Perm.mul_apply, he, hd]
  inv_mem' := by
    intro d hd
    change σ d s₀ = s₀ at hd
    change σ d⁻¹ s₀ = s₀
    apply (σ d).injective
    rw [hd, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

def baseStabilizer (s₀ : S) : Subgroup Δ := stabilizerOf act.σ s₀

def stabilizerAction (s₀ : S) : baseStabilizer act s₀ →* MulAut G where
  toFun d := act.φ d.val s₀
  map_one' := MulEquiv.ext (act.φ_one s₀)
  map_mul' d e := by
    apply MulEquiv.ext
    intro x
    change act.φ (d.val * e.val) s₀ x = act.φ d.val s₀ (act.φ e.val s₀ x)
    rw [act.φ_mul, show act.σ e.val s₀ = s₀ from e.property]

variable (p : ΓP →* Δ) (s₀ : S)

/-- The source of the factor parameter is the inverse image of the stabilizer. -/
def stabilizerPreimage : Subgroup ΓP := (baseStabilizer act s₀).comap p

variable (δ : ΓP →* ((S → G) ⋊[productAction act] Δ))
  (hδ : ∀ γ : ΓP, (δ γ).right = p γ)

include hδ in
private theorem left_mul_base (g h : stabilizerPreimage act p s₀) :
    (δ (g.val * h.val)).left s₀ =
      (δ g.val).left s₀ * act.φ (p g.val) s₀ ((δ h.val).left s₀) := by
  rw [map_mul, mul_left, Pi.mul_apply, hδ]
  have e := productAction_apply_image act (p g.val) (δ h.val).left s₀
  rw [show act.σ (p g.val) s₀ = s₀ from g.property] at e
  rw [e]

/-- Restrict first, then project to the base factor. -/
def factorParam (hδ : ∀ γ : ΓP, (δ γ).right = p γ) :
    stabilizerPreimage act p s₀ →* (G ⋊[stabilizerAction act s₀] baseStabilizer act s₀) where
  toFun γ := ⟨(δ γ.val).left s₀, ⟨p γ.val, γ.property⟩⟩
  map_one' := SemidirectProduct.ext
    (by change (δ 1).left s₀ = 1; rw [map_one]; rfl) (Subtype.ext (map_one p))
  map_mul' g h := SemidirectProduct.ext (left_mul_base act p s₀ δ hδ g h)
    (Subtype.ext (map_mul p g.val h.val))

theorem factorParam_apply (γ : stabilizerPreimage act p s₀) :
    factorParam act p s₀ δ hδ γ = ⟨(δ γ.val).left s₀, ⟨p γ.val, γ.property⟩⟩ := rfl

end Action

/-- Evaluation at the base point is bijective on equivariant sections.
The calculation with `h⁻¹ * g` is independence of the chosen transporter.
Only the composition law is needed, since the identity fixes the base value. -/
private theorem evaluation_bijective {P S X : Type*} [Group P]
    (σ : P →* Equiv.Perm S) (A : P → S → X → X)
    (hm : ∀ g h s x, A (g * h) s x = A g (σ h s) (A h s x))
    (s₀ : S) (htrans : ∀ s, ∃ g, σ g s₀ = s)
    {D : (S → X) → Prop} {E : X → Prop}
    (ev : Subtype D → Subtype E) (hev : ∀ f, (ev f).val = f.val s₀)
    (hD : ∀ f, D f ↔ ∀ g s, f (σ g s) = A g s (f s))
    (hE : ∀ x, E x → ∀ g, σ g s₀ = s₀ → A g s₀ x = x) :
    Function.Bijective ev := by
  constructor
  · intro f f' e
    have h0 : f.val s₀ = f'.val s₀ := by rw [← hev, ← hev, e]
    apply Subtype.ext
    funext s
    obtain ⟨g, rfl⟩ := htrans s
    rw [(hD _).mp f.property, (hD _).mp f'.property, h0]
  · intro y
    have fix := hE y.val y.property
    have agree (g h : P) (e : σ g s₀ = σ h s₀) : A g s₀ y.val = A h s₀ y.val := by
      have hs : σ (h⁻¹ * g) s₀ = s₀ := by
        rw [map_mul, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, ← map_mul,
          inv_mul_cancel, map_one]
        rfl
      have eq := hm h (h⁻¹ * g) s₀ y.val
      rwa [mul_inv_cancel_left, hs, fix _ hs] at eq
    choose r hr using htrans
    let f := fun s => A (r s) s₀ y.val
    have hf : D f := by
      apply (hD f).mpr
      intro g s
      have e : σ (r (σ g s)) s₀ = σ (g * r s) s₀ := by
        rw [hr, map_mul, Equiv.Perm.mul_apply, hr]
      exact (agree _ _ e).trans (by rw [hm, hr])
    exact ⟨⟨f, hf⟩, Subtype.ext ((hev _).trans (fix _ (hr s₀)))⟩

/-- Centralize the image in the dual group, not in the entire semidirect product. -/
def dualCentralizer {ΓP H Γ : Type*} [Group ΓP] [Group H] [Group Γ] {φ : Γ →* MulAut H}
    (ρ : ΓP →* (H ⋊[φ] Γ)) : Subgroup H :=
  (Subgroup.centralizer (Set.range ρ)).comap inl

theorem mem_dualCentralizer_iff {ΓP H Γ : Type*} [Group ΓP] [Group H] [Group Γ]
    {φ : Γ →* MulAut H} (ρ : ΓP →* (H ⋊[φ] Γ)) (h : H) :
    h ∈ dualCentralizer ρ ↔ ∀ γ : ΓP, h * (ρ γ).left = (ρ γ).left * φ (ρ γ).right h := by
  rw [dualCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  constructor
  · intro hc γ
    have e := congrArg SemidirectProduct.left (hc _ ⟨γ, rfl⟩).symm
    simpa only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] using e
  · rintro hc _ ⟨γ, rfl⟩
    apply SemidirectProduct.ext
    · simpa only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] using (hc γ).symm
    · simp

section Orbit

variable {S G Δ ΓP : Type*} [Group G] [Group Δ] [Group ΓP]
  (act : FactorPermAction S G Δ) (p : ΓP →* Δ) (s₀ : S)
  (δ : ΓP →* ((S → G) ⋊[productAction act] Δ)) (hδ : ∀ γ : ΓP, (δ γ).right = p γ)

/-- Action of the parameter on a single fibre, including its inner twist. -/
private def transport (g : ΓP) (s : S) (x : G) : G :=
  let c := (δ g).left (act.σ (p g) s)
  c * act.φ (p g) s x * c⁻¹

include hδ in
private theorem transport_mul (g h : ΓP) (s : S) (x : G) :
    transport act p δ (g * h) s x =
      transport act p δ g (act.σ (p h) s) (transport act p δ h s x) := by
  unfold transport
  simp only [map_mul, mul_left, hδ, Equiv.Perm.mul_apply, Pi.mul_apply,
    productAction_apply_image, act.φ_mul, map_inv]
  group

include hδ in
private theorem central_iff_section (f : S → G) :
    f ∈ dualCentralizer δ ↔
      ∀ g s, f (act.σ (p g) s) = transport act p δ g s (f s) := by
  rw [mem_dualCentralizer_iff]
  constructor
  · intro hf g s
    have e := congrFun (hf g) (act.σ (p g) s)
    rw [Pi.mul_apply, Pi.mul_apply, hδ, productAction_apply_image] at e
    exact (eq_mul_inv_iff_mul_eq.mpr e)
  · intro hf g
    funext t
    obtain ⟨s, rfl⟩ := (act.σ (p g)).surjective t
    rw [Pi.mul_apply, Pi.mul_apply, hδ, productAction_apply_image]
    exact eq_mul_inv_iff_mul_eq.mp (hf g s)

private theorem central_iff_fixed (x : G) :
    x ∈ dualCentralizer (factorParam act p s₀ δ hδ) ↔
      ∀ g, act.σ (p g) s₀ = s₀ → transport act p δ g s₀ x = x := by
  rw [mem_dualCentralizer_iff]
  constructor
  · intro hx g hg
    unfold transport
    rw [hg]
    exact (eq_mul_inv_iff_mul_eq.mpr (hx ⟨g, hg⟩)).symm
  · intro hx g
    have hg : act.σ (p g.val) s₀ = s₀ := g.property
    have e := hx g.val hg
    unfold transport at e
    rw [hg] at e
    exact eq_mul_inv_iff_mul_eq.mp e.symm

def evalBaseCentralizer :
    dualCentralizer δ →* dualCentralizer (factorParam act p s₀ δ hδ) where
  toFun f := ⟨f.val s₀, by
    apply (central_iff_fixed act p s₀ δ hδ _).mpr
    intro g hg
    rw [← (central_iff_section act p δ hδ _).mp f.property g s₀, hg]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evalBaseCentralizer_apply (x : dualCentralizer δ) :
    (evalBaseCentralizer act p s₀ δ hδ x).val = x.val s₀ := rfl

variable (htrans : ∀ s : S, ∃ γ : ΓP, act.σ (p γ) s₀ = s)

include htrans in
noncomputable def orbitCentralizerEquiv :
    dualCentralizer δ ≃* dualCentralizer (factorParam act p s₀ δ hδ) :=
  MulEquiv.ofBijective (evalBaseCentralizer act p s₀ δ hδ)
    (evaluation_bijective (act.σ.comp p) (transport act p δ) (transport_mul act p δ hδ)
      s₀ htrans (evalBaseCentralizer act p s₀ δ hδ) (evalBaseCentralizer_apply act p s₀ δ hδ)
      (central_iff_section act p δ hδ) (fun x => (central_iff_fixed act p s₀ δ hδ x).mp))

include htrans in
theorem orbitCentralizer_finite_iff :
    Finite (dualCentralizer δ) ↔ Finite (dualCentralizer (factorParam act p s₀ δ hδ)) :=
  (orbitCentralizerEquiv act p s₀ δ hδ htrans).toEquiv.finite_iff

end Orbit

section Family

variable {ι Δ ΓP : Type*} [Group Δ] [Group ΓP] (p : ΓP →* Δ)
  {S G : ι → Type*} [∀ i, Group (G i)] (acts : ∀ i, FactorPermAction (S i) (G i) Δ)
  (s₀ : ∀ i, S i)

/-- The index `i` labels orbits. Their factor groups can be unrelated. -/
def globalProductAction : Δ →* MulAut (∀ i, S i → G i) where
  toFun d := MulEquiv.piCongrRight fun i => productAction (acts i) d
  map_one' := by
    apply MulEquiv.ext
    intro x
    funext i
    exact DFunLike.congr_fun (map_one (productAction (acts i))) (x i)
  map_mul' d e := by
    apply MulEquiv.ext
    intro x
    funext i
    exact DFunLike.congr_fun (map_mul (productAction (acts i)) d e) (x i)

variable (δ : ΓP →* ((∀ i, S i → G i) ⋊[globalProductAction acts] Δ))

def orbitParam (i : ι) : ΓP →* ((S i → G i) ⋊[productAction (acts i)] Δ) where
  toFun g := ⟨(δ g).left i, (δ g).right⟩
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

private theorem central_iff_orbits (x : ∀ i, S i → G i) :
    x ∈ dualCentralizer δ ↔ ∀ i, x i ∈ dualCentralizer (orbitParam acts δ i) := by
  simp only [mem_dualCentralizer_iff]
  exact ⟨fun h i γ => congrFun (h γ) i, fun h γ => funext fun i => h i γ⟩

private def splitOrbits :
    dualCentralizer δ ≃* (∀ i, dualCentralizer (orbitParam acts δ i)) where
  toFun x i := ⟨x.val i, (central_iff_orbits acts δ _).mp x.property i⟩
  invFun y := ⟨fun i => (y i).val, (central_iff_orbits acts δ _).mpr fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (hδ : ∀ γ : ΓP, (δ γ).right = p γ)
  (htrans : ∀ i (s : S i), ∃ γ : ΓP, (acts i).σ (p γ) (s₀ i) = s)

include htrans in
noncomputable def globalCentralizerEquiv :
    dualCentralizer δ ≃*
      (∀ i : ι, dualCentralizer
        (factorParam (acts i) p (s₀ i) (orbitParam acts δ i) hδ)) :=
  (splitOrbits acts δ).trans (MulEquiv.piCongrRight fun i =>
    orbitCentralizerEquiv (acts i) p (s₀ i) (orbitParam acts δ i) hδ (htrans i))

include htrans in
theorem factorCentralizer_finite_of_global (hfin : Finite (dualCentralizer δ)) (i : ι) :
    Finite (dualCentralizer (factorParam (acts i) p (s₀ i) (orbitParam acts δ i) hδ)) := by
  let e := globalCentralizerEquiv p acts s₀ δ hδ htrans
  have := e.toEquiv.finite_iff.mp hfin
  exact Finite.of_surjective _ (Function.surjective_eval
    (β := fun j => ↥(dualCentralizer
      (factorParam (acts j) p (s₀ j) (orbitParam acts δ j) hδ))) i)

end Family

/-- Linear transport from `s` to `σ g s`, as on the Lie algebras of the factors. -/
structure LinearOrbitAction (k S L ΓP : Type*) [CommRing k] [AddCommGroup L]
    [Module k L] [Group ΓP] where
  σ : ΓP →* Equiv.Perm S
  ψ : ΓP → S → (L ≃ₗ[k] L)
  ψ_one : ∀ s x, ψ 1 s x = x
  ψ_mul : ∀ g h s x, ψ (g * h) s x = ψ g (σ h s) (ψ h s x)

section Linear

variable {k S L ΓP : Type*} [CommRing k] [AddCommGroup L] [Module k L] [Group ΓP]
  (lact : LinearOrbitAction k S L ΓP) (s₀ : S)

def linStabilizer : Subgroup ΓP := stabilizerOf lact.σ s₀

def lieOrbitInvariants : Submodule k (S → L) :=
  Submodule.ofLinearComb
    {f | ∀ g s, f (lact.σ g s) = lact.ψ g s (f s)}
    ⟨0, fun g s => (map_zero (lact.ψ g s)).symm⟩ (by
      intro f hf f' hf' a b g s
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, hf g s, hf' g s])

def lieFactorInvariants : Submodule k L :=
  Submodule.ofLinearComb
    {x | ∀ g : linStabilizer lact s₀, lact.ψ g.val s₀ x = x}
    ⟨0, fun _ => map_zero _⟩ (by
      intro x hx y hy a b g
      rw [map_add, map_smul, map_smul, hx g, hy g])

private def evalLinear :
    lieOrbitInvariants lact →ₗ[k] lieFactorInvariants lact s₀ where
  toFun f := ⟨f.val s₀, by
    intro g
    rw [← f.property g.val s₀, show lact.σ g.val s₀ = s₀ from g.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (htrans : ∀ s : S, ∃ γ : ΓP, lact.σ γ s₀ = s)

include htrans in
/-- Frobenius reciprocity for equivariant sections of a transitive family. -/
noncomputable def lieOrbitInvariantEquiv :
    lieOrbitInvariants lact ≃ₗ[k] lieFactorInvariants lact s₀ :=
  LinearEquiv.ofBijective (evalLinear lact s₀)
    (evaluation_bijective lact.σ (fun g s => lact.ψ g s) lact.ψ_mul s₀ htrans
      (evalLinear lact s₀) (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ hx g hg => hx ⟨g, hg⟩))

include htrans in
theorem lieFactorInvariants_eq_bot (hbot : lieOrbitInvariants lact = ⊥) :
    lieFactorInvariants lact s₀ = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  let e := lieOrbitInvariantEquiv lact s₀ htrans
  obtain ⟨f, hf⟩ := e.surjective ⟨x, hx⟩
  have hz : f = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hbot _ f.property)
  rw [hz, map_zero] at hf
  exact congrArg Subtype.val hf.symm

end Linear

end Liuxiv.SimpleFactorOrbitCentralizer

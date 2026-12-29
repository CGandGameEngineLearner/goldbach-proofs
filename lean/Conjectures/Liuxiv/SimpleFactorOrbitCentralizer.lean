import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Group

/-!
# Centralizers and linear invariants of a transitive orbit

Jihao Liu, liuxiv:2612.0205v2, Proposition 2.7, pp. 17–18.
We work with the induced product of groups. Restriction to a stabilizer
includes the component of the parameter, not just the diagram action.
-/

open SemidirectProduct

namespace Liuxiv.SimpleFactorOrbitCentralizer

structure FactorPermAction (S G Δ : Type*) [Group G] [Group Δ] where
  σ : Δ →* Equiv.Perm S
  φ : Δ → S → (G ≃* G)
  φ_one : ∀ s g, φ 1 s g = g
  φ_mul : ∀ a b s g, φ (a * b) s g = φ a (σ b s) (φ b s g)

theorem FactorPermAction.φ_inv_apply {S G Δ : Type*} [Group G]
    [Group Δ] (act : FactorPermAction S G Δ) (δ : Δ) (s : S)
    (g : G) :
    act.φ δ (act.σ δ⁻¹ s) (act.φ δ⁻¹ s g) = g := by
  rw [← act.φ_mul, mul_inv_cancel, act.φ_one]

theorem FactorPermAction.φ_apply_inv {S G Δ : Type*} [Group G]
    [Group Δ] (act : FactorPermAction S G Δ) (δ : Δ) (s : S)
    (g : G) :
    act.φ δ⁻¹ (act.σ δ s) (act.φ δ s g) = g := by
  rw [← act.φ_mul, inv_mul_cancel, act.φ_one]

def productAction {S G Δ : Type*} [Group G] [Group Δ] (act : FactorPermAction S G Δ) :
    Δ →* MulAut (S → G) where
  toFun a :=
    { toFun := fun x t => act.φ a (act.σ a⁻¹ t) (x (act.σ a⁻¹ t))
      invFun := fun x s => act.φ a⁻¹ (act.σ a s) (x (act.σ a s))
      left_inv := by
        intro x
        funext s
        dsimp only
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Equiv.Perm.one_apply, act.φ_apply_inv]
      right_inv := by
        intro x
        funext t
        dsimp only
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply, act.φ_inv_apply]
      map_mul' := by
        intro x y
        funext s
        exact map_mul _ _ _ }
  map_one' := by
    ext x s
    change act.φ 1 (act.σ (1 : Δ)⁻¹ s) (x (act.σ (1 : Δ)⁻¹ s)) = x s
    rw [inv_one, map_one, Equiv.Perm.one_apply, act.φ_one]
  map_mul' := by
    intro a b
    ext x s
    change act.φ (a*b) (act.σ (a*b)⁻¹ s) (x (act.σ (a*b)⁻¹ s)) =
      act.φ a (act.σ a⁻¹ s)
        (act.φ b (act.σ b⁻¹ (act.σ a⁻¹ s)) (x (act.σ b⁻¹ (act.σ a⁻¹ s))))
    rw [act.φ_mul, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left,
      map_mul, Equiv.Perm.mul_apply]

theorem productAction_apply {S G Δ : Type*} [Group G] [Group Δ]
    (act : FactorPermAction S G Δ) (δ : Δ) (x : S → G) (t : S) :
    productAction act δ x t = act.φ δ (act.σ δ⁻¹ t) (x (act.σ δ⁻¹ t)) := rfl

theorem productAction_apply_image {S G Δ : Type*} [Group G]
    [Group Δ] (act : FactorPermAction S G Δ) (δ : Δ) (x : S → G)
    (s : S) :
    productAction act δ x (act.σ δ s) = act.φ δ s (x s) := by
  rw [productAction_apply, ← Equiv.Perm.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Equiv.Perm.one_apply]

def baseStabilizer {S G Δ : Type*} [Group G] [Group Δ] (act : FactorPermAction S G Δ)
    (s₀ : S) :
    Subgroup Δ where
  carrier := {a | act.σ a s₀ = s₀}
  one_mem' := by show act.σ 1 s₀ = s₀; rw [map_one, Equiv.Perm.one_apply]
  mul_mem' := by
    intro a b ha hb
    change act.σ (a*b) s₀ = s₀
    rw [map_mul, Equiv.Perm.mul_apply, show act.σ b s₀ = s₀ from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change act.σ a⁻¹ s₀ = s₀
    apply (act.σ a).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    exact Eq.symm ha

def stabilizerAction {S G Δ : Type*} [Group G] [Group Δ]
    (act : FactorPermAction S G Δ) (s₀ : S) :
    baseStabilizer act s₀ →* MulAut G where
  toFun a := act.φ a.val s₀
  map_one' := MulEquiv.ext (act.φ_one s₀)
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro x
    change act.φ (a.val * b.val) s₀ x = act.φ a.val s₀ (act.φ b.val s₀ x)
    rw [act.φ_mul, show act.σ b.val s₀ = s₀ from b.property]

def stabilizerPreimage {S G Δ ΓP : Type*} [Group G] [Group Δ]
    [Group ΓP] (act : FactorPermAction S G Δ) (p : ΓP →* Δ)
    (s₀ : S) :
    Subgroup ΓP :=
  (baseStabilizer act s₀).comap p

def factorParam {S G Δ ΓP : Type*} [Group G] [Group Δ] [Group ΓP]
    (act : FactorPermAction S G Δ) (p : ΓP →* Δ) (s₀ : S) (δ : ΓP →* ((S → G) ⋊[productAction act] Δ))
    (hδ : ∀ γ : ΓP, (δ γ).right = p γ) :
    stabilizerPreimage act p s₀ →* (G ⋊[stabilizerAction act s₀] baseStabilizer act s₀) where
  toFun γ := ⟨(δ γ.val).left s₀, ⟨p γ.val, γ.property⟩⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change (δ 1).left s₀ = 1
      rw [map_one]; rfl
    · exact Subtype.ext (map_one p)
  map_mul' := by
    intro γ η
    apply SemidirectProduct.ext
    · change (δ (γ.val * η.val)).left s₀ =
        (δ γ.val).left s₀ * act.φ (p γ.val) s₀ ((δ η.val).left s₀)
      rw [map_mul, SemidirectProduct.mul_left, Pi.mul_apply, hδ]
      have e := productAction_apply_image act (p γ.val) (δ η.val).left s₀
      rw [show act.σ (p γ.val) s₀ = s₀ from γ.property] at e
      rw [e]
    · exact Subtype.ext (map_mul p γ.val η.val)

theorem factorParam_apply {S G Δ ΓP : Type*} [Group G] [Group Δ]
    [Group ΓP] (act : FactorPermAction S G Δ) (p : ΓP →* Δ)
    (s₀ : S) (δ : ΓP →* ((S → G) ⋊[productAction act] Δ)) (hδ : ∀ γ : ΓP, (δ γ).right = p γ)
    (γ : stabilizerPreimage act p s₀) :
    factorParam act p s₀ δ hδ γ = ⟨(δ γ.1).left s₀, ⟨p γ.1, γ.2⟩⟩ := rfl

def dualCentralizer {ΓP H Γ : Type*} [Group ΓP] [Group H]
    [Group Γ] {φ : Γ →* MulAut H} (ρ : ΓP →* (H ⋊[φ] Γ)) :
    Subgroup H :=
  (Subgroup.centralizer (Set.range ρ)).comap inl

theorem mem_dualCentralizer_iff {ΓP H Γ : Type*} [Group ΓP]
    [Group H] [Group Γ] {φ : Γ →* MulAut H} (ρ : ΓP →* (H ⋊[φ] Γ))
    (h : H) :
    h ∈ dualCentralizer ρ ↔ ∀ γ :
    ΓP, h * (ρ γ).left = (ρ γ).left * φ (ρ γ).right h := by
  rw [dualCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  constructor
  · intro he γ
    have hx := congrArg SemidirectProduct.left (he _ ⟨γ, rfl⟩).symm
    simpa only [SemidirectProduct.mul_left, left_inl, right_inl,
      map_one, MulAut.one_apply] using hx
  · rintro hf _ ⟨γ, rfl⟩
    apply SemidirectProduct.ext
    · simpa only [SemidirectProduct.mul_left, left_inl, right_inl,
        map_one, MulAut.one_apply] using (hf γ).symm
    · simp

def evalBaseCentralizer {S G Δ ΓP : Type*} [Group G] [Group Δ]
    [Group ΓP] (act : FactorPermAction S G Δ) (p : ΓP →* Δ)
    (s₀ : S) (δ : ΓP →* ((S → G) ⋊[productAction act] Δ)) (hδ : ∀ γ : ΓP, (δ γ).right = p γ) :
    dualCentralizer δ →* dualCentralizer (factorParam act p s₀ δ hδ) where
  toFun x := by
    refine ⟨x.val s₀, (mem_dualCentralizer_iff _ _).mpr ?_⟩
    intro γ
    have he := congrFun ((mem_dualCentralizer_iff δ x.val).mp x.property γ.val) s₀
    have he' := productAction_apply_image act (p γ.val) x.val s₀
    rw [show act.σ (p γ.val) s₀ = s₀ from γ.property] at he'
    rw [Pi.mul_apply, Pi.mul_apply, hδ, he'] at he
    exact he
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evalBaseCentralizer_apply {S G Δ ΓP : Type*} [Group G]
    [Group Δ] [Group ΓP] (act : FactorPermAction S G Δ) (p : ΓP →* Δ)
    (s₀ : S) (δ : ΓP →* ((S → G) ⋊[productAction act] Δ)) (hδ : ∀ γ : ΓP, (δ γ).right = p γ)
    (x : dualCentralizer δ) :
    (evalBaseCentralizer act p s₀ δ hδ x).1 = x.1 s₀ := rfl

/-- Transport a stabilizer-fixed element along an orbit. Two choices of
transport differ on the right by an element of the stabilizer. -/
private theorem transport_exists {S X Γ : Type*} [Group Γ] (σ : Γ →* Equiv.Perm S)
    (F : Γ → S → X → X)
    (hm : ∀ a b s x, F (a * b) s x = F a (σ b s) (F b s x))
    (s₀ : S) (ht : ∀ s, ∃ γ, σ γ s₀ = s) (z : X)
    (hz : ∀ γ, σ γ s₀ = s₀ → F γ s₀ z = z) :
    ∃ f : S → X, f s₀ = z ∧ ∀ γ s, f (σ γ s) = F γ s (f s) := by
  choose t he using ht
  let f := fun s => F (t s) s₀ z
  have well (s : S) (γ : Γ) (h : σ γ s₀ = s) : F γ s₀ z = f s := by
    have hfix : σ ((t s)⁻¹ * γ) s₀ = s₀ := by
      rw [map_mul, Equiv.Perm.mul_apply, h]
      refine (congrArg (σ (t s)⁻¹) (he s).symm).trans ?_
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    have hu := hm (t s) ((t s)⁻¹ * γ) s₀ z
    rw [mul_inv_cancel_left, hfix, hz _ hfix] at hu
    exact hu
  refine ⟨f, hz (t s₀) (he s₀), ?_⟩
  intro a s
  have ha : σ (a * t s) s₀ = σ a s := by rw [map_mul, Equiv.Perm.mul_apply, he]
  rw [← well _ _ ha, hm, he]

section Orbit

variable {S G Δ ΓP : Type*} [Group G] [Group Δ] [Group ΓP]
    (act : FactorPermAction S G Δ) (p : ΓP →* Δ)
    (δ : ΓP →* ((S → G) ⋊[productAction act] Δ))

private def transport (γ : ΓP) (s : S) (x : G) : G :=
  let u := (δ γ).left (act.σ (p γ) s)
  u * act.φ (p γ) s x * u⁻¹

private theorem transport_mul (hδ : ∀ γ : ΓP, (δ γ).right = p γ)
    (a b : ΓP) (s : S) (x : G) :
    transport act p δ (a*b) s x =
      transport act p δ a (act.σ (p b) s) (transport act p δ b s x) := by
  simp only [transport, map_mul, Equiv.Perm.mul_apply, act.φ_mul,
    SemidirectProduct.mul_left, Pi.mul_apply, hδ, productAction_apply_image,
    mul_inv_rev, map_inv]
  group

private theorem mem_transport (hδ : ∀ γ : ΓP, (δ γ).right = p γ) (f : S → G) :
    f ∈ dualCentralizer δ ↔
      ∀ γ s, f (act.σ (p γ) s) = transport act p δ γ s (f s) := by
  rw [mem_dualCentralizer_iff]
  constructor
  · intro h γ s
    have he := congrFun (h γ) (act.σ (p γ) s)
    rw [Pi.mul_apply, Pi.mul_apply, hδ, productAction_apply_image] at he
    exact eq_mul_inv_iff_mul_eq.mpr he
  · intro h γ
    funext t
    obtain ⟨s, rfl⟩ := (act.σ (p γ)).surjective t
    rw [Pi.mul_apply, Pi.mul_apply, hδ, productAction_apply_image]
    exact eq_mul_inv_iff_mul_eq.mp (h γ s)

end Orbit

noncomputable def orbitCentralizerEquiv {S G Δ ΓP : Type*}
    [Group G] [Group Δ] [Group ΓP] (act : FactorPermAction S G Δ)
    (p : ΓP →* Δ) (s₀ : S) (δ : ΓP →* ((S → G) ⋊[productAction act] Δ))
    (hδ : ∀ γ : ΓP, (δ γ).right = p γ) (htrans : ∀ s : S, ∃ γ : ΓP, act.σ (p γ) s₀ = s) :
    dualCentralizer δ ≃* dualCentralizer (factorParam act p s₀ δ hδ) :=
  MulEquiv.ofBijective (evalBaseCentralizer act p s₀ δ hδ) (by
    constructor
    · intro x y he
      have e : x.val s₀ = y.val s₀ := congrArg Subtype.val he
      apply Subtype.ext
      funext s
      obtain ⟨γ, rfl⟩ := htrans s
      rw [(mem_transport act p δ hδ _).mp x.property γ s₀,
        (mem_transport act p δ hδ _).mp y.property γ s₀, e]
    · intro z
      have hfix (γ : ΓP) (hg : act.σ (p γ) s₀ = s₀) :
          transport act p δ γ s₀ z.val = z.val := by
        have he := (mem_dualCentralizer_iff _ _).mp z.property ⟨γ, hg⟩
        simp only [transport, hg]
        exact eq_mul_inv_iff_mul_eq.mpr he |>.symm
      obtain ⟨f, hf, hact⟩ := transport_exists (act.σ.comp p) (transport act p δ)
        (transport_mul act p δ hδ) s₀ htrans z.val hfix
      exact ⟨⟨f, (mem_transport act p δ hδ f).mpr hact⟩, Subtype.ext hf⟩)

theorem orbitCentralizer_finite_iff {S G Δ ΓP : Type*} [Group G]
    [Group Δ] [Group ΓP] (act : FactorPermAction S G Δ) (p : ΓP →* Δ)
    (s₀ : S) (δ : ΓP →* ((S → G) ⋊[productAction act] Δ)) (hδ : ∀ γ : ΓP, (δ γ).right = p γ)
    (htrans : ∀ s : S, ∃ γ : ΓP, act.σ (p γ) s₀ = s) :
    Finite (dualCentralizer δ) ↔ Finite (dualCentralizer (factorParam act p s₀ δ hδ)) :=
  (orbitCentralizerEquiv act p s₀ δ hδ htrans).toEquiv.finite_iff

def globalProductAction {ι Δ : Type*} [Group Δ] {S G : ι → Type*}
    [∀ i, Group (G i)] (acts : ∀ i, FactorPermAction (S i) (G i) Δ) :
    Δ →* MulAut (∀ i, S i → G i) where
  toFun a := MulEquiv.piCongrRight (fun i => productAction (acts i) a)
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext i
    change productAction (acts i) 1 (f i) = f i
    rw [map_one]; rfl
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro f
    funext i
    change productAction (acts i) (a*b) (f i) =
      productAction (acts i) a (productAction (acts i) b (f i))
    rw [map_mul]; rfl

def orbitParam {ι Δ ΓP : Type*} [Group Δ] [Group ΓP] {S G : ι → Type*}
    [∀ i, Group (G i)] (acts : ∀ i, FactorPermAction (S i) (G i) Δ)
    (δ : ΓP →* ((∀ i, S i → G i) ⋊[globalProductAction acts] Δ))
    (i : ι) :
    ΓP →* ((S i → G i) ⋊[productAction (acts i)] Δ) where
  toFun γ := ⟨(δ γ).left i, (δ γ).right⟩
  map_one' := by rw [map_one]; rfl
  map_mul' := by intro a b; rw [map_mul]; rfl

private def orbitDecomposition {ι Δ ΓP : Type*} [Group Δ] [Group ΓP]
    {S G : ι → Type*} [∀ i, Group (G i)] (acts : ∀ i, FactorPermAction (S i) (G i) Δ)
    (δ : ΓP →* ((∀ i, S i → G i) ⋊[globalProductAction acts] Δ)) :
    dualCentralizer δ ≃* (∀ i, dualCentralizer (orbitParam acts δ i)) where
  toFun x i := ⟨x.val i, (mem_dualCentralizer_iff _ _).mpr fun γ =>
    congrFun ((mem_dualCentralizer_iff _ _).mp x.property γ) i⟩
  invFun f := ⟨fun i => (f i).val, (mem_dualCentralizer_iff _ _).mpr fun γ =>
    funext fun i => (mem_dualCentralizer_iff _ _).mp (f i).property γ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def globalCentralizerEquiv {ι Δ ΓP : Type*}
    [Group Δ] [Group ΓP] (p : ΓP →* Δ) {S G : ι → Type*} [∀ i, Group (G i)]
    (acts : ∀ i, FactorPermAction (S i) (G i) Δ) (s₀ : ∀ i, S i)
    (δ : ΓP →* ((∀ i, S i → G i) ⋊[globalProductAction acts] Δ))
    (hδ : ∀ γ : ΓP, (δ γ).right = p γ) (htrans : ∀ i (s : S i), ∃ γ : ΓP, (acts i).σ (p γ) (s₀ i) = s) :
    dualCentralizer δ ≃* (∀ i : ι, dualCentralizer (factorParam (acts i) p (s₀ i) (orbitParam acts δ i) hδ)) :=
  (orbitDecomposition acts δ).trans
    (MulEquiv.piCongrRight fun i =>
      orbitCentralizerEquiv (acts i) p (s₀ i) (orbitParam acts δ i) hδ (htrans i))

theorem factorCentralizer_finite_of_global {ι Δ ΓP : Type*}
    [Group Δ] [Group ΓP] (p : ΓP →* Δ) {S G : ι → Type*} [∀ i, Group (G i)]
    (acts : ∀ i, FactorPermAction (S i) (G i) Δ) (s₀ : ∀ i, S i)
    (δ : ΓP →* ((∀ i, S i → G i) ⋊[globalProductAction acts] Δ))
    (hδ : ∀ γ : ΓP, (δ γ).right = p γ) (htrans : ∀ i (s : S i), ∃ γ : ΓP, (acts i).σ (p γ) (s₀ i) = s)
    (hfin : Finite (dualCentralizer δ)) (i : ι) :
    Finite (dualCentralizer (factorParam (acts i) p (s₀ i) (orbitParam acts δ i) hδ)) := by
  let e := globalCentralizerEquiv p acts s₀ δ hδ htrans
  exact Finite.of_surjective ((Function.eval i) ∘ e)
    ((Function.surjective_eval i).comp e.surjective)

structure LinearOrbitAction (k S L ΓP : Type*) [CommRing k] [AddCommGroup L] [Module k L] [Group ΓP] where
  σ : ΓP →* Equiv.Perm S
  ψ : ΓP → S → (L ≃ₗ[k] L)
  ψ_one : ∀ s x, ψ 1 s x = x
  ψ_mul : ∀ a b s x, ψ (a*b) s x = ψ a (σ b s) (ψ b s x)

def linStabilizer {k S L ΓP : Type*} [CommRing k] [AddCommGroup L]
    [Module k L] [Group ΓP] (lact : LinearOrbitAction k S L ΓP)
    (s₀ : S) :
    Subgroup ΓP where
  carrier := {γ | lact.σ γ s₀ = s₀}
  one_mem' := by show lact.σ 1 s₀ = s₀; rw [map_one, Equiv.Perm.one_apply]
  mul_mem' := by
    intro a b ha hb
    change lact.σ (a*b) s₀ = s₀
    rw [map_mul, Equiv.Perm.mul_apply, show lact.σ b s₀ = s₀ from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change lact.σ a⁻¹ s₀ = s₀
    apply (lact.σ a).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    exact Eq.symm ha

def lieOrbitInvariants {k S L ΓP : Type*} [CommRing k] [AddCommGroup L]
    [Module k L] [Group ΓP] (lact : LinearOrbitAction k S L ΓP) :
    Submodule k (S → L) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {f | ∀ γ s, f (lact.σ γ s) = lact.ψ γ s (f s)} (by
        intro f g hf hg γ s
        rw [Pi.add_apply, Pi.add_apply, map_add, hf γ s, hg γ s]))
      (fun γ s => (map_zero (lact.ψ γ s)).symm))
    (by
      intro a f hf γ s
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, hf γ s])

def lieFactorInvariants {k S L ΓP : Type*} [CommRing k]
    [AddCommGroup L] [Module k L] [Group ΓP] (lact : LinearOrbitAction k S L ΓP)
    (s₀ : S) :
    Submodule k L :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {x | ∀ γ ∈ linStabilizer lact s₀, lact.ψ γ s₀ x = x} (by
        intro x y hx hy γ hγ
        rw [map_add, hx γ hγ, hy γ hγ]))
      (fun γ _ => map_zero (lact.ψ γ s₀)))
    (by
      intro a x hx γ hγ
      rw [map_smul, hx γ hγ])

noncomputable def lieOrbitInvariantEquiv {k S L ΓP : Type*}
    [CommRing k] [AddCommGroup L] [Module k L] [Group ΓP] (lact : LinearOrbitAction k S L ΓP)
    (s₀ : S) (htrans : ∀ s : S, ∃ γ : ΓP, lact.σ γ s₀ = s) :
    lieOrbitInvariants lact ≃ₗ[k] lieFactorInvariants lact
    s₀ := by
  let ev : lieOrbitInvariants lact →ₗ[k] lieFactorInvariants lact s₀ :=
    { toFun := fun f => ⟨f.val s₀, fun γ hγ =>
        (f.property γ s₀).symm.trans (congrArg f.val hγ)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective ev
  constructor
  · intro f g h
    have he : f.val s₀ = g.val s₀ := congrArg Subtype.val h
    apply Subtype.ext
    funext s
    obtain ⟨γ, rfl⟩ := htrans s
    rw [f.property γ s₀, g.property γ s₀, he]
  · intro x
    obtain ⟨f, hf, hact⟩ := transport_exists lact.σ (fun γ s => lact.ψ γ s)
      lact.ψ_mul s₀ htrans x.val (fun γ hγ => x.property γ hγ)
    exact ⟨⟨f, hact⟩, Subtype.ext hf⟩

theorem lieFactorInvariants_eq_bot {k S L ΓP : Type*} [CommRing k]
    [AddCommGroup L] [Module k L] [Group ΓP] (lact : LinearOrbitAction k S L ΓP)
    (s₀ : S) (htrans : ∀ s : S, ∃ γ : ΓP, lact.σ γ s₀ = s) (hbot : lieOrbitInvariants lact = ⊥) :
    lieFactorInvariants lact s₀ = ⊥ := by
  let e := lieOrbitInvariantEquiv lact s₀ htrans
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨f, hf⟩ := e.surjective ⟨x, hx⟩
  have hz : f = 0 := by
    apply Subtype.ext
    have hm := hbot.le f.property
    simpa using hm
  rw [hz, map_zero] at hf
  have hx0 : x = 0 := congrArg Subtype.val hf.symm
  rw [hx0]
  exact Submodule.zero_mem _

end Liuxiv.SimpleFactorOrbitCentralizer

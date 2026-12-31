import Conjectures.LanglandsBridges.Assembly.Core.WordTables
import Conjectures.LanglandsBridges.Assembly.Core.ReynoldsLift
noncomputable section
namespace ExcLabel
variable {k Γ J P R : Type} [Field k] [Group Γ] [Group J] [Group P]
  [CommRing R] [Algebra k R] {n : ℕ}

/-- Geometric input for one finite tuple. Coordinate ring B, invariant
ring A and excursion algebra R are distinct. The point condition is the
closed-orbit choice over an already existing geometric point. -/
structure TupleChart (r : J →* Matrix (Fin n) (Fin n) k)
    (p : J →* P) (δ : Γ →* P) (τ : Γ → R)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → R)
    (S : Finset Γ) where
  A : Type
  B : Type
  [ringA : CommRing A]
  [ringB : CommRing B]
  [algA : Algebra k A]
  [algB : Algebra k B]
  [ft : Algebra.FiniteType k B]
  j : A →ₐ[k] B
  avg : B →ₗ[k] A
  one : avg 1 = 1
  proj : ∀ a b, avg (j a * b) = a * avg b
  op : A →ₐ[k] R
  point : (B →ₐ[k] k) → Γ → J
  component : ∀ φ g, g ∈ S → p (point φ g) = δ g
  closed : ∀ φ : B →ₐ[k] k, ∃ ψ : B →ₐ[k] k, (∀ a, ψ (j a) = φ (j a)) ∧
    ∀ a ∈ wordSpace r S (point ψ), (∀ b ∈ wordSpace r S (point ψ), (a*b).trace = 0) → a = 0
  word : ∀ l ∈ Words S, ∃ a : A, op a = τ l.prod ∧
    ∀ φ : B →ₐ[k] k, φ (j a) = (r (wordEval (point φ) l)).trace
  coord : ∀ l (y : Fin l → Γ), (∀ i, y i ∈ S) → ∀ f ∈ inv l, ∃ a : A,
    op a = ev l y f ∧ ∀ φ : B →ₐ[k] k, φ (j a) = f (fun i => point φ (y i))

structure ExcursionSystem (r : J →* Matrix (Fin n) (Fin n) k)
    (p : J →* P) (δ : Γ →* P) (R : Type) [CommRing R] [Algebra k R] where
  inv : ∀ l : ℕ, Set ((Fin l → J) → k)
  ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → R
  τ : Γ → R
  invariant : ∀ l, ∀ f ∈ inv l, ∀ x : Fin l → J, ∀ g ∈ p.ker,
    f (fun j => g * x j * g⁻¹) = f x
  separate : ∀ l (x y : Fin l → J),
    red n (alg J n r (Set.range x)) → red n (alg J n r (Set.range y)) →
    (∀ f ∈ inv l, f x = f y) → ∃ g ∈ p.ker, ∀ j, g * x j * g⁻¹ = y j
  chart : ∀ S, TupleChart r p δ τ inv ev S

variable [IsAlgClosed k] {r : J →* Matrix (Fin n) (Fin n) k}
    {p : J →* P} {δ : Γ →* P}

theorem ExcursionSystem.parameter (D : ExcursionSystem r p δ R) (hr : Function.Injective r)
    (χ : R →ₐ[k] k) :
    ∃ σ : Γ →* J, (∀ γ, p (σ γ) = δ γ) ∧
      red n (alg J n r (Set.range σ)) ∧
      (∀ γ η, (r (σ γ) * r (σ η)).trace = χ (D.τ (γ*η))) ∧
      ∀ l (y : Fin l → Γ), ∀ u ∈ D.inv l, u (fun j => σ (y j)) = χ (D.ev l y u) := by
  apply glue r p δ (fun g => χ (D.τ g)) D.inv (fun l y f => χ (D.ev l y f))
    hr D.invariant D.separate
  apply cofinalTables hr
  intro S
  let T := D.chart S
  let := T.ringA
  let := T.ringB
  let := T.algA
  let := T.algB
  let := T.ft
  obtain ⟨φ,hφ⟩ := extendCharacter T.j T.avg T.one T.proj (χ.comp T.op)
  obtain ⟨ψ,hψ,hred⟩ := T.closed φ
  refine ⟨T.point ψ,hred,T.component ψ,?_,?_⟩
  · intro l hl
    obtain ⟨a,ha,he⟩ := T.word l hl
    rw [← he,hψ,hφ,AlgHom.comp_apply,ha]
  · intro l y hy f hf
    obtain ⟨a,ha,he⟩ := T.coord l y hy f hf
    rw [← he,hψ,hφ,AlgHom.comp_apply,ha]
end ExcLabel
#print axioms ExcLabel.ExcursionSystem.parameter

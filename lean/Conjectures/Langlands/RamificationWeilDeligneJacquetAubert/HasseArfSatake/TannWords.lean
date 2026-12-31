
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannFiber
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Mixed tensor words and the stabilizer theorem

Start with one generator, not necessarily self-dual. All arrows between
words are linear intertwiners. Naturality for evaluation forces the
contragredient action, so the evaluation homomorphism is injective.
Conversely, every allowed matrix extends to all words. To identify the image
it remains to exhibit enough invariant tensors to cut out the matrices.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open scoped TensorProduct

/-- Parenthesized mixed tensor words, with duals of arbitrary words. -/
inductive Word
  | unit
  | gen
  | dual (w : Word)
  | tens (w z : Word)

open Word

variable (K V : Type u) [Field K] [AddCommGroup V] [Module K V]

/-- The forgetful functor on objects. -/
def space : Word → ModuleCat.{u} K
  | unit => ModuleCat.of K K
  | gen => ModuleCat.of K V
  | dual w => ModuleCat.of K (Module.Dual K (space w))
  | tens w z => ModuleCat.of K (space w ⊗[K] space z)

theorem word_finite [Module.Finite K V] (w : Word) : Module.Finite K (space K V w) := by
  induction w with
  | unit => exact inferInstanceAs (Module.Finite K K)
  | gen => exact inferInstanceAs (Module.Finite K V)
  | dual w ih => exact inferInstanceAs (Module.Finite K (space K V w →ₗ[K] K))
  | tens w z ih jh =>
    exact inferInstanceAs (Module.Finite K (space K V w ⊗[K] space K V z))

variable {K V}

/-- A matrix extends functorially by tensor product and inverse transpose. -/
def act (g : V ≃ₗ[K] V) : (w : Word) → space K V w ≃ₗ[K] space K V w
  | unit => LinearEquiv.refl K K
  | gen => g
  | dual w => (act g w).symm.dualMap
  | tens w z => TensorProduct.congr (act g w) (act g z)

theorem act_tmul (g : V ≃ₗ[K] V) {w z : Word} (x : space K V w) (y : space K V z) :
    act g (tens w z) (x ⊗ₜ[K] y) = (act g w x ⊗ₜ[K] act g z y) :=
  TensorProduct.congr_tmul _ _ _ _

variable (P : (V ≃ₗ[K] V) → Prop)

/-- The mixed-tensor category for a family of matrices. Its arrows are
all linear intertwiners, so it also handles extra relations among tensors. -/
def mixed : Fiber K Word where
  obj := space K V
  maps w z := { f | ∀ g, P g → ∀ x, act g z (f x) = f (act g w x) }
  unit := unit
  η := id
  tensor := tens
  pure _ _ x y := x ⊗ₜ[K] y

/-- Evaluation at the generating word. -/
def eval : (mixed P).Aut →* (V ≃ₗ[K] V) :=
  (mixed P).component gen

/-- Allowed matrices act on every object and respect every intertwiner. -/
def extend (g : V ≃ₗ[K] V) (hg : P g) : (mixed P).Aut :=
  ⟨act g, fun _ _ _ hf x ↦ hf g hg x, fun _ ↦ rfl, fun _ _ x y ↦ act_tmul g x y⟩

theorem eval_extend (g : V ≃ₗ[K] V) (hg : P g) : eval P (extend P g hg) = g := rfl

theorem eval_congr {U : Type u} [AddCommGroup U] [Module K U] (b : U ≃ₗ[K] U)
    (x : Module.Dual K U ⊗[K] U) :
    let pair := TensorProduct.lift (LinearMap.id : Module.Dual K U →ₗ[K] Module.Dual K U)
    pair x = pair (TensorProduct.congr b.symm.dualMap b x) := by
  dsimp only
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul f x =>
    rw [TensorProduct.congr_tmul]
    change f x = f (b.symm (b x))
    rw [LinearEquiv.symm_apply_apply]

/-- Evaluation is an intertwiner for every family of matrices. -/
theorem evaluation_mem (w : Word) :
    TensorProduct.lift (LinearMap.id : Module.Dual K (space K V w) →ₗ[K] Module.Dual K (space K V w))
      ∈ (mixed P).maps (tens (dual w) w) unit := by
  intro g _ x
  exact eval_congr (act g w) x

theorem dual_pair (a : (mixed P).Aut) (w : Word)
    (f : Module.Dual K (space K V w)) (x : space K V w) :
    LinearMap.applyₗ (R := K) (M₂ := K) (a.val w x) (a.val (dual w) f) = f x := by
  have h := a.property.1 _ _ _ (evaluation_mem P w) (f ⊗ₜ[K] x)
  have t := a.property.2.2 (dual w) w f x
  rw [show a.val (tens (dual w) w) (f ⊗ₜ[K] x) = _ from t] at h
  exact h.symm.trans (a.property.2.1 _)

/-- The component on each word is forced by the component on the generator. -/
theorem determined (a : (mixed P).Aut) (w : Word) :
    a.val w = act (eval P a) w := by
  induction w with
  | unit => exact LinearEquiv.ext fun r ↦ a.property.2.1 r
  | gen => rfl
  | dual w ih =>
    change a.val (dual w) = (act (eval P a) w).symm.dualMap
    rw [← ih]
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro x
    have h := dual_pair P a w f ((a.val w).symm x)
    erw [LinearEquiv.apply_symm_apply] at h
    exact h
  | tens w z ih jh =>
    apply LinearEquiv.ext
    intro x
    induction x using TensorProduct.inductionOn with

    | add x y hx hy => erw [map_add, map_add, hx, hy]
    | tmul x y =>
      erw [act_tmul, ← ih, ← jh]
      exact a.property.2.2 w z x y

theorem eval_injective : Function.Injective (eval P) := by
  intro a b h
  apply Subtype.ext
  funext w
  rw [determined P a w, determined P b w, h]

/-- Every invariant covariant tensor is fixed by every tensor automorphism. -/
theorem invariant (a : (mixed P).Aut) {w : Word} (t : space K V w →ₗ[K] K)
    (ht : ∀ g, P g → ∀ x, t (act g w x) = t x) (x : space K V w) :
    t (act (eval P a) w x) = t x := by
  rw [← determined P a w]
  have hm : t ∈ (mixed P).maps w unit := fun g hg y ↦ (ht g hg y).symm
  exact (a.property.1 w unit t hm x).symm.trans (a.property.2.1 _)

end LanglandsGaloisGeo.HasseArfSatake.Tannaka

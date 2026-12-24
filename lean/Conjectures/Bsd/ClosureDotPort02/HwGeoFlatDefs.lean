import Conjectures.Bsd.ClosureDotPort02.HwGeoTensorPrice
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   Original module: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec
   Original file: lean/OAI/NumberTheory/Transcendence/Tensor/SensorTwo/FlatSpec.lean
   Original blob: 05cd32a03c0cbce2c16a7d6222ad57ba4db68446
   Scope: blockTensor and FlatTest, independent of the SensorTwo.Spec target.
   Original module: OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
   Original file: lean/OAI/NumberTheory/Transcendence/Tensor/Flat/Defs.lean
   Original blob: 680499b3c5a7b63b214ed3a867f943e9be0494ba
   The original FlatBound declaration depends on SensorTwo.Spec and is not included.
-/
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open scoped Classical

def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0

/-- Weak flat price in exponential units. Values outside nonempty finite
formats don't matter. -/
structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

/-- One shared label, nonempty finite support, size ≥ 2 as in EP. -/
structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size

namespace Label

variable (l : Label)

instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩

abbrev Index := ↥l.S → Fin l.size

def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _

def tensor : l.Index → ℤ :=
  shared _ _ _

def cost : ℝ :=
  width l.S * Real.logb 2 l.size

end Label

/-- Product of finitely many shared labels (possibly overlapping).
E.g., use `t.Y` for the entries; `t.cost` for price (justified separately).
Open `Classical` for `Fintype t.Index` as needed. -/
structure Target where
  n : ℕ
  label : Fin n → Label

namespace Target

variable (t : Target)

abbrev Index := ∀ i, (t.label i).Index

def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout

def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor

def cost : ℝ := ∑ i, (t.label i).cost

def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)

end Target

lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact ite_eq_left ‹_›
  · exact (hi rfl).elim

lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)

end OAI.NumberTheory.Transcendence.Tensor.Flat

import Mathlib

/-!
Faithful zero-sugar signature export for HeckeWeil Band, Information,
Interp, JM, and Tile modules.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Band
- OAI/NumberTheory/HeckeWeil/Information/{Basic,Law,Info}
- OAI/NumberTheory/HeckeWeil/Interp/{Common,Geo,Input,Rect,Cut}
- OAI/NumberTheory/HeckeWeil/JM/{Layer,Capacitor,Bank}
- OAI/NumberTheory/HeckeWeil/Tile/Box
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega

open NumberField Real Finset
open scoped BigOperators Classical

/-! ## Band and Slot (HeckeWeil.Band) -/

structure Band where
  lo : ℝ
  hi : ℝ

namespace Band

def len (I : Band) : ℝ := I.hi - I.lo
def u (I : Band) : ℝ := Real.exp I.lo
def mass (I : Band) : ℝ := Real.exp I.hi - I.u
def Valid (I : Band) : Prop := I.lo < I.hi
def sub (I J : Band) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
def Apart (I J : Band) : Prop := I.hi ≤ J.lo ∨ J.hi ≤ I.lo
def shift (I : Band) (c : ℝ) : Band := ⟨I.lo + c, I.hi + c⟩

end Band

structure Slot extends Band where
  w : ℝ

def Slot.r (s : Slot) : ℝ := s.w * s.len
def Slot.d (s : Slot) (fielddeg : ℝ) : ℝ := s.w / fielddeg * s.mass

/-! ## Shannon Entropy on Finite Alphabets (HeckeWeil.Information) -/

namespace Info

def prob {A : Type*} (p : A → Prop) : ℝ :=
  (Nat.card {a // p a} : ℝ) / (Nat.card A : ℝ)

def mass {A α : Type*} (f : A → α) (i : α) : ℝ :=
  prob fun a => f a = i

def Uniform {A α : Type*} (f : A → α) : Prop :=
  ∀ i : α, Nat.card {a // f a = i} * Nat.card α = Nat.card A

def info {A α : Type*} (f : A → α) : ℝ :=
  -∑' i : α, mass f i * Real.log (mass f i)

/-- Monotonicity of finite-alphabet entropy under refinement (Information.Info). -/
def InfoMonoProp : Prop :=
  ∀ (A α β : Type) [Finite A] (f : A → α) (g : A → β),
    (∀ a b : A, g a = g b → f a = f b) → info f ≤ info g

end Info

/-! ## Interpolation Weights and Integral Boxes (Interp, Tile) -/

namespace Interp

def absDeg (K : Type*) [Field K] [NumberField K] : ℝ :=
  (Module.finrank ℚ K : ℝ)

def ponWt (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  Real.log (p : ℝ) / absDeg K

/-- Support-and-level cut property linking JM layers and interpolation cuts. -/
structure Supports {X : Type*} [PartialOrder X] (g : X → WithTop ℝ) (m : X) : Prop where
  le_min : ∀ x : X, g m ≤ g x
  cut_eq : ∀ t : ℝ, ∃ y : X, y ≤ m ∧ g y ≤ g m + (t : WithTop ℝ)

end Interp

namespace Tile

abbrev I (K : Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def coord (K : Type) [Field K] [NumberField K] : 𝓞 K ≃+ (I K → ℤ) :=
  (RingOfIntegers.basis K).equivFun.toAddEquiv

def arch (K : Type) [Field K] [NumberField K] : 𝓞 K →+* mixedEmbedding.mixedSpace K :=
  (mixedEmbedding K).comp (algebraMap (𝓞 K) K)

/-- Basis cardinality identity for integral boxes (Tile.Box). -/
def CardIProp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Fintype.card (I K) = Module.finrank ℚ K

end Tile

end Conjectures.Bsd.HwCoreMega

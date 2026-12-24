import Conjectures.Bsd.ClosureExportShaSeedMainMega.M01Statement

/-!
Pure no-sugar, transparent port of OAI.NumberTheory.RankCircuits.Place.{Basic,Frobenius,Height,Divisor,API},
Analytic.Hartley (rdLog), and OAI.NumberTheory.ShaFiniteness.Op.VPlace.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaSeedMainMega

open NumberField Module Filter Real

/-! ## Finite and Infinite Places -/

abbrev Cp (p : Nat.Primes) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  PadicComplex p.val

abbrev Arch (K : Type*) [Field K] := K →+* ℂ
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace (K : Type*) [Field K] := Σ p : Nat.Primes, FinEmb K p

inductive Place (K : Type*) [Field K]
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs {K : Type*} [Field K] : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e =>
    letI : Fact e.1.val.Prime := ⟨e.1.property⟩
    (NormedField.toAbsoluteValue (Cp e.1)).comp e.2.injective

def psum {K : Type*} [Field K] [NumberField K] (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

def ht {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  psum (fun v => Real.posLog (v.abs x))

def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

def frobeniusAt {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (-Real.log ‖(discr K : Cp p)‖) / finrank ℚ K

def rdLog (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + Real.log (finrank ℚ K)) ^ 2 + rdLog K

/-! ## Arakelov Divisors -/

structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K,
    letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    ∃ x : K, ‖v.2 x‖ = Real.exp (val (.fin v))

namespace Divisor

variable {K : Type*} [Field K]

instance : CoeFun (Divisor K) (fun _ => Place K → ℝ) := ⟨val⟩

def deg [NumberField K] (a : Divisor K) : ℝ := psum a

def Cost (a : Divisor K) (x : K) : Prop := ∀ v : Place K, v.abs x ≤ Real.exp (a v)

end Divisor

class PlaceAPI : Prop where
  approx {K : Type} [Field K] [NumberField K] (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ Real.exp (a v)
  unram_iff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1
  unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v x‖ < 1 → ‖v x‖ ≤ (p.val : ℝ)⁻¹
  frobeniusAt_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v
  frobeniusAt_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    diffLog K p ≤ Real.log p.val - Real.log ‖(finrank ℚ K : Cp p)‖
  rdLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ Real.log (finrank ℚ K) + ∑ p ∈ s, Real.log p.val
  exists_split (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

/-! ## Vertical Finite Places (Op.VPlace) -/

def VPlace (K : Type) [Field K] (p : Nat.Primes) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Quotient (Setoid.ker fun v : FinEmb K p => fun x : K => ‖v x‖)

abbrev AllVPlace (K : Type) [Field K] := Σ p : Nat.Primes, VPlace K p

namespace VPlace

variable {K : Type} [Field K] {p : Nat.Primes}

def mk (v : FinEmb K p) : VPlace K p :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Quotient.mk _ v

def rep (v : VPlace K p) : FinEmb K p :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Quotient.out v

lemma mk_rep (v : VPlace K p) : mk v.rep = v :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Quotient.out_eq v

lemma mk_eq_mk {v w : FinEmb K p} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    mk v = mk w ↔ ∀ x : K, ‖v x‖ = ‖w x‖ := by
  let : Fact p.val.Prime := ⟨p.property⟩
  exact Quotient.eq.trans funext_iff

def weight (v : VPlace K p) : ℝ :=
  Nat.card {w : FinEmb K p // mk w = v} / (Nat.card (FinEmb K p) : ℝ)

lemma weight_pos [NumberField K] (v : VPlace K p) : 0 < v.weight := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have h1 : Nonempty {w : FinEmb K p // mk w = v} := ⟨⟨v.rep, mk_rep v⟩⟩
  have h2 : Nonempty (FinEmb K p) := ⟨v.rep⟩
  have : Finite (FinEmb K p) := by
    let f : FinEmb K p → (K →ₐ[ℚ] Cp p) := fun e => e.toRatAlgHom
    exact Finite.of_injective f fun _ _ h => DFunLike.ext _ _ fun x => DFunLike.congr_fun h x
  unfold weight
  exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

end VPlace

end Conjectures.Bsd.ShaSeedMainMega

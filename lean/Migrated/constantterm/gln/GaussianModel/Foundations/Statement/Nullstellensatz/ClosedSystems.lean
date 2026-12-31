-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Filter Topology Set

variable {k K L : Lin} [Sited k] [Sited K] [Sited L]

def ExistsFlatSpecialisation : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (P : Spins) (E : Extension K) (ρ : RankOneConstantFlag E.Ω), IsState (P.sites {0}) ρ →
  ∃ (E' : Extension K) (ρ' : RankOneConstantFlag E'.Ω), E'.IsFlat ∧ IsState (P.sites {0}) ρ' ∧
    (∀ b, ρ.LawSupportedIn (Iic b) → ρ'.LawSupportedIn (Iic b)) ∧ entropy ρ ≤ entropy ρ' ∧
    ∀ d C, P.IsTest d C → Flag.pair (P.statePower ρ d) (img E.j.toEmb C) ≤ Flag.pair (P.statePower ρ' d) (img E'.j.toEmb C)

structure ClosedSystem (K : Lin) [Sited K] where
  P : Spins
  bounds : Set ℝ
  nonempty : bounds.Nonempty
  entropies : Set ℝ
  I : Type
  d : I → ℕ
  C : I → RankOneConstantFlag K
  isTest (i) : P.IsTest (d i) (C i)
  θ : I → ℝ

structure ClosedSystem.Solves (s : ClosedSystem K) (j : SitedFieldEmbedding K L) (ρ : RankOneConstantFlag L) : Prop where
  state : IsState (s.P.sites {0}) ρ
  bound : ∀ b ∈ s.bounds, ρ.LawSupportedIn (Iic b)
  entropy : ∀ h ∈ s.entropies, h ≤ entropy ρ
  pair (i) : s.θ i ≤ Flag.pair (s.P.statePower ρ (s.d i)) (img j.toEmb (s.C i))

def Family.steps [Complete L] {I : Type} (C : I → RankOneConstantFlag L) : Family (fun _ => I × ℝ) L := fun n a => ((C a.1).above a.2).pow (Fin n)

structure ClosedSystem.Approximate [Complete K] (s : ClosedSystem K) (c : SitedFieldEmbedding k K) {N : Type} (l : Filter N) (E : N → Extension k)
    (C : ∀ n, s.I → RankOneConstantFlag (E n).Ω) (ρ : ∀ n, RankOneConstantFlag (E n).Ω) : Prop where
  state (n) : IsState (s.P.sites {0}) (ρ n)
  tests (i) : ∃ (S : Set Site) (a b : ℝ), S.Countable ∧ ∀ n, (∀ t, On S (C n i t)) ∧ (C n i).LawSupportedIn (Icc a b)
  type : Tendsto (fun n => typeOver (E n).j (.steps (C n))) l (𝓝 (typeOver c (.steps s.C)))
  bound : ∀ b ∈ s.bounds, ∀ ε > 0, ∀ᶠ n in l, (ρ n).LawSupportedIn (Iic (b + ε))
  entropy : ∀ h ∈ s.entropies, ∀ ε > 0, ∀ᶠ n in l, h - ε ≤ entropy (ρ n)
  pair (i) : ∀ ε > 0, ∀ᶠ n in l, s.θ i - ε ≤ Flag.pair (s.P.statePower (ρ n) (s.d i)) (C n i)

variable {J : Type} {ι : J → Type} [∀ a, Finite (ι a)]

variable (ι) in
@[reducible] def WordIndex : List J → Type
  | [] => Unit
  | a :: w => WordIndex w × ι a

instance WordIndex.finite : ∀ w, Finite (WordIndex ι w)
  | [] => inferInstanceAs (Finite Unit)
  | a :: w => have := finite w; inferInstanceAs (Finite (WordIndex ι w × ι a))

end GaussianFoundations.Nullstellensatz

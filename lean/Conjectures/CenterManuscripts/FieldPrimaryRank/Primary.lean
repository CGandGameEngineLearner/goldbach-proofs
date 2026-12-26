import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Classes

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K)

abbrev L (K : Type) [Field K] := AlgebraicClosure K
abbrev G (K : Type) [Field K] := L K ≃ₐ[K] L K
abbrev B := (E.toAffine.baseChange (L K)).Point
abbrev act (σ : G K) : B E →+ B E :=
  Affine.Point.map (W' := E.toAffine) σ.toAlgHom

def diff : B E →+ (G K → B E) where
  toFun t σ := act E σ t - t
  map_zero' := by funext σ; simp
  map_add' := by intro a b; funext σ; simp only [map_add,Pi.add_apply]; abel

def localSolution (z : G K → B E) (V : Type) [Field V] [Algebra K V] :=
  ∀ ι : L K →ₐ[K] AlgebraicClosure V, ∃ P : (E.toAffine.baseChange (AlgebraicClosure V)).Point,
    ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ : G K),
      (∀ x, τ (ι x) = ι (σ x)) →
      Affine.Point.map (W' := E.toAffine) ι (z σ) =
        Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P

def Z (z : G K → B E) :=
  IsLocallyConstant z ∧ (∀ σ τ, z (σ * τ) = z σ + act E σ (z τ)) ∧
  (∀ v : NumberField.InfinitePlace K, localSolution E z v.Completion) ∧
  ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
    localSolution E z (v.adicCompletion K)

abbrev C (m : ℕ) := {z : G K → B E // Z E z ∧ ∀ σ, m • z σ = 0}
abbrev Sel (m : ℕ) := Quot (fun z w : C E m => ∃ T : B E, m • T = 0 ∧
  ∀ σ, z.val σ - w.val σ = diff E T σ)
abbrev Sha (m : ℕ) := Classes (diff E) (fun z => Z E z ∧ ∃ P, ∀ σ, m • z σ = diff E P σ)
abbrev Primary (p : ℕ) := Classes (diff E)
  (fun z => Z E z ∧ ∃ j : ℕ, ∃ P, ∀ σ, (p^j) • z σ = diff E P σ)
abbrev rk := Module.finrank ℤ E.toAffine.Point

def Cardinality := ∀ m : ℕ, 2 ≤ m → Finite (Sel E m) ∧ Finite (Sha E m) ∧
  Nat.card (Sel E m) = m ^ rk E * Nat.card (Ker E.toAffine.Point m) * Nat.card (Sha E m)

lemma sha_nonempty (m : ℕ) : Nonempty (Sha E m) := by
  have h (V : Type) [Field V] [Algebra K V] : localSolution E 0 V := by
    intro ι
    exact ⟨0,fun τ σ _ => by simp⟩
  have hz : Z E 0 := ⟨IsLocallyConstant.const 0,fun σ τ => by simp,fun _ => h _,fun _ => h _⟩
  exact ⟨Quot.mk _ ⟨0,hz,0,fun σ => by simp⟩⟩

lemma sha_bound {p : ℕ} (hp : Finite (Primary E p)) (j : ℕ) :
    Nat.card (Sha E (p^j)) ≤ Nat.card (Primary E p) := by
  have aux : ∃ f : Sha E (p^j) → Primary E p, Function.Injective f :=
    incl _ (fun _ h => ⟨h.1,j,h.2⟩)
  obtain ⟨f,hf⟩ := aux
  exact Nat.card_le_card_of_injective f hf

variable [E.IsElliptic]
lemma lower (hc : Cardinality E) (m : ℕ) (hm : 2 ≤ m) :
    m ^ rk E ≤ Nat.card (Sel E m) := by
  have := FieldMordellWeil K E
  obtain ⟨_,hd,he⟩ := hc m hm
  have := sha_nonempty E m
  rw [he]
  exact (Nat.le_mul_of_pos_right _ (kernel_bounds E.toAffine.Point m (by omega)).1).trans
    (Nat.le_mul_of_pos_right _ Nat.card_pos)

lemma small (hc : Cardinality E) (hp : ∃ p : ℕ, Nat.Prime p ∧ Finite (Primary E p)) :
    ∃ m : ℕ, 2 ≤ m ∧ Nat.card (Sel E m) < m^(rk E + 1) := by
  have := FieldMordellWeil K E
  obtain ⟨p,hp,hf⟩ := hp
  let N := Nat.card (Tor E.toAffine.Point) * Nat.card (Primary E p)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (N+1) hp.one_lt
  have hm : 2 ≤ p^j := by omega
  refine ⟨p^j,hm,?_⟩
  rw [(hc _ hm).2.2,mul_assoc,pow_succ (p^j) (rk E)]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  exact lt_of_le_of_lt (Nat.mul_le_mul (kernel_bounds E.toAffine.Point (p^j) (by omega)).2
    (sha_bound E hf j)) (by change N < p^j;omega)

end
end PRank

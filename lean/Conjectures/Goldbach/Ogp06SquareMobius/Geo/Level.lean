import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Fibre

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Level.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open WeierstrassCurve RamanujanPetersson
namespace OgpMobiusProof

/-! Express the normalized trace sum by the finite marked family. -/
noncomputable section
namespace OGP.Geo
open Polynomial WeierstrassCurve RamanujanPetersson RamanujanPeterssonGeneral
  Dw Finset

variable {M : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

def markWeight (M : ℕ) (s : F) : ℤ :=
  if (curve s).Δ ≠ 0 then (marked (cover M) (exclude M) s:ℤ) else 0

def integral (F : Type) [Field F] [Fintype F] [DecidableEq F] (M : ℕ) (g : ℤ → ℤ) : ℤ :=
  ∑ s : F, markWeight M s * g (traceFrob (curve s))

abbrev OpenSet (F : Type) [Field F] := {s : F // (curve s).Δ ≠ 0}

theorem cover_all (a b : F) (h : (tnf a b).Δ ≠ 0)
    (u : OrdAt (tnf a b) 5 0 0) : ∃ s : OpenSet F, curve s.1 = tnf a b := by
  obtain ⟨ns,o⟩ := u
  have y := (five_iff h).mp o
  subst b
  exact ⟨⟨a,h⟩,rfl⟩

open Classical in
theorem ell_integral (g : ℤ → ℤ) (m : 0 < M) (e : (M:F) ≠ 0) :
    ellSumLevel F (5*M) g = (variableChangeCard (Fintype.card F):ℤ) * integral F M g := by
  have t := sum_coords (T:=OpenSet F) (N₀:=5) (M:=M) (N:=5*M) (fun t => curve t.val)
    (fun t => t.property) (fun t => ⟨_,_,rfl⟩)
    (fun t t' h _ => Subtype.ext (congrArg WeierstrassCurve.a₁ h))
    cover_all (by decide) m.ne' rfl (fun W => g (traceFrob W))
    (fun C W _ => congrArg g (traceFrob_variableChange' _ _))
  rw [card_variableChange] at t
  refine Eq.trans ?_ (t.trans ?_)
  · rw [ellSumLevel,ellSum,sum_filter]
    exact sum_congr rfl fun a _ => by rw [levelPointCount_eq _ (by omega : 5*M ≠ 1)]
  congr 1
  have r : integral F M g = ∑ s : OpenSet F,
      (marked (cover M) (exclude M) s.1:ℤ) * g (traceFrob (curve s.1)) := by
    rw [← sum_subtype (p:=fun s : F => (curve s).Δ ≠ 0) (univ.filter (fun s : F => (curve s).Δ ≠ 0)) (by simp) (fun s => (marked (cover M) (exclude M) s:ℤ) * g (traceFrob (curve s))),
      sum_filter,integral]
    exact sum_congr rfl fun s _ => by simp only [markWeight,ite_mul,zero_mul]
  rw [r]
  apply sum_congr rfl
  intro t _
  rw [← marked_card m e t.property,mul_comm]
  unfold labelled
  congr!

variable {p n : ℕ} [hp : Fact p.Prime]
theorem cast_nat (F : Type) [Field F] {a : ℕ} (b : 0 < a) (e : a < ringChar F) : (a:F) ≠ 0 :=
  fun h => e.not_ge (Nat.le_of_dvd b ((CharP.cast_eq_zero_iff F (ringChar F) a).mp h))

theorem card_eq (hn : 0 < n) : Fintype.card (GaloisField p n) = p^n := by
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne']

theorem quotient (g : ℤ → ℤ) (m : 0 < M) (e : M < p) (hn : 0 < n) :
    (ellSumLevel (GaloisField p n) (5*M) g:ℂ) / (variableChangeCard (p^n):ℂ) =
      (integral (GaloisField p n) M g:ℂ) := by
  have a : 1 < p^n := one_lt_pow₀ hp.out.one_lt hn.ne'
  have b : (variableChangeCard (p^n):ℂ) ≠ 0 := by
    exact_mod_cast (show variableChangeCard (p^n) ≠ 0 from
      (Nat.mul_pos (by omega : 0 < p^n-1) (pow_pos (by omega : 0 < p^n) 3)).ne')
  have r : (M:GaloisField p n) ≠ 0 := cast_nat _ m (by rw [ringChar.eq _ p];exact e)
  rw [ell_integral _ m r,card_eq hn,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ b]
end OGP.Geo

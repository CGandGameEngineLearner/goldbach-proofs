import ResearchSupport.DeltaGln.RatFinite
import ResearchSupport.DeltaGln.RatInfinity
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.DirichletCharacterData

/-! Build the completed L-function over ℚ from gln's classical parameter data.
The case of modulus one has no rank-one input. For larger moduli the twist
is by the actual primitive character, at every prime including the ramified ones. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Rational
open MeasureTheory
open Automorphic (IsChar)
open GeneralLinearForms.ClassicalNewforms
open scoped Classical

abbrev completedData (m d j : ℕ) (β : ℕ → Multiset ℂ) (Ξ : ℂ → ℂ) (n : ℝ → ℕ) :
    GeneralLinearForms.B.LFunctionData :=
  ⟨fun p => β p, archParams m j, 0, Real.sqrt ((d : ℝ)^(m+1)), Ξ, n⟩

def ClosedData (m : ℕ) {d : ℕ} (ψ : DirichletCharacter ℂ d) : Prop :=
  ∃ (j : ℕ) (β : ℕ → Multiset ℂ) (Ξ : ℂ → ℂ) (n : ℝ → ℕ),
    j ≤ 1 ∧ (∀ p : Nat.Primes, β p = twistedRoots m ψ p) ∧
      (completedData m d j β Ξ n).Ok (m+1)

private theorem assembleData {B : DeltaBase} {m d j : ℕ} {φ : B.Z → ℂ}
    {β : ℕ → Multiset ℂ} {μ : Multiset ℂ} {a : ℕ → ℝ} {ε : ℂ}
    (hd : 0 < d) (ψ : DirichletCharacter ℂ d)
    (hc : IsChar (m+1) φ) (hs : B.Still φ)
    (hz : ∫ g : B.Z.ker, φ g ∂GaussianFoundations.Zeros.haar B.Z = 0)
    (D : B.Data φ β μ a ε) (hj : j ≤ 1)
    (sh : FiniteCoverTheory.HasShifts (φ ∘ B.ι) (archParams m j))
    (h : ∀ p : Nat.Primes, β p = twistedRoots m ψ p ∧
      a p = ((d^(m+1)).factorization p : ℝ)) : ClosedData m ψ := by
  obtain ⟨unique,r,Ξ,n,int,-,ok⟩ := ((s_data B) _ _ _ _ _ _ hc D).2 hs
  obtain rfl := unique _ sh
  obtain rfl : r = 0 := Nat.cast_eq_zero.1 (int.symm.trans hz)
  have q : (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p) = (d : ℝ)^(m+1) := by
    rw [← Nat.cast_pow, ← Conv.prod_fact (pow_ne_zero (m+1) hd.ne')]
    refine finprod_congr fun p => ?_
    rw [(h p).2]
  rw [q, Multiset.replicate_zero] at ok
  exact ⟨j, β, Ξ, n, hj, fun p => (h p).1, ok⟩

theorem closedData {m d : ℕ} (hm : 1 ≤ m) (hd : 0 < d) (ψ : DirichletCharacter ℂ d)
    (hp : ψ.IsPrimitive) : ClosedData m ψ := by
  obtain ⟨B⟩ := s_deltaBase
  obtain ⟨φ,h⟩ := pureExists B hm
  obtain ⟨e,ε,β,hβ,D⟩ := h.data
  by_cases h1 : d = 1
  · subst d
    refine assembleData (B:=B) (m:=m) (j:=m/2 % 2) hd ψ h.char h.still ?_ D
      (by omega) D.2.2.1 ?_
    · simpa only [Pi.one_apply, one_mul] using h.orth 1 Automorphic.isChar_one
    · intro p
      have pv : ¬(p : ℕ) ∣ 1 := p.2.not_dvd_one
      have one : ψ (p : ℕ) = 1 := by
        rw [Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one]
      simp [twistedRoots, pv, one, hβ p]
  obtain ⟨χ, εχ, hc, sc, Dc⟩ := s_dir B s_semi d ψ (by omega) hp
  have hi : IsChar (m+1) (χ * φ) := by simpa using hc.mul h.char
  have st : B.Still (χ * φ) := fun t => by
    rw [Pi.mul_apply, sc t, h.still t]
    rfl
  obtain ⟨γ,μ,a,η,T⟩ := B.exists_data hi
  obtain ⟨j,hj,sh⟩ := twisted_shifts (m:=m) (e:=e) ψ.even_or_odd D.2.2.1 Dc.2.2.1
  refine assembleData (B:=B) (m:=m) (j:=j) hd ψ hi st (h.orth χ hc) T hj sh ?_
  intro p
  obtain ⟨hF,aF⟩ := D.2.2.2 p
  rw [hβ p] at hF aF
  obtain ⟨g,c⟩ := Dc.2.2.2 p
  obtain ⟨t,b⟩ := T.2.2.2 p
  have v := twistAtPrime (m:=m) (β:=γ p) ψ p (localChar (B:=B) h.char p)
    (localChar (B:=B) hc p) hF aF g c t
  exact ⟨v.1, b.trans v.2⟩

end GoldbachGL.Rational

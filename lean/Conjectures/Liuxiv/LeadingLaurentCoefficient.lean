import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Leading nonzero Laurent coefficient of polynomial families

Formalizes the polynomial extraction of the leading nonzero Laurent coefficient and lossless
specialization of polynomial-coefficient relations and eigenvalue identities at `s = 0`, used in
the proof of Theorem 4.13 (pp. 71–73) of Jihao Liu, *Global Langlands functoriality over
function fields*, `liuxiv:2612.0205v1`.

Given a field `k`, an arbitrary index type `Ω`, a polynomial family `F : Ω → Polynomial k` that is
not identically zero, and a denominator `p : Polynomial k`:
- `minOrder F hF : ℕ` is the minimal vanishing order `a = min_g ord₀(F g)`;
- `laurentOrder p F hF : ℤ := (minOrder F hF : ℤ) - (p.natTrailingDegree : ℤ)` is the Laurent
  order `d = a - b`;
- `leadingLaurent p F hF : Ω → k` extracts `g ↦ (F g).coeff a / p.coeff b`;
- All finite polynomial-coefficient linear relations and polynomial eigenvalue equations specialize
  at `s = 0` to `leadingLaurent p F hF`, and multiplying both `p` and `F` by a nonzero polynomial
  `q` leaves both `laurentOrder` and `leadingLaurent` invariant.
-/

namespace Liuxiv.LeadingLaurentCoefficient

section General

universe uK uO uI

variable {k : Type uK} [Field k] {Ω : Type uO}

/-- Every polynomial family `F : Ω → Polynomial k` that is not identically zero has a minimal
vanishing order `a : ℕ`: all coefficients of degree `< a` vanish for every `g : Ω`, and some
`g₀ : Ω` has nonzero coefficient of degree `a`. -/
theorem exists_minVanishingOrder (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0) :
    ∃ a : ℕ, (∀ (g : Ω) (j : ℕ), j < a → (F g).coeff j = 0) ∧ ∃ g₀ : Ω, (F g₀).coeff a ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ g : Ω, (F g).coeff n ≠ 0 := by
    rcases hF with ⟨g, hg⟩
    exact ⟨(F g).natTrailingDegree, g, Polynomial.trailingCoeff_ne_zero.mpr hg⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro g j hj
  by_contra hne
  exact Nat.find_min hex hj ⟨g, hne⟩

/-- Minimal vanishing order `a = min_g ord₀(F g)` of a non-identically-zero polynomial family. -/
noncomputable def minOrder (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0) : ℕ :=
  Classical.choose (exists_minVanishingOrder F hF)

/-- Every coefficient of degree strictly below `minOrder F hF` vanishes for every `g : Ω`. -/
theorem coeff_eq_zero_of_lt_minOrder (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0)
    (g : Ω) {j : ℕ} (hj : j < minOrder F hF) :
    (F g).coeff j = 0 :=
  (Classical.choose_spec (exists_minVanishingOrder F hF)).1 g j hj

/-- There exists `g₀ : Ω` whose coefficient at degree `minOrder F hF` is nonzero. -/
theorem exists_coeff_minOrder_ne_zero (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0) :
    ∃ g₀ : Ω, (F g₀).coeff (minOrder F hF) ≠ 0 :=
  (Classical.choose_spec (exists_minVanishingOrder F hF)).2

/-- Uniqueness characterization of `minOrder`: any `a : ℕ` satisfying the minimal-vanishing
properties equals `minOrder F hF`. -/
private theorem eq_minOrder_of_spec (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0) {a : ℕ}
    (hlt : ∀ (g : Ω) (j : ℕ), j < a → (F g).coeff j = 0)
    (hne : ∃ g₀ : Ω, (F g₀).coeff a ≠ 0) :
    minOrder F hF = a := by
  rcases lt_trichotomy (minOrder F hF) a with hlt' | heq | hgt'
  · rcases exists_coeff_minOrder_ne_zero F hF with ⟨g₀, hg₀⟩
    exact (hg₀ (hlt g₀ (minOrder F hF) hlt')).elim
  · exact heq
  · rcases hne with ⟨g₀, hg₀⟩
    exact (hg₀ (coeff_eq_zero_of_lt_minOrder F hF g₀ hgt')).elim

/-- Leading Laurent coefficient function `e(g) = [s^a](F g) / [s^b] p`, where `a = minOrder F hF`
and `b = p.natTrailingDegree`. -/
noncomputable def leadingLaurent (p : Polynomial k) (F : Ω → Polynomial k)
    (hF : ∃ g : Ω, F g ≠ 0) : Ω → k :=
  fun g => (F g).coeff (minOrder F hF) / p.coeff p.natTrailingDegree

/-- When the denominator `p` is nonzero, `leadingLaurent p F hF` is not identically zero. -/
theorem leadingLaurent_ne_zero (p : Polynomial k) (hp : p ≠ 0) (F : Ω → Polynomial k)
    (hF : ∃ g : Ω, F g ≠ 0) :
    ∃ g₀ : Ω, leadingLaurent p F hF g₀ ≠ 0 := by
  rcases exists_coeff_minOrder_ne_zero F hF with ⟨g₀, hg₀⟩
  have hp0 : p.coeff p.natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hp
  exact ⟨g₀, div_ne_zero hg₀ hp0⟩

/-- Lowest-order Cauchy truncation formula at `minOrder F hF`:
`(Q * F g).coeff (minOrder F hF) = Q.eval 0 * (F g).coeff (minOrder F hF)`. -/
theorem coeff_mul_at_minOrder (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0)
    (Q : Polynomial k) (g : Ω) :
    (Q * F g).coeff (minOrder F hF) = Q.eval 0 * (F g).coeff (minOrder F hF) := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, minOrder F hF)]
  · rw [Polynomial.coeff_zero_eq_eval_zero]
  · intro x hx hne
    have hsum : x.1 + x.2 = minOrder F hF := Finset.mem_antidiagonal.mp hx
    have hlt : x.2 < minOrder F hF := by
      rcases x with ⟨x1, x2⟩
      have hx1 : x1 ≠ 0 := by
        intro h0
        apply hne
        exact Prod.ext h0 (by omega)
      omega
    rw [coeff_eq_zero_of_lt_minOrder F hF g hlt, mul_zero]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr (zero_add (minOrder F hF)))

/-- Specialization of any finite polynomial-coefficient linear relation at `s = 0` to the
leading Laurent coefficient function. -/
theorem leadingLaurent_preserves_poly_rel {ι : Type uI} (p : Polynomial k)
    (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0)
    (S : Finset ι) (Q : ι → Polynomial k) (pts : ι → Ω)
    (hrel : ∑ i ∈ S, Q i * F (pts i) = 0) :
    ∑ i ∈ S, (Q i).eval 0 * leadingLaurent p F hF (pts i) = 0 := by
  have hcoeff : (∑ i ∈ S, Q i * F (pts i)).coeff (minOrder F hF) = 0 := by
    rw [hrel, Polynomial.coeff_zero]
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  have hsum : ∑ i ∈ S, (Q i).eval 0 * (F (pts i)).coeff (minOrder F hF) = 0 := by
    simpa [Polynomial.lcoeff_apply, coeff_mul_at_minOrder F hF] using hcoeff
  calc
    ∑ i ∈ S, (Q i).eval 0 * leadingLaurent p F hF (pts i)
      = ∑ i ∈ S, ((Q i).eval 0 * (F (pts i)).coeff (minOrder F hF)) / p.coeff p.natTrailingDegree := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [leadingLaurent, mul_div_assoc]
    _ = (∑ i ∈ S, (Q i).eval 0 * (F (pts i)).coeff (minOrder F hF)) / p.coeff p.natTrailingDegree := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ = 0 := by rw [hsum, zero_div]

/-- Constant-coefficient specialization: any finite `k`-linear relation satisfied by `F`
transfers to `leadingLaurent p F hF`. -/
theorem leadingLaurent_preserves_const_rel {ι : Type uI} (p : Polynomial k)
    (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0)
    (S : Finset ι) (c : ι → k) (pts : ι → Ω)
    (hrel : ∑ i ∈ S, Polynomial.C (c i) * F (pts i) = 0) :
    ∑ i ∈ S, c i * leadingLaurent p F hF (pts i) = 0 := by
  have h := leadingLaurent_preserves_poly_rel p F hF S (fun i => Polynomial.C (c i)) pts hrel
  simpa [Polynomial.eval_C] using h

/-- Polynomial eigenvalue specialization: if `∑ i ∈ S, C (c i) * F (pts i) = Λ * F g`,
then `∑ i ∈ S, c i * leadingLaurent p F hF (pts i) = Λ.eval 0 * leadingLaurent p F hF g`. -/
theorem leadingLaurent_preserves_poly_eigen {ι : Type uI} (p : Polynomial k)
    (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0)
    (S : Finset ι) (c : ι → k) (pts : ι → Ω) (Λ : Polynomial k) (g : Ω)
    (heigen : ∑ i ∈ S, Polynomial.C (c i) * F (pts i) = Λ * F g) :
    ∑ i ∈ S, c i * leadingLaurent p F hF (pts i) = Λ.eval 0 * leadingLaurent p F hF g := by
  have hcoeff : (∑ i ∈ S, Polynomial.C (c i) * F (pts i)).coeff (minOrder F hF) =
      (Λ * F g).coeff (minOrder F hF) := congrArg (fun P : Polynomial k => P.coeff (minOrder F hF)) heigen
  rw [← Polynomial.lcoeff_apply, map_sum, coeff_mul_at_minOrder F hF Λ g] at hcoeff
  have hsum : ∑ i ∈ S, c i * (F (pts i)).coeff (minOrder F hF) =
      Λ.eval 0 * (F g).coeff (minOrder F hF) := by
    simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] using hcoeff
  calc
    ∑ i ∈ S, c i * leadingLaurent p F hF (pts i)
      = ∑ i ∈ S, (c i * (F (pts i)).coeff (minOrder F hF)) / p.coeff p.natTrailingDegree := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [leadingLaurent, mul_div_assoc]
    _ = (∑ i ∈ S, c i * (F (pts i)).coeff (minOrder F hF)) / p.coeff p.natTrailingDegree := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ = (Λ.eval 0 * (F g).coeff (minOrder F hF)) / p.coeff p.natTrailingDegree := by rw [hsum]
    _ = Λ.eval 0 * leadingLaurent p F hF g := by simp only [leadingLaurent, mul_div_assoc]

/-- Helper: multiplying a polynomial family by `q ≠ 0` shifts coefficients cleanly at
degree `q.natTrailingDegree + minOrder F hF` and kills all lower degrees. -/
private theorem coeff_mul_left_lt (q : Polynomial k) (F : Ω → Polynomial k)
    (hF : ∃ g : Ω, F g ≠ 0) (g : Ω) {j : ℕ}
    (hj : j < q.natTrailingDegree + minOrder F hF) :
    (q * F g).coeff j = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < q.natTrailingDegree
  · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h1, zero_mul]
  · have h2 : x.2 < minOrder F hF := by omega
    rw [coeff_eq_zero_of_lt_minOrder F hF g h2, mul_zero]

private theorem coeff_mul_left_eq (q : Polynomial k) (F : Ω → Polynomial k)
    (hF : ∃ g : Ω, F g ≠ 0) (g : Ω) :
    (q * F g).coeff (q.natTrailingDegree + minOrder F hF) =
      q.coeff q.natTrailingDegree * (F g).coeff (minOrder F hF) := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (q.natTrailingDegree, minOrder F hF)]
  · intro x hx hne
    have hsum : x.1 + x.2 = q.natTrailingDegree + minOrder F hF := Finset.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < q.natTrailingDegree
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h1, zero_mul]
    · have h2 : x.2 < minOrder F hF := by
        rcases x with ⟨x1, x2⟩
        dsimp only at hsum h1 ⊢
        have hgt : q.natTrailingDegree < x1 := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt h1) with hxeq | hlt
          · exact absurd (Prod.ext hxeq.symm (by omega)) hne
          · exact hlt
        omega
      rw [coeff_eq_zero_of_lt_minOrder F hF g h2, mul_zero]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr rfl)

/-- Multiplying the polynomial family `F` by a nonzero polynomial `q` shifts `minOrder` by
`q.natTrailingDegree`. -/
theorem minOrder_mul_left (q : Polynomial k) (hq : q ≠ 0) (F : Ω → Polynomial k)
    (hF : ∃ g : Ω, F g ≠ 0) (hqF : ∃ g : Ω, q * F g ≠ 0) :
    minOrder (fun g => q * F g) hqF = q.natTrailingDegree + minOrder F hF := by
  refine eq_minOrder_of_spec (fun g => q * F g) hqF ?_ ?_
  · intro g j hj
    exact coeff_mul_left_lt q F hF g hj
  · rcases exists_coeff_minOrder_ne_zero F hF with ⟨g₀, hg₀⟩
    have hq0 : q.coeff q.natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hq
    refine ⟨g₀, ?_⟩
    rw [coeff_mul_left_eq q F hF g₀]
    exact mul_ne_zero hq0 hg₀

/-- Laurent order `d = a - b ∈ ℤ` of the quotient `F / p`. -/
noncomputable def laurentOrder (p : Polynomial k) (F : Ω → Polynomial k)
    (hF : ∃ g : Ω, F g ≠ 0) : ℤ :=
  (minOrder F hF : ℤ) - (p.natTrailingDegree : ℤ)

/-- Multiplying numerator and denominator by the same nonzero polynomial `q` preserves
`laurentOrder`. -/
theorem laurentOrder_mul_denom (q p : Polynomial k) (hq : q ≠ 0) (hp : p ≠ 0)
    (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0) (hqF : ∃ g : Ω, q * F g ≠ 0) :
    laurentOrder (q * p) (fun g => q * F g) hqF = laurentOrder p F hF := by
  unfold laurentOrder
  rw [minOrder_mul_left q hq F hF hqF, Polynomial.natTrailingDegree_mul hq hp]
  push_cast
  ring

/-- Multiplying numerator and denominator by the same nonzero polynomial `q` preserves
`leadingLaurent`. -/
theorem leadingLaurent_mul_denom (q p : Polynomial k) (hq : q ≠ 0) (hp : p ≠ 0)
    (F : Ω → Polynomial k) (hF : ∃ g : Ω, F g ≠ 0) (hqF : ∃ g : Ω, q * F g ≠ 0) :
    leadingLaurent (q * p) (fun g => q * F g) hqF = leadingLaurent p F hF := by
  let _ := hp
  funext g
  unfold leadingLaurent
  rw [minOrder_mul_left q hq F hF hqF, coeff_mul_left_eq q F hF g]
  have htrail : (q * p).coeff (q * p).natTrailingDegree =
      q.coeff q.natTrailingDegree * p.coeff p.natTrailingDegree := by
    exact Polynomial.trailingCoeff_mul q p
  rw [htrail]
  have hq0 : q.coeff q.natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hq
  exact mul_div_mul_left _ _ hq0

end General

section ConcreteExample

/-!
### Concrete witness with negative Laurent order `d = -1 < 0` and denominator rescaling `q = X`

Over `k = ℚ` and `Ω = Bool`, set `p = X^2`, `F true = X`, `F false = X^3`, `q = X`.
Then `minOrder F = 1`, `laurentOrder p F = -1 < 0`, `leadingLaurent p F true = 1`,
`leadingLaurent p F false = 0`, and rescaling by `q = X` preserves both `laurentOrder` and
`leadingLaurent`.
-/

/-- Example denominator `p = X^2` over `ℚ`. -/
noncomputable def exDenom : Polynomial ℚ := Polynomial.X ^ 2

/-- Example family `F true = X`, `F false = X^3` over `ℚ`. -/
noncomputable def exFamily : Bool → Polynomial ℚ
  | true => Polynomial.X
  | false => Polynomial.X ^ 3

/-- Example scaling factor `q = X` over `ℚ`. -/
noncomputable def exScale : Polynomial ℚ := Polynomial.X

theorem exDenom_ne_zero : exDenom ≠ 0 := by
  unfold exDenom
  exact pow_ne_zero 2 Polynomial.X_ne_zero

theorem exScale_ne_zero : exScale ≠ 0 := Polynomial.X_ne_zero

theorem exFamily_ne_zero : ∃ g : Bool, exFamily g ≠ 0 :=
  ⟨true, Polynomial.X_ne_zero⟩

theorem exScale_mul_exFamily_ne_zero : ∃ g : Bool, exScale * exFamily g ≠ 0 :=
  ⟨true, mul_ne_zero exScale_ne_zero Polynomial.X_ne_zero⟩

theorem exFamily_minOrder : minOrder exFamily exFamily_ne_zero = 1 := by
  refine eq_minOrder_of_spec exFamily exFamily_ne_zero ?_ ?_
  · intro g j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    cases g <;> simp [exFamily, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · refine ⟨true, ?_⟩
    simp [exFamily]

theorem exFamily_laurentOrder : laurentOrder exDenom exFamily exFamily_ne_zero = -1 := by
  unfold laurentOrder
  rw [exFamily_minOrder]
  have hp : exDenom.natTrailingDegree = 2 := by
    unfold exDenom
    exact Polynomial.natTrailingDegree_X_pow 2
  rw [hp]
  norm_num

theorem exFamily_leadingLaurent_true :
    leadingLaurent exDenom exFamily exFamily_ne_zero true = 1 := by
  unfold leadingLaurent
  rw [exFamily_minOrder]
  have hp : exDenom.natTrailingDegree = 2 := by
    unfold exDenom
    exact Polynomial.natTrailingDegree_X_pow 2
  rw [hp]
  simp [exDenom, exFamily]

theorem exFamily_leadingLaurent_false :
    leadingLaurent exDenom exFamily exFamily_ne_zero false = 0 := by
  unfold leadingLaurent
  rw [exFamily_minOrder]
  have hp : exDenom.natTrailingDegree = 2 := by
    unfold exDenom
    exact Polynomial.natTrailingDegree_X_pow 2
  rw [hp]
  simp [exDenom, exFamily, Polynomial.coeff_X_pow]

theorem exFamily_rescaling_invariance :
    laurentOrder (exScale * exDenom) (fun g => exScale * exFamily g) exScale_mul_exFamily_ne_zero = -1 ∧
      leadingLaurent (exScale * exDenom) (fun g => exScale * exFamily g) exScale_mul_exFamily_ne_zero =
        leadingLaurent exDenom exFamily exFamily_ne_zero := by
  refine ⟨?_, ?_⟩
  · rw [laurentOrder_mul_denom exScale exDenom exScale_ne_zero exDenom_ne_zero
      exFamily exFamily_ne_zero exScale_mul_exFamily_ne_zero, exFamily_laurentOrder]
  · exact leadingLaurent_mul_denom exScale exDenom exScale_ne_zero exDenom_ne_zero
      exFamily exFamily_ne_zero exScale_mul_exFamily_ne_zero

end ConcreteExample

end Liuxiv.LeadingLaurentCoefficient

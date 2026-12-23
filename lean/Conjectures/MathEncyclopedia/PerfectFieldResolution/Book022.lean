import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book020
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book021

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.Analysis.Nonarchimedean.Reduction.Polynomial
section
/-!
# Coefficientwise reduction of polynomials

For a polynomial with integral coefficients, reduction commutes with evaluation
at integral points and with composition of integral polynomials. It preserves
the degree when the leading coefficient is a unit. Every polynomial over the
residue ring lifts to an integral polynomial with exactly the same support.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.Reduction

open OAI.RingTheory Polynomial
open BoundedSeries (ofPolynomial reduceCoeff)

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- Reduction of polynomials, using `residue` coefficientwise. -/
def residuePolynomial (f : Polynomial R) : Polynomial (ResidueRing R) :=
  f.sum fun n a => monomial n (residue a)

@[simp] theorem coeff_residuePolynomial (f : Polynomial R) (n) :
    (residuePolynomial f).coeff n = residue (f.coeff n) := by
  rw [residuePolynomial, coeff_sum]
  simp only [coeff_monomial, Finsupp.single_apply, Polynomial.sum_def, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [mem_support_iff] at h
    rw [not_ne_iff.mp h, residue_zero]

theorem support_residuePolynomial_subset (f : Polynomial R) : (residuePolynomial f).support ⊆ f.support := by
  intro i hi
  rw [mem_support_iff, coeff_residuePolynomial] at hi
  exact mem_support_iff.mpr fun h => hi (by rw [h, residue_zero])

theorem isAdditivePolynomial_residuePolynomial {p : ℕ} {f : Polynomial R}
    (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (residuePolynomial f) :=
  fun i hi => hf i (mem_support_iff.mp (support_residuePolynomial_subset f (mem_support_iff.mpr hi)))

theorem natDegree_residuePolynomial_le (f : Polynomial R) :
    (residuePolynomial f).natDegree ≤ f.natDegree :=
  natDegree_le_natDegree (degree_mono (support_residuePolynomial_subset f))

variable {f g : Polynomial R}

theorem natDegree_residuePolynomial (hf : ‖f.leadingCoeff‖ = 1) :
    (residuePolynomial f).natDegree = f.natDegree :=
  le_antisymm (natDegree_residuePolynomial_le f)
    (le_natDegree_of_ne_zero (by rw [coeff_residuePolynomial]; exact residue_ne_zero.mpr hf))

theorem reduceCoeff_ofPolynomial (hf : ‖ofPolynomial f‖ ≤ 1) :
    reduceCoeff (ofPolynomial f) = residuePolynomial f := by
  ext
  rw [BoundedSeries.coeff_reduceCoeff hf, BoundedSeries.coeff_ofPolynomial, coeff_coe, coeff_residuePolynomial]

@[simp] theorem residuePolynomial_X : residuePolynomial (X : Polynomial R) = X := by
  ext
  rw [coeff_residuePolynomial, coeff_X, coeff_X]
  split <;> simp

omit [NormOneLeOne R] in
theorem norm_ofPolynomial_le_iff (c : ℝ) :
    ‖ofPolynomial f‖ ≤ c ↔ ∀ i, ‖f.coeff i‖ ≤ c := by
  simp only [BoundedSeries.norm_le_iff, BoundedSeries.coeff_ofPolynomial]

theorem residuePolynomial_map (φ :ContractiveHom R S) (hf : ‖ofPolynomial f‖ ≤ 1) :
    residuePolynomial (f.map φ.toRingHom) = (residuePolynomial f).map (ResidueRing.map φ) := by
  ext i
  rw [coeff_residuePolynomial, coeff_map, coeff_map, coeff_residuePolynomial]
  exact residue_map φ ((norm_ofPolynomial_le_iff _).mp hf i)

theorem ofPolynomial_ball_iff :
    ‖ofPolynomial f‖ ≤ 1 ↔ ∃ f' : Polynomial (UnitBall R), f'.map UnitBall.coe = f := by
  rw [norm_ofPolynomial_le_iff]
  refine ⟨fun h => ?_, ?_⟩
  · exact (mem_map_range UnitBall.coe).mpr (fun n => ⟨⟨_,h n⟩,rfl⟩)
  · rintro ⟨f',rfl⟩ i
    rw [coeff_map]
    exact UnitBall.norm_le _

theorem residuePolynomial_ball (f : Polynomial (UnitBall R)) :
    residuePolynomial (f.map UnitBall.coe) = f.map ResidueRing.mk := by
  ext
  rw [coeff_residuePolynomial, coeff_map, coeff_map]
  exact residue_coe _

theorem residue_eval (hf : ‖ofPolynomial f‖ ≤ 1) {x : R} (hx : ‖x‖ ≤ 1) :
    residue (f.eval x) = (residuePolynomial f).eval (residue x) := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  have xb : ∃ a : UnitBall R, UnitBall.coe a = x := ⟨⟨_,hx⟩,rfl⟩
  obtain ⟨a,rfl⟩ := xb
  rw [eval_map_apply, residuePolynomial_ball, UnitBall.coe_apply, UnitBall.coe_apply, residue_coe, residue_coe,
      eval_map_apply]

theorem norm_eval_le_one (hf : ‖ofPolynomial f‖ ≤ 1) {x : R} (hx : ‖x‖ ≤ 1) :
    ‖f.eval x‖ ≤ 1 := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  change ‖(f.map UnitBall.coe).eval (UnitBall.coe ⟨x,hx⟩)‖ ≤ 1
  rw [eval_map_apply]
  exact UnitBall.norm_le _

theorem residue_eval₂ (φ :ContractiveHom R S) (hf : ‖ofPolynomial f‖ ≤ 1) {x : S} (hx : ‖x‖ ≤ 1) :
    residue (f.eval₂ φ.toRingHom x) = (residuePolynomial f).eval₂ (ResidueRing.map φ) (residue x) := by
  have hm : ‖ofPolynomial (f.map φ.toRingHom)‖ ≤ 1 := by
    rw [← BoundedSeries.map_ofPolynomial]
    exact ((BoundedSeries.map φ).norm_le _).trans hf
  rw [← eval_map, residue_eval hm hx, residuePolynomial_map φ hf, eval_map]

theorem norm_ofPolynomial_comp_le_one (hf : ‖ofPolynomial f‖ ≤ 1) (hg : ‖ofPolynomial g‖ ≤ 1) :
    ‖ofPolynomial (f.comp g)‖ ≤ 1 := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  obtain ⟨g,rfl⟩ := ofPolynomial_ball_iff.mp hg
  exact ofPolynomial_ball_iff.mpr ⟨_, Polynomial.map_comp ..⟩

theorem residuePolynomial_comp (hf : ‖ofPolynomial f‖ ≤ 1) (hg : ‖ofPolynomial g‖ ≤ 1) :
    residuePolynomial (f.comp g) = (residuePolynomial f).comp (residuePolynomial g) := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  obtain ⟨g,rfl⟩ := ofPolynomial_ball_iff.mp hg
  rw [← Polynomial.map_comp, residuePolynomial_ball, residuePolynomial_ball, residuePolynomial_ball, Polynomial.map_comp]

/-- Lift a residue polynomial to an integral polynomial with the same support. -/
theorem exists_residuePolynomial (g : Polynomial (ResidueRing R)) :
    ∃ f, ‖ofPolynomial f‖ ≤ 1 ∧ residuePolynomial f = g ∧ f.support = g.support := by
  obtain ⟨f,hf,he,hs⟩ := BoundedSeries.exists_reduceCoeff_support (g : PowerSeries (ResidueRing R))
  have hp : BoundedSeries.IsPolynomial f :=
    BoundedSeries.isPolynomial_iff_coeff.mpr ⟨g.natDegree+1, fun i hi => hs i (by
      rw [coeff_coe]; exact coeff_eq_zero_of_natDegree_lt hi)⟩
  obtain ⟨f,rfl⟩ := hp
  rw [reduceCoeff_ofPolynomial hf] at he
  have h := Polynomial.coe_injective _ he
  subst g
  refine ⟨f,hf,rfl,Finset.Subset.antisymm ?_ (support_residuePolynomial_subset f)⟩
  intro i hi
  simp only [coeff_coe, BoundedSeries.coeff_ofPolynomial] at hs
  exact mem_support_iff.mpr (mt (hs i) (mem_support_iff.mp hi))

end OAI.Analysis.Nonarchimedean.Reduction
end
-- <<< OAI.Analysis.Nonarchimedean.Reduction.Polynomial


-- >>> OAI.LinearAlgebra.Unitriangular.CoefficientReduction
section
/-!
# Reduction of matrices of bounded series

Reducing each coefficient gives a matrix of formal series over the residue ring.
On integral matrices this commutes with group operations, substitution and
translation in a second series variable.
-/

open OAI.RingTheory

section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean Reduction

variable {n : ℕ} {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

section

/-- Reduce all coefficients in an integral entry and send nonintegral entries to zero. -/
def reduceCoeff (g : Unitriangular n (BoundedSeries R)) :
    Unitriangular n (PowerSeries (ResidueRing R)) :=
  map BoundedSeries.residueSeries g.reduction

@[simp] theorem reduceCoeff_apply (g : Unitriangular n (BoundedSeries R)) (i j) :
    g.reduceCoeff i j = BoundedSeries.reduceCoeff (g i j) := rfl

@[simp] theorem reduceCoeff_one : reduceCoeff (1 : Unitriangular n (BoundedSeries R)) = 1 := by
  simp [reduceCoeff]

variable {g h : Unitriangular n (BoundedSeries R)}

theorem reduceCoeff_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff (g * h) = g.reduceCoeff * h.reduceCoeff := by
  simp [reduceCoeff, reduction_mul hg hh]

theorem reduceCoeff_inv (hg : ‖g‖ ≤ 1) : reduceCoeff g⁻¹ = g.reduceCoeff⁻¹ := by
  simp [reduceCoeff, reduction_inv hg]

theorem reduceCoeff_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff (g / h) = g.reduceCoeff / h.reduceCoeff := by
  simp [reduceCoeff, reduction_div hg hh]

theorem exists_reduceCoeff (g : Unitriangular n (PowerSeries (ResidueRing R))) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g := by
  obtain ⟨g, rfl⟩ := map_surjective BoundedSeries.reductionSeries_surjective g
  obtain ⟨f, hf, rfl⟩ := exists_reduction g
  exact ⟨f, hf, rfl⟩

/-- Lift a based matrix, with entries in a prescribed subring containing constants. -/
theorem exists_reduceCoeff_based {g : Unitriangular n (PowerSeries (ResidueRing R))}
    (h : map PowerSeries.constantCoeff g = 1)
    (s : Subring (BoundedSeries R)) (hc : ∀ a, BoundedSeries.C a ∈ s)
    (hl : ∀ i j, ∃ x, ‖x‖ ≤ 1 ∧ BoundedSeries.reduceCoeff x = g i j ∧ x ∈ s) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ map BoundedSeries.constantCoeff.toRingHom f = 1 ∧
      ∀ i j, f i j ∈ s := by
  have aux (k : UpperIndex n) :
      ∃ x, ‖x‖ ≤ 1 ∧ BoundedSeries.reduceCoeff x = g k.val.1 k.val.2 ∧
        BoundedSeries.constantCoeff x = 0 ∧ x ∈ s := by
    obtain ⟨⟨i, j⟩, hij⟩ := k
    obtain ⟨x, hx, hxg, hxs⟩ := hl i j
    have hc₀ : residue (BoundedSeries.constantCoeff x) = 0 := by
      rw [← BoundedSeries.constantCoeff_reduceCoeff hx, hxg, ← map_apply, h, one_apply_ne hij.ne]
    have hn := (BoundedSeries.C.norm_le _).trans ((BoundedSeries.constantCoeff.norm_le _).trans hx)
    refine ⟨x - BoundedSeries.C (BoundedSeries.constantCoeff x), ?_, ?_, by simp,
      s.sub_mem hxs (hc _)⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (by simpa only [norm_neg]))
    · rw [BoundedSeries.reduceCoeff_sub hx hn, hxg, BoundedSeries.reduceCoeff_C, hc₀,
        map_zero, sub_zero]
  choose x hx hr hb hs using aux
  refine ⟨ofUpper x, norm_le_iff_upper.mpr ⟨le_rfl, fun i j h => ?_⟩,
    ext_lt (fun i j h => ?_), ext_lt (fun i j h => ?_), fun i j => ?_⟩
  · rw [ofUpper_apply _ h, one_pow]; exact hx _
  · rw [reduceCoeff_apply, ofUpper_apply _ h, hr]
  · rw [map_apply, ofUpper_apply _ h, one_apply_ne h.ne]; exact hb _
  · rcases lt_trichotomy i j with h | rfl | h
    · rw [ofUpper_apply _ h]; exact hs _
    · rw [diag_one]; exact s.one_mem
    · rw [below_diag_zero _ h]; exact s.zero_mem

theorem exists_reduceCoeff_based_poly {g : Unitriangular n (PowerSeries (ResidueRing R))}
    (h : map PowerSeries.constantCoeff g = 1)
    (hp : ∀ i j, PowerSeries.IsPolynomial (g i j)) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ map BoundedSeries.constantCoeff.toRingHom f = 1 ∧
      ∀ i j, BoundedSeries.IsPolynomial (f i j) :=
  exists_reduceCoeff_based h BoundedSeries.polynomialSubring BoundedSeries.isPolynomial_C
    (fun i j => BoundedSeries.exists_reduceCoeff_isPolynomial (hp i j))

theorem reduceCoeff_actVec {x : Fin n → BoundedSeries R} (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    BoundedSeries.reduceCoeff ∘ g.actVec x =
      g.reduceCoeff.actVec (BoundedSeries.reduceCoeff ∘ x) := by
  change BoundedSeries.residueSeries ∘ residue ∘ _ =
    g.reduceCoeff.actVec (BoundedSeries.residueSeries ∘ residue ∘ x)
  rw [residue_actVec hg hx, ← actVec_map]; rfl

@[simp] theorem reduceCoeff_C (g : Unitriangular n R) :
    (map BoundedSeries.C.toRingHom g).reduceCoeff = map PowerSeries.C g.reduction :=
  ext fun _ _ => BoundedSeries.reduceCoeff_C _

theorem constantCoeff_reduceCoeff (hg : ‖g‖ ≤ 1) :
    map PowerSeries.constantCoeff g.reduceCoeff =
      (map BoundedSeries.constantCoeff.toRingHom g).reduction :=
  ext fun i j => BoundedSeries.constantCoeff_reduceCoeff (norm_le_one_iff.mp hg i j)

theorem reduceCoeff_map (φ :ContractiveHom R (BoundedSeries S)) {g : Unitriangular n R} (hg : ‖g‖ ≤ 1) :
    (map φ.toRingHom g).reduceCoeff = map (BoundedSeries.reduceCoeffHom φ) g.reduction :=
  ext fun i j => (BoundedSeries.reduceCoeffHom_residue φ (norm_le_one_iff.mp hg i j)).symm

theorem reduceCoeff_natural
    (φ : BoundedSeries R →+* BoundedSeries S)
    (ψ : PowerSeries (ResidueRing R) →+* PowerSeries (ResidueRing S))
    (h : ∀ x, ‖x‖ ≤ 1 → BoundedSeries.reduceCoeff (φ x) = ψ (BoundedSeries.reduceCoeff x))
    (hg : ‖g‖ ≤ 1) :
    (map φ g).reduceCoeff = map ψ g.reduceCoeff :=
  ext fun i j => h _ (norm_le_one_iff.mp hg i j)

theorem reduceCoeff_map_map (φ :ContractiveHom R S) (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.map φ).toRingHom g).reduceCoeff =
      map (PowerSeries.map (ResidueRing.map φ)) g.reduceCoeff :=
  reduceCoeff_natural _ _ (fun _ => BoundedSeries.reduceCoeff_map φ) hg

theorem reduceCoeff_reparam {x : BoundedSeries R}
    (hx : BoundedSeries.constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.reparam x).toRingHom g).reduceCoeff =
      map (PowerSeries.reparam (BoundedSeries.reduceCoeff x)) g.reduceCoeff :=
  reduceCoeff_natural _ _ (fun _ => BoundedSeries.reduceCoeff_reparam hx hx') hg

end

section

/-- Reduce the coefficients in both variables of each integral entry.
As for `reduceCoeff`, send nonintegral entries to zero. -/
def reduceCoeff₂ (g : Unitriangular n (BoundedSeries (BoundedSeries R))) :
    Unitriangular n (PowerSeries (PowerSeries (ResidueRing R))) :=
  map BoundedSeries.residueSeries₂ g.reduction

@[simp] theorem reduceCoeff₂_apply (g : Unitriangular n (BoundedSeries (BoundedSeries R))) (i j) :
    g.reduceCoeff₂ i j = BoundedSeries.reduceCoeff₂ (g i j) := rfl

@[simp] theorem reduceCoeff₂_one : reduceCoeff₂ (1 :
    Unitriangular n (BoundedSeries (BoundedSeries R))) = 1 := by simp [reduceCoeff₂]

variable {g h : Unitriangular n (BoundedSeries (BoundedSeries R))}

theorem reduceCoeff₂_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff₂ (g * h) = g.reduceCoeff₂ * h.reduceCoeff₂ := by
  simp [reduceCoeff₂, reduction_mul hg hh]

theorem reduceCoeff₂_inv (hg : ‖g‖ ≤ 1) : reduceCoeff₂ g⁻¹ = g.reduceCoeff₂⁻¹ := by
  simp [reduceCoeff₂, reduction_inv hg]

theorem reduceCoeff₂_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff₂ (g / h) = g.reduceCoeff₂ / h.reduceCoeff₂ := by
  simp [reduceCoeff₂, reduction_div hg hh]

@[simp] theorem reduceCoeff₂_C (g : Unitriangular n (BoundedSeries R)) :
    (map BoundedSeries.C.toRingHom g).reduceCoeff₂ = map PowerSeries.C g.reduceCoeff :=
  ext fun _ _ => BoundedSeries.reduceCoeff₂_C _

theorem reduceCoeff₂_reparam {x : BoundedSeries (BoundedSeries R)}
    (hx : BoundedSeries.constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.reparam x).toRingHom g).reduceCoeff₂ =
      map (PowerSeries.reparam (BoundedSeries.reduceCoeff₂ x)) g.reduceCoeff₂ :=
  ext fun i j => BoundedSeries.reduceCoeff₂_reparam hx hx' (norm_le_one_iff.mp hg i j)

end

variable {g : Unitriangular n (BoundedSeries R)}

theorem reduceCoeff₂_natural
    (φ : BoundedSeries R →+* BoundedSeries (BoundedSeries S))
    (ψ : PowerSeries (ResidueRing R) →+* PowerSeries (PowerSeries (ResidueRing S)))
    (h : ∀ x, ‖x‖ ≤ 1 → BoundedSeries.reduceCoeff₂ (φ x) = ψ (BoundedSeries.reduceCoeff x))
    (hg : ‖g‖ ≤ 1) :
    (map φ g).reduceCoeff₂ = map ψ g.reduceCoeff :=
  ext fun i j => h _ (norm_le_one_iff.mp hg i j)

theorem reduceCoeff₂_translate (hg : ‖g‖ ≤ 1) :
    (map BoundedSeries.translate.toRingHom g).reduceCoeff₂ =
      map PowerSeries.translate g.reduceCoeff :=
  reduceCoeff₂_natural _ _ (fun _ => BoundedSeries.reduceCoeff₂_translate) hg

theorem reduceCoeff₂_map (φ :ContractiveHom R (BoundedSeries S)) (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.map φ).toRingHom g).reduceCoeff₂ =
      map (PowerSeries.map (BoundedSeries.reduceCoeffHom φ)) g.reduceCoeff :=
  reduceCoeff₂_natural _ _ (fun _ => BoundedSeries.reduceCoeff₂_map φ) hg

end OAI.LinearAlgebra.Unitriangular
end
-- <<< OAI.LinearAlgebra.Unitriangular.CoefficientReduction


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
section
/-!
# Triangular actions of the unitriangular group

`FrameAction` describes a triangular polynomial action on affine space.
`WoundStabilizer` rules out nonconstant based polynomial paths in the
stabilizer of a point. `WoundReduction` requires integral coordinates and
a wound stabilizer after reduction.

For finitely many coordinates, `FrameAction.degree_act` bounds the degree
of the transformed coordinates in terms of the degrees of the inputs.
We also show that the action commutes with reduction of bounded series
and give a power series criterion for a wound stabilizer.
-/

section

noncomputable section

open OAI.Analysis.Nonarchimedean Reduction

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra

universe u

/-- A natural action of unitriangular matrices on tuples over commutative rings.
Triangularity means that the displacement of each coordinate depends only
on coordinates of smaller rank. -/
structure FrameAction (n : ℕ) (ι : Type) where
  /-- Order used to express triangularity. -/
  rank : ι → ℕ
  act {R : Type u} [CommRing R] (g : Unitriangular n R) (x : ι → R) : ι → R
  one_act {R : Type u} [CommRing R] (x : ι → R) : act 1 x = x
  mul_act {R : Type u} [CommRing R] (g h : Unitriangular n R) (x : ι → R) :
    act (g * h) x = act g (act h x)
  map_act {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
      (g : Unitriangular n R) (x : ι → R) :
    f ∘ act g x = act (Unitriangular.map f g) (f ∘ x)
  triangular {R : Type u} [CommRing R] (g : Unitriangular n R) (x y : ι → R) (i : ι)
    (h : ∀ j, rank j < rank i → x j = y j) :
    act g x i - x i = act g y i - y i

namespace FrameAction

section Basic

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) {R S : Type u}

section Ring

variable [CommRing R] [CommRing S]


@[simp] theorem act_inv_act (g : Unitriangular n R) (x : ι → R) :
    U.act g (U.act g⁻¹ x) = x := by
  rw [← U.mul_act, mul_inv_cancel, U.one_act]

@[simp] theorem inv_act_act (g : Unitriangular n R) (x : ι → R) :
    U.act g⁻¹ (U.act g x) = x := by
  rw [← U.mul_act, inv_mul_cancel, U.one_act]

theorem div_act_act (g h : Unitriangular n R) (x : ι → R) :
    U.act (g / h) (U.act h x) = U.act g x := by
  rw [← U.mul_act, div_mul_cancel]

theorem map_act_apply (f : R →+* S) (g : Unitriangular n R) (x : ι → R) (i : ι) :
    f (U.act g x i) = U.act (Unitriangular.map f g) (f ∘ x) i :=
  congr_fun (U.map_act f g x) i

theorem act_mem {σ : Type*} [SetLike σ R] [SubringClass σ R] (s : σ)
    {g : Unitriangular n R} {x : ι → R} (hg : ∀ i j, g i j ∈ s) (hx : ∀ i, x i ∈ s) :
    ∀ i, U.act g x i ∈ s := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_subtype s hg
  let y : ι → s := fun i => ⟨x i, hx i⟩
  rw [show x = SubringClass.subtype s ∘ y from rfl, ← U.map_act]
  exact fun i => (U.act g y i).property

open Polynomial

/-- Triviality of based polynomial paths in the stabilizer. -/
def WoundStabilizer (x : ι → R) : Prop :=
  ∀ g : Unitriangular n R[X], Unitriangular.map (evalRingHom 0) g = 1 →
    U.act g (C ∘ x) = C ∘ x → g = 1

variable {U}

theorem WoundStabilizer.act {x : ι → R} (hx : U.WoundStabilizer x) (g : Unitriangular n R) :
    U.WoundStabilizer (U.act g x) := by
  intro h h0 he
  let g' := Unitriangular.map C g
  rw [U.map_act] at he
  have H : g'⁻¹ * h * g' = 1 := by
    apply hx
    · rw [map_mul, map_mul, h0, map_inv, mul_one, inv_mul_cancel]
    · rw [U.mul_act, U.mul_act, he, inv_act_act]
  simpa only [mul_inv_cancel_left, mul_assoc, mul_inv_cancel, mul_one]
    using congrArg (fun z => g' * z * g'⁻¹) H

/-- A wound stabilizer after injective change of scalars is already wound over the base. -/
theorem WoundStabilizer.of_map {x : ι → R} (f : R →+* S) (hf : Function.Injective f)
    (hx : U.WoundStabilizer (f ∘ x)) : U.WoundStabilizer x := by
  intro g h0 he
  let φ := mapRingHom f
  have inj : Function.Injective φ := map_injective f hf
  have hX : C ∘ f ∘ x = φ ∘ C ∘ x := by
    funext i
    exact (map_C f).symm
  apply Unitriangular.map_injective inj
  rw [map_one]
  apply hx
  · have hc : (evalRingHom 0).comp φ = f.comp (evalRingHom 0) := by
      exact RingHom.ext fun p => eval_zero_map f p
    rw [← Unitriangular.map_comp, hc, Unitriangular.map_comp, h0, map_one]
  · rw [hX, ← U.map_act, he]

end Ring

variable [Fintype ι]
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {g : Unitriangular n R} {x : ι → R}

/-- Integral with wound reduction. -/
def WoundReduction (x : ι → R) : Prop :=
  ‖x‖ ≤ 1 ∧ U.WoundStabilizer (residue ∘ x)

theorem norm_act_le (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖U.act g x‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_ball hg
  obtain ⟨x, rfl⟩ := exists_ball_comp hx
  rw [← map_act]
  exact norm_ball_comp _

theorem residue_act (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    residue ∘ U.act g x = U.act g.reduction (residue ∘ x) := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_ball hg
  obtain ⟨x, rfl⟩ := exists_ball_comp hx
  rw [← map_act, residue_comp_ball, Unitriangular.reduction_ball, residue_comp_ball, map_act]

variable {U}

theorem WoundReduction.act (hx : U.WoundReduction x) (hg : ‖g‖ ≤ 1) :
    U.WoundReduction (U.act g x) := by
  refine ⟨U.norm_act_le hg hx.1, ?_⟩
  rw [U.residue_act hg hx.1]
  exact hx.2.act _

theorem WoundReduction.of_map (f :ContractiveHom R S) (hf : Isometry f) (hx : U.WoundReduction (f ∘ x)) :
    U.WoundReduction x := by
  have hx' : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [← hf.norm_map_of_map_zero (map_zero _)]
    exact (norm_le_pi_norm (f ∘ x) i).trans hx.1
  refine ⟨hx', WoundStabilizer.of_map (ResidueRing.map f)
    (Reduction.map_injective zero_lt_one hf) ?_⟩
  rw [← residue_comp_map f hx']
  exact hx.2

end Basic

/-!
## Degree growth under a frame change

A triangular action on finitely many coordinates is polynomial in the matrix
entries and the coordinates. Evaluating at independent indeterminates gives
a uniform bound on the degree growth over any coefficient ring.
-/

section Degree

open Polynomial

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) [Fintype ι]

private theorem mv_bound {σ : Type u} (Q : MvPolynomial σ ℤ) :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] {d : ℕ} (s : σ → R[X]),
      (∀ i, (s i).natDegree ≤ d) →
      (MvPolynomial.eval₂Hom (Int.castRingHom _) s Q).natDegree ≤ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C z =>
    exact ⟨0, fun _ _ => by simp⟩
  | add P Q ihP ihQ =>
    obtain ⟨M, hP⟩ := ihP
    obtain ⟨N, hQ⟩ := ihQ
    refine ⟨max M N, fun {R} _ {d} s hs => ?_⟩
    rw [map_add]
    exact (natDegree_add_le ..).trans (max_le
      ((hP s hs).trans (Nat.mul_le_mul_right d (le_max_left ..)))
      ((hQ s hs).trans (Nat.mul_le_mul_right d (le_max_right ..))))
  | mul_X P i ih =>
    obtain ⟨M, hP⟩ := ih
    refine ⟨M + 1, fun s hs => ?_⟩
    rw [map_mul, MvPolynomial.eval₂Hom_X', Nat.succ_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (hP s hs) (hs i))

private theorem exists_bound :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] {d : ℕ} {g : Unitriangular n R[X]} {x : ι → R[X]},
      g.WeightedDegreeLE d → (∀ i, (x i).natDegree ≤ d) →
        ∀ i, (U.act g x i).natDegree ≤ N * d := by
  -- Evaluate the action at universal entries.
  let σ := ULift.{u} (Unitriangular.UpperIndex n ⊕ ι)
  let A := MvPolynomial σ ℤ
  let G : Unitriangular n A := Unitriangular.ofUpper fun i => MvPolynomial.X ⟨.inl i⟩
  let Y : ι → A := fun i => MvPolynomial.X ⟨.inr i⟩
  choose N hN using fun i => mv_bound (U.act G Y i)
  refine ⟨(Finset.univ.sup N) * (n+1), ?_⟩
  intro R _ d g x hg hx i
  let s (i : σ) := i.down.elim (Unitriangular.upperEquiv g) x
  let f := MvPolynomial.eval₂Hom (Int.castRingHom _) s
  have eg : Unitriangular.map f G = g := Unitriangular.ext_lt fun i j h => by
    simp [G, f, Unitriangular.ofUpper_apply _ h, s]
  have ex : f ∘ Y = x := funext fun i => by simp [f, Y, s]
  rw [← eg, ← ex, ← U.map_act_apply, Nat.mul_assoc]
  refine (hN i s ?_).trans (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))
  rintro ⟨i | i⟩
  · exact (hg.entry i.1.1 i.1.2).trans (Nat.mul_le_mul_right d (Nat.le_succ n))
  · exact (hx i).trans (Nat.le_mul_of_pos_left d (Nat.succ_pos n))

/-- Multiplicative degree bound for this action, independent of the coefficient ring. -/
def degree : ℕ :=
  (exists_bound U).choose

/-- Acting by a matrix of weighted degree at most `d` takes polynomials of
degree at most `d` to polynomials of degree at most `U.degree * d`. -/
theorem degree_act {R : Type u} [CommRing R] {d : ℕ} {g : Unitriangular n R[X]} {x : ι → R[X]}
    (hg : g.WeightedDegreeLE d) (hx : ∀ i, (x i).natDegree ≤ d) (i : ι) :
    (U.act g x i).natDegree ≤ U.degree * d :=
  (exists_bound U).choose_spec hg hx i

end Degree

/-!
## Frame changes over power series

For an integral bounded series frame and an integral change of basis,
coefficientwise reduction commutes with the action. The polynomial path
test for a wound stabilizer can also be made in the power series ring.
-/

open OAI.RingTheory

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) {R : Type u}

theorem reduceCoeff_act [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
    [Fintype ι] {g : Unitriangular n (BoundedSeries R)} {x : ι → BoundedSeries R}
    (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    BoundedSeries.reduceCoeff ∘ U.act g x =
      U.act g.reduceCoeff (BoundedSeries.reduceCoeff ∘ x) := by
  change BoundedSeries.residueSeries ∘ residue ∘ _ =
    U.act g.reduceCoeff (BoundedSeries.residueSeries ∘ residue ∘ x)
  rw [U.residue_act hg hx, U.map_act]; rfl

/-- Polynomial paths based at the identity can be tested inside the
power series ring by requiring every matrix entry to be polynomial. -/
theorem woundStabilizer_iff_polynomial_series [CommRing R] (x : ι → R) :
    U.WoundStabilizer x ↔
    ∀ g : Unitriangular n (PowerSeries R), (∀ i j, PowerSeries.IsPolynomial (g i j)) →
      Unitriangular.map PowerSeries.constantCoeff g = 1 →
      U.act g (PowerSeries.C ∘ x) = PowerSeries.C ∘ x → g = 1 := by
  let f : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have hf : Function.Injective f := Polynomial.coe_injective _
  have hf₀ : PowerSeries.constantCoeff.comp f = Polynomial.evalRingHom 0 := by
    apply Polynomial.ringHom_ext <;> simp [f]
  have hc : PowerSeries.C ∘ x = f ∘ Polynomial.C ∘ x :=
    funext fun _ => (Polynomial.coe_C _).symm
  rw [hc]
  constructor
  · intro h g hg h₀ ha
    obtain ⟨g, rfl⟩ := Unitriangular.exists_map f hg
    rw [← Unitriangular.map_comp, hf₀] at h₀
    rw [← U.map_act] at ha
    have hg1 := h g h₀ (funext fun i => hf (congrFun ha i))
    rw [hg1, map_one]
  · intro h g h₀ ha
    apply Unitriangular.map_injective hf
    rw [map_one]
    exact h _ (fun i j => ⟨g i j, rfl⟩) (by rw [← Unitriangular.map_comp, hf₀, h₀])
      (by rw [← U.map_act, ha])

end FrameAction

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.CoarseReduction
section
/-!
# Coarse reduction of sequences of valued fields

The coarse reduction of a sequence of valued fields is the ring of sequences
with limsup norm at most one, modulo sequences with limsup norm strictly
below one. Membership in the image of the unit balls detects eventual
integrality (`mem_unitBall_reduction_iff`). For a constant sequence of
fields the left shift induces an endomorphism of the quotient, used in
`WoundReduction` to compare successive changes of frame.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.CoarseReduction

open OAI.LinearAlgebra.Unitriangular (framesOver mem_framesOver)
open OAI.LinearAlgebra
open Filter Topology OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.Reduction

universe u

variable (L : ℕ → Type u) [∀ m, NormedField (L m)] [∀ m, IsUltrametricDist (L m)]

theorem norm_sub_bound {E : Type*} [NormedField E] [IsUltrametricDist E] (x y : E) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- Sequences with limsup norm at most one. -/
def asymptoticBall : Subring (∀ m, L m) := {
  carrier := {x | ∀ r : ℝ, 1 < r → ∀ᶠ m in atTop, ‖x m‖ ≤ r}
  zero_mem' := fun _ hr => Eventually.of_forall fun _ =>
    (norm_zero.trans_le (zero_le_one.trans hr.le))
  one_mem' := fun _ hr => Eventually.of_forall fun _ => norm_one.trans_le hr.le
, add_mem' := fun hx hy _ hr => ((hx _ hr).and (hy _ hr)).mono fun _ h =>
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.1 h.2)
  neg_mem' := fun hx _ hr => (hx _ hr).mono fun _ h => (norm_neg _).trans_le h
  mul_mem' := by
    intro x y hx hy r hr
    obtain ⟨s, hs, hs'⟩ := exists_between hr
    have hs0 := lt_trans zero_lt_one hs
    have h : 1 < r / s := (one_lt_div hs0).mpr hs'
    filter_upwards [hx _ h, hy _ hs] with m hm hm'
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_mul hm hm' (norm_nonneg _) (zero_le_one.trans h.le)).trans_eq
      (div_mul_cancel₀ _ hs0.ne')
}

variable {L}

/-- Evaluation at the specified index. -/
def evalAt (m : ℕ) : asymptoticBall L →+* L m :=
  (Pi.evalRingHom L m).comp (asymptoticBall L).subtype

theorem evalAt_bound (x : asymptoticBall L) (r : ℝ) (hr : 1 < r) :
    ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ r :=
  x.property r hr

variable (L)

/-- Sequences with limsup norm strictly below one. -/
def smallIdeal : Ideal (asymptoticBall L) := {
  carrier := {x | ∃ r : ℝ, r < 1 ∧ ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ r}
  zero_mem' := ⟨0, zero_lt_one, by simp⟩
, add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    refine ⟨max r s, max_lt hr hs, ?_⟩
    filter_upwards [hx, hy] with m hm hm'
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max hm hm')
  smul_mem' := by
    rintro x y ⟨r, hr, hy⟩
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by simp) hr)
    rw [max_lt_iff] at hs
    have h : 1 < s⁻¹ := (one_lt_inv₀ hs.1).mpr hs'
    refine ⟨s⁻¹*r, by rw [inv_mul_lt_iff₀ hs.1, mul_one]; exact hs.2, ?_⟩
    filter_upwards [evalAt_bound x _ h, hy] with m hm hm'
    rw [smul_eq_mul, map_mul, norm_mul]
    exact mul_le_mul hm hm' (norm_nonneg _) (zero_le_one.trans h.le)
}

/-- The coarse reduction ring. -/
def SequenceResidue : Type u := (asymptoticBall L) ⧸ smallIdeal L

instance : CommRing (SequenceResidue L) :=
    inferInstanceAs (CommRing ((asymptoticBall L) ⧸ smallIdeal L))

variable {L}

/-- Quotient map. -/
def quotientMap : asymptoticBall L →+* SequenceResidue L := Ideal.Quotient.mk _

theorem quotientMap_surjective : Function.Surjective (quotientMap (L := L)) :=
  Ideal.Quotient.mk_surjective

theorem quotientMap_eq_zero_iff (x : asymptoticBall L) :
    quotientMap x = 0 ↔ ∃ r : ℝ, r < 1 ∧ ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ r :=
  Ideal.Quotient.eq_zero_iff_mem

theorem quotientMap_eq_iff (x y : asymptoticBall L) :
    quotientMap x = quotientMap y ↔ ∃ r : ℝ, r < 1 ∧ ∀ᶠ m in atTop, ‖evalAt m x - evalAt m y‖ ≤ r := by
  rw [← sub_eq_zero, ← map_sub, quotientMap_eq_zero_iff]
  simp only [map_sub]

variable (B : ∀ m, Subring (L m))

/-- Sequences living over prescribed subrings. -/
def sequenceSubring : Subring (asymptoticBall L) := {
  carrier := {x | ∀ m, evalAt m x ∈ B m}
  zero_mem' := fun _ => by simp
  one_mem' := fun _ => by simp
, add_mem' := fun hx hy m => by rw [map_add]; exact (B m).add_mem (hx m) (hy m)
  neg_mem' := fun hx m => by rw [map_neg]; exact (B m).neg_mem (hx m)
  mul_mem' := fun hx hy m => by rw [map_mul]; exact (B m).mul_mem (hx m) (hy m)
}

/-- The image of the componentwise subrings in the coarse reduction ring. -/
def reducedSubring : Subring (SequenceResidue L) := (sequenceSubring B).map quotientMap

theorem quotientMap_mem (x : asymptoticBall L) (hx : ∀ m, evalAt m x ∈ B m) :
    quotientMap x ∈ reducedSubring B := ⟨x, hx, rfl⟩

theorem mem_reducedSubring_iff (x : asymptoticBall L) :
    quotientMap x ∈ reducedSubring B ↔ ∃ r : ℝ, r < 1 ∧
      ∀ᶠ m in atTop, ∃ y ∈ B m, ‖evalAt m x - y‖ ≤ r := by
  classical
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨r, hr, hd⟩ := (quotientMap_eq_iff ..).mp h.symm
    exact ⟨r, hr, hd.mono fun m hm => ⟨evalAt m y, hy m, hm⟩⟩

  · rintro ⟨r, hr, hd⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hd
    have h (m) : ∃ y ∈ B m, N ≤ m → ‖evalAt m x - y‖ ≤ r := by
      by_cases hm : N ≤ m
      · simpa [hm] using hN m hm
      · exact ⟨0, (B m).zero_mem, fun hh => (hm hh).elim⟩
    choose y hy hy' using h
    have hb : y ∈ asymptoticBall L := by
      intro s hs
      filter_upwards [evalAt_bound x s hs, eventually_ge_atTop N] with m hm hm'
      rw [← sub_sub_cancel (evalAt m x) (y m)]
      exact (norm_sub_bound ..).trans
        (max_le hm ((hy' m hm').trans (hr.trans hs).le))
    exact ⟨⟨y, hb⟩, hy, ((quotientMap_eq_iff ..).mpr ⟨r, hr, eventually_atTop.2 ⟨N, hy'⟩⟩).symm⟩

theorem mem_unitBall_reduction_iff (x : asymptoticBall L) :
    quotientMap x ∈ reducedSubring (fun m => UnitBall.subring (L m)) ↔
      ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ 1 := by
  rw [mem_reducedSubring_iff]
  constructor
  · rintro ⟨r, hr, hd⟩
    refine hd.mono ?_
    rintro m ⟨y, hy, hy'⟩
    rw [← sub_add_cancel (evalAt m x) y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hy'.trans hr.le) hy)
  · intro h
    exact ⟨0, zero_lt_one, h.mono fun m hm => ⟨evalAt m x, hm, by simp⟩⟩

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable (f : ∀ m,ContractiveHom K (L m))

/-- Diagonal on the unit ball. -/
def const : UnitBall K →+* asymptoticBall L where
  toFun x := ⟨fun m => f m x, fun _ hr =>
    Eventually.of_forall fun m => ((f m).norm_le _).trans (x.norm_le.trans hr.le)⟩
  map_zero' := Subtype.ext (funext fun m => (f m).map_zero)
  map_one' := Subtype.ext (funext fun m => (f m).map_one)
  map_add' _ _ := Subtype.ext (funext fun m => (f m).map_add _ _)
  map_mul' _ _ := Subtype.ext (funext fun m => (f m).map_mul _ _)

theorem evalAt_const (m) (x : UnitBall K) : evalAt m (const f x) = f m x := rfl

/-- Diagonal on the reduction. -/
def diagonalMap : ResidueRing K →+* SequenceResidue L :=
  Reduction.lift 1 (quotientMap.comp (const f)) fun x hx =>
    (quotientMap_eq_zero_iff _).mpr ⟨‖x‖, hx, Eventually.of_forall fun m => (f m).norm_le x⟩

theorem diagonalMap_mk (x : UnitBall K) : diagonalMap f (ResidueRing.mk x) = quotientMap (const f x) :=
  Reduction.lift_mk ..

theorem diagonalMap_mem (h : ∀ m (x : UnitBall K), f m x ∈ B m) (a) :
    diagonalMap f a ∈ reducedSubring B := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
  rw [diagonalMap_mk]
  exact quotientMap_mem _ _ (fun m => h m x)

section Unitriangular

variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

/-- Assemble a matrix from components with height bound tending to one. -/
theorem exists_frame_of_tendsto_one (g : ∀ m, Unitriangular n (L m)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hg : ∀ m, ‖g m‖ ≤ r m) :
    ∃ h : Unitriangular n (asymptoticBall L), ∀ m, Unitriangular.map (evalAt m) h = g m := by
  have ht : Tendsto (fun m => r m ^ n) atTop (𝓝 1) := by simpa using hr.pow n
  have h (i j) : (fun m => g m i j) ∈ asymptoticBall L :=
    fun _ hs => (ht.eventually (ge_mem_nhds hs)).mono
      fun m hm => (Unitriangular.entry_le_pow (hg m) i j).trans hm
  refine ⟨Unitriangular.ofUpper (fun ij => ⟨_, h ij.val.1 ij.val.2⟩), fun m => Unitriangular.ext_lt ?_⟩
  intro i j hij; rw [Unitriangular.map_apply, Unitriangular.ofUpper_apply _ hij]; rfl

/-- Acting over the quotient with a point over the diagonal. -/
theorem act_mem (g : Unitriangular n (asymptoticBall L)) {w : ι → K} (hw : ‖w‖ ≤ 1)
    (hm : ∀ m i, U.act (Unitriangular.map (evalAt m) g) (f m ∘ w) i ∈ B m) (i) :
    U.act (Unitriangular.map quotientMap g) (diagonalMap f ∘ residue ∘ w) i ∈ reducedSubring B := by
  obtain ⟨w, rfl⟩ := exists_ball_comp hw
  rw [residue_comp_ball, show diagonalMap f ∘ ResidueRing.mk ∘ w = quotientMap ∘ const f ∘ w from
    funext (fun i => diagonalMap_mk ..), ← U.map_act_apply]
  apply quotientMap_mem
  intro m
  rw [U.map_act_apply]
  exact hm m i

/-- If all entries reduce into the subring of integral sequences, the frames are eventually integral. -/
theorem eventually_integral (g : Unitriangular n (asymptoticBall L))
    (hg : ∀ i j, quotientMap (g i j) ∈ reducedSubring (fun m => UnitBall.subring (L m))) :
    ∀ᶠ m in atTop, ‖Unitriangular.map (evalAt m) g‖ ≤ 1 := by
  simp only [Unitriangular.norm_le_one_iff, eventually_all, Unitriangular.map_apply]
  exact fun i j => (mem_unitBall_reduction_iff _).mp (hg i j)

theorem exists_lift_over_subrings (g : Unitriangular n (SequenceResidue L))
    (hg : g ∈ framesOver n (reducedSubring B)) :
    ∃ g' : Unitriangular n (asymptoticBall L), Unitriangular.map quotientMap g' = g ∧
      ∀ m i j, evalAt m (g' i j) ∈ B m := by
  obtain ⟨g', h⟩ := Unitriangular.exists_map (quotientMap.comp (sequenceSubring B).subtype)
    (g := g) fun i j => by
      obtain ⟨x, hx, h⟩ := (mem_framesOver ..).mp hg i j
      exact ⟨⟨_, hx⟩, h⟩
  exact ⟨Unitriangular.map (sequenceSubring B).subtype g', h, fun m i j => (g' i j).property m⟩

end Unitriangular

section Translations


/-- Left shift. -/
def leftShift : asymptoticBall ((fun _ : ℕ => K)) →+* asymptoticBall ((fun _ : ℕ => K)) where
  toFun x := ⟨fun m => evalAt (m+1) x, fun _ hr =>
    (tendsto_add_atTop_nat 1).eventually (evalAt_bound x _ hr)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem evalAt_leftShift (m) (x : asymptoticBall ((fun _ : ℕ => K))) : evalAt m (leftShift x) = evalAt (m+1) x := rfl

/-- The left shift on the coarse reduction ring. -/
def shift : SequenceResidue ((fun _ : ℕ => K)) →+* SequenceResidue (fun _ : ℕ => K) :=
  Ideal.Quotient.lift (smallIdeal ((fun _ : ℕ => K))) (quotientMap.comp leftShift) (by
    rintro x ⟨r, hr, hx⟩
    exact (quotientMap_eq_zero_iff _).mpr ⟨r, hr, (tendsto_add_atTop_nat 1).eventually hx⟩)

theorem shift_quotientMap (x : asymptoticBall ((fun _ : ℕ => K))) : shift (quotientMap x) = quotientMap (leftShift x) :=
  Ideal.Quotient.lift_mk ..

theorem shift_diagonalMap (x : ResidueRing K) :
    shift (diagonalMap (fun _ => ContractiveHom.id K) x) =
      diagonalMap (fun _ => ContractiveHom.id K) x := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective x
  rw [diagonalMap_mk, shift_quotientMap]
  rfl

theorem shift_mem (B : Subring K) (x : SequenceResidue ((fun _ : ℕ => K))) (hx : x ∈ reducedSubring (fun _ => B)) :
    shift x ∈ reducedSubring (fun _ => B) := by
  obtain ⟨x, hx, rfl⟩ := hx
  rw [shift_quotientMap]
  exact quotientMap_mem _ _ fun m => hx (m+1)

end Translations

end OAI.AlgebraicGeometry.Resolution.Arcs.CoarseReduction
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.CoarseReduction


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.Plucker
section
/-!
# Plücker coordinates for polynomial relations

Words of length `d` index monomials of degree at most `d` in the coordinates
of a vector `Y`. Contracting a tensor in any slot with this monomial vector
gives a polynomial in `Y`. The tensor records relations when all these
polynomials vanish. Additional linear forms in `Y` give the marked elements.

A unitriangular change of frame acts on these data by the dual action.
It preserves the vanishing of the relations and the values of the marks.
`Plucker.exists_integral_coordinates` constructs these data from maximal
minors of a basis of relations. The coordinates lie in a prescribed subring
in the original frame and in the unit ball in the new frame.
-/

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Plucker

open OAI.LinearAlgebra Matrix Function

universe u

variable {n d r : ℕ} {ι : Type} {R S : Type u} [CommRing R] [CommRing S]

/-- Words index monomials in `n` variables of degree ≤ `d` (with repetitions). -/
abbrev Word (n d : ℕ) := Fin d → Option (Fin n)

def letter (Y : Fin n → R) : Option (Fin n) → R
  | none => 1
  | some i => Y i

/-- Evaluate the word of length `d`, treating empty slots as factors of one. -/
def word (Y : Fin n → R) (a : Word n d) := ∏ i, letter Y (a i)

theorem map_letter (f : R →+* S) (Y : Fin n → R) (i) :
    f (letter Y i) = letter (f ∘ Y) i := by
  cases i <;> simp [letter]

theorem map_word (f : R →+* S) (Y : Fin n → R) (a : Word n d) :
    f (word Y a) = word (f ∘ Y) a := by
  simp only [word, map_prod, map_letter]

/-- Indices of the tensor of relations and the family of linear forms
representing the marked elements. -/
abbrev Coordinate (n d r : ℕ) (ι : Type) :=
  (Fin r → Word n d) ⊕ (ι × Fin n)

/-- Evaluate the linear form representing the `i`th marked element at `Y`. -/
def mark (w : Coordinate n d r ι → R) (Y : Fin n → R) (i : ι) : R :=
  ∑ j, w (.inr (i, j)) * Y j

theorem map_mark (f : R →+* S) (w : Coordinate n d r ι → R) (Y : Fin n → R) :
    f ∘ mark w Y = mark (f ∘ w) (f ∘ Y) := by
  funext i
  simp [mark]

/-- Polynomial equations encoded by the tensor. -/
def SatisfiesEquations (w : Coordinate n d r ι → R) (Y : Fin n → R) : Prop :=
  ∀ (s : Fin r → Word n d) (j : Fin r),
    ∑ a, w (.inl (update s j a)) * word Y a = 0

theorem SatisfiesEquations.map {w : Coordinate n d r ι → R} {Y : Fin n → R}
    (h : SatisfiesEquations w Y) (f : R →+* S) :
    SatisfiesEquations (f ∘ w) (f ∘ Y) := by
  intro s j
  simpa only [map_sum, map_mul, map_word, map_zero, Function.comp_apply] using congrArg f (h s j)

/-- There is a norm-one tensor coordinate such that the slices through that
coordinate reconstruct every relation on the words by Cramer's rule. -/
def SpansRelations {D : Type u} [NormedField D]
    (w : Coordinate n d r ι → D) (f : D →+* R) (Y : Fin n → R) : Prop :=
  ∃ s : Fin r → Word n d, ‖w (.inl s)‖ = 1 ∧
    ∀ ℓ : Word n d → D, ∑ a, f (ℓ a) * word Y a = 0 →
      ∀ a, w (.inl s) * ℓ a = ∑ j, ℓ (s j) * w (.inl (update s j a))

/-! ## Tensor matrices -/

section tensor
variable {I : Type}

/-- Matrix tensor power. -/
def tensor (d : ℕ) (A : Matrix I I R) :
    Matrix (Fin d → I) (Fin d → I) R :=
  of fun s t => ∏ j, A (s j) (t j)

private theorem tensor_map (d : ℕ) (f : R →+* S) (A : Matrix I I R) :
    tensor d (A.map f) = (tensor d A).map f := by
  ext
  simp [tensor]

private theorem tensor_mul [Fintype I] (d : ℕ) (A B : Matrix I I R) :
    tensor d (A * B) = tensor d A * tensor d B := by
  ext s t
  simp only [tensor, of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem tensor_one [DecidableEq I] (d : ℕ) :
    tensor d (1 : Matrix I I R) = 1 := by
  ext s t
  rcases eq_or_ne s t with rfl | h
  · simp [tensor]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, tensor, of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

private def IsRankTriangular (A : Matrix I I R) (k : I → ℕ) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, A i j ≠ 0 → i ≠ j → k i < k j

private theorem IsRankTriangular.tensor {A : Matrix I I R} {k : I → ℕ}
    (h : IsRankTriangular A k) (d : ℕ) :
    IsRankTriangular (Plucker.tensor d A) (fun s => ∑ j, k (s j)) := by
  refine ⟨fun s => by simp [Plucker.tensor, h.1], ?_⟩
  intro s t hn hne
  have hlt j : s j ≠ t j → k (s j) < k (t j) :=
    h.2 _ _ (fun e => hn (Finset.prod_eq_zero (Finset.mem_univ j) e))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, hlt _ hj⟩
  rcases eq_or_ne (s i) (t i) with e | e
  · rw [e]
  · exact (hlt i e).le

private theorem IsRankTriangular.vecMul [Fintype I] {A : Matrix I I R} {k : I → ℕ}
    (h : IsRankTriangular A k) (x y : I → R) (j : I)
    (he : ∀ i, k i < k j → x i = y i) :
    (x ᵥ* A) j - x j = (y ᵥ* A) j - y j := by
  classical
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => y i * A i j) (Finset.mem_univ j)]
  simp only [h.1, mul_one, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases eq_or_ne (A i j) 0 with e | e
  · simp [e]
  · rw [he i (h.2 i j e (Finset.mem_erase.mp hi).1)]

private theorem tensor_contract [Fintype I] (A : Matrix I I R)
    (v : (Fin d → I) → R) (x : I → R) (t : Fin d → I) (j : Fin d)
    (h : ∀ s, ∑ i, v (update s j i) * (A *ᵥ x) i = 0) :
    ∑ a, (v ᵥ* tensor d A) (update t j a) * x a = 0 := by
  let e := (Equiv.piSplitAt j (fun _ => I)).symm
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm, ← e.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun b _ => ?_
  let s := e (t j, b)
  have ins (i : I) : e (i, b) = update s j i := by
    funext k
    rcases eq_or_ne k j with rfl | h <;>
      simp [e, s, Equiv.piSplitAt_symm_apply, *]
  let c := ∏ k ∈ Finset.univ.erase j, A (s k) (t k)
  rw [← zero_mul c, ← h s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ins, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : tensor d A (update s j i) (update t j a) = A i a * c := by
    rw [tensor, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        update_self, update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  rw [hz]
  ac_rfl

end tensor

/-! ## Change of frame on letters and words -/

private theorem unitriangular_rankTriangular (g : Unitriangular n R) :
    IsRankTriangular g.toMatrix Fin.val := by
  refine ⟨g.diag_one, fun i j h hne => ?_⟩
  exact hne.lt_or_gt.resolve_right fun hh => h (g.below_diag_zero hh)

/-- Change of frame on letters, leaving constant fixed. -/
def letterMatrix (g : Unitriangular n R) : Matrix (Option (Fin n)) (Option (Fin n)) R :=
  of fun
    | none, none => 1
    | some i, some j => g i j
    | _, _ => 0

private theorem letter_actVec (g : Unitriangular n R) (Y : Fin n → R) (i) :
    letter (g.actVec Y) i = ∑ j, letterMatrix g i j * letter Y j := by
  cases i <;> simp [letterMatrix, letter, Fintype.sum_option, Unitriangular.actVec_apply]

private theorem letterMatrix_mul (g h : Unitriangular n R) :
    letterMatrix (g * h) = letterMatrix g * letterMatrix h := by
  ext (_ | i) (_ | j) <;>
    simp [letterMatrix, Matrix.mul_apply, Fintype.sum_option, Unitriangular.mul_apply]

private theorem letterMatrix_one : letterMatrix (1 : Unitriangular n R) = 1 := by
  ext (_ | i) (_ | j) <;> simp [letterMatrix, Matrix.one_apply, Unitriangular.one_apply]

private theorem letterMatrix_map (f : R →+* S) (g : Unitriangular n R) :
    letterMatrix (Unitriangular.map f g) = (letterMatrix g).map f := by
  ext (_ | i) (_ | j) <;> simp [letterMatrix]

private theorem letterMatrix_triangular (g : Unitriangular n R) :
    IsRankTriangular (letterMatrix g) (fun i => i.elim 0 Fin.val) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) <;> simp [letterMatrix]
  · rintro (_ | i) (_ | j) <;> simp [letterMatrix]
    exact (unitriangular_rankTriangular g).2 i j

/-- Change of frame on words. -/
def wordMatrix (d : ℕ) (g : Unitriangular n R) : Matrix (Word n d) (Word n d) R :=
  tensor d (letterMatrix g)

theorem word_actVec (d : ℕ) (g : Unitriangular n R) (Y : Fin n → R) :
    word (g.actVec Y) = wordMatrix d g *ᵥ word Y := by
  funext a
  simp only [word, Matrix.mulVec, dotProduct, letter_actVec, Fintype.prod_sum,
    Finset.prod_mul_distrib]
  rfl

theorem wordMatrix_mul (d : ℕ) (g h : Unitriangular n R) :
    wordMatrix d (g * h) = wordMatrix d g * wordMatrix d h := by
  simp only [wordMatrix, letterMatrix_mul, tensor_mul]

theorem wordMatrix_one (d : ℕ) : wordMatrix d (1 : Unitriangular n R) = 1 := by
  rw [wordMatrix, letterMatrix_one, tensor_one]

theorem wordMatrix_map (d : ℕ) (f : R →+* S) (g : Unitriangular n R) :
    wordMatrix d (Unitriangular.map f g) = (wordMatrix d g).map f := by
  simp only [wordMatrix, letterMatrix_map, tensor_map]

/-! ## Dual action on relations and marks -/

/-- A change of frame acts on the relation tensor by the dual of the
`r`-fold tensor action on words. On each marked linear form it acts
by the dual of the original change of frame. -/
def action (n d r : ℕ) (ι : Type) : FrameAction.{u} n (Coordinate n d r ι) where
  rank
    | .inl s => ∑ j, ∑ k, (s j k).elim 0 Fin.val
    | .inr ij => ij.2.val
  act g w := Sum.elim
    ((w ∘ Sum.inl) ᵥ* tensor r (wordMatrix d g⁻¹))
    (fun ij => ((fun k => w (.inr (ij.1, k))) ᵥ* g⁻¹.toMatrix) ij.2)
  one_act w := by
    rw [inv_one, wordMatrix_one, tensor_one, Unitriangular.toMatrix_one]
    funext i
    cases i <;> simp
  mul_act g h w := by
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by group, wordMatrix_mul, tensor_mul, Unitriangular.toMatrix_mul]
    simp only [← vecMul_vecMul]
    rfl
  map_act f g w := by
    rw [← map_inv, wordMatrix_map, tensor_map]
    funext i
    cases i <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      RingHom.map_vecMul] <;> rfl
  triangular g w w' i h := by
    rcases i with s | ⟨i, j⟩
    · exact (((letterMatrix_triangular g⁻¹).tensor d).tensor r).vecMul _ _ s (fun t => h (.inl t))
    · exact (unitriangular_rankTriangular g⁻¹).vecMul _ _ j (fun k => h (.inr (i, k)))

theorem act_inl (g : Unitriangular n R) (w : Coordinate n d r ι → R) :
    (action n d r ι).act g w ∘ Sum.inl = (w ∘ Sum.inl) ᵥ* tensor r (wordMatrix d g⁻¹) := rfl

theorem act_inr (g : Unitriangular n R) (w : Coordinate n d r ι → R) (i : ι) (j : Fin n) :
    (action n d r ι).act g w (.inr (i, j)) =
      ((fun k => w (.inr (i, k))) ᵥ* g⁻¹.toMatrix) j := rfl

theorem mark_act (g : Unitriangular n R) (w : Coordinate n d r ι → R) (Y : Fin n → R) :
    mark ((action n d r ι).act g w) (g.actVec Y) = mark w Y := by
  funext i
  change (fun j => w (.inr (i, j))) ᵥ* g⁻¹.toMatrix ⬝ᵥ (g.toMatrix *ᵥ Y) = _
  rw [dotProduct_mulVec, vecMul_vecMul, ← Unitriangular.toMatrix_mul,
    inv_mul_cancel, Unitriangular.toMatrix_one, vecMul_one]
  rfl

theorem SatisfiesEquations.act {w : Coordinate n d r ι → R} {Y : Fin n → R}
    (h : SatisfiesEquations w Y) (g : Unitriangular n R) :
    SatisfiesEquations ((action n d r ι).act g w) (g.actVec Y) := by
  intro t j
  refine tensor_contract _ _ _ _ _ fun s => ?_
  rw [← word_actVec, ← Unitriangular.actVec_mul, inv_mul_cancel, Unitriangular.actVec_one]
  exact h s j

/-!
## Encoding relations by minors

Maximal minors of a basis matrix encode the space of relations by Cramer's rule.
The minors transform tensorially under a change of frame. If the relations are
spanned by rows over a given subring, one can first choose such rows as a basis.
After changing frames, a common scalar from the subring normalizes the minors.
-/

section Minors
variable {I J : Type}

private def minors (A : Matrix (Fin r) I R) (s : Fin r → I) :=
  det (A.submatrix id s)

private theorem minors_map (A : Matrix (Fin r) I R) (f : R →+* S) (s) :
    f (minors A s) = minors (A.map f) s :=
  f.map_det _

private theorem minors_mem (coordinateRing : Subring R) (A : Matrix (Fin r) I R)
    (h : ∀ i j, A i j ∈ coordinateRing) (s) : minors A s ∈ coordinateRing := by
  rw [minors, det_apply']
  exact sum_mem fun _ _ =>
    coordinateRing.mul_mem (intCast_mem coordinateRing _) (prod_mem fun _ _ => h _ _)

private theorem minors_mul [Fintype I] (A : Matrix (Fin r) I R)
    (B : Matrix I J R) (t : Fin r → J) :
    minors (A * B) t = ∑ s, minors A s * ∏ j, B (s j) (t j) := by
  simp only [minors, det_apply', submatrix_apply, id_eq, Matrix.mul_apply,
    Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem minors_update (A : Matrix (Fin r) I R) (s) (j) (a) :
    minors A (update s j a) = (A.submatrix id s).cramer (A.col a) j := by
  rw [minors, cramer_apply]
  congr 1
  ext i k
  rcases eq_or_ne k j with rfl | h <;>
    simp [*, Matrix.col]

private theorem minors_reconstruct (A : Matrix (Fin r) I R)
    (v : Fin r → R) (s) (a) :
    minors A s * (v ᵥ* A) a = ∑ j, (v ᵥ* A) (s j) * minors A (update s j a) := by
  let T := A.submatrix id s
  simp only [minors_update]
  change T.det * (v ⬝ᵥ A.col a) = (v ᵥ* T) ⬝ᵥ T.cramer (A.col a)
  rw [← dotProduct_mulVec, mulVec_cramer, dotProduct_smul]
  rfl

private theorem minors_contract [Fintype I] (A : Matrix (Fin r) I R)
    (x : I → R) (h : A *ᵥ x = 0) (s) (j) :
    ∑ a, minors A (update s j a) * x a = 0 := by
  simp only [minors_update, cramer_eq_adjugate_mulVec]
  let T := A.submatrix id s
  change ((T.adjugate * A) *ᵥ x) j = 0
  rw [← mulVec_mulVec, h, mulVec_zero]
  rfl

private theorem exists_minor [Fintype I] [Nontrivial R]
    (A : Matrix (Fin r) I R) (B : Matrix I (Fin r) R) (h : A * B = 1) :
    ∃ s, minors A s ≠ 0 := by
  by_contra! hz
  have he : minors (A * B) id = 0 := by simp [minors_mul, hz]
  rw [h, minors, submatrix_id_id, det_one] at he
  exact one_ne_zero he

private theorem row_basis {K : Type u} [Field K] [Fintype I] (t : Set (I → K)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) I K) (B : Matrix I (Fin r) K),
      A * B = 1 ∧ (∀ i, A.row i ∈ t) ∧
        Submodule.span K t ≤ LinearMap.range A.vecMulLinear := by
  classical
  obtain ⟨b, hs, hb, hi⟩ := exists_linearIndependent K t
  have := hi.finite
  let := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  let A := of (fun i => (e i).val)
  have hinj : Injective (toLin' Aᵀ) :=
    mulVec_injective_iff.mpr (hi.comp e e.injective)
  obtain ⟨g, hg⟩ := (toLin' Aᵀ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨B, rfl⟩ := toLin'.surjective g
  refine ⟨_, A, Bᵀ, ?_, fun i => hs (e i).2, ?_⟩
  · apply transpose_injective
    rw [transpose_mul, transpose_transpose, transpose_one]
    apply toLin'.injective
    rw [toLin'_mul, hg, toLin'_one]
  · rw [← hb, Submodule.span_le]
    intro x hx
    obtain ⟨i, h⟩ := e.surjective ⟨x, hx⟩
    refine ⟨Pi.single i 1, ?_⟩
    change Pi.single i 1 ᵥ* A = x
    rw [single_vecMul, one_smul]
    exact congrArg Subtype.val h

end Minors

variable {D L : Type u} [NormedField D] [NormedField L]

private theorem normalizer {I : Type} [Fintype I] (coordinateRing : Subring D)
    (hscale : ∀ x : D, ∃ a ∈ coordinateRing, ‖a‖ = ‖x‖)
    (v : I → D) (hv : ∃ s, v s ≠ 0) :
    ∃ a ∈ coordinateRing, (∀ t, ‖a * v t‖ ≤ 1) ∧ ∃ s, ‖a * v s‖ = 1 := by
  obtain ⟨s₀, hs₀⟩ := hv
  obtain ⟨s, -, hs⟩ := Finset.univ.exists_max_image
    (fun t => ‖v t‖) ⟨s₀, Finset.mem_univ _⟩
  have hpos := (norm_pos_iff.mpr hs₀).trans_le (hs s₀ (Finset.mem_univ _))
  obtain ⟨a, ha, he⟩ := hscale (v s)⁻¹
  have eqn : ‖a * v s‖ = 1 := by
    rw [norm_mul, he, norm_inv, inv_mul_cancel₀ hpos.ne']
  refine ⟨a, ha, fun t => ?_, s, eqn⟩
  rw [← eqn, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hs t (Finset.mem_univ _)) (norm_nonneg _)

/-- Encode the relations of degree at most `d` at `Y` in a normalized tensor.
Assume that the relations in the original frame `y` are spanned by relations
over `coordinateRing`, and that the integral markers are linear forms over this
ring in `y`. The encoding has coefficients in `coordinateRing` in the original
frame and is integral in the new frame. -/
theorem exists_integral_coordinates [Fintype ι] (d : ℕ) (f : D →+* L)
    (coordinateRing : Subring D)
    (hscale : ∀ x : D, ∃ a ∈ coordinateRing, ‖a‖ = ‖x‖)
    (y Y : Fin n → L) (g : Unitriangular n D) (hY : Y = (Unitriangular.map f g).actVec y)
    (hon : ∀ c : Fin n → D, ‖∑ j, f (c j) * Y j‖ ≤ 1 → ∀ j, ‖c j‖ ≤ 1)
    (hrel : ∀ ℓ : Word n d → D, ∑ a, f (ℓ a) * word y a = 0 →
      ℓ ∈ Submodule.span D {l | (∀ a, l a ∈ coordinateRing) ∧ ∑ a, f (l a) * word y a = 0})
    (μ : ι → L) (hμ : ∀ i, ‖μ i‖ ≤ 1)
    (hm : ∀ i, ∃ c : Fin n → D, (∀ j, c j ∈ coordinateRing) ∧ ∑ j, f (c j) * y j = μ i) :
    ∃ (r : ℕ) (u : Coordinate n d r ι → D),
      let w := (action n d r ι).act g u
      (∀ i, u i ∈ coordinateRing) ∧ ‖w‖ ≤ 1 ∧
        mark (f ∘ w) Y = μ ∧ SatisfiesEquations (f ∘ w) Y ∧ SpansRelations w f Y := by
  -- Basis rows change by right multiplication with the inverse word matrix.
  obtain ⟨r, A, B, hAB, hA, hspan⟩ := row_basis
    {l : Word n d → D | (∀ a, l a ∈ coordinateRing) ∧ ∑ a, f (l a) * word y a = 0}
  let A' := A * wordMatrix d g⁻¹
  have hAB' : A' * (wordMatrix d g * B) = 1 := by
    dsimp only [A']
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordMatrix d g⁻¹),
      ← wordMatrix_mul, inv_mul_cancel, wordMatrix_one, Matrix.one_mul, hAB]
  obtain ⟨z, hz, hzle, s, hs⟩ :=
    normalizer coordinateRing hscale _ (exists_minor A' _ hAB')
  choose c hc he using hm
  let u : Coordinate n d r ι → D :=
    Sum.elim (z • minors A) (fun ij => c ij.1 ij.2)
  let w := (action n d r ι).act g u
  have hw (t) : w (.inl t) = z * minors A' t := by
    change (((action _ _ _ _).act g u) ∘ Sum.inl) t = _
    rw [act_inl]
    change ((z • minors A) ᵥ* _) t = _
    rw [smul_vecMul, minors_mul]
    rfl
  have mark₁ : mark (f ∘ w) Y = μ := by
    rw [FrameAction.map_act, hY, mark_act]
    exact funext he
  unfold w at hw
  refine ⟨r, u, ?_, ?_, mark₁, ?_, ?_⟩
  · rintro (t | ⟨i, j⟩)
    · exact coordinateRing.mul_mem hz (minors_mem coordinateRing A (fun i => (hA i).1) t)
    · exact hc i j
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (t | ⟨i, j⟩)
    · rw [hw]
      exact hzle _
    · refine hon (fun k => w (.inr (i, k))) ?_ j
      change ‖mark (f ∘ w) Y i‖ ≤ 1
      rw [mark₁]
      exact hμ i
  · -- Use the equations in the original frame.
    rw [FrameAction.map_act, hY]
    apply SatisfiesEquations.act
    intro t j
    change ∑ a, f (z * minors A (update t j a)) * word y a = 0
    simp only [map_mul, minors_map, mul_assoc, ← Finset.mul_sum]
    rw [minors_contract, mul_zero]
    exact funext fun i => (hA i).2
  · refine ⟨s, by rw [hw]; exact hs, ?_⟩
    intro ℓ hℓ a
    -- In the original frame the relation is a linear combination of the chosen rows.
    change (f ∘ ℓ) ⬝ᵥ word Y = 0 at hℓ
    rw [hY, word_actVec, wordMatrix_map, dotProduct_mulVec] at hℓ
    have hrel₀ : ∑ a, f ((ℓ ᵥ* wordMatrix d g) a) * word y a = 0 := by
      simp only [RingHom.map_vecMul]
      exact hℓ
    obtain ⟨v, hv⟩ := hspan (hrel _ hrel₀)
    change v ᵥ* A = ℓ ᵥ* wordMatrix d g at hv
    have eq : v ᵥ* A' = ℓ := by
      rw [← vecMul_vecMul, hv, vecMul_vecMul, ← wordMatrix_mul,
        mul_inv_cancel, wordMatrix_one, vecMul_one]
    rw [← eq]
    simp only [hw]
    rw [mul_assoc, minors_reconstruct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

end OAI.AlgebraicGeometry.Resolution.Arcs.Plucker
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.Plucker

-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame
section
/-!
# Cartier frames and their existence

A Cartier frame consists of an initial family of polynomial vectors, a unitriangular
change to an orthonormal family and integral coordinates encoding relations among the
new vectors. Elements of the unit ball of their span possess Cartier presentations after
clearing a denominator of norm one.

For a complete coordinate basis, `CartierFrame.exists_cover_of_finite` constructs
a frame covering any prescribed finite set of coordinate polynomials. It uses
a large monomial window and the integral Plücker coordinates of its relations.
-/

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean NormedSpace Unramified Plucker

universe u

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  (s : DefectField p n Z) {ι : Type} (X : ι → Z) (D : Subfield Z)

/-- Membership in the span with coefficients in the coordinate ring. -/
def CartierFrame.InSpan {m : ℕ} (y : Fin m → s.completedField D) (x : Z) : Prop :=
  ∃ c : Fin m → D, (∀ i, (c i : Z) ∈ s.coordinateRing X) ∧
    (↑(∑ i, s.inclusion D (c i) * y i) : Z) = x

/-- A unitriangular change of basis with integral Plücker data and Cartier
presentations of the integral vectors. The original vectors cover the
coordinates and the constant one over the coordinate ring. -/
structure CartierFrame where
  /-- Number of vectors in each frame. -/
  size : ℕ
  /-- Length of the words encoding monomials in the vectors. -/
  degree : ℕ
  /-- Number of slots of the tensor of polynomial relations. -/
  rank : ℕ
  degree_ge : n * p + p + 1 ≤ degree
  /-- Unitriangular matrix taking the original family to the orthonormal family. -/
  basisChange : Unitriangular size D
  original : Fin size → s.completedField D
  vectors : Fin size → s.completedField D
  /-- Relation tensor and marked linear forms in the original coordinates. -/
  originalData : Coordinate size degree rank (Fin s.residueRank) → D
  /-- The p-basis used for the Cartier expansions. -/
  axis : Fin n → s.completedField D
  original_mem : ∀ i, (original i : Z) ∈ s.allCoordinateRing
  frame : vectors = (Unitriangular.map (s.inclusion D) basisChange).actVec original
  orthonormal : OrthonormalFamily D vectors
  pBasis : IsOrthonormalPBasis p axis
  axis_mem_span : ∀ i, axis i ∈ Submodule.span D (Set.range vectors)
  coordinate_cover : ∀ i, CartierFrame.InSpan s X D original (s.coordinates i)
  one_cover : CartierFrame.InSpan s X D original 1
  originalData_mem : ∀ i, (originalData i : Z) ∈ s.coordinateRing X
  /-- In the new coordinates the Plücker data are integral and recover all
  relations and the chosen lifts of a residue p-basis. -/
  encoded :
    let data := (action size degree rank (Fin s.residueRank)).act basisChange originalData
    ‖data‖ ≤ 1 ∧
      (∀ i, (↑(mark (s.inclusion D ∘ data) vectors i) : Z) = s.marker i) ∧
      SatisfiesEquations (s.inclusion D ∘ data) vectors ∧ SpansRelations data (s.inclusion D) vectors
  /-- Multiplication by the p-th power of a norm-one denominator gives
  Cartier coefficients inside the unit ball of the same span. -/
  cartier (x : s.completedField D) (hx : x ∈ Submodule.span D (Set.range vectors)) (hn : ‖x‖ ≤ 1) :
    ∃ (j : s.completedField D) (l : (Fin n → Fin p) → s.completedField D),
      j ∈ Submodule.span D (Set.range vectors) ∧ ‖j‖ = 1 ∧
      (∀ i, l i ∈ Submodule.span D (Set.range vectors)) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
      j ^ p * x = ∑ i, (∏ t, axis t ^ (i t).val) * l i ^ p

variable {s X D}

namespace CartierFrame

variable (P : CartierFrame s X D)

abbrev action := Plucker.action.{u} P.size P.degree P.rank (Fin s.residueRank)

/-- The Plücker coordinates of the frame after its unitriangular basis change. -/
abbrev data := P.action.act P.basisChange P.originalData

/-- Membership in the span of the original family over the chosen coordinate ring. -/
abbrev Covers := InSpan s X D P.original

theorem norm_data : ‖P.data‖ ≤ 1 := P.encoded.1

theorem mark_vectors_eq (i) : (↑(mark (s.inclusion D ∘ P.data) P.vectors i) : Z) = s.marker i :=
  P.encoded.2.1 i

theorem equations : SatisfiesEquations (s.inclusion D ∘ P.data) P.vectors :=
  P.encoded.2.2.1

theorem spansRelations : SpansRelations P.data (s.inclusion D) P.vectors :=
  P.encoded.2.2.2

theorem vectors_mem_span (i) : P.vectors i ∈ Submodule.span D (Set.range P.vectors) :=
  Submodule.subset_span (Set.mem_range_self _)

theorem frame_inv :
    P.original = (Unitriangular.map (s.inclusion D) P.basisChange⁻¹).actVec P.vectors := by
  rw [P.frame, ← Unitriangular.actVec_mul, ← map_mul, inv_mul_cancel, map_one, Unitriangular.actVec_one]

theorem original_mem_span (i) : P.original i ∈ Submodule.span D (Set.range P.vectors) := by
  rw [P.frame_inv, Unitriangular.actVec_apply]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (P.basisChange⁻¹ i j) (P.vectors_mem_span j)

theorem one_mem_span : (1 : s.completedField D) ∈ Submodule.span D (Set.range P.vectors) := by
  obtain ⟨c, -, hc⟩ := P.one_cover
  rw [← show ∑ i, s.inclusion D (c i) * P.original i = 1 from Subtype.ext hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (P.original_mem_span i)

theorem inclusion_mem_span (x : D) : s.inclusion D x ∈ Submodule.span D (Set.range P.vectors) := by
  rw [← mul_one (s.inclusion D x)]
  exact Submodule.smul_mem _ x P.one_mem_span

/-- Integral vectors in the span have integral coordinates in the new basis. -/
theorem exists_integral_coordinates (x : s.completedField D)
    (hx : x ∈ Submodule.span D (Set.range P.vectors)) (hn : ‖x‖ ≤ 1) :
    ∃ c : Fin P.size → D, (∑ i, s.inclusion D (c i) * P.vectors i) = x ∧ ∀ i, ‖c i‖ ≤ 1 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hx
  exact ⟨c, rfl, fun i => le_trans (P.orthonormal.coeff_le_univ c i) hn⟩

/-!
## Constructing a frame

Choose a monomial grid from the powered coordinates and an orthonormal
p-basis of grid polynomials. A single window must contain the prescribed
polynomials and the residue markers, and be stable under the Cartier operators
after clearing their common denominator.
-/

open Reduction Filter

private abbrev coefficientRing (s : DefectField p n Z) (X : ι → Z) (D : Subfield Z) : Subring D :=
  (s.coordinateRing X).comap D.subtype

variable [Finite ι]

private lemma polynomial_eq_coordinateRing (h : s.CoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    t.polynomial (coefficientRing s X D) = s.allCoordinateRing.comap (s.completedField D).subtype := by
  apply le_antisymm
  · exact t.polynomial_le (fun c => h.powered.coordinateRing_le c.2) s.coordinates_mem_allCoordinateRing
  have hle : s.allCoordinateRing ≤ (t.polynomial (coefficientRing s X D)).map
      (s.completedField D).subtype := by
    apply Subring.closure_le.mpr
    rintro x (hx | ⟨i, rfl⟩)
    · let c : coefficientRing s X D := ⟨⟨x, h.ground_le hx⟩, s.ground_le_coordinateRing X hx⟩
      exact ⟨_, t.algebraMap_mem_polynomial _ c, rfl⟩
    · exact ⟨_, t.variable_mem_polynomial _ i, rfl⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := hle hx
  exact (show y = x from Subtype.ext he) ▸ hy

private lemma scales (h : s.CoordinateBasis X D) (u : ℝ) (hu : 0 ≤ u) :
    ∃ c ∈ coefficientRing s X D, c⁻¹ ∈ coefficientRing s X D ∧ ‖c‖ = u := by
  rcases hu.eq_or_lt with he | hp
  · exact ⟨0, zero_mem _, by rw [inv_zero]; exact zero_mem _, norm_zero.trans he⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) _ hp
  exact ⟨Subfield.inclusion h.ground_le x, s.ground_le_coordinateRing X x.2,
    s.ground_le_coordinateRing X (x⁻¹).2, hx⟩

variable [Fact p.Prime] [CharP Z p]

private lemma exists_polynomial_basis (h : s.CompleteCoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    ∃ b : Fin n → s.completedField D, IsOrthonormalPBasis p b ∧ ∀ i, b i ∈ t.polynomial D := by
  let R := (t.polynomial D).map (s.completedField D).subtype
  have hd : (Subfield.closure (R : Set Z)).topologicalClosure = s.completedField D := by
    apply le_antisymm
    · refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.mpr ?_) (s.isClosed_completedField D)
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    apply s.completedField_le
    · exact fun x hx => (Subfield.closure _).le_topologicalClosure (Subfield.subset_closure
        ⟨_, t.algebraMap_mem_polynomial D ⟨x, hx⟩, rfl⟩)
    · exact fun i => (Subfield.closure _).le_topologicalClosure (Subfield.subset_closure
        ⟨_, t.variable_mem_polynomial D i, rfl⟩)
    · exact Subfield.isClosed_topologicalClosure _
  have hr : AllRadii R := by
    refine ⟨fun u hu => ?_⟩
    have := h.radii
    obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := D) _ hu
    exact ⟨⟨_, _, t.algebraMap_mem_polynomial D c, rfl⟩, hc⟩
  obtain ⟨b, hb, hm⟩ := exists_isOrthonormalPBasis_dense hd hr ⟨_, t.pBasis⟩ h.full
  refine ⟨b, hb, fun i => ?_⟩
  obtain ⟨x, hx, he⟩ := hm i
  exact (show x = b i from Subtype.ext he) ▸ hx

private lemma exists_grid [CompleteSpace Z] (h : s.CoordinateBasis X D) :
    ∃ t : MonomialGrid p D (s.completedCoordinate D), ∀ i, t.parameter i ∈ coefficientRing s X D := by
  obtain ⟨e, a, he⟩ := h.powered
  have at_axis (i) :
      ∃ (m : ℕ) (x : D), (m = 0 ∨ ∃ k, m = p ^ k) ∧
        s.completedCoordinate D i ^ m = algebraMap D (s.completedField D) x ∧
        x ∈ coefficientRing s X D ∧ ∀ j, e j = i → (x : Z) = X j := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨p ^ a j, ⟨_, h.mem j⟩, Or.inr ⟨_, rfl⟩, Subtype.ext (he j).symm,
        s.mem_coordinateRing X j, fun k hk => congrArg X (e.injective hk.symm)⟩
    exact ⟨0, 1, Or.inl rfl, by rw [pow_zero, map_one], one_mem _,
      fun _ hj => False.elim (hi ⟨_, hj⟩)⟩
  choose m x hm hr hx he using at_axis
  refine ⟨⟨m, hm, x, hr, .of_subfamily e e.injective ?_, h.pBasis_completedField⟩, hx⟩
  have heq : x ∘ e = (fun j => ⟨_, h.mem j⟩) :=
    funext fun j => Subtype.ext (he _ j rfl)
  rw [heq]
  exact h.pBasis.spanning

/-- Integral vectors have Cartier presentations within the subspace after
clearing a denominator of norm one. -/
private def HasCartierPresentations (s : DefectField p n Z) (D : Subfield Z)
    (V : Submodule D (s.completedField D)) : Prop :=
  ∃ b : Fin n → s.completedField D, IsOrthonormalPBasis p b ∧ (∀ i, b i ∈ V) ∧
    ∀ x ∈ V, ‖x‖ ≤ 1 →
      ∃ (j : s.completedField D) (l : (Fin n → Fin p) → s.completedField D),
        j ∈ V ∧ ‖j‖ = 1 ∧
        (∀ i, l i ∈ V) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
        j ^ p * x = ∑ i, (∏ t, b t ^ (i t).val) * l i ^ p

private lemma eventually_hasCartierPresentations (h : s.CompleteCoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    ∀ᶠ N in atTop, HasCartierPresentations s D (t.window D (p * N)) := by
  obtain ⟨b, hb, hm⟩ := exists_polynomial_basis h t
  obtain ⟨J, hJ, hn, clear⟩ := t.exists_cartier_denominator hb.pBasis hm
  have := h.radii
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := D) _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  let j := c • J
  have hj : ‖j‖ = 1 := by
    rw [norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  simp only [t.mem_polynomial] at hm hJ
  filter_upwards [clear, eventually_all.mpr hm, hJ] with N hclear hbN hJN
  have le := t.window_mono D (Nat.le_mul_of_pos_left N (NeZero.pos p))
  refine ⟨b, hb, fun i => le (hbN i), fun x hx hx' =>
    ⟨j, hb.pBasis.coeff (j ^ p * x), le (Submodule.smul_mem _ _ hJN), hj,
      fun i => ?_, fun i => ?_, ?_⟩⟩
  · rw [hb.pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hclear x hx i)
  · apply hb.coeff_le_one
    rwa [norm_mul, norm_pow, hj, one_pow, one_mul]
  · simpa only [pSum_eq, pMonomial_eq, mul_comm] using (hb.pBasis.pSum_coeff (j ^ p * x)).symm

/-- Any finite set of coordinate polynomials lies in the span of the original
vectors of a Cartier frame, with coefficients in the selected coordinate ring. -/
theorem exists_cover_of_finite [CompleteSpace Z] (h : s.CompleteCoordinateBasis X D)
    (T : Set Z) (hfin : T.Finite) (hT : T ⊆ s.allCoordinateRing) :
    ∃ P : CartierFrame s X D, ∀ x ∈ T, P.Covers x := by
  obtain ⟨t, ht⟩ := exists_grid h.toCoordinateBasis
  let R := coefficientRing s X D
  let μ (i : Fin s.residueRank) : s.completedField D :=
    ⟨_, h.allCoordinateRing_le (s.marker_mem_allCoordinateRing i)⟩
  let lift (z : T) : s.completedField D := ⟨z.1, h.allCoordinateRing_le (hT z.2)⟩
  have := hfin.fintype
  have catch_all : ∀ᶠ N in atTop,
      (∀ i, s.completedCoordinate D i ∈ t.window R N) ∧
      (∀ i, μ i ∈ t.window R N) ∧
      (∀ z, lift z ∈ t.window R N) := by
    simp only [eventually_and, eventually_all, ← t.mem_polynomial, R,
      polynomial_eq_coordinateRing h.toCoordinateBasis]
    exact ⟨s.coordinates_mem_allCoordinateRing, s.marker_mem_allCoordinateRing, fun z => hT z.2⟩
  obtain ⟨N, hc, hr, hμ, hz⟩ := ((eventually_hasCartierPresentations h t).and catch_all).exists
  have := h.sphericallyComplete
  obtain ⟨m, y, Y, g, frame, orth, hy, hY⟩ := t.exists_orthonormal_frame R ht
    (fun _ hu => scales h.toCoordinateBasis _ hu.le) (p * N)
  rw [hY] at hc
  obtain ⟨b, hb, hbY, cartier⟩ := hc
  have ypoly (i) : y i ∈ t.polynomial R :=
    t.window_mem_polynomial (hy.symm ▸ Submodule.subset_span (Set.mem_range_self i))
  have cover (x) (hx : x ∈ t.window R N) : InSpan s X D y (x : Z) := by
    have hx' := t.window_mono _ (Nat.le_mul_of_pos_left N (NeZero.pos p)) hx
    rw [hy] at hx'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx'
    exact ⟨_, fun i => (c i).2, rfl⟩
  let d := n * p + p + 1
  obtain ⟨r, u, coordinateRing, integral, mark_eq, eqns, full⟩ :=
    Plucker.exists_integral_coordinates d (s.inclusion D) R
    (fun c => by
      obtain ⟨a, ha, -, he⟩ := scales h.toCoordinateBasis _ (norm_nonneg c)
      exact ⟨a, ha, he⟩)
    y Y g frame (fun c hc i => le_trans (orth.coeff_le_univ c i) hc)
    (t.mem_span_relations R ht (word y) (fun a => by
      apply prod_mem
      intro j _
      cases a j
      · exact one_mem _
      · exact ypoly _))
    μ s.norm_marker (fun i => by
      obtain ⟨c, hc, he⟩ := cover _ (hμ i)
      exact ⟨c, hc, Subtype.ext he⟩)
  rw [polynomial_eq_coordinateRing h.toCoordinateBasis] at ypoly
  exact ⟨
    { size := m, degree := d, rank := r, degree_ge := le_rfl
      basisChange := g, original := y, vectors := Y, originalData := u, axis := b
      original_mem := ypoly
      frame, orthonormal := orth
      pBasis := hb
      axis_mem_span := hbY
      coordinate_cover := fun i => cover _ (hr i)
      one_cover := cover 1 (t.one_mem R N)
      originalData_mem := coordinateRing
      encoded :=
        ⟨integral, fun i => congrArg Subtype.val (congrFun mark_eq i), eqns, full⟩
      cartier },
    fun x hx => cover _ (hz ⟨x, hx⟩)⟩

/-- A complete coordinate basis admits a Cartier frame. -/
theorem nonempty [CompleteSpace Z] (h : s.CompleteCoordinateBasis X D) :
    Nonempty (CartierFrame s X D) := by
  obtain ⟨P, -⟩ := exists_cover_of_finite h ∅ Set.finite_empty (Set.empty_subset _)
  exact ⟨P⟩

end CartierFrame

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.Newton
section
/-!
# Newton improvement for Cartier frames

Given a motion of the base field and an integral frame ratio, we construct a
commutative square of motions on the base field and the completed compositum.
In the lifted frame the constant p-basis elements are integral linear
combinations of the lifted vectors.

* `improvesFiltration` uses the Plücker equations and denominator-cleared
  Cartier relations to pass from one subring in a filtration to the next.
* `nonempty_formalSquare` supplies the coefficient transport and the lifted
  vectors used in this argument.
* `FormalSquare.dist_lt_one_and_mem` transfers strict displacement and
  membership in a Tate subring from the compositum to the base field.

The frame ratio criterion applies these results to the jet and tube
filtrations on bounded series.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Newton

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean BoundedSeries Reduction Plucker
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

/-! ## Integral forms and filtration steps -/

section IntegralForms

variable {D : Type*} [NormedField D] [IsUltrametricDist D]
variable {n : ℕ}

section Words

variable {R : Type*} [CommRing R]
variable (φ : D →+* R) (Y : Fin n → R)

/-- Values of integral forms in the letters `Y` over `φ`, in degree ≤ `d`. -/
def integralForms (d : ℕ) : AddSubgroup R := {
  carrier := { x | ∃ f : Word n d → D, (∀ w, ‖f w‖ ≤ 1) ∧
    x = ∑ w, φ (f w) * word Y w }
  zero_mem' := ⟨fun _ => 0, by simp, by simp⟩
, add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun w => f w + g w, fun w => Ultrametric.add (hf w) (hg w), by
      simp only [map_add, add_mul, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun w => - f w, fun w => (norm_neg _).trans_le (hf w), by simp⟩
}

private lemma forms_word {d} (w : Word n d) {a} (ha : ‖a‖ ≤ 1) :
    φ a * word Y w ∈ integralForms φ Y d := by
  refine ⟨fun v => if v = w then a else 0, fun v => ?_, ?_⟩ <;> dsimp only
  · split <;> simp [ha]
  · rw [Finset.sum_eq_single w]
    · rw [ite_eq_left rfl]
    · intro v _ hv
      rw [ite_eq_right hv, map_zero, zero_mul]
    · simp

private lemma forms_const (d) {a} (ha : ‖a‖ ≤ 1) : φ a ∈ integralForms φ Y d := by
  simpa [word, letter] using forms_word φ Y (d := d) (fun _ => none) ha

private lemma forms_one (d) : (1 : R) ∈ integralForms φ Y d :=
  map_one φ ▸ forms_const φ Y d norm_one.le

private lemma forms_var (i) : Y i ∈ integralForms φ Y 1 := by
  simpa [word, letter] using forms_word φ Y (d := 1) (fun _ => some i) norm_one.le

variable {φ Y}

private lemma forms_mul {d e x y} (hx : x ∈ integralForms φ Y d) (hy : y ∈ integralForms φ Y e) :
    x * y ∈ integralForms φ Y (d + e) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  rw [Finset.sum_mul]
  apply sum_mem
  intro i _
  rw [Finset.mul_sum]
  apply sum_mem
  intro j _
  rw [mul_mul_mul_comm]
  have := forms_word φ Y (Fin.append i j) (norm_mul_le_of_left (hf i) (hg j))
  rw [map_mul, word, Fin.prod_univ_add] at this
  simpa only [word, Fin.append_left, Fin.append_right] using this

private lemma forms_mono {d e} (h : d ≤ e) : integralForms φ Y d ≤ integralForms φ Y e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  simpa only [mul_one] using forms_mul hx (forms_one φ Y j)

private lemma forms_pow {x} (hx : x ∈ integralForms φ Y 1) (k : ℕ) :
    x ^ k ∈ integralForms φ Y k := by
  induction k with
  | zero => rw [pow_zero]; exact forms_one ..
  | succ k ih => rw [pow_succ]; exact forms_mul ih hx

private lemma forms_prod {ι : Type*} {d} {x : ι → R} (hx : ∀ i, x i ∈ integralForms φ Y d) (s : Finset ι) :
    ∏ i ∈ s, x i ∈ integralForms φ Y (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact forms_one ..
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm (_ * d)]
    exact forms_mul (hx i) ih

private lemma forms_lin {a : Fin n → D} (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∑ i, φ (a i) * Y i ∈ integralForms φ Y 1 :=
  sum_mem fun i _ => forms_mul (forms_const φ Y 0 (ha i)) (forms_var φ Y i)

private lemma forms_le (T : Subring R) (hφ : ∀ x, ‖x‖ ≤ 1 → φ x ∈ T) (hY : ∀ i, Y i ∈ T)
    {d x} (hx : x ∈ integralForms φ Y d) : x ∈ T := by
  obtain ⟨f, hf, rfl⟩ := hx
  have hl : ∀ i, letter Y i ∈ T
    | none => T.one_mem
    | some i => hY i
  exact sum_mem fun w _ => T.mul_mem (hφ _ (hf w)) (prod_mem fun i _ => hl _)

end Words

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- Move `x` down a step by a denominator-cleared Cartier relation. The
selected basis `b` is used as a tuple of *constants*: these series are
themselves assumed to be values of integral linear forms. -/
private lemma lift_cartier_relation
    {T S : Subring (BoundedSeries L)} (h : FiltrationStep T S)
    {k p d : ℕ} [Fact p.Prime] [CharP L p] (hd : k * p + p + 1 ≤ d)
    {φ : D →+* BoundedSeries L} {Y : Fin n → BoundedSeries L}
    (hT : ∀ x ∈ integralForms φ Y 1, x ∈ T)
    (hrel : ∀ x ∈ integralForms φ Y d, constantCoeff x = 0 → x ∈ S)
    (b : Fin k → L) (hb : ∀ i, C (b i) ∈ integralForms φ Y 1)
    {x} (hx : x ∈ integralForms φ Y 1)
    {J} (hJ : J ∈ integralForms φ Y 1) (hJ0 : ‖constantCoeff J‖ = 1)
    {R : (Fin k → Fin p) → BoundedSeries L} (hR : ∀ i, R i ∈ integralForms φ Y 1)
    (he : constantCoeff J ^ p * constantCoeff x =
      ∑ i, (∏ j, b j ^ (i j).val) * constantCoeff (R i) ^ p) :
    x ∈ S := by
  let f := ∑ i : Fin k → Fin p, (∏ j, C (b j) ^ (i j).val) * R i ^ p
  have he' : constantCoeff (J ^ p * x - f) = 0 := by
    simp [f, he]
  have hf : f ∈ integralForms φ Y d := by
    apply sum_mem
    intro i _
    refine forms_mono ?_ (forms_mul
      (forms_prod (fun j => forms_mono (i j).isLt.le (forms_pow (hb j) _)) _)
      (forms_pow (hR i) _))
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.le_succ _).trans hd
  have hf' : f ∈ S := sum_mem fun i _ =>
    S.mul_mem (prod_mem fun j _ => S.pow_mem (h.const (by simpa using h.norm (hT _ (hb j)))) _)
      (h.pow_mem p (hT _ (hR i)))
  refine h.mem_of_pow_mul_mem p (hT _ hJ) hJ0 (hT _ hx) ?_
  rw [← sub_add_cancel (J ^ p * x) f]
  refine S.add_mem (hrel _ (sub_mem ?_ hf) he') hf'
  exact forms_mono (by omega) (forms_mul (forms_pow hJ _) hx)

section Relations

open Function

variable {K L : Type u} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]
  {d r : ℕ} {ι : Type}
  {inclusion : K →+* L} {w : Coordinate n d r ι → K} {Y : Fin n → L}
  {φ : K →+* BoundedSeries L} {w' : Coordinate n d r ι → BoundedSeries L} {Y' : Fin n → BoundedSeries L}

/-- Value at `Y'` of a relation at `Y`: by Plücker coordinates, we can
rewrite it as a combination of the errors `φ (w i) - w' i`. -/
private lemma relation_mem (hf : SpansRelations w inclusion Y) (he : SatisfiesEquations w' Y')
    (hφ : ∀ x, constantCoeff (φ x) = inclusion x)
    (hY : constantCoeff ∘ Y' = Y)
    {T S : Subring (BoundedSeries L)}
    (hφT : ∀ x, ‖x‖ ≤ 1 → φ x ∈ T)
    (hYT : ∀ i, Y' i ∈ T)
    (herr : ∀ i, ∀ t ∈ T, (φ (w i) - w' i) * t ∈ S)
    (x) (hx : x ∈ integralForms φ Y' d) (hx0 : constantCoeff x = 0) : x ∈ S := by
  obtain ⟨f, hfn, rfl⟩ := hx
  have hf0 : ∑ a, inclusion (f a) * word Y a = 0 := by
    have hw (a : Word n d) : constantCoeff (word Y' a) = word Y a := by
      rw [← hY]
      exact map_word constantCoeff.toRingHom Y' a
    simpa only [map_sum, map_mul, hφ, hw] using hx0
  obtain ⟨s, hu, hm⟩ := hf
  let c j := (w (.inl s))⁻¹ * f (s j)
  have heq a : f a = ∑ j, c j * w (.inl (update s j a)) := by
    simp only [c, mul_assoc, ← Finset.mul_sum, ← hm f hf0 a]
    exact (inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)) _).symm
  simp_rw [heq, map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply sum_mem
  intro j _
  rw [← Finset.mul_sum, ← sub_zero (∑ _, _), ← he s j, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply sum_mem
  intro a _
  rw [← sub_mul, mul_left_comm]
  refine herr _ _ (T.mul_mem (hφT _ (by simpa [c, hu] using hfn (s j))) (prod_mem ?_))
  intro i _
  cases a i
  · exact T.one_mem
  · exact hYT _

end Relations
end IntegralForms

variable {p n : ℕ}
  {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  {s : DefectField p n Z} {ι : Type} {X : ι → Z} {D : Subfield Z}


/-- Suppose the lifted vectors satisfy the Plücker equations with errors of
norm at most `r` in the frame data, and their integral linear forms contain
the constant p-basis. If multiplication by these errors takes each filtration
step into the next, so do the lifted vectors and images of integral constants. -/
theorem improvesFiltration [Fact p.Prime] [CharP Z p] (P : CartierFrame s X D)
    {β :ContractiveHom (BoundedSeries D) (BoundedSeries (s.completedField D))} (hβ : ∀ x, constantCoeff (β (C x)) = s.inclusion D x)
    {Y' : Fin P.size → BoundedSeries (s.completedField D)} (hY : ∀ i, constantCoeff (Y' i) = P.vectors i)
    (hb : ∀ i, C (P.axis i) ∈ integralForms (β.comp C).toRingHom Y' 1)
    {w' : Coordinate P.size P.degree P.rank (Fin s.residueRank) → BoundedSeries D}
    (he : SatisfiesEquations (β ∘ w') Y')
    {A : Subring (BoundedSeries D)} {r : ℝ}
    (herr : ∀ i, C (P.data i) - w' i ∈ A)
    (hnorm : ∀ i, ‖C (P.data i) - w' i‖ ≤ r) :
    ImprovesFiltration A β Y' r := by
  intro T S h hsmall hβT hYT
  let φ := (β.comp C).toRingHom
  let V := Submodule.span D (Set.range P.vectors)
  let F := integralForms φ Y' 1
  have hlift y (hy : y ∈ V) (hn : ‖y‖ ≤ 1) : ∃ x ∈ F, constantCoeff x = y := by
    obtain ⟨c, hc, hc'⟩ := P.exists_integral_coordinates y hy hn
    refine ⟨_, forms_lin hc', ?_⟩
    simp [φ, hβ, hY, hc]
  have hT : ∀ x ∈ F, x ∈ T :=
    fun _ hx => forms_le T (φ := φ) hβT hYT hx
  have hs x (hx : x ∈ F) (hx0 : constantCoeff x ∈ V) : x ∈ S := by
    obtain ⟨j, l, hj, hj', hl, hl', hjl⟩ :=
      P.cartier _ hx0 ((constantCoeff.norm_le _).trans (h.norm (hT _ hx)))
    obtain ⟨J, hJ, rfl⟩ := hlift j hj hj'.le
    choose R hR hR0 using fun i => hlift _ (hl i) (hl' i)
    refine lift_cartier_relation h P.degree_ge hT ?_ P.axis hb hx hJ hj' hR (by simp only [hR0]; exact hjl)
    refine relation_mem P.spansRelations he hβ (funext hY) hβT hYT ?_
    intro i
    change ∀ t ∈ T, (β (C (P.data i)) - β (w' i)) * t ∈ S
    rw [← map_sub]
    exact hsmall _ (herr i) (hnorm i)
  constructor
  · intro x hx
    exact hs _ (forms_const _ _ _ hx) (by rw [hβ]; exact P.inclusion_mem_span x)
  · intro i
    exact hs _ (forms_var _ _ _) (by rw [hY]; exact P.vectors_mem_span i)

/-!
## Constructing the formal square

Given a based motion `τ` over the base field `D` and an integral frame
ratio `v` based at one, we can transport it to a based motion `χ` on
the compositum `(s.completedField D)`, allowing a change of coefficients `β`:

    D --- τ ---> bounded series over D
    |                   | β
    v                   v
    (s.completedField D) --- χ ---> bounded series over (s.completedField D)

First invert the extension of `τ` to bounded series. A second change of
coefficients sends the lifted p-basis elements to constant series. In the
frame rotated back by `β(v)`, these constants are then values of integral
linear forms, as required by `improvesFiltration`.
-/

/-- The contractive inclusion of the base field in the completed compositum. -/
def compositumEmbedding (s : DefectField p n Z) (D : Subfield Z) :ContractiveHom D (s.completedField D) :=
  ⟨s.inclusion D, fun _ => le_rfl⟩

/-- The coefficient transport `β` and the motion `χ` on the compositum close the
square. The lifted vectors satisfy the frame relation, and their integral linear
forms over the transported coefficients contain the constant p-basis elements. -/
structure FormalSquare (P : CartierFrame s X D) (τ :ContractiveHom D (BoundedSeries D))
    (v : Unitriangular P.size (BoundedSeries D)) where
  transport :ContractiveHom (BoundedSeries D) (BoundedSeries (s.completedField D))
  motion :ContractiveHom (s.completedField D) (BoundedSeries (s.completedField D))
  vectors : Fin P.size → BoundedSeries (s.completedField D)
  constantCoeff_transport : ∀ x, constantCoeff (transport (C x)) = s.inclusion D x
  transport_X : transport BoundedSeries.X = BoundedSeries.X
  constantCoeff_motion : ∀ x, constantCoeff (motion x) = x
  commute : ∀ x, transport (τ x) = motion (s.inclusion D x)
  constantCoeff_vectors : ∀ i, constantCoeff (vectors i) = P.vectors i
  norm_vectors_le_one : ‖vectors‖ ≤ 1
  frame : (Unitriangular.map transport.toRingHom v).actVec vectors = motion ∘ P.vectors
  basis : ∀ i, C (P.axis i) ∈ integralForms (transport.comp C).toRingHom vectors 1

section OverField
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem exists_inverse_extend (τ :ContractiveHom K (BoundedSeries K)) (h : ∀ x, constantCoeff (τ x) = x) :
    ∃ g :ContractiveHom (BoundedSeries K) (BoundedSeries K),
      Function.LeftInverse g (extend τ) ∧ Function.RightInverse g (extend τ) ∧
      (∀ x, constantCoeff (g x) = constantCoeff x) ∧ g BoundedSeries.X = BoundedSeries.X ∧
      ∀ x, g (τ x) = C x := by
  obtain ⟨g, hl, hr⟩ := exists_inverse_of_based (extend τ) (by simpa) (extend_X τ)
  exact ⟨g, hl, hr,
    fun x => by simpa [h] using congrArg constantCoeff (hr x),
    by simpa using hl BoundedSeries.X, fun x => by simpa using hl (C x)⟩

private lemma straighten [Fact p.Prime] [CharP K p]
    {b : Fin n → K} (hb : IsOrthonormalPBasis p b) (z : Fin n → BoundedSeries K)
    (h0 : ∀ i, constantCoeff (z i) = b i) (hn : ∀ i, ‖z i‖ ≤ 1) :
    ∃ g :ContractiveHom (BoundedSeries K) (BoundedSeries K),
      (∀ x, constantCoeff (g x) = constantCoeff x) ∧
      g BoundedSeries.X = BoundedSeries.X ∧ ∀ i, g (z i) = C (b i) := by
  obtain ⟨τ, hτ0, hτ⟩ := hb.pBasis.exists_boundedSeries hb.bound (.id K) z h0 fun i =>
    (hn i).trans (hb.unit i).ge
  obtain ⟨g, -, -, h0, hX, h⟩ := exists_inverse_extend τ hτ0
  exact ⟨g, h0, hX, fun i => by rw [← hτ i, h]⟩

end OverField

/-- Postcomposition on finite vectors preserves integrality. -/
lemma norm_comp_le_one {R S κ : Type*} [NormedCommRing R] [NormedCommRing S] [Fintype κ]
    (φ :ContractiveHom R S) {x : κ → R} (hx : ‖x‖ ≤ 1) : ‖φ ∘ x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (φ.norm_le _).trans ((norm_le_pi_norm x i).trans hx)

private lemma norm_vectors_le_one (P : CartierFrame s X D) : ‖P.vectors‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (P.orthonormal.norm_eq_one i).le

variable [Fact p.Prime] [CharP Z p]

/-- A motion based at the identity and an integral ratio based at one
possess a formal square whose lifted frame represents the constant p-basis. -/
theorem nonempty_formalSquare (P : CartierFrame s X D)
    (τ :ContractiveHom D (BoundedSeries D)) (hτ : ∀ x, constantCoeff (τ x) = x)
    (v : Unitriangular P.size (BoundedSeries D))
    (hv0 : Unitriangular.map constantCoeff.toRingHom v = 1) (hv : ‖v‖ ≤ 1) :
    Nonempty (FormalSquare P τ v) := by
  obtain ⟨t, -, -, ht0, htX, ht⟩ := exists_inverse_extend τ hτ
  let ρ := (BoundedSeries.map (compositumEmbedding s D)).comp t
  have hρ0 r : constantCoeff (ρ r) = s.inclusion D (constantCoeff r) := by
    rw [ContractiveHom.comp_apply, constantCoeff_map, ht0]
    rfl
  let M := Unitriangular.map ρ.toRingHom v
  have hM : Unitriangular.map constantCoeff.toRingHom M = 1 := calc
    _ = Unitriangular.map (s.inclusion D) (Unitriangular.map constantCoeff.toRingHom v) :=
      Unitriangular.ext fun _ _ => hρ0 _
    _ = 1 := by rw [hv0, map_one]
  let y := M⁻¹.actVec (C ∘ P.vectors)
  have hy : ‖y‖ ≤ 1 := Unitriangular.norm_actVec_le_one
    ((Unitriangular.norm_inv _).trans_le ((Unitriangular.norm_map_le ..).trans hv))
    (norm_comp_le_one C (norm_vectors_le_one P))
  have hy0 : constantCoeff.toRingHom ∘ y = P.vectors := by
    rw [← Unitriangular.actVec_map, map_inv, hM, inv_one, Unitriangular.actVec_one]
    exact funext fun _ => constantCoeff_C _
  have hy0' i : constantCoeff (y i) = P.vectors i := congrFun hy0 i

  -- Lift each p-basis element as a linear combination in this frame.
  choose c hc hc' using fun i => P.exists_integral_coordinates _ (P.axis_mem_span i) (P.pBasis.unit i).le
  let z i := ∑ j, ρ (C (c i j)) * y j
  have hz0 i : constantCoeff (z i) = P.axis i := by simp [z, hρ0, hy0', hc]
  have hz i : ‖z i‖ ≤ 1 := Ultrametric.sum zero_le_one fun j _ =>
    norm_mul_le_of_left (((ρ.comp C).norm_le _).trans (hc' i j)) ((norm_le_pi_norm y j).trans hy)

  obtain ⟨g, hg0, hgX, hg⟩ := straighten P.pBasis z hz0 hz
  refine ⟨{
    transport := g.comp ρ
    motion := g.comp C
    vectors := g ∘ y
    constantCoeff_transport := by simp [hg0, hρ0]
    transport_X := by simp [ρ, htX, hgX]
    constantCoeff_motion := by simp [hg0]
    commute := ?_
    constantCoeff_vectors := by simp [hg0, hy0']
    norm_vectors_le_one := norm_comp_le_one g hy
    frame := ?_
    basis := ?_
  }⟩
  · intro x
    rw [ContractiveHom.comp_apply, ContractiveHom.comp_apply, ht, map_C]
    rfl
  · rw [Unitriangular.map_normNonincreasing_comp]
    change (Unitriangular.map g.toRingHom M).actVec (g.toRingHom ∘ y) = _
    rw [Unitriangular.actVec_map, ← Unitriangular.actVec_mul, mul_inv_cancel, Unitriangular.actVec_one]
    rfl
  · intro i
    rw [← hg i]
    simp only [z, map_sum, map_mul]
    exact forms_lin (hc' i)

namespace FormalSquare

variable {P : CartierFrame s X D} {τ :ContractiveHom D (BoundedSeries D)} {v : Unitriangular P.size (BoundedSeries D)}

/-- The original motion has displacement below one and takes values in
`A` if the lifted motion and coefficient transport have the corresponding
bounds over `B` and the coefficient embedding reflects membership. -/
theorem dist_lt_one_and_mem (q : FormalSquare P τ v) (hτ : ∀ x, constantCoeff (τ x) = x)
    {A : Subring (BoundedSeries D)} {B : Subring (BoundedSeries (s.completedField D))}
    (hA : IsTateSubring p A) (hB : IsTateSubring p B)
    (href : ∀ x, BoundedSeries.map (compositumEmbedding s D) x ∈ B → x ∈ A)
    (hdβ : dist q.transport (BoundedSeries.map (compositumEmbedding s D)) < 1) (hβ : ∀ x ∈ A, q.transport x ∈ B)
    (hdχ : dist q.motion C < 1) (hχ : ∀ x, q.motion x ∈ B) (hs : PreservesScales (extend q.motion)) :
    dist τ C < 1 ∧ ∀ x, τ x ∈ A := by
  let i := BoundedSeries.map (compositumEmbedding s D)
  let f := extend q.motion
  have hi : Isometry i := MvBoundedSeries.isometry_map (compositumEmbedding s D).isometry
  have hfd : dist f (.id _) < 1 := by rwa [← extend_id, dist_extend]
  have he : q.transport.comp (extend τ) = f.comp i := by
    apply hom_ext_of_constantCoeff
    · simp [q.transport_X]
    · intro x
      simpa [f, i, show compositumEmbedding s D x = s.inclusion D x from rfl] using q.commute x
    · simp [q.transport_X, f, i]
  have hd : dist (extend τ) (.id _) < 1 := by
    rw [← ContractiveHom.dist_postcomp hi]
    apply (IsUltrametricDist.dist_triangle_max _ (q.transport.comp (extend τ)) _).trans_lt
    rw [max_lt_iff]
    constructor
    · rw [dist_comm]
      exact (ContractiveHom.dist_precomp_le ..).trans_lt hdβ
    · rw [he]
      exact (i.dist_precomp_le f (.id _)).trans_lt hfd
  refine ⟨by rwa [← dist_extend, extend_id], fun x => ?_⟩
  -- Pull back through the converse of two strict perturbations.
  obtain ⟨g, -, hgr, -, -, hgτ⟩ := exists_inverse_extend τ hτ
  have hgd : dist g (.id _) < 1 := by
    rw [dist_comm, ← show (extend τ).comp g = .id _ from ContractiveHom.ext hgr]
    exact (g.dist_precomp_le (extend τ) (.id _)).trans_lt hd
  have hg y (hy : y ∈ A) : g y ∈ A := by
    refine href _ (mem_of_map_mem_of_dist_lt_one hB.closed hfd
      (hB.preserved hs hfd (extend_X _) (by simpa only [f, extend_C])) _ ?_)
    change (f.comp i) _ ∈ B
    rw [← he, ContractiveHom.comp_apply, hgr]
    exact hβ y hy
  exact mem_of_map_mem_of_dist_lt_one hA.closed hgd hg _ (by rw [hgτ]; exact hA.const x)

end FormalSquare

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma constant_on_base (τ :ContractiveHom D (BoundedSeries K)) (h : s.ground ≤ D) (x : s.ground) :
    ∃ c, τ (Subfield.inclusion h x) = C c := by
  let := s.perfect
  refine ⟨constantCoeff (τ (Subfield.inclusion h x)), toPowerSeries_injective ?_⟩
  rw [toPowerSeries_C]
  exact powerSeries_apply_of_perfect p (Subfield.inclusion h) (toPowerSeries.comp τ.toRingHom) x

lemma preservesScales (h : s.ground ≤ D) (β :ContractiveHom (BoundedSeries D) (BoundedSeries K)) : PreservesScales β := by
  intro r hr
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) r hr
  exact ⟨Subfield.inclusion h x, hx, constant_on_base (β.comp C) h x⟩

end OAI.AlgebraicGeometry.Resolution.Arcs.Newton
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.Newton


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.UnipotentDescent
section
/-!
# Unipotent descent along the coordinate filtration

Let `k` be an infinite field of positive characteristic. Suppose `B` is
a subalgebra of a `k`-algebra `R` and every anisotropic
additive presentation over `k` taking a value in `B` has all its inputs
in `B`. If a point over `k` has wound stabilizer, every frame over `R`
carrying the point into `B` already has entries in `B`. This is
`entries_mem_of_woundStabilizer`.

`DescentDiagram.descendsModuloConstants` allows a larger field of
constants `C` and gives descent up to a frame over `C`. The proof fixes
coordinates in order of increasing rank. At each step the displacement
of the next coordinate is an additive character of a retract subgroup
fixing the previous coordinates.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.UnipotentDescent

open OAI.LinearAlgebra OAI.RingTheory.AdditivePolynomial

section Descent

open Unitriangular

universe u

variable {n : ℕ} {ι : Type}
variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
variable {H : RetractSubgroup n k} {U : FrameAction.{u} n ι} {t : Finset ι} {v : ι → k}

/-- Coordinates in `t` being fixed at values `v`. -/
def AgreesOn (t : Finset ι) (v : ι → k) (z : ι → A) : Prop :=
  ∀ i ∈ t, z i = algebraMap k A (v i)

theorem AgreesOn.map {B : Type u} [CommRing B] [Algebra k B]
    {z : ι → A} (hz : AgreesOn t v z) (φ : A →ₐ[k] B) :
    AgreesOn t v (φ ∘ z) :=
  fun i hi => by rw [Function.comp_apply, hz i hi, AlgHom.commutes]

theorem agreesOn_insert [DecidableEq ι] {i} (hi : i ∉ t) (a : k) (z : ι → A) :
    AgreesOn (insert i t) (Function.update v i a) z ↔
      AgreesOn t v z ∧ z i = algebraMap k A a := by
  simp only [AgreesOn, Finset.forall_mem_insert, Function.update_self]
  rw [and_comm]
  congr! 4 with j hj
  rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]

/-- The subgroup preserves the previously fixed coordinates. -/
def FixesCoordinates (H : RetractSubgroup n k) (U : FrameAction.{u} n ι)
    (t : Finset ι) (v : ι → k) : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra k A] {g : Unitriangular n A}, g ∈ H.group A →
    ∀ {z : ι → A}, AgreesOn t v z → AgreesOn t v (U.act g z)

namespace FixesCoordinates

theorem displacement (U : FrameAction.{u} n ι) {z : ι → A} (hz : AgreesOn t v z)
    {i} (hlt : ∀ j, U.rank j < U.rank i → j ∈ t) (g : Unitriangular n A) :
    U.act g z i - z i = U.act g (algebraMap k A ∘ v) i - algebraMap k A (v i) :=
  U.triangular g z _ i (fun j h => hz j (hlt j h))

/-- Displacement gives a character. -/
def displacementCharacter (hf : FixesCoordinates H U t v) {i} (hlt : ∀ j, U.rank j < U.rank i → j ∈ t) :
    Character H where
  val {A} _ _ g := U.act g (algebraMap k A ∘ v) i - algebraMap k A (v i)
  val_mul {A} _ _ {g h} _ hh := by
    rw [U.mul_act, ← displacement U (hf hh (z := algebraMap k A ∘ v)
      (fun _ _ => rfl)) hlt g, sub_add_sub_cancel]
  natural {A B} _ _ _ _ φ g := by
    rw [map_sub, AlgHom.commutes]
    congr 1
    rw [show algebraMap k B ∘ v = φ.toRingHom ∘ (algebraMap k A ∘ v) from
      funext (fun j => (φ.commutes (v j)).symm)]
    exact U.map_act_apply φ.toRingHom g _ i

theorem eq_displacementCharacter (hf : FixesCoordinates H U t v) {z : ι → A} (hz : AgreesOn t v z)
    {i} (hlt : ∀ j, U.rank j < U.rank i → j ∈ t) (g : Unitriangular n A) :
    U.act g z i - z i = (hf.displacementCharacter hlt).val g := displacement U hz hlt g

/-- A retract subgroup fixing every coordinate is trivial by woundedness. -/
theorem eq_one_of_woundStabilizer [Fintype ι] [Infinite k]
    (hf : FixesCoordinates H U Finset.univ v) (hw : U.WoundStabilizer v)
    {g : Unitriangular n A} (hg : g ∈ H.group A) : g = 1 := by
  rw [← H.proj_eq hg, ← ofUpper_upperEquiv g]
  apply ext_lt
  intro i j hij
  rw [one_apply_ne hij.ne]
  refine eq_zero_of_based_paths (k := k) (fun x => H.proj (ofUpper x) i j) ?_ ?_ _
  · intro _ _ _ _ _ _ φ x
    change Unitriangular.map φ.toRingHom (H.proj (ofUpper x)) i j = _
    rw [H.natural, map_ofUpper]; rfl
  · intro x hx
    suffices H.proj (ofUpper x) = 1 by rw [this, one_apply_ne hij.ne]
    apply hw
    · change Unitriangular.map (Polynomial.aeval 0 : Polynomial k →ₐ[k] k).toRingHom _ = _
      rw [H.natural, map_ofUpper, show
        (Polynomial.aeval 0 : Polynomial k →ₐ[k] k).toRingHom ∘ x = 0 from hx, ofUpper_zero, H.proj_one]
    · exact funext fun i => hf (H.proj_mem _) (z := Polynomial.C ∘ v)
        (fun _ _ => rfl) i (Finset.mem_univ i)

end FixesCoordinates

variable {p : ℕ} [Fact p.Prime] [CharP k p]
variable {C R S : Type u} [Field C] [CommRing R] [CommRing S]
variable [Algebra k C] [Algebra k R] [Algebra k S]

/-- Descent data for two maps agreeing on a field of constants. The additive
test requires compatible tuples to descend modulo constants whenever their
anisotropic additive combination does. -/
structure DescentDiagram (p : ℕ) (k C R S : Type u) [Field k] [Fact p.Prime] [CharP k p]
    [Field C] [CommRing R] [CommRing S] [Algebra k C] [Algebra k R] [Algebra k S] where
  constants : C →ₐ[k] R
  source : Subalgebra k R
  mem_base_of_mem_source (x : C) : constants x ∈ source → x ∈ Set.range (algebraMap k C)
  target : Subalgebra k S
  left : R →ₐ[k] S
  right : R →ₐ[k] S
  agree_constants (x : C) : left (constants x) = right (constants x)
  left_mem : ∀ x ∈ source, left x ∈ target
  right_mem : ∀ x ∈ source, right x ∈ target
  additive_test {τ : Type} [Fintype τ] {P : τ → Polynomial k} (hP : AnisotropicPresentation p P)
    (x : τ → R) (a : C) :
    columnMap p hP.additive R x - constants a ∈ source →
    (∀ j, left (x j) - right (x j) ∈ target) →
    ∀ j, ∃ a, x j - constants a ∈ source

namespace DescentDiagram

variable (d : DescentDiagram p k C R S)

/-- The two images of the frame agree up to multiplication by a frame over the target subalgebra. -/
def Compatible (g : Unitriangular n R) : Prop :=
  Unitriangular.map d.left.toRingHom g * (Unitriangular.map d.right.toRingHom g)⁻¹ ∈
    framesOver n d.target.toSubring

/-- The frame is a product of a frame over the source subalgebra and a constant frame. -/
def DescendsModuloConstants (g : Unitriangular n R) : Prop :=
  ∃ a : Unitriangular n C, g * (Unitriangular.map d.constants.toRingHom a)⁻¹ ∈
    framesOver n d.source.toSubring

private theorem compatibleMaps_shift {g : Unitriangular n R} (hg : d.Compatible g)
    {b : Unitriangular n R} (hb : b ∈ framesOver n d.source.toSubring) (a : Unitriangular n C) :
    d.Compatible (b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹) := by
  let T := framesOver n d.target.toSubring
  have hm := (mem_framesOver ..).mp hb
  have h₁ : Unitriangular.map d.left.toRingHom b ∈ T :=
    (mem_framesOver ..).mpr fun i j => d.left_mem _ (hm i j)
  have h₂ : Unitriangular.map d.right.toRingHom b ∈ T :=
    (mem_framesOver ..).mpr fun i j => d.right_mem _ (hm i j)
  have agree_constants : Unitriangular.map d.left.toRingHom (Unitriangular.map d.constants.toRingHom a) =
      Unitriangular.map d.right.toRingHom (Unitriangular.map d.constants.toRingHom a) :=
    Unitriangular.ext fun i j => d.agree_constants (a i j)
  unfold Compatible
  simpa only [map_mul, map_inv, agree_constants, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left] using T.mul_mem (T.mul_mem (T.inv_mem h₁) hg) h₂

private theorem descends_of_shift {b g : Unitriangular n R}
    (hb : b ∈ framesOver n d.source.toSubring) {a : Unitriangular n C}
    (h : d.DescendsModuloConstants (b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹)) :
    d.DescendsModuloConstants g := by
  obtain ⟨a', ha'⟩ := h
  refine ⟨a' * a, ?_⟩
  simpa only [map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
    (framesOver n d.source.toSubring).mul_mem hb ha'

/-- One application of the additive test shifts both sides so the frame
lies in a smaller retract subgroup (killing the character). -/
private theorem cancel {χ : Character H} {τ : Type} [Fintype τ]
    {P : τ → Polynomial k} {hP : AnisotropicPresentation p P} (s : CharacterSplitting χ hP)
    {g : Unitriangular n R} (hg : g ∈ H.group R) (hp : d.Compatible g)
    (z : C) (hz : χ.val g - d.constants z ∈ d.source) :
    ∃ a ∈ H.group C, ∃ b ∈ framesOver n d.source.toSubring,
      b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹ ∈ s.ker.group R := by
  rw [← s.column_coords hg] at hz
  have hdiff (j) : d.left (s.coords g j) - d.right (s.coords g j) ∈ d.target := by
    have h₁ := H.map_mem d.left hg
    have h₂ := H.map_mem d.right hg
    have := s.coords_over d.target hp j
    rw [s.coords_mul h₁ ((H.group S).inv_mem h₂), s.coords_inv h₂,
      ← s.map_coords, ← s.map_coords] at this
    rw [sub_eq_add_neg]
    exact this
  choose x hx using d.additive_test hP _ z hz hdiff
  let y := s.coords g - d.constants ∘ x
  refine ⟨s.slice x, s.slice_mem _, s.slice y, s.slice_over _ _ hx, ?_⟩
  rw [s.map_slice]

  have hx' := s.slice_mem (d.constants ∘ x)
  have hy := s.slice_mem y
  have hx'' := (H.group R).inv_mem hx'
  have hy' := (H.group R).inv_mem hy
  have hg' := (H.group R).mul_mem hy' hg
  refine ⟨(H.group R).mul_mem hg' hx'', ?_⟩
  rw [s.coords_mul hg' hx'', s.coords_mul hy' hg, s.coords_inv hy, s.coords_inv hx',
    s.coords_slice, s.coords_slice]
  change -(_ - _) + _ + _ = _
  rw [neg_sub, sub_add_cancel, add_neg_cancel]

variable [Fintype ι] [Infinite k]

private theorem descendCoordinates {w : ι → C} (hw : U.WoundStabilizer w)
    {g : Unitriangular n R} (hp : d.Compatible g) (hm : ∀ i, U.act g (d.constants ∘ w) i ∈ d.source)
    (hg : g ∈ H.group R) (hf : FixesCoordinates H U t v) (hmatch : AgreesOn t v w) :
    d.DescendsModuloConstants g := by
  classical
  induction t using (@WellFounded.induction (Finset ι) (· > ·) (wellFounded_gt)) generalizing
    v H w g with
  | h t ih =>
    by_cases ht : t = Finset.univ
    · subst t
      have : U.WoundStabilizer ((algebraMap k C) ∘ v) := by
        rwa [show (algebraMap k C) ∘ v = w from
          funext fun i => (hmatch i (Finset.mem_univ i)).symm]
      rw [hf.eq_one_of_woundStabilizer
        (FrameAction.WoundStabilizer.of_map _ (algebraMap k C).injective this) hg]
      exact ⟨1, by simp⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image tᶜ U.rank
      (by simpa [Finset.nonempty_iff_ne_empty] using ht)
    rw [Finset.mem_compl] at hi
    have hlt : ∀ j, U.rank j < U.rank i → j ∈ t :=
      fun j hj => by_contra fun h => hj.not_ge (hmin j (Finset.mem_compl.mpr h))
    let χ := hf.displacementCharacter hlt
    obtain ⟨τ, _, P, hP, ⟨s⟩⟩ := χ.exists_splitting p
    have hz : χ.val g - d.constants (-w i) ∈ d.source := by
      rw [← hf.eq_displacementCharacter (hmatch.map d.constants), Function.comp_apply, map_neg,
        sub_neg_eq_add, sub_add_cancel]
      exact hm i
    obtain ⟨a, ha, b, hb, hg'⟩ := d.cancel s hg hp _ hz
    let g' := b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹
    let w' := U.act a w
    have hm' (j) : U.act g' (d.constants ∘ w') j ∈ d.source := by
      have hact : d.constants ∘ w' =
          U.act (Unitriangular.map d.constants.toRingHom a) (d.constants ∘ w) :=
        U.map_act d.constants.toRingHom a w
      unfold g'
      rw [hact, U.mul_act, U.inv_act_act, U.mul_act]
      exact U.act_mem d.source
        ((mem_framesOver ..).mp ((framesOver n d.source.toSubring).inv_mem hb)) hm j
    have hw' : AgreesOn t v w' := hf ha hmatch
    have hgeq : U.act g' (d.constants ∘ w') i = d.constants (w' i) :=
      sub_eq_zero.mp ((hf.eq_displacementCharacter (hw'.map d.constants) hlt g').trans (s.val_ker hg'))
    obtain ⟨x, hx⟩ := d.mem_base_of_mem_source _ (hgeq ▸ hm' i)
    refine d.descends_of_shift hb (ih (insert i t) (Finset.ssubset_insert hi)
      (hw.act a) (d.compatibleMaps_shift hp hb a) hm' hg' ?_
      ((agreesOn_insert hi x w').mpr ⟨hw', hx.symm⟩))
    intro A _ _ g hg z hz
    rw [agreesOn_insert hi] at hz ⊢
    exact ⟨hf hg.1 hz.1, (sub_eq_zero.mp
      ((hf.eq_displacementCharacter hz.1 hlt g).trans (s.val_ker hg))).trans hz.2⟩

/-- If a compatible frame carries a constant point with wound stabilizer into
the source subalgebra, the frame descends to this subalgebra modulo constants. -/
theorem descendsModuloConstants {w : ι → C} (hw : U.WoundStabilizer w)
    {g : Unitriangular n R} (hp : d.Compatible g) (hm : ∀ i, U.act g (d.constants ∘ w) i ∈ d.source) :
    d.DescendsModuloConstants g :=
  d.descendCoordinates (t := ∅) (v := 0) (H := .full n k) hw hp hm trivial
    (by simp [FixesCoordinates, AgreesOn]) (by simp [AgreesOn])

end DescentDiagram

/-- If the subalgebra is closed under anisotropic additive roots, every frame
carrying the given wound point into the subalgebra has all its entries there. -/
theorem entries_mem_of_woundStabilizer [Fintype ι] [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {w : ι → k} (hw : U.WoundStabilizer w) (B : Subalgebra k R)
    (test : ∀ {τ : Type} [Fintype τ] {P : τ → Polynomial k} (hP : AnisotropicPresentation p P)
      (x : τ → R), columnMap p hP.additive R x ∈ B → ∀ j, x j ∈ B)
    {g : Unitriangular n R} (hm : ∀ i, U.act g (algebraMap k R ∘ w) i ∈ B) :
    ∀ i j, g i j ∈ B := by
  let d : DescentDiagram p k k R R := {
    constants := Algebra.ofId k R
    source := B
    mem_base_of_mem_source := fun x _ => ⟨x, rfl⟩
    target := B
    left := AlgHom.id k R
    right := AlgHom.id k R
    agree_constants := fun _ => rfl
    left_mem := fun _ h => h
    right_mem := fun _ h => h
    additive_test := by
      intro τ _ P hP x a hx _ j
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]

      apply test hP x
      rw [← sub_add_cancel (columnMap p hP.additive R x) (Algebra.ofId k R a)]
      exact B.add_mem hx (B.algebraMap_mem a)
  }
  obtain ⟨a, ha⟩ := d.descendsModuloConstants hw (g := g) (by
    unfold DescentDiagram.Compatible
    dsimp only [d]
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _) hm
  have ha' : Unitriangular.map d.constants.toRingHom a ∈ framesOver n d.source.toSubring :=
    (mem_framesOver ..).mpr (fun i j => B.algebraMap_mem (a i j))
  have := (framesOver n d.source.toSubring).mul_mem ha ha'
  rw [inv_mul_cancel_right] at this
  exact (mem_framesOver ..).mp this

end Descent

section AdditiveRoots

open OAI.Analysis.Nonarchimedean

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

/-- Closure condition on K inside M. For additive polynomials that
have anisotropic principal part in reduction, if the sum belongs
to K modulo the unit ball, so does every input. -/
def ClosedUnderAdditiveRoots (p : ℕ) (K : Subfield M) : Prop :=
  ∀ {τ : Type} [Fintype τ] (d : τ → ℕ) (a : τ → ℕ → UnitBall K),
    (∀ x : τ → ResidueRing K, ∑ i, ResidueRing.mk (a i (d i)) * x i ^ p ^ d i = 0 → x = 0) →
    ∀ z : τ → M, (∃ b ∈ K,
      ‖(∑ i, ∑ j ∈ Finset.range (d i+1), K.subtype (a i j) * z i ^ p ^ j) - b‖ ≤ 1) →
      ∀ i, ∃ b ∈ K, ‖z i - b‖ ≤ 1

end AdditiveRoots

end OAI.AlgebraicGeometry.Resolution.Arcs.UnipotentDescent
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.UnipotentDescent


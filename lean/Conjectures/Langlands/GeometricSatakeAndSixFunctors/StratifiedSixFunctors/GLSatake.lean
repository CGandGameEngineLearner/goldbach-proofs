import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Torus
import Mathlib.Data.Finset.Powerset

/-! Exterior characters in the normalized Satake algebra. A basis element
of the d-th exterior weight space is indexed by a d-subset, so repeated
weights contribute with multiplicity. -/


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory
open scoped Classical MonoidalCategory
open Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open TorusIC

namespace Exterior
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {k : Type} [Field k]

def elementary {R : Type} [CommSemiring R] (x : ι → R) (d : ℕ) : R :=
  ∑ s ∈ Finset.univ.powersetCard d, ∏ i ∈ s, x i

theorem elementary_one (x : ι → k) : elementary x 1 = ∑ i, x i := by
  simp [elementary, Finset.powersetCard_one]

theorem elementary_top (x : ι → k) : elementary x (Fintype.card ι) = ∏ i, x i := by
  rw [elementary, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]

theorem reindex {R : Type} [CommSemiring R] (x : κ → R) (d : ℕ) (σ : ι ≃ κ) :
    elementary (x ∘ σ) d = elementary x d := by
  have h : Finset.univ.map σ.toEmbedding = Finset.univ := by
    ext j
    exact iff_of_true (Finset.mem_map.mpr ⟨σ.symm j, Finset.mem_univ _, σ.apply_symm_apply j⟩)
      (Finset.mem_univ _)
  unfold elementary
  conv_rhs => rw [← h, Finset.powersetCard_map, Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => (Finset.prod_map s σ.toEmbedding x).symm

def space (k : Type) [Field k] (w : ι → Lat n) (d : ℕ) : Space k (Lat n) where
  I := ↥((Finset.univ : Finset ι).powersetCard d)
  V := ModuleCat.of k (↥((Finset.univ : Finset ι).powersetCard d) → k)
  b := Pi.basisFun _ _
  wt s := (0, ∑ i ∈ s.val, w i)

def wedge (k : Type) [Field k] (w : ι → Lat n) (d : ℕ) : Heart k (Lat n) :=
  heart (space k w d) (fun _ => rfl)

/-- Equality of finitely supported tests, prior to evaluation. -/
theorem polynomial (w : ι → Lat n) (d : ℕ) :
    traceFn (wedge k w d) = elementary (fun i => delta k (w i)) d := by
  change (∑ s : ↥((Finset.univ : Finset ι).powersetCard d), delta k (∑ i ∈ s.val, w i)) = _
  rw [Finset.sum_coe_sort _ (fun s : Finset ι => delta k (∑ i ∈ s, w i)), elementary]
  refine Finset.sum_congr rfl fun s hs => ?_
  clear hs
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, delta_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, delta_add, ih]

theorem wedge_read (w : ι → Lat n) (d : ℕ) (z : Tor n k) :
    eval z (traceFn (wedge k w d)) = elementary (fun i => monomial (w i) z) d := by
  rw [polynomial, elementary, elementary, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (pairing k n).integral z (w i)

theorem character (w : ι → Lat n) (d : ℕ) (z : Tor n k) :
    ((pairing k n).onHeart.obj (wedge k w d)).character z =
      elementary (fun i => monomial (w i) z) d := by
  rw [← Pairing.read]
  exact wedge_read w d z

end Exterior

namespace GeneralLinear
open Exterior
variable {k : Type} [Field k] {n : ℕ}

/-- Normalized exterior test for the dual standard representation of GLₙ. -/
def test (k : Type) [Field k] (n d : ℕ) : Hecke k (Lat n) :=
  traceFn (wedge k e d)

theorem wedge_read (d : ℕ) (z : Tor n k) :
    eval z (test k n d) = elementary (fun i => (z i : k)) d := by
  simp only [test, Exterior.wedge_read, coordinate]

theorem stable (σ : Equiv.Perm (Fin n)) (d : ℕ) (z : Tor n k) :
    eval (z ∘ σ) (test k n d) = eval z (test k n d) := by
  rw [wedge_read, wedge_read]
  exact reindex (fun i => (z i : k)) d σ

theorem convolution (d j : ℕ) (z : Tor n k) :
    eval z (test k n d * test k n j) =
      elementary (fun i => (z i : k)) d * elementary (fun i => (z i : k)) j := by
  rw [map_mul, wedge_read, wedge_read]

theorem fusion (d j : ℕ) (z : Tor n k) :
    traceFn (wedge k e d ⊗ wedge k e j : Heart k (Lat n)) = test k n d * test k n j ∧
    ((pairing k n).onHeart.obj (wedge k e d ⊗ wedge k e j)).character z =
      elementary (fun i => (z i : k)) d * elementary (fun i => (z i : k)) j := by
  refine ⟨trace_conv _ _, ?_⟩
  rw [← Pairing.read, trace_conv]
  exact convolution d j z

/-- Conversion to the unnormalized minuscule test, given a square root of q. -/
def scaled (root : k) (n d : ℕ) := root ^ (d * (n-d)) • test k n d

theorem compare (root : k) (d : ℕ) (z : Tor n k) :
    (-1 : k)^d * eval z (scaled root n d) =
      ((-1 : k)^d * root ^ (d*n - d*d)) * elementary (fun i => (z i : k)) d := by
  rw [scaled, map_smul, smul_eq_mul, wedge_read, mul_assoc, Nat.mul_sub]

end GeneralLinear
end LFInfra.StratifiedSixFunctors
end

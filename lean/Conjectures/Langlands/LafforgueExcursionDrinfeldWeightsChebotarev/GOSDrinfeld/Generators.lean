
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Synchronization
import Mathlib.GroupTheory.OrderOfElement

/-! # From individual Frobenius operators to all Weil relations -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Finset
variable {ι : Type*}

/-- Endomorphisms are automatically invertible when they commute and their
product is the given base automorphism. -/
theorem partial_units {M : Type*} [Monoid M] [Fintype ι] (φ : ι → M)
    (comm : Pairwise fun i j => Commute (φ i) (φ j))
    (unit : IsUnit (univ.noncommProd φ (fun _ _ _ _ hij => comm hij))) (i : ι) :
    IsUnit (φ i) := by
  have hc : (↑(univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute φ) :=
    fun _ _ _ _ h => comm h
  rw [← univ.noncommProd_erase_mul (mem_univ i) φ hc] at unit
  exact ((noncommProd_commute _ _ _ _ (fun j hj =>
    comm (mem_erase.mp hj).1.symm)).symm.isUnit_mul_iff.mp unit).2

namespace Weil
variable {W M : Type*} [Group W] [Group M] (D : Weil W)

theorem turn_mul (a b : Degrees) (x : D.deg.ker) :
    D.turn (a*b) x = D.turn a (D.turn b x) := by
  exact Subtype.ext (by simp [turn, mul_assoc])

theorem turn_one (x : D.deg.ker) : D.turn 1 x = x :=
  Subtype.ext (by simp [turn])

def Covariant (f : D.deg.ker →* M) (φ : M) (z : Degrees) : Prop :=
  ∀ x, φ ^ z.toAdd * f x = f (D.turn z x) * φ ^ z.toAdd

theorem covariance_mul {f : D.deg.ker →* M} {φ : M} {z t : Degrees}
    (h : D.Covariant f φ z) (l : D.Covariant f φ t) :
    D.Covariant f φ (z*t) := by
  intro x
  change φ^(z.toAdd + t.toAdd) * _ = _ * φ^(z.toAdd + t.toAdd)
  rw [zpow_add, mul_assoc, l, ← mul_assoc, h, D.turn_mul, mul_assoc]

def fromGenerator (f : D.deg.ker →* M) (φ : M)
    (hf : ∀ x, φ * f x = f (D.turn step x) * φ) : D.Datum M where
  geom := f
  phase := zpowersHom M φ
  covariance z := by
    have h₀ : D.Covariant f φ 1 := by intro x; simp [turn_one]
    have h₁ : D.Covariant f φ step := by intro x; simpa [step] using hf x
    have h₂ : D.Covariant f φ step⁻¹ := by
      intro x
      have h := hf (D.turn step⁻¹ x)
      rw [← D.turn_mul, mul_inv_cancel, D.turn_one] at h
      change φ^(-1 : ℤ) * _ = _ * φ^(-1 : ℤ)
      rw [zpow_neg_one]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc, mul_inv_cancel, mul_one]
    have hp (a : Degrees) (ha : D.Covariant f φ a) (n : ℕ) : D.Covariant f φ (a^n) := by
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ]; exact D.covariance_mul ih ha
    change D.Covariant f φ z
    have he : z = step ^ z.toAdd := by
      apply Multiplicative.toAdd.injective
      simp [step]
    rw [he]
    cases z.toAdd with
    | ofNat n => exact hp _ h₁ n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hp _ h₂ _

end Weil

variable {M : Type*} [Group M] {U : ι → Type*} [∀ i, Group (U i)]

def fromOperators (D : ∀ i, Weil (U i)) (geom : ∀ i, (D i).deg.ker →* M)
    (φ : ι → M) (cov : ∀ i x, φ i * geom i x = geom i ((D i).turn step x) * φ i)
    (gg : Pairwise fun i j => ∀ x y, Commute (geom i x) (geom j y))
    (fg : Pairwise fun i j => ∀ y, Commute (φ i) (geom j y))
    (ff : Pairwise fun i j => Commute (φ i) (φ j))
    (hgeom : ∀ i, (Set.range (geom i)).Finite) (ht : ∀ i, IsOfFinOrder (φ i)) :
    Legs D M where
  data i := (D i).fromGenerator (geom i) (φ i) (cov i)
  independent := by
    intro i j h x y
    change Commute (geom i ((D i).inertia x) * φ i ^ ((D i).deg x).toAdd)
      (geom j ((D j).inertia y) * φ j ^ ((D j).deg y).toAdd)
    exact ((gg h _ _).mul_right ((fg h.symm _).symm.zpow_right _)).mul_left
      (((fg h _).mul_right ((ff h).zpow_right _)).zpow_left _)
  finiteGeom := hgeom
  finitePhase i := by
    have h : Finite (Subgroup.zpowers (φ i)) :=
      Finite.of_equiv _ (finEquivZPowers (ht i))
    refine (Set.finite_coe_iff.mp h).subset ?_
    rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_zpowers_iff.mpr ⟨z.toAdd, rfl⟩

end LanglandsGaloisGeo.GOSDrinfeld

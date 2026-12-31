
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Principal
import Mathlib.Data.Fintype.BigOperators


/-! # Hermite and Cartan partitions of one determinant shell -/
noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.GJ

variable {n : ℕ}

def digits (m : Fin n → ℕ) : ℕ := ∑ i, (n - 1 - i.val) * m i

abbrev Hermite (n q d : ℕ) :=
  (m : ↥(compositions n d)) × Fin (q ^ digits m.val)

def partitions (n d : ℕ) : Finset (Fin n → ℕ) := by
  classical
  exact (compositions n d).filter Antitone

abbrev Cartan (n q : ℕ) := ∀ d, Hermite n q d → ↥(partitions n d)

variable {q : ℕ} (c : Cartan n q)

def orbit (d : ℕ) (l : Fin n → ℕ) : Finset (Hermite n q d) :=
  univ.filter fun x => (c d x).val = l

/-- b is the positive square root of q. The first quotient is the half modulus. -/
def flatSection (q : ℕ) (b : ℂ) (z : Fin n → ℂ) (d : ℕ) (x : Hermite n q d) : ℂ :=
  (b ^ (n - 1)) ^ d / (q : ℂ) ^ digits x.1.val * monomial z x.1.val

def spherical (b : ℂ) (z : Fin n → ℂ) (d : ℕ) (l : Fin n → ℕ) : ℂ :=
  (∑ x ∈ orbit c d l, flatSection q b z d x) / (orbit c d l).card

def cartanMass (b : ℂ) (z : Fin n → ℂ) (d : ℕ) : ℂ :=
  ∑ l ∈ partitions n d, (orbit c d l).card * spherical c b z d l

theorem orbit_sum (b : ℂ) (z : Fin n → ℂ) (d : ℕ) :
    cartanMass c b z d = ∑ x : Hermite n q d, flatSection q b z d x := by
  classical
  unfold cartanMass
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := partitions n d)
    (g := fun x => (c d x).val) (fun x _ => (c d x).property) (flatSection q b z d)]
  apply sum_congr rfl
  intro l _
  change (orbit c d l).card * spherical c b z d l = ∑ x ∈ orbit c d l, _
  rw [spherical]
  by_cases h : orbit c d l = ∅
  · simp [h]
  · have h' : ((orbit c d l).card : ℂ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    field_simp

theorem hermite_sum (hq : q ≠ 0) (b : ℂ) (z : Fin n → ℂ) (d : ℕ) :
    cartanMass c b z d = (b ^ (n - 1)) ^ d * homogeneous z d := by
  classical
  rw [orbit_sum, Fintype.sum_sigma, homogeneous, mul_sum, ← sum_attach (compositions n d), attach_eq_univ]
  apply sum_congr rfl
  intro m _
  simp only [flatSection, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  field_simp

theorem cartan_series (hq : q ≠ 0) {b : ℂ} (hb : b ≠ 0)
    (z : Fin n → ℂ) (u : ℂ) (hu : ∀ i, ‖z i * u‖ < 1) :
    HasSum (fun d => cartanMass c b z d * ((b ^ (n - 1))⁻¹ * u) ^ d)
      (principal z u) := by
  refine (graded z u hu).congr_fun fun d => ?_
  rw [hermite_sum c hq, mul_pow, inv_pow]
  field_simp

theorem spherical_one (b : ℂ) (z : Fin n → ℂ) :
    spherical c b z 0 0 = 1 := by
  classical
  have hz : compositions n 0 = {0} := by simp [compositions]
  have hc : ∀ x : Hermite n q 0, (c 0 x).val = 0 := by
    intro x
    have h := (mem_filter.mp (c 0 x).property).1
    simpa [hz] using h
  have hu : ∀ x : Hermite n q 0, x.1.val = 0 := by
    intro x
    simpa [hz] using x.1.property
  have hone : ∀ x : Hermite n q 0, flatSection q b z 0 x = 1 := by
    intro x
    simp [flatSection, hu x, digits, monomial]
  let a : ↥(compositions n 0) := ⟨0, by simp [hz]⟩
  have : Nonempty (Hermite n q 0) := ⟨⟨a, ⟨0, by simp [a, digits]⟩⟩⟩
  have hne : (Fintype.card (Hermite n q 0) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hu' : orbit c 0 0 = univ := by simp [orbit, hc]
  simp only [spherical, hu', hone, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hne]

end LanglandsAutomorphic.GodementJacquetCS.GJ

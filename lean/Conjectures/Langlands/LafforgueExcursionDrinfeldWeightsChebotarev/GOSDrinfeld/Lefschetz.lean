
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Conductor

/-! # From intersection multiplicities to conductors

At a geometric point with stabilizer I the translates of a given inertia element
are indexed by G, with weight 1/|I|. Off the identity the local Lefschetz
multiplicity counts all layers. Removing the boundary deletes the zeroth one.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Finset Representation Module
variable {G k S : Type*} [Group G] [Fintype G] [Field k]

def pair (χ L : G → k) := (Nat.card G : k)⁻¹ * ∑ g, χ g * L g
def mean (L : G → k) := (Nat.card G : k)⁻¹ * ∑ g, L g

def pointMass (x g : G) : k := if g = x then 1 else 0

def translates (H : Subgroup G) (g : G) : k :=
  ∑ a : G, ∑ h ∈ members H, pointMass (a * h * a⁻¹) g

omit [Group G] in
theorem mass_pair (φ : G → k) (x : G) : ∑ g, φ g * pointMass x g = φ x := by
  simp [pointMass]

omit [Group G] in
theorem sum_swap {I : Type*} (s : Finset I) (φ : G → k) (f : I → G → k) :
    (∑ g, φ g * ∑ i ∈ s, f i g) = ∑ i ∈ s, ∑ g, φ g * f i g := by
  simp only [mul_sum]
  rw [sum_comm]

theorem translates_sum (H : Subgroup G) (χ : G → k)
    (hc : ∀ g a, χ (a * g * a⁻¹) = χ g) :
    ∑ g, (χ 1 - χ g) * translates H g = (Nat.card G : k) * defect H χ := by
  unfold translates
  rw [sum_swap univ _ (fun a g => ∑ h ∈ members H, pointMass (a * h * a⁻¹) g)]
  simp_rw [sum_swap (members H) _ (fun h g => pointMass (_ * h * _⁻¹) g)]
  simp only [mass_pair, hc, sum_const, card_univ, nsmul_eq_mul, defect, Nat.card_eq_fintype_card]

/-- One tower for each closed boundary point, including unramified punctures. -/
structure Boundary (G S : Type*) [Group G] where
  localGroup : S → Tower G
  degree : S → ℕ
  positive : ∀ v, 0 < degree v

namespace Boundary
variable [Fintype S] (B : Boundary G S)

def fixed (s : S → Finset ℕ) (g : G) : k :=
  ∑ v, (B.degree v : k) * ((∑ i ∈ s v, translates ((B.localGroup v).level i) g) /
    (B.localGroup v).e)

def expense (s : S → Finset ℕ) (χ : G → k) :=
  ∑ v, (B.degree v : k) * (B.localGroup v).charge (s v) χ

def allLevels (v : S) := (B.localGroup v).layers
def higher (v : S) := (B.localGroup v).wild
def punctures (g : G) : k := B.fixed (fun _ => {0}) g

theorem remove_boundary (g : G) :
    B.fixed B.allLevels g - B.punctures g = (B.fixed B.higher g : k) := by
  simp only [punctures, fixed, allLevels, higher, sum_singleton, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [(B.localGroup v).split, add_div, mul_add, add_sub_cancel_left]

theorem fixed_sum (s : S → Finset ℕ) (χ : G → k)
    (hc : ∀ g a, χ (a * g * a⁻¹) = χ g) :
    ∑ g, (χ 1 - χ g) * B.fixed s g = (Nat.card G : k) * B.expense s χ := by
  unfold fixed expense
  rw [sum_swap univ _ (fun v g => (B.degree v : k) *
    ((∑ i ∈ s v, translates ((B.localGroup v).level i) g) / (B.localGroup v).e)), mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [mul_left_comm (χ 1 - χ _ ) (B.degree v : k), div_eq_mul_inv, ← mul_sum]
  simp only [← mul_assoc (χ 1 - χ _), ← sum_mul]
  rw [sum_swap (s v) _ (fun i g => translates ((B.localGroup v).level i) g)]
  simp only [translates_sum _ _ hc, ← mul_sum, Tower.charge]
  ring

variable [CharZero k]

/-- Only the nonidentity traces are needed. The invariant part fixes the
identity term, so the genus formula need not be supplied as an input. -/
theorem trace_defect (s : S → Finset ℕ) (L χ : G → k)
    (lef : ∀ g, g ≠ 1 → L g = B.fixed s g)
    (hc : ∀ g a, χ (a * g * a⁻¹) = χ g) :
    pair χ L = χ 1 * mean L - B.expense s χ := by
  have h : ∑ g, (χ 1 - χ g) * L g = (Nat.card G : k) * B.expense s χ := by
    rw [← B.fixed_sum s χ hc]
    refine sum_congr rfl fun g _ => ?_
    by_cases e : g = 1
    · simp [e]
    rw [lef g e]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at h
  have hn : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [pair, mean, mul_left_comm, ← inv_mul_cancel_left₀ hn (B.expense s χ),
    ← h, ← mul_sub, sub_sub_cancel]

theorem punctures_mean : mean (B.punctures : G → k) = ∑ v, (B.degree v : k) := by
  have hn : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold mean punctures fixed
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [sum_singleton, div_eq_mul_inv, ← mul_sum, ← sum_mul]
  have he (H : Subgroup G) : (∑ g, translates H g : k) = (Nat.card G : k) * Nat.card H := by
    unfold translates
    rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := members H)]
    simp [pointMass, mul_comm]
  rw [he, ← Tower.e]
  have hz : ((B.localGroup v).e : k) ≠ 0 := (B.localGroup v).e_ne
  field_simp

end Boundary
end LanglandsGaloisGeo.GOSDrinfeld


import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Euler

/-! # The fixed point input in local coordinates

The length of the intersection with the diagonal at a nonidentity
stabilizer is measured on a uniformizer. We count geometric points
by translates and only then pass to the lower groups.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Finset Representation Module
variable {G k S : Type*} [Group G] [Fintype G] [Field k]

namespace Tower
variable (T : Tower G)

def contacts (d : G → ℕ) (g : G) : k :=
  ∑ a : G, ∑ h ∈ T.nonid 0, (d h : k) * pointMass (a * h * a⁻¹) g

theorem contacts_eq (d : G → ℕ)
    (lower : ∀ h ∈ T.nonid 0, ∀ i, h ∈ T.level i ↔ i < d h)
    (g : G) (hg : g ≠ 1) :
    T.contacts d g = ∑ i ∈ T.layers, (translates (T.level i) g : k) := by
  unfold contacts translates
  rw [sum_comm (s := T.layers)]
  refine sum_congr rfl fun a _ => ?_
  have he := T.depth_sum d lower (fun h => (pointMass (a*h*a⁻¹) g : k))
  simp only [nsmul_eq_mul] at he
  rw [he]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← sum_erase_add _ _ (mem_members.mpr (T.level i).one_mem)]
  simp [nonid, pointMass, hg]

end Tower

namespace Boundary
variable [Fintype S] (B : Boundary G S) [CharZero k]
  {E O : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup O] [Module k O] [FiniteDimensional k O]
  {P : Representation k G E} {Q : Representation k G O} {gX gY : ℕ}

def lengths (d : S → G → ℕ) (g : G) : k :=
  ∑ v, (B.degree v : k) * ((B.localGroup v).contacts (d v) g / (B.localGroup v).e)

omit [CharZero k] [FiniteDimensional k E] [FiniteDimensional k O] in
theorem from_intersections (d : S → G → ℕ)
    (lower : ∀ v, ∀ h ∈ (B.localGroup v).nonid 0, ∀ i,
      h ∈ (B.localGroup v).level i ↔ i < d v h)
    (top : (finrank k E : k) - finrank k O = 2 - 2 * (gY : k))
    (quotient : euler P Q = 2 - 2 * (gX : k))
    (fixedPoints : ∀ g, g ≠ 1 → alt P Q g = B.lengths d g) :
    B.CompactTrace P Q gX gY := by
  refine ⟨top, quotient, fun g hg => ?_⟩
  rw [fixedPoints g hg, lengths, fixed]
  refine sum_congr rfl fun v _ => ?_
  rw [Tower.contacts_eq _ _ (lower v) g hg]
  rfl

variable {B}

/-- Integral version. The fibre over v has r(v) closed points, each with
residue extension of degree f(v). -/
theorem CompactTrace.integral_genus (h : B.CompactTrace P Q gX gY)
    (r f : S → ℕ) (fibres : ∀ v, r v * f v * (B.localGroup v).e = Nat.card G) :
    2 * (gY : ℤ) - 2 = (Nat.card G : ℤ) * (2 * (gX : ℤ) - 2) +
      ∑ v, (B.degree v : ℤ) * (r v * (f v : ℤ) * (B.localGroup v).different) := by
  have eq := h.wild_genus
  have hf (v : S) : (Nat.card G : k) / (B.localGroup v).e = r v * (f v : k) := by
    rw [div_eq_iff (B.localGroup v).e_ne]
    exact_mod_cast (fibres v).symm
  simp_rw [hf] at eq
  apply (Int.cast_injective (α := k))
  push_cast
  exact eq

/-- The tame summand counts the lost geometric boundary points.
This formula remains valid at unramified punctures. -/
theorem CompactTrace.open_genus (h : B.CompactTrace P Q gX gY) :
    (2 - 2 * (gY : k)) - ∑ v, B.degree v * ((Nat.card G : k) / (B.localGroup v).e) =
    (Nat.card G : k) * B.openEuler gX -
      ∑ v, B.degree v * ((Nat.card G : k) / (B.localGroup v).e *
        ∑ i ∈ (B.localGroup v).wild, (↑(Nat.card ((B.localGroup v).level i) - 1) : k)) := by
  have corr (T : Tower G) :
      (Nat.card G : k) / T.e * T.different + (Nat.card G : k) / T.e =
      (Nat.card G : k) + (Nat.card G : k) / T.e *
        ∑ i ∈ T.wild, (↑(Nat.card (T.level i) - 1) : k) := by
    rw [T.tame_wild, Nat.cast_add, Nat.cast_sum, Nat.cast_sub T.e_pos, Nat.cast_one]
    have hz : (T.e : k) ≠ 0 := T.e_ne
    field_simp
    ring
  rw [← neg_sub (2 * (gY : k)), h.wild_genus, openEuler, mul_sub _ (2 - _), mul_sum]
  have combine : ∀ A B C : k, -(A + B) - C = -A - (B + C) := by intros; ring
  rw [combine, ← sum_add_distrib]
  simp_rw [← mul_add, corr, mul_add (↑(B.degree _) : k), sum_add_distrib]
  simp_rw [mul_comm (↑(B.degree _) : k) (↑(Nat.card G) : k)]
  ring

end Boundary
end LanglandsGaloisGeo.GOSDrinfeld

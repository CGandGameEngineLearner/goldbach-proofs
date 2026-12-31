
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Lefschetz

/-! # Cohomological descent, GOS and Riemann–Hurwitz

The alternating trace is represented by actual even and odd representations.
For a compactification we require the dimensions at the identity, the dimensions
of the invariant part and the off-identity local intersection formula.
The localization sequence enters only by additivity of characters.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Finset Representation Module
variable {G k S V E O : Type*} [Group G] [Fintype G] [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup O] [Module k O] [FiniteDimensional k O]

def alt (P : Representation k G E) (Q : Representation k G O) (g : G) :=
  P.character g - Q.character g

def euler (P : Representation k G E) (Q : Representation k G O) :=
  (finrank k (invariants P) : k) - finrank k (invariants Q)

def twistEuler (ρ : Representation k G V) (P : Representation k G E) (Q : Representation k G O) :=
  euler (tprod ρ P) (tprod ρ Q)

theorem invariant_euler (P : Representation k G E) (Q : Representation k G O) :
    euler P Q = mean (alt P Q) := by
  rw [euler, ← average P, ← average Q, ← mul_sub, ← sum_sub_distrib]
  rfl

theorem equivariant_pushforward (ρ : Representation k G V)
    (P : Representation k G E) (Q : Representation k G O) :
    twistEuler ρ P Q = pair ρ.character (alt P Q) := by
  simp only [twistEuler, invariant_euler, mean, alt, char_tensor, Pi.mul_apply, pair, mul_sub]

theorem regular_pair (L : G → k) : pair (regular k G).character L = L 1 := by
  have hn : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [pair, Fintype.sum_eq_single 1, regular_value, ite_eq_left_iff.mpr (by simp)]
  · exact inv_mul_cancel_left₀ hn _
  · intro g hg
    simp [regular_value, hg]

namespace Boundary
variable [Fintype S] (B : Boundary G S)

def openEuler (gX : ℕ) : k := 2 - 2 * (gX : k) - ∑ v, (B.degree v : k)

structure CompactTrace (P : Representation k G E) (Q : Representation k G O)
    (gX gY : ℕ) : Prop where
  betti : (finrank k E : k) - finrank k O = 2 - 2 * (gY : k)
  quotient : euler P Q = 2 - 2 * (gX : k)
  lefschetz : ∀ g, g ≠ 1 → alt P Q g = B.fixed B.allLevels g

variable {B} {P : Representation k G E} {Q : Representation k G O} {gX gY : ℕ}

theorem CompactTrace.gos_compact (h : B.CompactTrace P Q gX gY)
    (ρ : Representation k G V) :
    twistEuler ρ P Q = (finrank k V : k) * (2 - 2 * (gX : k)) -
      ∑ v, (B.degree v : k) * (B.localGroup v).artin ρ.character := by
  rw [equivariant_pushforward, B.trace_defect _ _ _ h.lefschetz ρ.char_conj, char_one,
    ← invariant_euler, h.quotient]
  rfl

theorem CompactTrace.gos_open {E' O' : Type*}
    [AddCommGroup E'] [Module k E'] [FiniteDimensional k E']
    [AddCommGroup O'] [Module k O'] [FiniteDimensional k O']
    (h : B.CompactTrace P Q gX gY) (ρ : Representation k G V)
    (Pc : Representation k G E') (Qc : Representation k G O')
    (localization : ∀ g, alt Pc Qc g = alt P Q g - B.punctures g) :
    twistEuler ρ Pc Qc = (finrank k V : k) * B.openEuler gX -
      ∑ v, (B.degree v : k) * (B.localGroup v).swan ρ.character := by
  have ho : ∀ g, g ≠ 1 → alt Pc Qc g = B.fixed B.higher g := by
    intro g hg
    rw [localization, h.lefschetz g hg, B.remove_boundary]
  have he : mean (alt Pc Qc) = B.openEuler gX := by
    simp only [mean, localization, sum_sub_distrib, mul_sub]
    change mean (alt P Q) - mean B.punctures = _
    rw [← invariant_euler, h.quotient, B.punctures_mean, openEuler]
  rw [equivariant_pushforward, B.trace_defect _ _ _ ho ρ.char_conj, char_one, he]
  rfl

theorem CompactTrace.riemann_hurwitz_artin (h : B.CompactTrace P Q gX gY) :
    2 * (gY : k) - 2 = (Nat.card G : k) * (2 * (gX : k) - 2) +
      ∑ v, (B.degree v : k) * (B.localGroup v).artin (regular k G).character := by
  have eq := h.gos_compact (regular k G)
  rw [equivariant_pushforward, regular_pair, alt, char_one, char_one, h.betti,
    finrank_pi, Fintype.card_eq_nat_card] at eq
  rw [← neg_sub, eq]
  ring

theorem CompactTrace.wild_genus (h : B.CompactTrace P Q gX gY) :
    2 * (gY : k) - 2 = (Nat.card G : k) * (2 * (gX : k) - 2) +
      ∑ v, (B.degree v : k) * ((Nat.card G : k) / (B.localGroup v).e *
        (B.localGroup v).different) := by
  simpa only [regular_artin] using h.riemann_hurwitz_artin

theorem CompactTrace.wild_genus_closed_points (h : B.CompactTrace P Q gX gY)
    (f : S → ℕ) (hf : ∀ v, 0 < f v) :
    2 * (gY : k) - 2 = (Nat.card G : k) * (2 * (gX : k) - 2) +
      ∑ v, (Nat.card G : k) / ((B.localGroup v).e * (f v : k)) * f v *
        (∑ i ∈ (B.localGroup v).layers, (↑(Nat.card ((B.localGroup v).level i) - 1) : k)) *
        B.degree v := by
  rw [h.wild_genus]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hn : (f v : k) ≠ 0 := by exact_mod_cast (hf v).ne'
  rw [Tower.different, Nat.cast_sum, ← div_div, div_mul_cancel₀ _ hn, mul_comm]

end Boundary
end LanglandsGaloisGeo.GOSDrinfeld

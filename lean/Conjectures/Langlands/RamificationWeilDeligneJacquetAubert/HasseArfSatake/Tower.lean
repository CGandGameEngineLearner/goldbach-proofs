
import Mathlib.Tactic.LinearCombination
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Induced
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Reciprocity



noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

namespace Filtration
variable {G : Type*} [Group G] [Finite G] (F : Filtration G) (H : Subgroup G)

/-- Difference of the two Hilbert different sums for L/K and L/Lᴴ.
It is computed over the same lower indices even if the upper clocks differ. -/
def gap (i : ℕ) : ℕ := Nat.card (F.lower i) - Nat.card ((F.restrictTo H).lower i)

def differentGap : ℕ := ∑ i ∈ Finset.range (F.stop + 1), F.gap H i

/-- f and d belong to Lᴴ/K. The two numerical hypotheses are the
ramification-degree identity and Hilbert's different formula with
transitivity of the different. They involve no character. -/
structure Tower where
  normal : ∀ i, (F.lower i).Normal
  f : ℕ
  d : ℕ
  residue : H.index * Nat.card ((F.restrictTo H).lower 0) = f * Nat.card (F.lower 0)
  discriminant : H.index * F.differentGap H = d * Nat.card (F.lower 0)

theorem card_restrict (i : ℕ) :
    Nat.card ((F.restrictTo H).lower i) ≤ Nat.card (F.lower i) := by
  let e : (F.restrictTo H).lower i → F.lower i := fun g => ⟨g.val.val,g.property⟩
  exact Nat.card_le_card_of_injective e fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : F.lower i => x.val) h))

def correction (i : ℕ) : ℂ :=
  H.index * (F.gap H i : ℂ) / Nat.card (F.lower 0)

namespace Tower
variable {F H} (T : F.Tower H)

theorem layer_induction (f : H → ℂ) (i : ℕ) :
    F.layer (induced H f) i = F.correction H i * f 1 +
      T.f * (F.restrictTo H).layer f i := by
  have := T.normal i
  have he : (H.index : ℂ) * Nat.card ((F.restrictTo H).lower 0) =
      T.f * (Nat.card (F.lower 0) : ℂ) := by exact_mod_cast T.residue
  rw [layer, layer, induced_one, mass_induced, correction, gap,
    Nat.cast_sub (F.card_restrict H i)]
  change (_ - H.index * mass ((F.restrictTo H).lower i) f) / _ = _
  have ha := F.inertia_ne
  have hb := (F.restrictTo H).inertia_ne
  field_simp
  linear_combination (Nat.card ((F.restrictTo H).lower i) * f 1 -
    mass ((F.restrictTo H).lower i) f) * he

theorem correction_zero :
    F.correction H 0 = (H.index : ℂ) - T.f := by
  have he : (H.index : ℂ) * Nat.card ((F.restrictTo H).lower 0) =
      T.f * (Nat.card (F.lower 0) : ℂ) := by exact_mod_cast T.residue
  rw [correction, gap, Nat.cast_sub (F.card_restrict H 0), div_eq_iff F.inertia_ne]
  linear_combination -he

theorem correction_sum :
    ∑ i ∈ Finset.range (F.stop+1), F.correction H i = (T.d : ℂ) := by
  unfold correction
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Finset.mul_sum, div_eq_iff F.inertia_ne]
  have hd := T.discriminant
  unfold differentGap at hd
  exact_mod_cast hd

/-- Exact Swan induction, including the negative tame correction. -/
theorem swan_induction (f : H → ℂ) :
    F.Sw (induced H f) = (T.d - (H.index : ℂ) + T.f) * f 1 +
      T.f * (F.restrictTo H).Sw f := by
  have hs := T.correction_sum
  rw [Finset.sum_range_succ', T.correction_zero] at hs
  have he : ∑ i ∈ Finset.range F.stop, F.correction H (i+1) =
      T.d - (H.index : ℂ) + T.f := by
    linear_combination hs
  unfold Sw
  simp_rw [T.layer_induction]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, he]
  rfl

theorem artin_induction (f : H → ℂ) :
    F.Art (induced H f) = T.d * f 1 + T.f * (F.restrictTo H).Art f := by
  rw [Art, Art, T.swan_induction, T.layer_induction, T.correction_zero]
  ring

end Tower

end Filtration
end LanglandsGaloisGeo.HasseArfSatake

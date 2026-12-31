
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Different
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Character defects and the regular representation -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Finset Representation Module
variable {G k V : Type*} [Group G] [Fintype G] [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def defect (H : Subgroup G) (χ : G → k) := ∑ h ∈ members H, (χ 1 - χ h)

def fixedRank (H : Subgroup G) (ρ : Representation k G V) :=
  finrank k (invariants (show Representation k H V from ρ.comp H.subtype))

theorem average (ρ : Representation k G V) :
    (Nat.card G : k)⁻¹ * ∑ g, ρ.character g = finrank k (invariants ρ) := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  exact ρ.card_inv_mul_sum_char_eq_finrank

theorem defect_invariants (H : Subgroup G) (ρ : Representation k G V) :
    defect H ρ.character = (Nat.card H : k) * ((finrank k V : k) - fixedRank H ρ) := by
  let τ : Representation k H V := ρ.comp H.subtype
  have hc : (Nat.card H : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have he : ∑ h ∈ members H, ρ.character h = ∑ h, τ.character h :=
    sum_subtype _ (fun _ => mem_members) _
  rw [defect, sum_sub_distrib, sum_const, card_members, nsmul_eq_mul, char_one, he]
  change _ = _ * (_ - (finrank k (invariants τ) : k))
  rw [← average τ, mul_sub, mul_inv_cancel_left₀ hc]

namespace Tower
variable (T : Tower G)

def charge (s : Finset ℕ) (χ : G → k) : k :=
  (∑ i ∈ s, defect (T.level i) χ) / T.e

def artin (χ : G → k) := T.charge T.layers χ
def swan (χ : G → k) := T.charge T.wild χ

theorem e_ne : (T.e : k) ≠ 0 := by exact_mod_cast T.e_pos.ne'

theorem charge_invariants (s : Finset ℕ) (ρ : Representation k G V) :
    T.charge s ρ.character = ∑ i ∈ s, ((Nat.card (T.level i) : k) / T.e) *
      ((finrank k V : k) - fixedRank (T.level i) ρ) := by
  simp only [charge, defect_invariants, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

theorem artin_swan (ρ : Representation k G V) :
    T.artin ρ.character = ((finrank k V : k) - fixedRank (T.level 0) ρ) +
      T.swan ρ.character := by
  rw [artin, swan, charge, T.split, add_div, defect_invariants, charge]
  change (T.e : k) * _ / T.e + _ = _
  rw [mul_div_cancel_left₀ _ T.e_ne]

end Tower

/-- Translation on the delta basis, over any coefficient field. -/
def regular (k G : Type*) [Field k] [Group G] : Representation k G (G → k) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_assoc]

omit [CharZero k] in
theorem regular_value (g : G) : (regular k G).character g =
    if g = 1 then (Nat.card G : k) else 0 := by
  by_cases h : g = 1
  · simp [h]
  rw [ite_eq_right h, character, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k G),
    Matrix.trace]
  refine sum_eq_zero fun i _ => ?_
  have hi : g⁻¹ * i ≠ i := fun he => h (inv_eq_one.mp (mul_right_cancel (he.trans (one_mul i).symm)))
  simp [Matrix.diag_apply, regular, hi]

omit [CharZero k] in
theorem regular_defect (H : Subgroup G) :
    defect H (regular k G).character = (Nat.card G : k) * ↑(Nat.card H - 1) := by
  rw [defect, ← sum_erase_add _ _ (mem_members.mpr (H.one_mem))]
  simp only [sub_self, add_zero]
  have he := card_erase_of_mem (mem_members.mpr H.one_mem)
  rw [← card_members H, ← he, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun g hg => ?_
  simp [regular_value, (mem_erase.mp hg).1]

omit [CharZero k] in
theorem regular_artin (T : Tower G) :
    T.artin (regular k G).character = (Nat.card G : k) / T.e * T.different := by
  simp only [Tower.artin, Tower.charge, Tower.different, regular_defect,
    Nat.cast_sum, ← mul_sum, div_mul_eq_mul_div]

omit [FiniteDimensional k V] in
/-- Exactness on the right for invariants, by explicitly averaging a lift. -/
theorem lift_fixed {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    (f : IntertwiningMap ρ σ) (hf : Function.Surjective f)
    (w : W) (hw : ∀ g, σ g w = w) :
    ∃ v : V, (∀ g, ρ g v = v) ∧ f v = w := by
  obtain ⟨x, rfl⟩ := hf w
  refine ⟨(Nat.card G : k)⁻¹ • ∑ g, ρ g x, fun h => ?_, ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    have he : ∑ g, ρ (h * g) x = ∑ g, ρ g x :=
      Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g x)
    simpa only [map_mul, mul_apply_eq_comp] using he
  · change f.toLinearMap _ = _
    rw [map_smul, map_sum]
    simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining, hw,
      sum_const, card_univ, Fintype.card_eq_nat_card, ← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul₀ (by exact_mod_cast Nat.card_pos.ne') _

end LanglandsGaloisGeo.GOSDrinfeld

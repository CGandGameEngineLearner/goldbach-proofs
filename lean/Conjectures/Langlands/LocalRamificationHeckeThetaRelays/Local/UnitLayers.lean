import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

namespace LanglandsBCKit.LocalInterfaces

/-! Unit congruence layers for the canonical valuation of a local field.
The zero layer is the full group of units of the valuation ring. -/

noncomputable section
namespace LanglandsBCLocal.Local

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

abbrev integers := (ValuativeRel.valuation K).integer

abbrev residueField := IsLocalRing.ResidueField (integers K)

def residueSize : ℕ := Nat.card (residueField K)

theorem residueSizeGt : 1 < residueSize K := Finite.one_lt_card

def unitLayer (n : ℕ) : Subgroup Kˣ where
  carrier := {x | ValuativeRel.valuation K (x : K) = 1 ∧
    ValuativeRel.valuation K ((x : K) - 1) ≤ ValuativeRel.uniformizer K ^ n}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    refine ⟨by rw [Units.val_mul, map_mul, hx.1, hy.1, one_mul], ?_⟩
    rw [Units.val_mul, show (x : K) * y - 1 = x * ((y : K) - 1) + (x - 1) by ring]
    apply le_trans ((ValuativeRel.valuation K).map_add _ _)
    rw [map_mul, hx.1, one_mul]
    exact max_le hy.2 hx.2
  inv_mem' := by
    intro x hx
    refine ⟨by rw [Units.val_inv_eq_inv_val, map_inv₀, hx.1, inv_one], ?_⟩
    rw [Units.val_inv_eq_inv_val, show (x : K)⁻¹ - 1 = (x : K)⁻¹ * (1 - x) by
      rw [mul_sub, mul_one, inv_mul_cancel₀ x.ne_zero]]
    rw [map_mul, map_inv₀, hx.1, inv_one, one_mul, Valuation.map_sub_swap]
    exact hx.2

theorem unitLayerAnti : Antitone (unitLayer K) := by
  intro m n h x hx
  exact ⟨hx.1, hx.2.trans (pow_le_pow_of_le_one zero_le
    ValuativeRel.uniformizer_lt_one.le h)⟩

theorem memUnitZero (x : Kˣ) : x ∈ unitLayer K 0 ↔ ValuativeRel.valuation K (x : K) = 1 := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  apply le_trans ((ValuativeRel.valuation K).map_sub _ _)
  simp [h]

theorem cosetTest {n : ℕ} (x y : unitLayer K n) :
    x⁻¹ * y ∈ (unitLayer K (n + 1)).subgroupOf (unitLayer K n) ↔
    ValuativeRel.valuation K (((x : Kˣ) : K) - ((y : Kˣ) : K)) ≤
      ValuativeRel.uniformizer K ^ (n + 1) := by
  let a := (x : Kˣ)
  let b := (y : Kˣ)
  have ha : ValuativeRel.valuation K (a : K) = 1 := x.property.1
  have hb : ValuativeRel.valuation K (b : K) = 1 := y.property.1
  change (ValuativeRel.valuation K (((a⁻¹ * b : Kˣ) : K)) = 1 ∧ ValuativeRel.valuation K (((a⁻¹ * b : Kˣ) : K) - 1) ≤ _) ↔ _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ha, hb, inv_one,
    one_mul, and_iff_right rfl, show (a : K)⁻¹ * b - 1 = (a : K)⁻¹ * ((b : K) - a) by
      rw [mul_sub, inv_mul_cancel₀ a.ne_zero], map_mul, map_inv₀, ha, inv_one, one_mul,
      Valuation.map_sub_swap]

theorem layerCard {n : ℕ} {T : Type*} (r : unitLayer K n → T)
    (onto : Function.Surjective r)
    (fiber : ∀ x y, r x = r y ↔ ValuativeRel.valuation K (((x : Kˣ) : K) -
      ((y : Kˣ) : K)) ≤ ValuativeRel.uniformizer K ^ (n+1)) :
    (unitLayer K (n+1)).relIndex (unitLayer K n) = Nat.card T := by
  let H := (unitLayer K (n+1)).subgroupOf (unitLayer K n)
  let f : (unitLayer K n ⧸ H) → T := Quotient.lift r
    (fun x y h => (fiber x y).mpr ((cosetTest K x y).mp (QuotientGroup.leftRel_apply.mp h)))
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ x y => exact fun h => QuotientGroup.eq.mpr ((cosetTest K x y).mpr ((fiber x y).mp h))
  · intro t
    obtain ⟨x, hx⟩ := onto t
    exact ⟨QuotientGroup.mk x, hx⟩

theorem residueZero (x : integers K) :
    IsLocalRing.residue (integers K) x = 0 ↔ ValuativeRel.valuation K (x : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

theorem firstLayer :
    (unitLayer K 1).relIndex (unitLayer K 0) = residueSize K - 1 := by
  let a : unitLayer K 0 → integers K := fun x => ⟨((x : Kˣ) : K), x.property.1.le⟩
  let r : unitLayer K 0 → (residueField K)ˣ := fun x =>
    Units.mk0 (IsLocalRing.residue (integers K) (a x))
      (fun h => (not_lt_of_ge x.property.1.ge) ((residueZero K (a x)).mp h))
  rw [residueSize, ← Nat.card_units]
  apply layerCard K r
  · intro u
    obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (u : residueField K)
    have he : ValuativeRel.valuation K (b : K) = 1 :=
      le_antisymm b.property (le_of_not_gt fun h => u.ne_zero (hb.symm.trans
        ((residueZero K b).mpr h)))
    have hn : (b : K) ≠ 0 := fun h => by rw [h, map_zero] at he; exact zero_ne_one he
    exact ⟨⟨Units.mk0 _ hn, (memUnitZero K _).mpr he⟩, Units.ext hb⟩
  · intro x y
    rw [← Units.val_inj]
    change IsLocalRing.residue (integers K) (a x) = IsLocalRing.residue (integers K) (a y) ↔ _
    rw [← sub_eq_zero, ← map_sub, residueZero, pow_one, ValuativeRel.le_uniformizer_iff]
    rfl

theorem nextLayer (n : ℕ) (hn : n ≠ 0) :
    (unitLayer K (n+1)).relIndex (unitLayer K n) = residueSize K := by
  obtain ⟨t, ht⟩ := ValuativeRel.valuation_surjective (ValuativeRel.uniformizer K ^ n)
  have hp : 0 < ValuativeRel.valuation K t := ht.symm ▸ pow_pos ValuativeRel.uniformizer_pos n
  have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at hp; exact lt_irrefl _ hp
  let a : unitLayer K n → integers K := fun x =>
    ⟨(((x : Kˣ) : K) - 1) / t, by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_iff₀ hp, one_mul, ht]
      exact x.property.2⟩
  apply layerCard K (fun x => IsLocalRing.residue (integers K) (a x))
  · intro u
    obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective u
    have h : ValuativeRel.valuation K ((b : K) * t) ≤ ValuativeRel.uniformizer K ^ n := by
      rw [map_mul, ht]
      exact (mul_le_mul_of_nonneg_right (show ValuativeRel.valuation K (b : K) ≤ 1 from b.property)
        zero_le).trans_eq (one_mul _)
    have eq := (ValuativeRel.valuation K).map_one_add_of_lt
      (h.trans_lt (pow_lt_one₀ zero_le ValuativeRel.uniformizer_lt_one hn))
    have nz : 1 + (b : K) * t ≠ 0 :=
      fun e => by rw [e, map_zero] at eq; exact zero_ne_one eq
    let x : unitLayer K n := ⟨Units.mk0 _ nz, eq, by
      change ValuativeRel.valuation K (1 + (b : K) * t - 1) ≤ _
      rwa [add_sub_cancel_left]⟩
    have ax : a x = b := by
      apply Subtype.ext
      change (1 + (b : K) * t - 1) / t = b
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ ht0]
    exact ⟨x, (congrArg _ ax).trans hb⟩
  · intro x y
    rw [← sub_eq_zero, ← map_sub, residueZero, ← ValuativeRel.le_uniformizer_iff]
    change ValuativeRel.valuation K ((((x : Kˣ) : K) - 1) / t -
      (((y : Kˣ) : K) - 1) / t) ≤ _ ↔ _
    rw [← sub_div, sub_sub_sub_cancel_right, map_div₀, div_le_iff₀ hp, ht, pow_succ']

/-- The unit quotient modulo the power with exponent k+1 has the expected size. -/
theorem unitLayerIndex (k : ℕ) :
    (unitLayer K (k+1)).relIndex (unitLayer K 0) = residueSize K ^ (k+1) - residueSize K ^ k := by
  induction k with
  | zero => simpa using firstLayer K
  | succ k ih =>
    rw [← Subgroup.relIndex_mul_relIndex _ (unitLayer K (k+1)) _
      (unitLayerAnti K (Nat.le_succ _)) (unitLayerAnti K (Nat.zero_le _)),
      nextLayer K _ (Nat.succ_ne_zero _), ih, Nat.mul_sub, ← pow_succ', ← pow_succ']

end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces

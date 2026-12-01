import Lib.Analytic.AbelianDedekindZeta
import Lib.Analytic.HeckeHalfPlane
import Lib.General.NumberTheory.CMFields
import Mathlib.NumberTheory.NumberField.Units.Regulator

/-!
# Brumer–Stark Node H5: Analytic Class Number Formula for CM Minus Parts

This file formalises Node `H5` of the Brumer–Stark dependency map (`#1823`, Washington Thm 4.17,
Dasgupta–Kakde *Ann. of Math.* 197 (2023) §5 & Lemma 2.1 (22)–(23),
Dasgupta–Kakde–Silliman–Wang `arXiv:2310.16399` §2.5 & Lemmas 2.12–2.13):

1. **Hasse's CM unit index (`New.BrumerStark.hasseUnitIndex`, `hasseUnitIndex_dvd_two`):**
   for any CM number field `H` with maximal totally real subfield `F = maximalRealSubfield H`,
   `Q_H := [(𝓞 H)ˣ : torsion H ⊔ (𝓞 F)ˣ]` divides `2` (`Q_H ∈ {1, 2}`), proved via the homomorphism
   `u ↦ u / star u : (𝓞 H)ˣ →* torsion H` (Kronecker's theorem).
2. **Hasse's CM regulator ratio (`New.BrumerStark.regulator_cm_eq`):**
   `NumberField.Units.regulator H = (2 ^ ([F : ℚ] - 1) / Q_H) * NumberField.Units.regulator F`,
   proved directly from Mathlib's `NumberField.Units.finrank_mul_regulator_eq_det`,
   `NumberField.Units.exist_unique_eq_mul_prod`, and `AddSubgroup.relIndex_eq_natAbs_det`.
3. **Exact CM Dedekind zeta residue quotient (`New.BrumerStark.dedekindZeta_residue_cm_div_eq`,
   `tendsto_dedekindZeta_cm_div`):**
   `dedekindZeta_residue H / dedekindZeta_residue F =
     (2π) ^ [F : ℚ] * classNumber H / (Q_H * torsionOrder H * classNumber F * √(|discr H| / |discr F|))`
   and the exact `s → 1⁺` limit of `ζ_H(s) / ζ_F(s)`.
4. **Minus-part analytic class number formula (`New.BrumerStark.odd_L_zero_prod_eq_relativeClassNumber`,
   `smoothed_odd_L_zero_prod_eq`):**
   yields `L0 = 2 ^ [F : ℚ] * h_H / (Q_H * w_H * h_F)` and its `(Σ, Σ')`-smoothed version.
5. **Unconditional CM minus-part analytic class number formula and general ramified-or-inert
   `Σ_c`-depletion (`New.BrumerStark.cm_entireQuotient_zero_eq_relativeClassNumber`,
   `prod_odd_depletion_mul_ramificationIdx_eq_two_pow`):**
   consuming `Lib.Analytic.AbelianDedekindZeta`, discharges the signed `s = 0` identity
   `L_minus 0 = 2 ^ [H⁺ : ℚ] * h_H / (Q_H * w_H * h_{H⁺})` unconditionally for every CM field `H`
   (with zero Conductor–Discriminant input) together with the exact ramified-or-inert depletion
   identity `(∏_{ψ odd} (1 - ψ(v))) * (∏_{w ∣ v} e(w | w⁺)) = 2 ^ #{w ∣ v}` for every `v` with
   `c ∈ D_v` (including wildly ramified dyadic places `v ∣ 2`).

## Next consumers

* `New.Congruences.BrumerStark.ClassGroupMinusPart` — exact CM relative class number `h⁻(H) = h_H / h_{H⁺}`
  (Washington Thm 4.10), odd-`ℓ` minus class group splitting `Cl(H)[ℓ^∞]⁻` (Washington Prop. 4.11),
  and unconditional smoothed `(Σ_c, Σ')` ray-class number formulas for BOTH odd `ℓ ≠ 2` (DK Lemma 2.1
  (22)–(23)) and `ℓ = 2` (DKSW §2.5, Lemmas 2.12–2.13).
* `New.Congruences.BrumerStark.CharacterIndexEquality`, `CharacterGroupRing`, and `DyadicCounting`
  — feeding the `inclusion ⟹ equality` step of `ERH.DasguptaKakdeOddInput` (`S1`) and
  `ERH.DKSWAtTwoInput` (`S2`), consumed by `ERH.target2_oddClasses_of_brumerStark` in
  `New.Congruences.FirstOrder.OddClasses`.
-/

noncomputable section

open scoped Classical NumberField Matrix
open Finset Module NumberField Real Subgroup

namespace New.BrumerStark

/-! ### 1. Hasse's CM unit index `Q_H ∈ {1, 2}` -/

section HasseUnitIndex

variable (H : Type) [Field H] [NumberField H] [IsCMField H]

/-- Image of the real unit group `(𝓞 (maximalRealSubfield H))ˣ` inside `(𝓞 H)ˣ`. -/
def realUnitsSubgroup : Subgroup (𝓞 H)ˣ :=
  (Units.map (algebraMap (𝓞 (maximalRealSubfield H)) (𝓞 H)).toMonoidHom).range

/-- Hasse's subgroup `μ(H) · (𝓞 H⁺)ˣ` inside `(𝓞 H)ˣ`. -/
def hasseUnitSubgroup : Subgroup (𝓞 H)ˣ :=
  NumberField.Units.torsion H ⊔ realUnitsSubgroup H

/-- Hasse's CM unit index `Q_H = [(𝓞 H)ˣ : μ(H) · (𝓞 H⁺)ˣ]`. -/
def hasseUnitIndex : ℕ :=
  (hasseUnitSubgroup H).index

/-- Complex conjugation on `(𝓞 H)ˣ`. -/
private def unitStar : (𝓞 H)ˣ →* (𝓞 H)ˣ :=
  Units.map (starRingEnd (𝓞 H)).toMonoidHom

private lemma unitStar_val (u : (𝓞 H)ˣ) : ((unitStar H u : 𝓞 H) : H) = star ((u : 𝓞 H) : H) := by
  change (star (u : 𝓞 H) : H) = star ((u : 𝓞 H) : H)
  exact New.coe_star_ringOfIntegers (u : 𝓞 H)

private lemma mem_realUnitsSubgroup_iff (u : (𝓞 H)ˣ) :
    u ∈ realUnitsSubgroup H ↔ unitStar H u = u := by
  let F := maximalRealSubfield H
  constructor
  · rintro ⟨v, rfl⟩
    apply Units.ext
    apply Subtype.ext
    change ((unitStar H (Units.map (algebraMap (𝓞 F) (𝓞 H)).toMonoidHom v) : 𝓞 H) : H) =
      ((Units.map (algebraMap (𝓞 F) (𝓞 H)).toMonoidHom v : 𝓞 H) : H)
    rw [unitStar_val]
    have hv : ((algebraMap (𝓞 F) (𝓞 H) (v : 𝓞 F) : 𝓞 H) : H) ∈ F :=
      ((v : 𝓞 F) : F).2
    exact New.mem_maximalRealSubfield_iff_star_eq.mp hv
  · intro h_fix
    have hu_mem : ((u : 𝓞 H) : H) ∈ F :=
      New.mem_maximalRealSubfield_iff_star_eq.mpr (by
        rw [← unitStar_val, h_fix])
    have huinv_mem : (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) ∈ F := by
      have h_inv : unitStar H u⁻¹ = u⁻¹ := by rw [map_inv, h_fix]
      exact New.mem_maximalRealSubfield_iff_star_eq.mpr (by rw [← unitStar_val, h_inv])
    have hu_int : IsIntegral ℤ (⟨((u : 𝓞 H) : H), hu_mem⟩ : F) := by
      obtain ⟨p, hp_mon, hp_ev⟩ := (u : 𝓞 H).2
      refine ⟨p, hp_mon, Subtype.ext ?_⟩
      have h_hom := Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F H)
        ⟨((u : 𝓞 H) : H), hu_mem⟩
      have h_comp : (algebraMap F H).comp (algebraMap ℤ F) = algebraMap ℤ H :=
        RingHom.ext fun _ ↦ map_intCast _ _
      rw [h_comp] at h_hom
      exact h_hom.trans hp_ev
    have huinv_int : IsIntegral ℤ (⟨(((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H), huinv_mem⟩ : F) := by
      obtain ⟨p, hp_mon, hp_ev⟩ := ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H).2
      refine ⟨p, hp_mon, Subtype.ext ?_⟩
      have h_hom := Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F H)
        ⟨(((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H), huinv_mem⟩
      have h_comp : (algebraMap F H).comp (algebraMap ℤ F) = algebraMap ℤ H :=
        RingHom.ext fun _ ↦ map_intCast _ _
      rw [h_comp] at h_hom
      exact h_hom.trans hp_ev
    let v : (𝓞 F)ˣ :=
      { val := ⟨⟨((u : 𝓞 H) : H), hu_mem⟩, hu_int⟩
        inv := ⟨⟨(((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H), huinv_mem⟩, huinv_int⟩
        val_inv := by
          apply Subtype.ext; apply Subtype.ext
          change ((u : 𝓞 H) : H) * (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1
          rw [← map_mul, Units.mul_inv, map_one]
        inv_val := by
          apply Subtype.ext; apply Subtype.ext
          change (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) * ((u : 𝓞 H) : H) = 1
          rw [← map_mul, Units.inv_mul, map_one] }
    exact ⟨v, by apply Units.ext; apply Subtype.ext; rfl⟩

/-- The Hasse homomorphism `u ↦ u / star u : (𝓞 H)ˣ →* torsion H`. -/
private def hasseHom : (𝓞 H)ˣ →* NumberField.Units.torsion H where
  toFun u := ⟨u * (unitStar H u)⁻¹, (NumberField.Units.mem_torsion H).mpr fun w ↦ by
    have h_mul : ((u * (unitStar H u)⁻¹ : (𝓞 H)ˣ) : H) =
        ((u : 𝓞 H) : H) * (star ((u : 𝓞 H) : H))⁻¹ := by
      have h1 : ((((unitStar H u)⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = (star ((u : 𝓞 H) : H))⁻¹ := by
        have h_prod : ((unitStar H u : 𝓞 H) : H) * ((((unitStar H u)⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [unitStar_val] at h_prod
        exact eq_inv_of_mul_eq_one_right h_prod
      change ((u : 𝓞 H) : H) * ((((unitStar H u)⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = _
      rw [h1]
    rw [h_mul, map_mul, map_inv₀]
    have h_star : w (star ((u : 𝓞 H) : H)) = w ((u : 𝓞 H) : H) := by
      rw [← w.norm_embedding_eq, ← w.norm_embedding_eq, New.map_star_complex, norm_star]
    have h_ne : w ((u : 𝓞 H) : H) ≠ 0 := by
      rw [ne_eq, map_eq_zero]
      exact (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u))
    rw [h_star, mul_inv_cancel₀ h_ne]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change a * b * (unitStar H (a * b))⁻¹ = (a * (unitStar H a)⁻¹) * (b * (unitStar H b)⁻¹)
    rw [map_mul, mul_inv, mul_assoc, mul_left_comm b (unitStar H a)⁻¹ _, ← mul_assoc]

private lemma unitStar_eq_inv_of_mem_torsion {ζ : (𝓞 H)ˣ}
    (hζ : ζ ∈ NumberField.Units.torsion H) : unitStar H ζ = ζ⁻¹ := by
  apply Units.ext
  apply Subtype.ext
  change ((unitStar H ζ : 𝓞 H) : H) = (((ζ⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H)
  rw [unitStar_val]
  have h_prod : ((ζ : 𝓞 H) : H) * star ((ζ : 𝓞 H) : H) = 1 := by
    refine NumberField.canonicalEmbedding_injective H (funext fun φ ↦ ?_)
    have h_norm : ‖φ ((ζ : 𝓞 H) : H)‖ = 1 :=
      (NumberField.Units.mem_torsion H).mp hζ (NumberField.InfinitePlace.mk φ)
    change φ (((ζ : 𝓞 H) : H) * star ((ζ : 𝓞 H) : H)) = φ 1
    rw [map_mul, map_one, New.map_star_complex, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h_norm, one_pow, Complex.ofReal_one]
  have h_inv : ((ζ : 𝓞 H) : H) * (((ζ⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  exact mul_left_cancel₀ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero ζ))
    (h_prod.trans h_inv.symm)

/-- **Hasse's CM unit index theorem (Washington Thm 4.12):** `hasseUnitIndex H ∣ 2`
(hence `Q_H = 1` or `Q_H = 2`). -/
theorem hasseUnitIndex_dvd_two : hasseUnitIndex H ∣ 2 := by
  let sqTors : Subgroup (NumberField.Units.torsion H) :=
    (powMonoidHom 2 : NumberField.Units.torsion H →* NumberField.Units.torsion H).range
  have h_comap : hasseUnitSubgroup H = sqTors.comap (hasseHom H) := by
    ext u
    simp only [hasseUnitSubgroup, Subgroup.mem_comap, sqTors, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · intro hu
      obtain ⟨ζ, hζ, r, hr, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu
      refine ⟨⟨ζ, hζ⟩, ?_⟩
      apply Subtype.ext
      change (ζ : (𝓞 H)ˣ) ^ 2 = (ζ * r) * (unitStar H (ζ * r))⁻¹
      rw [map_mul, (mem_realUnitsSubgroup_iff H r).mp hr, unitStar_eq_inv_of_mem_torsion H hζ,
        mul_inv, inv_inv, sq]
      rw [mul_assoc, mul_left_comm r ζ r⁻¹, mul_inv_cancel, mul_one]
    · rintro ⟨⟨ζ, hζ⟩, hsq⟩
      have h_val : (ζ : (𝓞 H)ˣ) ^ 2 = u * (unitStar H u)⁻¹ := congrArg Subtype.val hsq
      have hr : ζ⁻¹ * u ∈ realUnitsSubgroup H := by
        rw [mem_realUnitsSubgroup_iff]
        rw [map_mul, map_inv, unitStar_eq_inv_of_mem_torsion H hζ, inv_inv]
        have h1 : unitStar H u = (ζ ^ 2)⁻¹ * u := by
          have h2 : (ζ ^ 2)⁻¹ * ζ ^ 2 * unitStar H u =
              (ζ ^ 2)⁻¹ * (u * (unitStar H u)⁻¹) * unitStar H u := by rw [h_val]
          rw [inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel_right] at h2
          exact h2
        rw [h1, sq, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      have hu_eq : u = ζ * (ζ⁻¹ * u) := by group
      rw [hu_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hζ) (Subgroup.mem_sup_right hr)
  have h_sq_idx : sqTors.index = 2 := by
    let p2 : NumberField.Units.torsion H →* NumberField.Units.torsion H := powMonoidHom 2
    have h_card : Nat.card (NumberField.Units.torsion H) =
        Nat.card p2.ker * Nat.card p2.range := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup p2.ker
      have h2 : Nat.card (NumberField.Units.torsion H ⧸ p2.ker) = Nat.card p2.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange p2).toEquiv
      rw [h2, mul_comm] at h1
      exact h1
    have h_neg1_mem : (-1 : (𝓞 H)ˣ) ∈ NumberField.Units.torsion H :=
      (NumberField.Units.mem_torsion H).mpr fun w ↦ by
        change w (-1 : H) = 1
        rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
    have h_ker_card : Nat.card p2.ker = 2 := by
      have h_eq : (p2.ker : Set (NumberField.Units.torsion H)) =
          {1, ⟨-1, h_neg1_mem⟩} := by
        ext ⟨z, hz⟩
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, p2, powMonoidHom_apply, Set.mem_insert_iff,
          Set.mem_singleton_iff, Subtype.ext_iff, Units.ext_iff]
        constructor
        · intro h2
          have hsq : ((z : 𝓞 H) : H) ^ 2 = 1 := by
            have := congrArg (fun x : 𝓞 H ↦ (x : H)) h2
            simpa [sq] using this
          rcases sq_eq_one_iff.mp hsq with hpos | hneg
          · left; exact Subtype.ext hpos
          · right; exact Subtype.ext hneg
        · rintro (hpos | hneg)
          · change (z : 𝓞 H) ^ 2 = 1
            have : (z : 𝓞 H) = 1 := hpos
            rw [this]; norm_num
          · change (z : 𝓞 H) ^ 2 = 1
            have : (z : 𝓞 H) = -1 := hneg
            rw [this]; norm_num
      have h_ne : (1 : NumberField.Units.torsion H) ≠ ⟨-1, h_neg1_mem⟩ := by
        intro h
        have h1 : (1 : H) = -1 := by
          have := congrArg (fun x : NumberField.Units.torsion H ↦ ((x.1 : 𝓞 H) : H)) h
          simpa using this
        have : (2 : H) = 0 := by linear_combination h1
        exact two_ne_zero this
      change Nat.card (p2.ker : Set (NumberField.Units.torsion H)) = 2
      rw [Nat.card_coe_set_eq, h_eq, Set.ncard_pair h_ne]
    have h_idx_mul : sqTors.index * Nat.card sqTors = Nat.card (NumberField.Units.torsion H) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqTors
      rw [Subgroup.index_eq_card]
      exact h1.symm
    have h_pos : 0 < Nat.card sqTors := Nat.card_pos
    have h_eq2 : sqTors.index * Nat.card sqTors = 2 * Nat.card sqTors := by
      rw [h_idx_mul, h_card, h_ker_card]
    exact Nat.eq_of_mul_eq_mul_right h_pos h_eq2
  rw [hasseUnitIndex, h_comap, ← h_sq_idx]
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal sqTors (hasseHom H).range

theorem hasseUnitIndex_pos : 0 < hasseUnitIndex H :=
  Nat.pos_of_dvd_of_pos (hasseUnitIndex_dvd_two H) two_pos

theorem hasseUnitIndex_eq_one_or_two : hasseUnitIndex H = 1 ∨ hasseUnitIndex H = 2 := by
  have hd := hasseUnitIndex_dvd_two H
  have hpos := hasseUnitIndex_pos H
  have hle := Nat.le_of_dvd two_pos hd
  omega

/-! ### 2. Hasse's CM regulator formula `R_H = (2 ^ ([H⁺ : ℚ] - 1) / Q_H) * R_{H⁺}` -/

/-- Canonical bijection between the infinite places of a CM field `H` and those of its maximal
totally real subfield `H⁺`. -/
def cmInfinitePlaceEquiv :
    NumberField.InfinitePlace H ≃ NumberField.InfinitePlace (maximalRealSubfield H) := by
  let F := maximalRealSubfield H
  have h_inj : Function.Injective fun w : NumberField.InfinitePlace H ↦ w.comap F.subtype := by
    intro w₁ w₂ h
    refine NumberField.InfinitePlace.ext w₁ w₂ fun x ↦ ?_
    have h_real : x * star x ∈ F := New.mem_maximalRealSubfield_iff_star_eq.mpr (by
      rw [star_mul, star_star, mul_comm])
    have h_sq (w : NumberField.InfinitePlace H) : w (x * star x) = w x ^ 2 := by
      rw [map_mul, ← w.norm_embedding_eq (star x), New.map_star_complex, norm_star,
        w.norm_embedding_eq, sq]
    have h_eq : w₁ (x * star x) = w₂ (x * star x) :=
      DFunLike.congr_fun h ⟨x * star x, h_real⟩
    rw [h_sq, h_sq] at h_eq
    exact (sq_eq_sq₀ (by rw [← w₁.norm_embedding_eq]; exact norm_nonneg _)
      (by rw [← w₂.norm_embedding_eq]; exact norm_nonneg _)).mp h_eq
  exact Equiv.ofBijective _ ⟨h_inj, NumberField.InfinitePlace.comap_surjective⟩

private lemma cm_units_rank_eq :
    NumberField.Units.rank H = NumberField.Units.rank (maximalRealSubfield H) := by
  simp only [NumberField.Units.rank]
  rw [Fintype.card_congr (cmInfinitePlaceEquiv H)]

/-- **Hasse's CM regulator identity (Washington Prop. 4.16):**
`regulator H = (2 ^ ([H⁺ : ℚ] - 1) / hasseUnitIndex H) * regulator H⁺`. -/
theorem regulator_cm_eq :
    NumberField.Units.regulator H =
      (2 ^ (finrank ℚ (maximalRealSubfield H) - 1) : ℝ) / (hasseUnitIndex H : ℝ) *
        NumberField.Units.regulator (maximalRealSubfield H) := by
  let F := maximalRealSubfield H
  let d : ℕ := finrank ℚ F
  let r : ℕ := NumberField.Units.rank H
  have hd_pos : 0 < d := Module.finrank_pos
  have h_fin_H : finrank ℚ H = 2 * d := by
    have h1 := Module.finrank_mul_finrank ℚ F H
    have h2 : finrank F H = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F H
    rw [h2, mul_comm] at h1
    exact h1.symm
  have h_card_F : Fintype.card (NumberField.InfinitePlace F) = d := by
    symm; simp [d, ← NumberField.InfinitePlace.sum_mult_eq]
  have h_card_H : Fintype.card (NumberField.InfinitePlace H) = d :=
    (Fintype.card_congr (cmInfinitePlaceEquiv H)).trans h_card_F
  have hr_eq : r = d - 1 := by
    simp only [r, NumberField.Units.rank, h_card_H]
  have hrF_eq : NumberField.Units.rank F = r := (cm_units_rank_eq H).symm
  -- Express each real fundamental unit `fundSystem F` in terms of `fundSystem H` modulo `torsion H`.
  let ιU : (𝓞 F)ˣ →* (𝓞 H)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 H)).toMonoidHom
  have h_ιU_inj : Function.Injective ιU := fun u₁ u₂ h ↦ by
    apply Units.ext; apply Subtype.ext; apply Subtype.ext
    have := congrArg (fun u : (𝓞 H)ˣ ↦ ((u : 𝓞 H) : H)) h
    exact this
  choose fH h_repH using fun u : (𝓞 H)ˣ ↦
    (NumberField.Units.exist_unique_eq_mul_prod H u).exists
  let tH (u : (𝓞 H)ˣ) : NumberField.Units.torsion H := (fH u).1
  let cH (u : (𝓞 H)ˣ) : Fin r → ℤ := (fH u).2
  have h_uniqueH (u : (𝓞 H)ˣ) (ζ₁ ζ₂ : NumberField.Units.torsion H) (a₁ a₂ : Fin r → ℤ)
      (h1 : u = (ζ₁ : (𝓞 H)ˣ) * ∏ j : Fin r, NumberField.Units.fundSystem H j ^ a₁ j)
      (h2 : u = (ζ₂ : (𝓞 H)ˣ) * ∏ j : Fin r, NumberField.Units.fundSystem H j ^ a₂ j) :
      ζ₁ = ζ₂ ∧ a₁ = a₂ := by
    have hu := (NumberField.Units.exist_unique_eq_mul_prod H u).unique
      (y₁ := (ζ₁, a₁)) (y₂ := (ζ₂, a₂)) h1 h2
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  -- Exponent homomorphism `expH : (𝓞 H)ˣ →* Multiplicative (Fin r → ℤ)`.
  let expH : (𝓞 H)ˣ →* Multiplicative (Fin r → ℤ) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (cH u)
      map_one' := by
        have h0 := (h_uniqueH 1 (tH 1) 1 (cH 1) 0 (h_repH 1) (by simp)).2
        simp [h0]
      map_mul' := fun u₁ u₂ ↦ by
        have h_prod : u₁ * u₂ =
            ((tH u₁ * tH u₂ : NumberField.Units.torsion H) : (𝓞 H)ˣ) *
              ∏ j : Fin r, NumberField.Units.fundSystem H j ^ (cH u₁ j + cH u₂ j) := by
          conv_lhs => rw [h_repH u₁, h_repH u₂]
          simp only [Subgroup.coe_mul, zpow_add, Finset.prod_mul_distrib]
          ac_rfl
        have h_eq := (h_uniqueH (u₁ * u₂) (tH (u₁ * u₂)) (tH u₁ * tH u₂)
          (cH (u₁ * u₂)) (cH u₁ + cH u₂) (h_repH (u₁ * u₂)) h_prod).2
        simp [h_eq] }
  have hexpH_surj : Function.Surjective expH := fun x ↦ by
    let a : Fin r → ℤ := Multiplicative.toAdd x
    let u : (𝓞 H)ˣ := ∏ j : Fin r, NumberField.Units.fundSystem H j ^ a j
    refine ⟨u, ?_⟩
    have h_eq := (h_uniqueH u (tH u) 1 (cH u) a (h_repH u) (by simp [u])).2
    change Multiplicative.ofAdd (cH u) = x
    rw [h_eq]; exact ofAdd_toAdd x
  have hexpH_ker : expH.ker = NumberField.Units.torsion H := by
    ext u
    simp only [MonoidHom.mem_ker, expH, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hc
      have hc0 : cH u = 0 := Multiplicative.ofAdd.injective (by simpa using hc)
      rw [h_repH u]
      change (tH u : (𝓞 H)ˣ) * ∏ i : Fin r, NumberField.Units.fundSystem H i ^ cH u i ∈
        NumberField.Units.torsion H
      rw [hc0]
      simp [(tH u).2]
    · intro hu
      have hc0 : cH u = 0 := (h_uniqueH u (tH u) ⟨u, hu⟩ (cH u) 0 (h_repH u) (by simp)).2
      rw [hc0]; rfl
  -- Transition matrix `A : Matrix (Fin r) (Fin r) ℤ` where row `i` is `cH (ιU (fundSystem F i))`.
  let eRF : Fin r ≃ Fin (NumberField.Units.rank F) := finCongr hrF_eq.symm
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j ↦ cH (ιU (NumberField.Units.fundSystem F (eRF i))) j
  -- Show `A.det.natAbs = hasseUnitIndex H`.
  have h_det_A : A.det.natAbs = hasseUnitIndex H := by
    let S_add : AddSubgroup (Fin r → ℤ) :=
      AddSubgroup.map (Matrix.vecMulLinear A).toAddMonoidHom ⊤
    have h_img_eq :
        ((hasseUnitSubgroup H).map expH : Set (Multiplicative (Fin r → ℤ))) =
          (Multiplicative.ofAdd '' (S_add : Set (Fin r → ℤ))) := by
      ext y
      obtain ⟨v, rfl⟩ : ∃ v : Fin r → ℤ, Multiplicative.ofAdd v = y := ⟨Multiplicative.toAdd y, by simp⟩
      simp only [SetLike.mem_coe, Subgroup.mem_map, Set.mem_image, Multiplicative.ofAdd.injective.eq_iff,
        exists_eq_right]
      constructor
      · rintro ⟨u, hu, h_eu⟩
        obtain ⟨ζ, hζ, _, ⟨uF, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu
        obtain ⟨⟨ζF, aF⟩, huF⟩ := (NumberField.Units.exist_unique_eq_mul_prod F uF).exists
        have h_uF_exp : cH (ιU uF) = fun j ↦ ∑ i : Fin r, aF (eRF i) * A i j := by
          have h1 : expH (ιU uF) = expH (ιU (ζF : (𝓞 F)ˣ)) *
              ∏ i : Fin r, (expH (ιU (NumberField.Units.fundSystem F (eRF i)))) ^ (aF (eRF i)) := by
            rw [huF, map_mul, map_mul, map_prod, map_prod]
            congr 1
            rw [← eRF.prod_comp]
            exact Finset.prod_congr rfl fun i _ ↦ by rw [map_zpow, map_zpow]
          have hζF_tors : ιU (ζF : (𝓞 F)ˣ) ∈ NumberField.Units.torsion H :=
            (NumberField.Units.mem_torsion H).mpr fun w ↦ by
              exact (NumberField.Units.mem_torsion F).mp ζF.2 (cmInfinitePlaceEquiv H w)
          have hζF_one : expH (ιU (ζF : (𝓞 F)ˣ)) = 1 :=
            MonoidHom.mem_ker.mp (hexpH_ker.symm ▸ hζF_tors)
          rw [hζF_one, one_mul] at h1
          have h2 := congrArg Multiplicative.toAdd h1
          simp only [expH, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_prod, toAdd_zpow] at h2
          funext j
          have h3 := congrFun h2 j
          simpa [A, zsmul_eq_mul] using h3
        have h_eu' : cH (ιU uF) = v := by
          have h_z : expH ζ = 1 := MonoidHom.mem_ker.mp (hexpH_ker.symm ▸ hζ)
          rw [map_mul, h_z, one_mul] at h_eu
          exact Multiplicative.ofAdd.injective h_eu
        refine ⟨fun i ↦ aF (eRF i), trivial, ?_⟩
        funext j
        rw [← h_eu', h_uF_exp]
        simp [Matrix.vecMul, dotProduct]
      · rintro ⟨a, -, rfl⟩
        let uF : (𝓞 F)ˣ := ∏ i : Fin r, NumberField.Units.fundSystem F (eRF i) ^ a i
        refine ⟨ιU uF, Subgroup.mem_sup_right ⟨uF, rfl⟩, ?_⟩
        change Multiplicative.ofAdd (cH (ιU uF)) = _
        congr 1
        have h1 : expH (ιU uF) =
            ∏ i : Fin r, (expH (ιU (NumberField.Units.fundSystem F (eRF i)))) ^ a i := by
          simp only [uF, map_prod, map_zpow]
        have h2 := congrArg Multiplicative.toAdd h1
        simp only [expH, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_prod, toAdd_zpow] at h2
        funext j
        have h3 := congrFun h2 j
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, A, zsmul_eq_mul] using h3
    have h_idx_eq : hasseUnitIndex H = S_add.index := by
      have h_comap : ((hasseUnitSubgroup H).map expH).comap expH = hasseUnitSubgroup H :=
        Subgroup.comap_map_eq_self (hexpH_ker.le.trans le_sup_left)
      have h1 : hasseUnitIndex H = ((hasseUnitSubgroup H).map expH).index := by
        rw [hasseUnitIndex]
        conv_lhs => rw [← h_comap]
        exact Subgroup.index_comap_of_surjective _ hexpH_surj
      rw [h1]
      have h_equiv : (Multiplicative (Fin r → ℤ) ⧸ (hasseUnitSubgroup H).map expH) ≃
          ((Fin r → ℤ) ⧸ S_add) :=
        Quotient.congr Multiplicative.toAdd fun x y ↦ by
          rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
          rw [← SetLike.mem_coe, h_img_eq, Set.mem_image]
          constructor
          · rintro ⟨w, hw, heq⟩
            have h_w : w = -Multiplicative.toAdd x + Multiplicative.toAdd y := by
              have := congrArg Multiplicative.toAdd heq
              simpa [sub_eq_add_neg, add_comm] using this
            rwa [← h_w]
          · intro hmem
            refine ⟨-Multiplicative.toAdd x + Multiplicative.toAdd y, hmem, ?_⟩
            simp [ofAdd_add, ofAdd_neg]
      rw [Subgroup.index_eq_card, AddSubgroup.index_eq_card]
      exact Nat.card_congr h_equiv
    have h_S_fin : S_add.index ≠ 0 := by
      rw [← h_idx_eq]; exact (hasseUnitIndex_pos H).ne'
    have h_inj_lin : Function.Injective (Matrix.vecMulLinear A) := by
      intro x y hxy
      have h_lin_fin : Finite ((Fin r → ℤ) ⧸ S_add) := Nat.finite_of_card_ne_zero h_S_fin
      let : Fintype ((Fin r → ℤ) ⧸ S_add) := Fintype.ofFinite _
      have h_surj_rat : Function.Surjective (Matrix.vecMulLinear (A.map (algebraMap ℤ ℚ))) := by
        rw [← LinearMap.range_eq_top, eq_top_iff]
        intro v _
        have h_std (j : Fin r) : (Pi.single j (1 : ℚ) : Fin r → ℚ) ∈
            LinearMap.range (Matrix.vecMulLinear (A.map (algebraMap ℤ ℚ))) := by
          let m := S_add.index
          have hm_pos : 0 < m := Nat.pos_of_ne_zero h_S_fin
          have h_mem : (m : ℤ) • (Pi.single j (1 : ℤ) : Fin r → ℤ) ∈ S_add := by
            have h_zero : m • (QuotientAddGroup.mk' S_add (Pi.single j (1 : ℤ))) = 0 := by
              rw [show m = Fintype.card ((Fin r → ℤ) ⧸ S_add) from by
                rw [← Nat.card_eq_fintype_card]; rfl]
              exact card_nsmul_eq_zero
            rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h_zero
            simpa [natCast_zsmul] using h_zero
          obtain ⟨w, -, hw⟩ := h_mem
          refine ⟨fun i ↦ (w i : ℚ) / (m : ℚ), ?_⟩
          funext k
          have hwk : ∑ i : Fin r, w i * A i k = (m : ℤ) * ((Pi.single j (1 : ℤ) : Fin r → ℤ) k) := by
            have := congrFun hw k
            simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using this
          have hwkQ : ∑ i : Fin r, (w i : ℚ) * (A i k : ℚ) = (m : ℚ) * ((Pi.single j (1 : ℚ) : Fin r → ℚ) k) := by
            have hcast := congrArg (algebraMap ℤ ℚ) hwk
            simp only [map_sum, map_mul, eq_intCast] at hcast
            rw [hcast]
            by_cases hkj : k = j <;> simp [hkj]
          have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
          simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, eq_intCast]
          calc ∑ i : Fin r, ((w i : ℚ) / (m : ℚ)) * (A i k : ℚ)
              = (∑ i : Fin r, (w i : ℚ) * (A i k : ℚ)) / (m : ℚ) := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (m : ℚ) * (Pi.single j (1 : ℚ) : Fin r → ℚ) k / (m : ℚ) := by rw [hwkQ]
            _ = (Pi.single j (1 : ℚ) : Fin r → ℚ) k := mul_div_cancel_left₀ _ hmQ
        have hv_eq : v = ∑ j : Fin r, v j • Pi.single j (1 : ℚ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv_eq]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h_std j)
      have h_inj_rat : Function.Injective (Matrix.vecMulLinear (A.map (algebraMap ℤ ℚ))) :=
        LinearMap.injective_iff_surjective.mpr h_surj_rat
      have h_eq_rat : (fun i ↦ (x i : ℚ)) = (fun i ↦ (y i : ℚ)) := by
        apply h_inj_rat
        funext k
        have := congrArg (algebraMap ℤ ℚ) (congrFun hxy k)
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using this
      funext i
      exact Int.cast_injective (congrFun h_eq_rat i)
    let b0 : Basis (Fin r) ℤ (⊤ : AddSubgroup (Fin r → ℤ)).toIntSubmodule :=
      (Pi.basisFun ℤ (Fin r)).map (LinearEquiv.ofTop (⊤ : Submodule ℤ (Fin r → ℤ)) rfl).symm
    have h_range_eq : (Matrix.vecMulLinear A).range = S_add.toIntSubmodule := by
      ext z
      change z ∈ (Matrix.vecMulLinear A).range ↔ z ∈ S_add
      simp [S_add]
    let eS : (Fin r → ℤ) ≃ₗ[ℤ] S_add.toIntSubmodule :=
      (LinearEquiv.ofInjective (Matrix.vecMulLinear A) h_inj_lin).trans
        (LinearEquiv.ofEq _ _ h_range_eq)
    let bS : Basis (Fin r) ℤ S_add.toIntSubmodule := (Pi.basisFun ℤ (Fin r)).map eS
    have h_rel := AddSubgroup.relIndex_eq_natAbs_det S_add ⊤ (le_top) bS b0
    have h_rel_eq : S_add.relIndex ⊤ = S_add.index := AddSubgroup.relIndex_top_right S_add
    rw [h_idx_eq, ← h_rel_eq, h_rel]
    congr 1
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    have h_coe : (((LinearEquiv.ofEq _ _ h_range_eq
        ((LinearEquiv.ofInjective A.vecMulLinear h_inj_lin) (Pi.single j 1)) :
        S_add.toIntSubmodule) : Fin r → ℤ)) = A.row j := by
      ext k
      change ((A.vecMulLinear (Pi.single j 1)) k) = A j k
      simp [Matrix.single_vecMul]
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    change A j i = (b0.repr ⟨((eS ((Pi.basisFun ℤ (Fin r)) j) : S_add.toIntSubmodule) : Fin r → ℤ), trivial⟩) i
    have h_eS : ((eS ((Pi.basisFun ℤ (Fin r)) j) : S_add.toIntSubmodule) : Fin r → ℤ) = A.row j := by
      simpa only [eS, LinearEquiv.trans_apply, Pi.basisFun_apply] using h_coe
    rw [h_eS]
    change A j i = ((Pi.basisFun ℤ (Fin r)).repr (A.row j)) i
    rfl
  -- Now compare `finrank_mul_regulator_eq_det` for `H` and `F`.
  let w₀ : NumberField.InfinitePlace H := NumberField.Units.dirichletUnitTheorem.w₀
  let v₀ : NumberField.InfinitePlace F := cmInfinitePlaceEquiv H w₀
  let ηH : {w : NumberField.InfinitePlace H // w ≠ w₀} ≃ Fin r :=
    (NumberField.Units.equivFinRank H).symm
  let ηF : {v : NumberField.InfinitePlace F // v ≠ v₀} ≃ Fin (NumberField.Units.rank F) :=
    { toFun := fun v ↦ eRF (ηH ⟨(cmInfinitePlaceEquiv H).symm v.1, fun h ↦
        v.2 (by rw [← (cmInfinitePlaceEquiv H).apply_symm_apply v.1, h])⟩)
      invFun := fun k ↦ ⟨cmInfinitePlaceEquiv H (ηH.symm (eRF.symm k)).1, fun h ↦
        (ηH.symm (eRF.symm k)).2 ((cmInfinitePlaceEquiv H).injective h)⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by simp)
      right_inv := fun k ↦ by simp }
  have h_regH := NumberField.Units.finrank_mul_regulator_eq_det H w₀ ηH
  have h_regF := NumberField.Units.finrank_mul_regulator_eq_det F v₀ ηF
  let MH : Matrix (NumberField.InfinitePlace H) (NumberField.InfinitePlace H) ℝ :=
    Matrix.of fun i w ↦
      if hi : i = w₀ then (w.mult : ℝ)
      else (w.mult : ℝ) * Real.log (w ((NumberField.Units.fundSystem H (ηH ⟨i, hi⟩) : 𝓞 H) : H))
  let MF : Matrix (NumberField.InfinitePlace H) (NumberField.InfinitePlace H) ℝ :=
    Matrix.of fun i w ↦
      if hi : i = w₀ then ((cmInfinitePlaceEquiv H w).mult : ℝ)
      else ((cmInfinitePlaceEquiv H w).mult : ℝ) *
        Real.log ((cmInfinitePlaceEquiv H w)
          ((NumberField.Units.fundSystem F (eRF (ηH ⟨i, hi⟩)) : 𝓞 F) : F))
  let Bmat : Matrix (NumberField.InfinitePlace H) (NumberField.InfinitePlace H) ℝ :=
    Matrix.of fun i j ↦
      if hi : i = w₀ then (if j = w₀ then 1 else 0)
      else if hj : j = w₀ then 0
      else (A (ηH ⟨i, hi⟩) (ηH ⟨j, hj⟩) : ℝ)
  have h_BM_eq : Bmat * MH = (2 : ℝ) • MF := by
    ext i w
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Bmat, MH, MF, Matrix.of_apply]
    have hw_mult : (w.mult : ℝ) = 2 := by
      have : w.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w, IsTotallyComplex.isComplex w⟩
      exact_mod_cast this
    have hv_mult : ((cmInfinitePlaceEquiv H w).mult : ℝ) = 1 := by
      have : (cmInfinitePlaceEquiv H w).mult = 1 :=
        NumberField.InfinitePlace.mult_isReal
          ⟨cmInfinitePlaceEquiv H w, IsTotallyReal.isReal (cmInfinitePlaceEquiv H w)⟩
      exact_mod_cast this
    by_cases hi : i = w₀
    · simp only [hi, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hw_mult, hv_mult, mul_one]
    · simp only [hi, ↓reduceDIte, hv_mult, one_mul]
      have h_sum_eq :
          ∑ j : NumberField.InfinitePlace H,
              (if hj : j = w₀ then (0 : ℝ) else (A (ηH ⟨i, hi⟩) (ηH ⟨j, hj⟩) : ℝ)) *
                (if hj : j = w₀ then (w.mult : ℝ)
                 else (w.mult : ℝ) *
                   Real.log (w ((NumberField.Units.fundSystem H (ηH ⟨j, hj⟩) : 𝓞 H) : H))) =
          2 * ∑ k : Fin r, (A (ηH ⟨i, hi⟩) k : ℝ) *
              Real.log (w ((NumberField.Units.fundSystem H k : 𝓞 H) : H)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j = w₀)]
        have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ j = w₀),
            (if hj : j = w₀ then (0 : ℝ) else (A (ηH ⟨i, hi⟩) (ηH ⟨j, hj⟩) : ℝ)) *
              (if hj : j = w₀ then (w.mult : ℝ)
               else (w.mult : ℝ) *
                 Real.log (w ((NumberField.Units.fundSystem H (ηH ⟨j, hj⟩) : 𝓞 H) : H))) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj0 : j = w₀ := (Finset.mem_filter.mp hj).2
            simp [hj0]
        rw [h1, zero_add, Finset.mul_sum]
        refine Finset.sum_bij (fun j hj ↦ ηH ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ h₁ j₂ h₂ h ↦ congrArg Subtype.val (ηH.injective h))
          (fun k _ ↦ ⟨(ηH.symm k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ηH.symm k).2⟩, by simp⟩)
          (fun j hj ↦ by
            have hj0 : j ≠ w₀ := (Finset.mem_filter.mp hj).2
            simp only [hj0, ↓reduceDIte, hw_mult]
            ring)
      rw [h_sum_eq]
      congr 1
      -- Use `h_repH (ιU (fundSystem F (eRF (ηH ⟨i, hi⟩))))`.
      let uF := NumberField.Units.fundSystem F (eRF (ηH ⟨i, hi⟩))
      have h_rep := h_repH (ιU uF)
      have h_w_eq : w ((ιU uF : 𝓞 H) : H) =
          ∏ k : Fin r, (w ((NumberField.Units.fundSystem H k : 𝓞 H) : H)) ^ (A (ηH ⟨i, hi⟩) k) := by
        let coeH : (𝓞 H)ˣ →* Hˣ := Units.map (algebraMap (𝓞 H) H).toMonoidHom
        have h_coe_val (u : (𝓞 H)ˣ) : ((coeH u : Hˣ) : H) = ((u : 𝓞 H) : H) := rfl
        have h_coe : ((ιU uF : 𝓞 H) : H) =
            (((tH (ιU uF) : (𝓞 H)ˣ) : 𝓞 H) : H) *
              ∏ k : Fin r, ((NumberField.Units.fundSystem H k : 𝓞 H) : H) ^ (A (ηH ⟨i, hi⟩) k) := by
          have h1 := congrArg (fun u : (𝓞 H)ˣ ↦ (Units.coeHom H) (coeH u)) h_rep
          rw [map_mul, map_mul, map_prod, map_prod] at h1
          simpa only [Units.coeHom_apply, h_coe_val, map_zpow, Units.val_zpow_eq_zpow_val, A,
            Matrix.of_apply] using h1
        rw [h_coe, map_mul, map_prod]
        have ht1 : w (((tH (ιU uF) : (𝓞 H)ˣ) : 𝓞 H) : H) = 1 :=
          (NumberField.Units.mem_torsion H).mp (tH (ιU uF)).2 w
        rw [ht1, one_mul]
        exact Finset.prod_congr rfl fun k _ ↦ map_zpow₀ w _ _
      have h_w_pos (k : Fin r) : 0 < w ((NumberField.Units.fundSystem H k : 𝓞 H) : H) := by
        rw [← w.norm_embedding_eq]
        exact norm_pos_iff.mpr (map_ne_zero_iff _ (RingHom.injective _) |>.mpr
          (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr
            (Units.ne_zero (NumberField.Units.fundSystem H k))))
      have h_log_eq : Real.log (w ((ιU uF : 𝓞 H) : H)) =
          ∑ k : Fin r, (A (ηH ⟨i, hi⟩) k : ℝ) *
            Real.log (w ((NumberField.Units.fundSystem H k : 𝓞 H) : H)) := by
        rw [h_w_eq, Real.log_prod fun k _ ↦ (zpow_pos (h_w_pos k) _).ne']
        exact Finset.sum_congr rfl fun k _ ↦ Real.log_zpow _ _
      rw [← h_log_eq]
      rfl
  -- Compute `|Bmat.det| = |A.det| = hasseUnitIndex H`.
  have h_det_B : |Bmat.det| = (hasseUnitIndex H : ℝ) := by
    let eSplit : Unit ⊕ Fin r ≃ NumberField.InfinitePlace H :=
      { toFun := Sum.elim (fun _ ↦ w₀) (fun k ↦ (ηH.symm k).1)
        invFun := fun i ↦ if hi : i = w₀ then Sum.inl () else Sum.inr (ηH ⟨i, hi⟩)
        left_inv := fun o ↦ by
          cases o with
          | inl u => cases u; simp
          | inr k => simp [(ηH.symm k).2]
        right_inv := fun i ↦ by
          by_cases hi : i = w₀ <;> simp [hi] }
    have h_reindex : Bmat.det = (Bmat.submatrix eSplit eSplit).det :=
      (Matrix.det_reindex_self eSplit.symm Bmat).symm
    have h_sub : Bmat.submatrix eSplit eSplit =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (A.map (algebraMap ℤ ℝ)) := by
      ext a b
      cases a with
      | inl u =>
        cases b with
        | inl v => cases u; cases v; simp [Bmat, eSplit]
        | inr k => simp [Bmat, eSplit, (ηH.symm k).2]
      | inr i =>
        cases b with
        | inl u => simp [Bmat, eSplit, (ηH.symm i).2]
        | inr j =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
            Bmat, Matrix.of_apply, eSplit, Equiv.coe_fn_mk, Sum.elim_inr,
            (ηH.symm i).2, (ηH.symm j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply,
            eq_intCast]
    rw [h_reindex, h_sub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    change |((algebraMap ℤ ℝ).mapMatrix A).det| = (hasseUnitIndex H : ℝ)
    rw [← RingHom.map_det (algebraMap ℤ ℝ) A, eq_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast, h_det_A]
  -- Compute `|MH.det| = 2 * d * regulator H` and `|MF.det| = d * regulator F`.
  have h_det_MH : |MH.det| = (2 * d : ℝ) * NumberField.Units.regulator H := by
    have h1 : (finrank ℚ H : ℝ) * NumberField.Units.regulator H = |MH.det| := by
      convert h_regH using 2
    rw [← h1, h_fin_H]; push_cast; rfl
  have h_det_MF : |MF.det| = (d : ℝ) * NumberField.Units.regulator F := by
    have h_sub_F : MF = (Matrix.of fun i (v : NumberField.InfinitePlace F) ↦
        if hi : i = v₀ then (v.mult : ℝ)
        else (v.mult : ℝ) * Real.log (v ((NumberField.Units.fundSystem F (ηF ⟨i, hi⟩) : 𝓞 F) : F))).submatrix
          (cmInfinitePlaceEquiv H) (cmInfinitePlaceEquiv H) := by
      ext i w
      simp only [MF, Matrix.submatrix_apply, Matrix.of_apply]
      by_cases hi : i = w₀
      · subst hi; simp [v₀]
      · have hne : cmInfinitePlaceEquiv H i ≠ v₀ := fun h ↦ hi ((cmInfinitePlaceEquiv H).injective h)
        simp only [hi, hne, ↓reduceDIte, ηF, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    have h_det_eq : MF.det = (Matrix.of fun i (v : NumberField.InfinitePlace F) ↦
        if hi : i = v₀ then (v.mult : ℝ)
        else (v.mult : ℝ) * Real.log (v ((NumberField.Units.fundSystem F (ηF ⟨i, hi⟩) : 𝓞 F) : F))).det := by
      rw [h_sub_F]
      have h_eq_re :
          (Matrix.of fun i (v : NumberField.InfinitePlace F) ↦
              if hi : i = v₀ then (v.mult : ℝ)
              else (v.mult : ℝ) * Real.log (v ((NumberField.Units.fundSystem F (ηF ⟨i, hi⟩) : 𝓞 F) : F))).submatrix
            (cmInfinitePlaceEquiv H) (cmInfinitePlaceEquiv H) =
          Matrix.reindex (cmInfinitePlaceEquiv H).symm (cmInfinitePlaceEquiv H).symm
            (Matrix.of fun i (v : NumberField.InfinitePlace F) ↦
              if hi : i = v₀ then (v.mult : ℝ)
              else (v.mult : ℝ) * Real.log (v ((NumberField.Units.fundSystem F (ηF ⟨i, hi⟩) : 𝓞 F) : F))) := rfl
      rw [h_eq_re]
      exact Matrix.det_reindex_self (cmInfinitePlaceEquiv H).symm _
    rw [h_det_eq]
    have h1 : (finrank ℚ F : ℝ) * NumberField.Units.regulator F =
        |(Matrix.of fun i (v : NumberField.InfinitePlace F) ↦
          if hi : i = v₀ then (v.mult : ℝ)
          else (v.mult : ℝ) * Real.log (v ((NumberField.Units.fundSystem F (ηF ⟨i, hi⟩) : 𝓞 F) : F))).det| := by
      convert h_regF using 2
    exact h1.symm
  -- Combine `|Bmat.det| * |MH.det| = 2 ^ d * |MF.det|`.
  have h_comb := congrArg (fun M : Matrix (NumberField.InfinitePlace H) (NumberField.InfinitePlace H) ℝ ↦ |M.det|) h_BM_eq
  rw [Matrix.det_mul, abs_mul, Matrix.det_smul, h_card_H, abs_mul,
    h_det_B, h_det_MH, h_det_MF, abs_of_pos (pow_pos (two_pos : (0 : ℝ) < 2) d)] at h_comb
  have hQ_ne : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
  have h_pow2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd_pos]
  rw [h_pow2] at h_comb
  field_simp [hQ_ne]
  have h_cancel : (2 * (d : ℝ)) * (NumberField.Units.regulator H * (hasseUnitIndex H : ℝ)) =
      (2 * (d : ℝ)) * ((2 : ℝ) ^ (d - 1) * NumberField.Units.regulator F) := by linarith
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hd_ne) h_cancel

end HasseUnitIndex

/-! ### 3. Exact Dedekind zeta residue quotient for CM fields (`H5.2`) -/

section DedekindZetaQuotient

/-- Every totally real number field `F` has `NumberField.Units.torsionOrder F = 2`
(the only roots of unity in `ℝ` are `±1`). -/
theorem torsionOrder_eq_two_of_isTotallyReal (F : Type) [Field F] [NumberField F]
    [IsTotallyReal F] : NumberField.Units.torsionOrder F = 2 := by
  have h_neg1_mem : (-1 : (𝓞 F)ˣ) ∈ NumberField.Units.torsion F :=
    (NumberField.Units.mem_torsion F).mpr fun w ↦ by
      change w (-1 : F) = 1
      rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
  have h_eq : (NumberField.Units.torsion F : Set (𝓞 F)ˣ) = {1, -1} := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      obtain ⟨v⟩ : Nonempty (NumberField.InfinitePlace F) := inferInstance
      have h_real : NumberField.ComplexEmbedding.IsReal v.embedding :=
        NumberField.InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal v)
      have h_conj : star (v.embedding ((u : 𝓞 F) : F)) = v.embedding ((u : 𝓞 F) : F) :=
        RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp h_real) ((u : 𝓞 F) : F)
      have h_im : (v.embedding ((u : 𝓞 F) : F)).im = 0 :=
        Complex.conj_eq_iff_im.mp h_conj
      have h_norm : ‖v.embedding ((u : 𝓞 F) : F)‖ = 1 := by
        rw [v.norm_embedding_eq]
        exact (NumberField.Units.mem_torsion F).mp hu v
      have h_re_abs : |(v.embedding ((u : 𝓞 F) : F)).re| = 1 := by
        have h1 : v.embedding ((u : 𝓞 F) : F) = ((v.embedding ((u : 𝓞 F) : F)).re : ℂ) :=
          Complex.ext rfl (by simp [h_im])
        rw [h1, Complex.norm_real, Real.norm_eq_abs] at h_norm
        exact h_norm
      rcases (abs_eq (zero_le_one' ℝ)).mp h_re_abs with h1 | hm1
      · left
        apply Units.ext; apply Subtype.ext
        change ((u : 𝓞 F) : F) = 1
        exact v.embedding.injective (Complex.ext (by simp [h1]) (by simp [h_im]))
      · right
        apply Units.ext; apply Subtype.ext
        change ((u : 𝓞 F) : F) = -1
        exact v.embedding.injective (Complex.ext (by simp [hm1]) (by simp [h_im]))
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact h_neg1_mem
  have h_ne : (1 : (𝓞 F)ˣ) ≠ -1 := by
    intro h
    have h1 : (1 : F) = -1 := by
      have := congrArg (fun u : (𝓞 F)ˣ ↦ ((u : 𝓞 F) : F)) h
      simpa using this
    exact two_ne_zero (show (2 : F) = 0 by linear_combination h1)
  rw [NumberField.Units.torsionOrder,
    show Nat.card (NumberField.Units.torsion F) =
      Nat.card (NumberField.Units.torsion F : Set (𝓞 F)ˣ) from rfl,
    Nat.card_coe_set_eq, h_eq, Set.ncard_pair h_ne]

/-- **Exact CM Dedekind zeta residue quotient (H5.2):** for any CM field `H` with maximal totally
real subfield `F = maximalRealSubfield H` (`d = [F : ℚ]`):
`dedekindZeta_residue H / dedekindZeta_residue F =
  (2 * π) ^ d * classNumber H / (hasseUnitIndex H * torsionOrder H * classNumber F * √(|discr H| / |discr F|))`. -/
theorem dedekindZeta_residue_cm_div_eq (H : Type) [Field H] [NumberField H] [IsCMField H] :
    NumberField.dedekindZeta_residue H / NumberField.dedekindZeta_residue (maximalRealSubfield H) =
      (2 * Real.pi) ^ finrank ℚ (maximalRealSubfield H) * (NumberField.classNumber H : ℝ) /
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) *
          (NumberField.classNumber (maximalRealSubfield H) : ℝ) *
          Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
            ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ))) := by
  have hd_pos : 0 < finrank ℚ (maximalRealSubfield H) := Module.finrank_pos
  have hr1_H : NumberField.InfinitePlace.nrRealPlaces H = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)) hw⟩
  have hr2_H : NumberField.InfinitePlace.nrComplexPlaces H = finrank ℚ (maximalRealSubfield H) := by
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank H
    have h2 : finrank ℚ H = 2 * finrank ℚ (maximalRealSubfield H) := by
      have hm := Module.finrank_mul_finrank ℚ (maximalRealSubfield H) H
      rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield H) H, mul_comm] at hm
      exact hm.symm
    omega
  have hr2_F : NumberField.InfinitePlace.nrComplexPlaces (maximalRealSubfield H) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨v, hv⟩ ↦
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hv) (IsTotallyReal.isReal v)⟩
  have hr1_F : NumberField.InfinitePlace.nrRealPlaces (maximalRealSubfield H) =
      finrank ℚ (maximalRealSubfield H) := by
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (maximalRealSubfield H)
    omega
  have hw_F : NumberField.Units.torsionOrder (maximalRealSubfield H) = 2 :=
    torsionOrder_eq_two_of_isTotallyReal (maximalRealSubfield H)
  have hreg_H := regulator_cm_eq H
  have hreg_F_ne : NumberField.Units.regulator (maximalRealSubfield H) ≠ 0 :=
    NumberField.Units.regulator_ne_zero (maximalRealSubfield H)
  have hQ_ne : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
  have hwH_ne : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
  have hhF_ne : (NumberField.classNumber (maximalRealSubfield H) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.classNumber_ne_zero (maximalRealSubfield H))
  have hdH_pos : (0 : ℝ) < (NumberField.discr H).natAbs :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero H))
  have hdF_pos : (0 : ℝ) < (NumberField.discr (maximalRealSubfield H)).natAbs :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero (maximalRealSubfield H)))
  have hpow2 : (2 : ℝ) ^ finrank ℚ (maximalRealSubfield H) =
      2 * (2 : ℝ) ^ (finrank ℚ (maximalRealSubfield H) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd_pos]
  rw [NumberField.dedekindZeta_residue, NumberField.dedekindZeta_residue,
    hr1_H, hr2_H, hr1_F, hr2_F, hw_F, hreg_H, Real.sqrt_div hdH_pos.le]
  have h_abs_H : (|(NumberField.discr H : ℝ)|) = ((NumberField.discr H).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h_abs_F : (|(NumberField.discr (maximalRealSubfield H) : ℝ)|) =
      ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  simp only [pow_zero, one_mul, mul_one, h_abs_H, h_abs_F, Nat.cast_ofNat]
  rw [hpow2]
  have hp2_ne : (2 : ℝ) ^ (finrank ℚ (maximalRealSubfield H) - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsH_ne : Real.sqrt ((NumberField.discr H).natAbs : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdH_pos).ne'
  have hsF_ne : Real.sqrt ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 hdF_pos).ne'
  generalize (2 * Real.pi) ^ finrank ℚ (maximalRealSubfield H) = piD
  generalize (2 : ℝ) ^ (finrank ℚ (maximalRealSubfield H) - 1) = p2 at hp2_ne ⊢
  generalize (hasseUnitIndex H : ℝ) = Q at hQ_ne ⊢
  generalize (NumberField.Units.torsionOrder H : ℝ) = wH at hwH_ne ⊢
  generalize (NumberField.classNumber H : ℝ) = hH
  generalize (NumberField.classNumber (maximalRealSubfield H) : ℝ) = hF at hhF_ne ⊢
  generalize NumberField.Units.regulator (maximalRealSubfield H) = rF at hreg_F_ne ⊢
  generalize Real.sqrt ((NumberField.discr H).natAbs : ℝ) = sH at hsH_ne ⊢
  generalize Real.sqrt ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ) = sF at hsF_ne ⊢
  field_simp [hp2_ne, hQ_ne, hwH_ne, hhF_ne, hreg_F_ne, hsH_ne, hsF_ne]

private lemma tendsto_dedekindZeta_div (K₁ K₂ : Type) [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] :
    Filter.Tendsto
      (fun s : ℝ ↦ NumberField.dedekindZeta K₁ s / NumberField.dedekindZeta K₂ s)
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((NumberField.dedekindZeta_residue K₁ / NumberField.dedekindZeta_residue K₂ : ℝ) : ℂ)) := by
  rw [Complex.ofReal_div]
  have h1 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K₁
  have h2 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K₂
  have h_div := h1.div h2 (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K₂))
  refine h_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : ((s : ℂ) - 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith [Set.mem_Ioi.mp hs]
  exact mul_div_mul_left (NumberField.dedekindZeta K₁ (s : ℂ))
    (NumberField.dedekindZeta K₂ (s : ℂ)) hs1

/-- **Analytic limit at `s → 1⁺` of `ζ_H(s) / ζ_{H⁺}(s)` (H5.2):**
follows unconditionally from Mathlib's `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` and
`dedekindZeta_residue_cm_div_eq`. -/
theorem tendsto_dedekindZeta_cm_div (H : Type) [Field H] [NumberField H] [IsCMField H] :
    Filter.Tendsto
      (fun s : ℝ ↦ NumberField.dedekindZeta H s /
        NumberField.dedekindZeta (maximalRealSubfield H) s)
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((((2 * Real.pi) ^ finrank ℚ (maximalRealSubfield H) * (NumberField.classNumber H : ℝ) /
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) *
          (NumberField.classNumber (maximalRealSubfield H) : ℝ) *
          Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
            ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ))) : ℝ) : ℂ))) := by
  rw [← dedekindZeta_residue_cm_div_eq H]
  exact tendsto_dedekindZeta_div H (maximalRealSubfield H)

/-! ### 4. Minus-part Analytic Class Number Formula (`H5.3`, Washington Thm 4.17 / DK §5 / DKSW §2.5) -/

/-- **Analytic Class Number Formula for CM minus parts (`H5`, Washington Thm 4.17 / DK §5 / DKSW §2.5):**
if a finite product `L1` of odd `L`-values at `s = 1` agrees with `lim_{s → 1⁺} ζ_H(s) / ζ_{H⁺}(s)`
(i.e. `dedekindZeta_residue H / dedekindZeta_residue H⁺`) and the corresponding product `L0` at
`s = 0` satisfies the combined `s = 0 ↔ 1` functional-equation / conductor-discriminant identity
`L0 = (√(|d_H| / |d_{H⁺}|) / π ^ [H⁺ : ℚ]) * L1`, then:
`L0 = 2 ^ [H⁺ : ℚ] * classNumber H / (hasseUnitIndex H * torsionOrder H * classNumber H⁺)`. -/
theorem odd_L_zero_prod_eq_relativeClassNumber (H : Type) [Field H] [NumberField H] [IsCMField H]
    {L0 L1 : ℝ}
    (h_res : L1 = NumberField.dedekindZeta_residue H /
      NumberField.dedekindZeta_residue (maximalRealSubfield H))
    (h_fe : L0 = Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
        ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
        Real.pi ^ finrank ℚ (maximalRealSubfield H) * L1) :
    L0 = (2 : ℝ) ^ finrank ℚ (maximalRealSubfield H) * (NumberField.classNumber H : ℝ) /
      ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) *
        (NumberField.classNumber (maximalRealSubfield H) : ℝ)) := by
  let F := maximalRealSubfield H
  have hdH_pos : (0 : ℝ) < (NumberField.discr H).natAbs :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero H))
  have hdF_pos : (0 : ℝ) < (NumberField.discr F).natAbs :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero F))
  have hQ_ne : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
  have hwH_ne : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
  have hhF_ne : (NumberField.classNumber F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.classNumber_ne_zero F)
  have hsqrt_ne : Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
      ((NumberField.discr F).natAbs : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos hdH_pos hdF_pos)).ne'
  have hpi_ne : Real.pi ^ finrank ℚ F ≠ 0 := pow_ne_zero _ Real.pi_pos.ne'
  rw [h_fe, h_res, dedekindZeta_residue_cm_div_eq H, mul_pow]
  field_simp [hQ_ne, hwH_ne, hhF_ne, hsqrt_ne, hpi_ne]
  exact mul_div_mul_left _ _ hsqrt_ne

/-- **Smoothed `(Σ, Σ')`-version of the CM minus-part analytic class number formula (for `S1` & `S2`):**
multiplying `L0` by any Euler/smoothing factor product `E_fac` scales the relative class number
formula identically. -/
theorem smoothed_odd_L_zero_prod_eq (H : Type) [Field H] [NumberField H] [IsCMField H]
    {L0 L1 E_fac : ℝ}
    (h_res : L1 = NumberField.dedekindZeta_residue H /
      NumberField.dedekindZeta_residue (maximalRealSubfield H))
    (h_fe : L0 = Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
        ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
        Real.pi ^ finrank ℚ (maximalRealSubfield H) * L1) :
    E_fac * L0 = E_fac * ((2 : ℝ) ^ finrank ℚ (maximalRealSubfield H) *
      (NumberField.classNumber H : ℝ) /
      ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) *
        (NumberField.classNumber (maximalRealSubfield H) : ℝ))) := by
  rw [odd_L_zero_prod_eq_relativeClassNumber H h_res h_fe]

end DedekindZetaQuotient

/-! ### 5. Unconditional abelian CM minus-part formula and general `Σ_c`-depletion (`H5.4`) -/

section UnconditionalAbelianCMFormula

open New

/-- **Unconditional signed CM minus-part Analytic Class Number Formula (`H5`, Washington Thm 4.17):**
for ANY CM field `H` and ANY function `L_minus : ℂ → ℂ` holomorphic on `{s : ℂ | -1 < s.re}`
satisfying `ζ_H(s) = ζ_{H⁺}(s) · L_minus s` on `1 < s.re`:
`L_minus 0 = 2 ^ [H⁺ : ℚ] * classNumber H / (hasseUnitIndex H * torsionOrder H * classNumber H⁺)`.
Requires zero Conductor–Discriminant input and zero separate functional-equation hypothesis. -/
theorem cm_entireQuotient_zero_eq_relativeClassNumber
    (H : Type) [Field H] [NumberField H] [IsCMField H]
    {L_minus : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L_minus {s : ℂ | -1 < s.re})
    (hL_eq : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta H s =
        NumberField.dedekindZeta (maximalRealSubfield H) s * L_minus s) :
    L_minus 0 =
      (((2 : ℝ) ^ finrank ℚ (maximalRealSubfield H) * (NumberField.classNumber H : ℝ) /
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) *
          (NumberField.classNumber (maximalRealSubfield H) : ℝ)) : ℝ) : ℂ) := by
  rw [New.cm_entireQuotient_zero_eq H hL_diff hL_eq]
  congr 1
  exact odd_L_zero_prod_eq_relativeClassNumber H rfl rfl

private lemma finite_finPlace_above {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (v : FinPlace K) :
    ({u : FinPlace L | u.below K = v} : Set (FinPlace L)).Finite := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : FinPlace L, w₀.below K = v := by
    obtain ⟨P, _, hP_prime, hP_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 L))
        (by simp [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))])
    have hP_ne : P ≠ ⊥ := by
      intro hbot
      have h0 : v.asIdeal = ⊥ := by
        rw [← hP_under, hbot]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
      exact v.ne_bot h0
    refine ⟨⟨P, hP_prime, hP_ne⟩, ?_⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext hP_under
  have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := K) (L := L) (w := w₀)
  rw [hw₀] at hefg
  refine Set.finite_of_ncard_ne_zero fun h0 ↦ ?_
  rw [h0, zero_mul] at hefg
  exact Module.finrank_pos.ne hefg

private lemma card_quotient_decompGroup_eq_ncard_above {F L : Type} [Field F] [EmbeddedNumberField F]
    [Field L] [EmbeddedNumberField L] [Algebra F L] [IsScalarTower F L Ω] [IsGalois F L]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup L Ω]
    (v : FinPlace F) :
    Nat.card ((Gal(Ω/F) ⧸ U.toSubgroup) ⧸
        (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) =
      {u : FinPlace L | u.below F = v}.ncard := by
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let A := placeOver v
  let D_v : Subgroup G := (decompGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
  obtain ⟨w₀, hw₀, hw₀_below⟩ := v.isPlaceOver_placeOver.exists_above (L := L)
  have : Fact U.toSubgroup.IsOpen := ⟨U.isOpen'⟩
  have h1 := v.isPlaceOver_placeOver.relIndex_decompGroup_eq U.toSubgroup hw₀
  have hcard_D : Nat.card D_v = w₀.asIdeal.ramificationIdx (𝓞 F) * w₀.asIdeal.inertiaDeg (𝓞 F) := by
    let resD : decompGroup Gal(Ω/F) A →* D_v :=
      ((QuotientGroup.mk' U.toSubgroup).comp (decompGroup Gal(Ω/F) A).subtype).codRestrict D_v
        fun g ↦ ⟨g.1, g.2, rfl⟩
    have hsurj : Function.Surjective resD := by
      rintro ⟨_, g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
    have hker : resD.ker = U.toSubgroup.subgroupOf (decompGroup Gal(Ω/F) A) := by
      ext ⟨g, hg⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      exact ⟨fun h ↦ (QuotientGroup.eq_one_iff g).1 (congrArg Subtype.val h),
        fun h ↦ Subtype.ext ((QuotientGroup.eq_one_iff g).2 h)⟩
    have h2 : Nat.card D_v = U.toSubgroup.relIndex (decompGroup Gal(Ω/F) A) := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card, ← hker]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective resD hsurj).toEquiv).symm
    exact h2.trans h1
  have hcard_G : Nat.card G = finrank F L := by
    rw [← Subgroup.index_eq_card]
    exact (eq_fixingSubgroup_of_isProGalois (K := F) (L := L) (V := U.toSubgroup)).2
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup D_v
  have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) (L := L) (w := w₀)
  rw [hw₀_below] at hefg
  have hef_pos : 0 < w₀.asIdeal.ramificationIdx (𝓞 F) * w₀.asIdeal.inertiaDeg (𝓞 F) :=
    mul_pos (w₀.asIdeal.ramificationIdx_pos (𝓞 F)) (w₀.asIdeal.inertiaDeg_pos (𝓞 F))
  rw [hcard_G, hcard_D] at hlag
  exact Nat.eq_of_mul_eq_mul_right hef_pos (hlag.symm.trans hefg.symm)

private lemma decomp_mod_inertia_zpowers {F : Type} [Field F] [EmbeddedNumberField F]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)] (v : FinPlace F) :
    let G := Gal(Ω/F) ⧸ U.toSubgroup
    let A := placeOver v
    let I_v : Subgroup G := (inertiaGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
    let D_v : Subgroup G := (decompGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
    let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
    let φ_G : G := QuotientGroup.mk φ
    I_v ≤ D_v ∧ φ_G ∈ D_v ∧
      ∀ d ∈ D_v, ∃ i ∈ I_v, ∃ n : ℤ, d = i * φ_G ^ n := by
  intro G A I_v D_v φ φ_G
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  have hφ : IsFrob A v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec
  have hID : I_v ≤ D_v := Subgroup.map_mono fun _ hg ↦ hg.1
  have hφD : φ_G ∈ D_v := ⟨φ, hφ.1, rfl⟩
  refine ⟨hID, hφD, fun d hd ↦ ?_⟩
  let V : Subgroup Gal(Ω/F) := (U.toSubgroup ⊔ inertiaGroup Gal(Ω/F) A) ⊔ Subgroup.zpowers φ
  have hV_open : V.IsOpen := Subgroup.isOpen_mono (le_sup_left.trans le_sup_left) U.isOpen'
  have hD_le_V : decompGroup Gal(Ω/F) A ≤ V :=
    v.isPlaceOver_placeOver.decompGroup_le hφ hV_open (le_sup_right.trans le_sup_left)
      ((le_sup_right : Subgroup.zpowers φ ≤ V) (Subgroup.mem_zpowers φ))
  obtain ⟨g, hgD, rfl⟩ := hd
  have hgV : g ∈ V := hD_le_V hgD
  have h_in_sup : QuotientGroup.mk (s := U.toSubgroup) g ∈ I_v ⊔ Subgroup.zpowers φ_G := by
    have hmap : V.map (QuotientGroup.mk' U.toSubgroup) = I_v ⊔ Subgroup.zpowers φ_G := by
      rw [Subgroup.map_sup, Subgroup.map_sup]
      have hUbot : U.toSubgroup.map (QuotientGroup.mk' U.toSubgroup) = ⊥ := by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_bot]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact (QuotientGroup.eq_one_iff u).2 hu
        · rintro rfl; exact ⟨1, U.toSubgroup.one_mem, map_one _⟩
      have hφmap : (Subgroup.zpowers φ).map (QuotientGroup.mk' U.toSubgroup) = Subgroup.zpowers φ_G := by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (map_zpow (QuotientGroup.mk' U.toSubgroup) φ n).symm⟩
        · rintro ⟨n, rfl⟩; exact ⟨φ ^ n, ⟨n, rfl⟩, map_zpow (QuotientGroup.mk' U.toSubgroup) φ n⟩
      rw [hUbot, bot_sup_eq, hφmap]
    rw [← hmap]
    exact ⟨g, hgV, rfl⟩
  obtain ⟨i, hi, _, ⟨n, rfl⟩, hmul⟩ := Subgroup.mem_sup.1 h_in_sup
  exact ⟨i, hi, n, hmul.symm⟩

/-- **General ramified-or-inert `Σ_c`-depletion identity (H5.4, DKSW §2.5, all primes incl. `v ∣ 2`):**
for EVERY finite abelian CM extension `H / F` (`U, c, U_plus`) and EVERY finite place `v : FinPlace F`
(ramified OR unramified in `H / F`) whose decomposition group contains complex conjugation `c`:
`(∏_{ψ odd} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) *`
`  (∏_{w ∣ v} e(w | w⁺)) = 2 ^ #{w ∣ v}`.
In particular:
* if `v` is inert in `H / H⁺` (`c ∉ I_v`), then `e(w | w⁺) = 1` and `∏_{ψ odd} (1 - ψ(v)) = 2 ^ #{w ∣ v}`;
* if `v` is ramified in `H / H⁺` (`c ∈ I_v`), then `e(w | w⁺) = 2` and `∏_{ψ odd} (1 - ψ(v)) = 1`.
In BOTH cases the product equals `2 ^ #{w ∣ v}` identically, matching the `S`-localization kernel ratio
in `ClassGroupMinusPart` / `SmoothedClassNumberMinus`. -/
theorem prod_odd_depletion_mul_ramificationIdx_eq_two_pow
    {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : FinPlace F}
    (hcd : c ∈ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    let S_v := (finite_finPlace_above (K := F) (L := H) v).toFinset
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) *
      (∏ w ∈ S_v, (w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) : ℂ)) =
      (2 : ℂ) ^ {u : FinPlace H | u.below F = v}.ncard := by
  intro hFinG hFintypeHom S_v
  let Hplus := maximalRealSubfield H
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let A := placeOver v
  let I_v : Subgroup G := (inertiaGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
  let D_v : Subgroup G := (decompGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
  let C : Subgroup G := Subgroup.zpowers c
  have hU_le : U.toSubgroup ≤ U_plus.toSubgroup := by
    rw [hU_plus]
    intro g hg
    change QuotientGroup.mk g ∈ C
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact C.one_mem
  have hC_le_D : C ≤ D_v := Subgroup.zpowers_le.2 hcd
  -- Show `#{u : FinPlace H | u.below F = v} = #{u⁺ : FinPlace H⁺ | u⁺.below F = v}`.
  have hncard_H_eq_Hp : {u : FinPlace H | u.below F = v}.ncard =
      {u : FinPlace Hplus | u.below F = v}.ncard := by
    rw [← card_quotient_decompGroup_eq_ncard_above (L := H) U v,
      ← card_quotient_decompGroup_eq_ncard_above (L := Hplus) U_plus v]
    let qMap : G →* Gal(Ω/F) ⧸ U_plus.toSubgroup :=
      QuotientGroup.map U.toSubgroup U_plus.toSubgroup (MonoidHom.id _) hU_le
    have hqMap_surj : Function.Surjective qMap := by
      intro y; induction y using QuotientGroup.induction_on with | H g => exact ⟨QuotientGroup.mk g, rfl⟩
    have hqMap_ker : qMap.ker = C := by
      ext x
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [MonoidHom.mem_ker]
        change QuotientGroup.mk (s := U_plus.toSubgroup) g = 1 ↔ _
        rw [QuotientGroup.eq_one_iff g, hU_plus]
        rfl
    let Dp : Subgroup (Gal(Ω/F) ⧸ U_plus.toSubgroup) :=
      (decompGroup Gal(Ω/F) A).map (QuotientGroup.mk' U_plus.toSubgroup)
    have hDp_eq : Dp = D_v.map qMap := by
      change (decompGroup Gal(Ω/F) A).map (qMap.comp (QuotientGroup.mk' U.toSubgroup)) = _
      rw [← Subgroup.map_map]
    have : Dp.Normal := by
      constructor
      intro n hn g
      obtain ⟨x, rfl⟩ := hqMap_surj g
      obtain ⟨y, rfl⟩ := hqMap_surj n
      have hcomm : qMap x * qMap y * (qMap x)⁻¹ = qMap y := by
        rw [← map_mul, ← map_inv, ← map_mul, mul_comm x y, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hcomm]
    let f : G →* (Gal(Ω/F) ⧸ U_plus.toSubgroup) ⧸ Dp := (QuotientGroup.mk' Dp).comp qMap
    have hf_surj : Function.Surjective f := (QuotientGroup.mk'_surjective Dp).comp hqMap_surj
    have hf_ker : f.ker = D_v := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, hDp_eq]
      constructor
      · rintro ⟨d, hd, hdx⟩
        have hx : x * d⁻¹ ∈ qMap.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hdx, mul_inv_cancel]
        rw [hqMap_ker] at hx
        have h1 : x = (x * d⁻¹) * d := by group
        rw [h1]
        exact D_v.mul_mem (hC_le_D hx) hd
      · intro hx
        exact ⟨x, hx, rfl⟩
    change Nat.card (G ⧸ D_v) = Nat.card ((Gal(Ω/F) ⧸ U_plus.toSubgroup) ⧸ Dp)
    rw [← hf_ker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
  -- Therefore EVERY `w ∈ S_v` is the unique prime of `H` above `w.below Hplus`, so `e * f = 2`.
  have h_ef_two : ∀ w ∈ S_v,
      w.asIdeal.ramificationIdx (𝓞 Hplus) * w.asIdeal.inertiaDeg (𝓞 Hplus) = 2 := by
    intro w hw
    have hw_below : w.below F = v := (Set.Finite.mem_toFinset _).1 hw
    have hfinH : ({u : FinPlace H | u.below F = v} : Set (FinPlace H)).Finite :=
      finite_finPlace_above v
    have hfinHp : ({u : FinPlace Hplus | u.below F = v} : Set (FinPlace Hplus)).Finite :=
      finite_finPlace_above v
    have hbelow_maps : ∀ u ∈ hfinH.toFinset, u.below Hplus ∈ hfinHp.toFinset := by
      intro u hu
      rw [Set.Finite.mem_toFinset] at hu ⊢
      change (u.below Hplus).below F = v
      have h1 : (u.below Hplus).below F = u.below F := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        change Ideal.comap (algebraMap (𝓞 F) (𝓞 Hplus))
            (Ideal.comap (algebraMap (𝓞 Hplus) (𝓞 H)) u.asIdeal) =
          Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) u.asIdeal
        rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      rw [h1, hu]
    have hbelow_surj : ∀ up ∈ hfinHp.toFinset, ∃ u ∈ hfinH.toFinset, u.below Hplus = up := by
      intro up hup
      rw [Set.Finite.mem_toFinset] at hup
      obtain ⟨P, _, hP_prime, hP_under⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral up.asIdeal (⊥ : Ideal (𝓞 H))
          (by simp [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 Hplus) (𝓞 H))])
      have hP_ne : P ≠ ⊥ := by
        intro hbot
        have h0 : up.asIdeal = ⊥ := by
          rw [← hP_under, hbot]
          exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 Hplus) (𝓞 H))
        exact up.ne_bot h0
      let u : FinPlace H := ⟨P, hP_prime, hP_ne⟩
      have hu_Hp : u.below Hplus = up := IsDedekindDomain.HeightOneSpectrum.ext hP_under
      have hu_F : u.below F = v := by
        have h1 : (u.below Hplus).below F = u.below F := by
          apply IsDedekindDomain.HeightOneSpectrum.ext
          change Ideal.comap (algebraMap (𝓞 F) (𝓞 Hplus))
              (Ideal.comap (algebraMap (𝓞 Hplus) (𝓞 H)) u.asIdeal) =
            Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) u.asIdeal
          rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        rw [← h1, hu_Hp, hup]
      exact ⟨u, (Set.Finite.mem_toFinset _).2 hu_F, hu_Hp⟩
    have hcard_eq : hfinH.toFinset.card = hfinHp.toFinset.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
      simpa using hncard_H_eq_Hp
    -- A surjection between finite sets of equal cardinality is injective!
    let belowFun : hfinH.toFinset → hfinHp.toFinset := fun u ↦ ⟨u.1.below Hplus, hbelow_maps u.1 u.2⟩
    have hbelow_bij : Function.Bijective belowFun :=
      (Fintype.bijective_iff_surjective_and_card belowFun).2
        ⟨fun up ↦ by
          obtain ⟨u, hu, heq⟩ := hbelow_surj up.1 up.2
          exact ⟨⟨u, hu⟩, Subtype.ext heq⟩,
         by simpa using hcard_eq⟩
    have hfib_sing : {u : FinPlace H | u.below Hplus = w.below Hplus} = {w} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hu
        have hu_F : u.below F = v := by
          have h1 : (u.below Hplus).below F = u.below F := by
            apply IsDedekindDomain.HeightOneSpectrum.ext
            change Ideal.comap (algebraMap (𝓞 F) (𝓞 Hplus))
                (Ideal.comap (algebraMap (𝓞 Hplus) (𝓞 H)) u.asIdeal) =
              Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) u.asIdeal
            rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
          have h2 : (w.below Hplus).below F = w.below F := by
            apply IsDedekindDomain.HeightOneSpectrum.ext
            change Ideal.comap (algebraMap (𝓞 F) (𝓞 Hplus))
                (Ideal.comap (algebraMap (𝓞 Hplus) (𝓞 H)) w.asIdeal) =
              Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal
            rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
          rw [← h1, hu, h2, hw_below]
        exact congrArg Subtype.val
          (hbelow_bij.1 (a₁ := ⟨u, (Set.Finite.mem_toFinset _).2 hu_F⟩)
            (a₂ := ⟨w, hw⟩) (Subtype.ext hu))
      · rintro rfl; rfl
    have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := Hplus) (L := H) (w := w)
    rw [hfib_sing, Set.ncard_singleton, one_mul,
      Algebra.IsQuadraticExtension.finrank_eq_two Hplus H] at hefg
    exact hefg
  -- Pick `w₀` below `A = placeOver v`; all `w ∈ S_v` share the same `e(w | H⁺)`!
  obtain ⟨w₀, hw₀, hw₀_below⟩ := v.isPlaceOver_placeOver.exists_above (L := H)
  have hw₀_mem : w₀ ∈ S_v := (Set.Finite.mem_toFinset _).2 hw₀_below
  have he_const : ∀ w ∈ S_v,
      w.asIdeal.ramificationIdx (𝓞 Hplus) = w₀.asIdeal.ramificationIdx (𝓞 Hplus) := by
    intro w hw
    have hw_below : w.below F = v := (Set.Finite.mem_toFinset _).1 hw
    have hw_lies : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw_below.symm⟩
    have hw₀_lies : w₀.asIdeal.LiesOver v.asIdeal := ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw₀_below.symm⟩
    have hwp_below : (w.below Hplus).below F = v := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      change Ideal.comap (algebraMap (𝓞 F) (𝓞 Hplus))
          (Ideal.comap (algebraMap (𝓞 Hplus) (𝓞 H)) w.asIdeal) = v.asIdeal
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw_below
    have hw₀p_below : (w₀.below Hplus).below F = v := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      change Ideal.comap (algebraMap (𝓞 F) (𝓞 Hplus))
          (Ideal.comap (algebraMap (𝓞 Hplus) (𝓞 H)) w₀.asIdeal) = v.asIdeal
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw₀_below
    have hwp_lies : (w.below Hplus).asIdeal.LiesOver v.asIdeal :=
      ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hwp_below.symm⟩
    have hw₀p_lies : (w₀.below Hplus).asIdeal.LiesOver v.asIdeal :=
      ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw₀p_below.symm⟩
    have hq_eq : w.q = w₀.q := by
      have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = w₀.asIdeal.inertiaDeg (𝓞 F) := by
        rw [← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(H/F),
          ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w₀.asIdeal Gal(H/F)]
      change w.asIdeal.absNorm = w₀.asIdeal.absNorm
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
        ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w₀.asIdeal, hf1]
    have hqp_eq : (w.below Hplus).q = (w₀.below Hplus).q := by
      have hf1 : (w.below Hplus).asIdeal.inertiaDeg (𝓞 F) = (w₀.below Hplus).asIdeal.inertiaDeg (𝓞 F) := by
        rw [← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal (w.below Hplus).asIdeal Gal(Hplus/F),
          ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal (w₀.below Hplus).asIdeal Gal(Hplus/F)]
      change (w.below Hplus).asIdeal.absNorm = (w₀.below Hplus).asIdeal.absNorm
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal (w.below Hplus).asIdeal,
        ← Ideal.absNorm_pow_inertiaDeg v.asIdeal (w₀.below Hplus).asIdeal, hf1]
    have hw_Hp_lies : w.asIdeal.LiesOver (w.below Hplus).asIdeal := ⟨rfl⟩
    have hw₀_Hp_lies : w₀.asIdeal.LiesOver (w₀.below Hplus).asIdeal := ⟨rfl⟩
    have hf_rel : w.asIdeal.inertiaDeg (𝓞 Hplus) = w₀.asIdeal.inertiaDeg (𝓞 Hplus) := by
      have h1 : (w.below Hplus).q ^ w.asIdeal.inertiaDeg (𝓞 Hplus) =
          (w.below Hplus).q ^ w₀.asIdeal.inertiaDeg (𝓞 Hplus) := by
        calc (w.below Hplus).asIdeal.absNorm ^ w.asIdeal.inertiaDeg (𝓞 Hplus)
            = w.asIdeal.absNorm := Ideal.absNorm_pow_inertiaDeg (w.below Hplus).asIdeal w.asIdeal
          _ = w₀.asIdeal.absNorm := hq_eq
          _ = (w₀.below Hplus).asIdeal.absNorm ^ w₀.asIdeal.inertiaDeg (𝓞 Hplus) :=
              (Ideal.absNorm_pow_inertiaDeg (w₀.below Hplus).asIdeal w₀.asIdeal).symm
          _ = (w.below Hplus).asIdeal.absNorm ^ w₀.asIdeal.inertiaDeg (𝓞 Hplus) :=
              congrArg (· ^ w₀.asIdeal.inertiaDeg (𝓞 Hplus)) hqp_eq.symm
      exact Nat.pow_right_injective (w.below Hplus).one_lt_q h1
    have hef1 := h_ef_two w hw
    have hef2 := h_ef_two w₀ hw₀_mem
    rw [hf_rel] at hef1
    exact Nat.eq_of_mul_eq_mul_right (w₀.asIdeal.inertiaDeg_pos (𝓞 Hplus)) (hef1.trans hef2.symm)
  have hS_card : S_v.card = {u : FinPlace H | u.below F = v}.ncard := by
    rw [← Set.ncard_coe_finset]
    simp [S_v]
  -- Split on whether `c ∈ I_v` (ramified in `H / H⁺`) or `c ∉ I_v` (inert in `H / H⁺`).
  by_cases hcI : c ∈ I_v
  · -- Case 1: `c ∈ I_v`. Every odd character is ramified at `v`, and `e(w₀ | H⁺) = 2`.
    have hprod_one : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) = 1 := by
      refine Finset.prod_eq_one fun ψ hψ ↦ ?_
      have hodd : ψ c ≠ 1 := (Finset.mem_filter.1 hψ).2
      have hram : ¬ inertiaGroup Gal(Ω/F) A ≤ QZChar.ker (pullbackQZChar U ψ) := by
        intro hle
        obtain ⟨g, hgI, hgc⟩ := hcI
        have hg_ker : (pullbackQZChar U ψ).val g = 0 := hle hgI
        have h1 : ψ c = 1 := by
          have : ψ (QuotientGroup.mk g) = 1 := by
            rw [← pullbackQZChar_apply U ψ g, QZChar.toHom_apply, hg_ker, ofAdd_zero]
          rwa [← hgc]
        exact hodd h1
      rw [QZChar.artinHeckeChar_prime_of_ramified _ hram, sub_zero]
    -- Show `e(w₀ | H⁺) = 2` by ruling out `f(w₀ | H⁺) = 2`: `y ↦ y ^ 2` lands in `ResField (w₀.below H⁺)`!
    have he_two : w₀.asIdeal.ramificationIdx (𝓞 Hplus) = 2 := by
      obtain ⟨g, hgI, hgc⟩ := hcI
      have hg_Uplus : g ∈ U_plus.toSubgroup := by
        rw [hU_plus]
        change QuotientGroup.mk' U.toSubgroup g ∈ C
        rw [hgc]
        exact Subgroup.mem_zpowers c
      have hg_notU : g ∉ U.toSubgroup := by
        intro hU
        exact hc1 (hgc.symm.trans ((QuotientGroup.eq_one_iff g).2 hU))
      -- `g` fixes `H⁺` pointwise and acts nontrivially on `H`, hence `g` acts as `star` on `H`.
      have hg_star : ∀ x : H, g • algebraMap H Ω x = algebraMap H Ω (star x) := by
        have hfix_Hp : ∀ y : Hplus, g • algebraMap Hplus Ω y = algebraMap Hplus Ω y := fun y ↦
          smul_algebraMap (⟨g, hg_Uplus⟩ : U_plus.toSubgroup) y
        have hU_fix : U.toSubgroup = fixingSubgroup Gal(Ω/F) (Set.range (algebraMap H Ω)) :=
          (eq_fixingSubgroup_of_isProGalois (K := F) (L := H) (V := U.toSubgroup)).1
        have hfixed_H : ∀ z : Ω, (∀ u ∈ U.toSubgroup, u • z = z) → ∃ y : H, z = algebraMap H Ω y := by
          intro z hz
          let LH : IntermediateField F Ω := (IsScalarTower.toAlgHom F H Ω).fieldRange
          have hU_LH : U.toSubgroup = fixingSubgroup Gal(Ω/F) (LH : Set Ω) := hU_fix
          have hz_LH : z ∈ fixedFieldOf (fixingSubgroup Gal(Ω/F) (LH : Set Ω)) := by
            intro ⟨u, hu⟩
            exact hz u (hU_LH.symm ▸ hu)
          rw [fixedFieldOf_fixingSubgroup] at hz_LH
          obtain ⟨y, hy⟩ := hz_LH
          exact ⟨y, hy.symm⟩
        have hstab_H : ∀ x : H, ∃ y : H, g • algebraMap H Ω x = algebraMap H Ω y := by
          intro x
          refine hfixed_H (g • algebraMap H Ω x) fun u hu ↦ ?_
          have hconj : g⁻¹ * u * g ∈ U.toSubgroup :=
            Subgroup.Normal.conj_mem' inferInstance u hu g
          have hfix_u : (g⁻¹ * u * g) • algebraMap H Ω x = algebraMap H Ω x :=
            smul_algebraMap (⟨g⁻¹ * u * g, hconj⟩ : U.toSubgroup) x
          calc u • (g • algebraMap H Ω x)
              = g • ((g⁻¹ * u * g) • algebraMap H Ω x) := by
                rw [mul_smul, mul_smul, smul_inv_smul]
            _ = g • algebraMap H Ω x := by rw [hfix_u]
        have hchoice : ∀ x : H, g • algebraMap H Ω x = algebraMap H Ω x ∨
            g • algebraMap H Ω x = algebraMap H Ω (star x) := by
          intro x
          obtain ⟨y, hy⟩ := hstab_H x
          have htr : x + star x ∈ Hplus :=
            New.mem_maximalRealSubfield_iff_star_eq.2 (by rw [star_add, star_star, add_comm])
          have hnm : x * star x ∈ Hplus :=
            New.mem_maximalRealSubfield_iff_star_eq.2 (by rw [star_mul, star_star, mul_comm])
          have hpoly : (y - x) * (y - star x) = 0 := by
            apply FaithfulSMul.algebraMap_injective H Ω
            have hsum_eq : algebraMap H Ω (x + star x) = g • algebraMap H Ω (x + star x) := by
              have h1 := hfix_Hp ⟨x + star x, htr⟩
              rw [IsScalarTower.algebraMap_apply Hplus H Ω] at h1
              exact h1.symm
            have hprod_eq : algebraMap H Ω (x * star x) = g • algebraMap H Ω (x * star x) := by
              have h1 := hfix_Hp ⟨x * star x, hnm⟩
              rw [IsScalarTower.algebraMap_apply Hplus H Ω] at h1
              exact h1.symm
            have hquad : y ^ 2 - (x + star x) * y + x * star x = 0 := by
              apply FaithfulSMul.algebraMap_injective H Ω
              have hx_quad : x * x - (x + star x) * x + x * star x = 0 := by ring
              have hgx := congrArg (fun z : Ω ↦ g • z) (congrArg (algebraMap H Ω) hx_quad)
              rw [map_add (algebraMap H Ω), map_sub (algebraMap H Ω), map_mul (algebraMap H Ω),
                map_mul (algebraMap H Ω), map_zero (algebraMap H Ω),
                smul_add, smul_sub, smul_mul', smul_mul', smul_zero,
                hy, ← hsum_eq, ← hprod_eq] at hgx
              rw [sq, map_add (algebraMap H Ω), map_sub (algebraMap H Ω), map_mul (algebraMap H Ω),
                map_mul (algebraMap H Ω), map_zero (algebraMap H Ω)]
              exact hgx
            calc algebraMap H Ω ((y - x) * (y - star x))
                = algebraMap H Ω (y ^ 2 - (x + star x) * y + x * star x) := by congr 1; ring
              _ = algebraMap H Ω 0 := by rw [hquad]
          rcases mul_eq_zero.1 hpoly with h1 | h2
          · left; rw [hy, sub_eq_zero.1 h1]
          · right; rw [hy, sub_eq_zero.1 h2]
        -- Pick `α : H` with `g • α ≠ α` (since `g ∉ U`), so `g • α = star α` and `star α ≠ α`.
        have hex : ∃ α : H, g • algebraMap H Ω α ≠ algebraMap H Ω α := by
          by_contra hall
          push Not at hall
          have hg_fix : g ∈ fixingSubgroup Gal(Ω/F) (Set.range (algebraMap H Ω)) := by
            rintro ⟨_, x, rfl⟩; exact hall x
          exact hg_notU (hU_fix.symm ▸ hg_fix)
        obtain ⟨α, hα_ne⟩ := hex
        have hα_star : g • algebraMap H Ω α = algebraMap H Ω (star α) :=
          (hchoice α).resolve_left hα_ne
        intro x
        rcases hchoice x with hx_fix | hx_star
        · by_cases hx_real : star x = x
          · rw [hx_real, hx_fix]
          · exfalso
            rcases hchoice (x + α) with hxa1 | hxa2
            · rw [map_add, smul_add, hx_fix] at hxa1
              exact hα_ne (add_left_cancel hxa1)
            · rw [map_add, smul_add, hx_fix, hα_star, star_add, map_add] at hxa2
              exact hx_real (FaithfulSMul.algebraMap_injective H Ω (add_right_cancel hxa2)).symm
        · exact hx_star
      -- Since `g ∈ inertiaGroup Gal(Ω/F) A`, `star x - x ∈ w₀.asIdeal` for every `x : 𝓞 H`!
      have hstar_sub_mem : ∀ x : 𝓞 H, star x - x ∈ w₀.asIdeal := by
        intro x
        rw [← hw₀]
        have hle : A.valuation (algebraMap H Ω (x : H)) ≤ 1 :=
          (A.valuation_le_one_iff _).mpr (Subring.isIntegrallyClosedIn_iff.mp inferInstance
            (x.2.map (algebraMap H Ω).toIntAlgHom).tower_top)
        have hdiff := hgI.2 (algebraMap H Ω (x : H)) hle
        rw [pow_one, hg_star] at hdiff
        have heq : algebraMap H Ω ((star x - x : 𝓞 H) : H) =
            algebraMap H Ω (star (x : H)) - algebraMap H Ω (x : H) := by
          have hsub : ((star x - x : 𝓞 H) : H) = star (x : H) - (x : H) := by
            change ((star x : 𝓞 H) : H) - (x : H) = star (x : H) - (x : H)
            rw [New.coe_star_ringOfIntegers]
          rw [hsub, map_sub]
        rwa [heq]
      -- Therefore in `L = 𝓞 H ⧸ w₀.asIdeal`, every square `y ^ 2` lies in the image of `𝓞 Hplus`!
      have h_f_one : w₀.asIdeal.inertiaDeg (𝓞 Hplus) = 1 := by
        let Lq := 𝓞 H ⧸ w₀.asIdeal
        let kq := 𝓞 Hplus ⧸ (w₀.below Hplus).asIdeal
        have := w₀.isMaximal
        have := (w₀.below Hplus).isMaximal
        let _ : Field Lq := Ideal.Quotient.field w₀.asIdeal
        let _ : Field kq := Ideal.Quotient.field (w₀.below Hplus).asIdeal
        have hfin_Lq : Finite Lq := Ideal.finiteQuotientOfFreeOfNeBot w₀.asIdeal w₀.ne_bot
        have hfin_kq : Finite kq :=
          Ideal.finiteQuotientOfFreeOfNeBot (w₀.below Hplus).asIdeal (w₀.below Hplus).ne_bot
        let inc : kq →+* Lq := Ideal.Quotient.lift (w₀.below Hplus).asIdeal
          ((Ideal.Quotient.mk w₀.asIdeal).comp (algebraMap (𝓞 Hplus) (𝓞 H))) fun a ha ↦ by
            rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
            exact ha
        let sqMap : Lqˣ →* Lqˣ := powMonoidHom 2
        have hrange_le : ∀ u : Lqˣ, ∃ t : kqˣ, Units.map inc.toMonoidHom t = sqMap u := by
          intro u
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := w₀.asIdeal) (u : Lq)
          have hxnm_mem : ((x : H) * star (x : H)) ∈ Hplus :=
            New.mem_maximalRealSubfield_iff_star_eq.2 (by rw [star_mul, star_star, mul_comm])
          have hxnm_int : IsIntegral ℤ (⟨(x : H) * star (x : H), hxnm_mem⟩ : Hplus) := by
            have hprod : IsIntegral ℤ ((x * star x : 𝓞 H) : H) := (x * star x).2
            obtain ⟨p, hp_mon, hp_ev⟩ := hprod
            refine ⟨p, hp_mon, Subtype.ext ?_⟩
            have h_hom := Polynomial.hom_eval₂ p (algebraMap ℤ Hplus) (algebraMap Hplus H)
              ⟨(x : H) * star (x : H), hxnm_mem⟩
            have h_comp : (algebraMap Hplus H).comp (algebraMap ℤ Hplus) = algebraMap ℤ H :=
              RingHom.ext fun _ ↦ map_intCast _ _
            rw [h_comp] at h_hom
            have hcoe : ((x * star x : 𝓞 H) : H) = (x : H) * star (x : H) := by
              change (x : H) * ((star x : 𝓞 H) : H) = (x : H) * star (x : H)
              rw [New.coe_star_ringOfIntegers]
            rw [hcoe] at hp_ev
            exact h_hom.trans hp_ev
          let y : 𝓞 Hplus := ⟨⟨(x : H) * star (x : H), hxnm_mem⟩, hxnm_int⟩
          have hy_eq : algebraMap (𝓞 Hplus) (𝓞 H) y = x * star x := by
            apply Subtype.ext
            change (x : H) * star (x : H) = (x : H) * ((star x : 𝓞 H) : H)
            rw [New.coe_star_ringOfIntegers]
          have hinc_y : inc (Ideal.Quotient.mk _ y) = (u : Lq) ^ 2 := by
            change Ideal.Quotient.mk w₀.asIdeal (algebraMap (𝓞 Hplus) (𝓞 H) y) = (u : Lq) ^ 2
            rw [hy_eq, ← hx, ← map_pow, Ideal.Quotient.eq]
            have hdiff : x * star x - x ^ 2 = x * (star x - x) := by ring
            rw [hdiff]
            exact Ideal.mul_mem_left _ x (hstar_sub_mem x)
          have hy_ne : Ideal.Quotient.mk (w₀.below Hplus).asIdeal y ≠ 0 := by
            intro h0
            have h1 : inc (Ideal.Quotient.mk _ y) = 0 := by rw [h0, map_zero]
            rw [hinc_y] at h1
            exact (pow_ne_zero 2 u.ne_zero) h1
          exact ⟨Units.mk0 _ hy_ne, Units.ext (by simpa [sqMap] using hinc_y)⟩
        have hker_le : Nat.card sqMap.ker ≤ 2 := by
          have hsub : (sqMap.ker : Set Lqˣ) ⊆ {1, -1} := by
            intro u hu
            have hsq : (u : Lq) ^ 2 = 1 := by
              simpa [sqMap, Units.val_pow_eq_pow_val] using congrArg Units.val hu
            rcases sq_eq_one_iff.1 hsq with h1 | hm1
            · left; exact Units.ext h1
            · right; exact Units.ext hm1
          calc Nat.card sqMap.ker
              = (sqMap.ker : Set Lqˣ).ncard := by rw [← Nat.card_coe_set_eq]; rfl
            _ ≤ ({(1 : Lqˣ), -1} : Set Lqˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ ({(-1 : Lqˣ)} : Set Lqˣ).ncard + 1 := Set.ncard_insert_le _ _
            _ = 2 := by rw [Set.ncard_singleton]
        have hrange_card : Nat.card sqMap.range ≤ Nat.card kqˣ := by
          let f_inc : kqˣ →* Lqˣ := Units.map inc.toMonoidHom
          have hle : sqMap.range ≤ f_inc.range := by
            rintro _ ⟨u, rfl⟩
            exact hrange_le u
          have h1 : Nat.card sqMap.range ≤ Nat.card f_inc.range :=
            Subgroup.card_le_of_le hle
          have h2 : Nat.card f_inc.range ≤ Nat.card kqˣ := by
            have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f_inc.ker
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f_inc).toEquiv] at hlag
            exact Nat.le_of_dvd Nat.card_pos ⟨Nat.card f_inc.ker, hlag⟩
          exact h1.trans h2
        have hcard_Lq_units : Nat.card Lqˣ ≤ 2 * Nat.card kqˣ := by
          have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup sqMap.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sqMap).toEquiv] at hlag
          rw [hlag, mul_comm]
          exact Nat.mul_le_mul hker_le hrange_card
        have hLq_q : Nat.card Lq = w₀.q := (Ideal.absNorm_apply w₀.asIdeal).symm
        have hkq_q : Nat.card kq = (w₀.below Hplus).q :=
          (Ideal.absNorm_apply (w₀.below Hplus).asIdeal).symm
        have hu_Lq : Nat.card Lqˣ = w₀.q - 1 := by
          let _ : Fintype Lq := Fintype.ofFinite Lq
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hLq_q]
        have hu_kq : Nat.card kqˣ = (w₀.below Hplus).q - 1 := by
          let _ : Fintype kq := Fintype.ofFinite kq
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hkq_q]
        rw [hu_Lq, hu_kq] at hcard_Lq_units
        have hw₀_Hp_lies : w₀.asIdeal.LiesOver (w₀.below Hplus).asIdeal := ⟨rfl⟩
        have hq_pow : (w₀.below Hplus).q ^ w₀.asIdeal.inertiaDeg (𝓞 Hplus) = w₀.q :=
          Ideal.absNorm_pow_inertiaDeg (w₀.below Hplus).asIdeal w₀.asIdeal
        have hef := h_ef_two w₀ hw₀_mem
        have hf_pos : 0 < w₀.asIdeal.inertiaDeg (𝓞 Hplus) := w₀.asIdeal.inertiaDeg_pos (𝓞 Hplus)
        have hf_le : w₀.asIdeal.inertiaDeg (𝓞 Hplus) ≤ 2 :=
          Nat.le_of_dvd (by norm_num) ⟨w₀.asIdeal.ramificationIdx (𝓞 Hplus), by rw [mul_comm]; exact hef.symm⟩
        by_contra hf_ne
        have hf_two : w₀.asIdeal.inertiaDeg (𝓞 Hplus) = 2 := by omega
        rw [hf_two] at hq_pow
        have hq_ge : 2 ≤ (w₀.below Hplus).q := (w₀.below Hplus).one_lt_q
        rw [← hq_pow] at hcard_Lq_units
        have hq_sq : 4 ≤ (w₀.below Hplus).q ^ 2 := by nlinarith
        zify [show 1 ≤ (w₀.below Hplus).q ^ 2 by omega, show 1 ≤ (w₀.below Hplus).q by omega]
          at hcard_Lq_units
        nlinarith
      have hef := h_ef_two w₀ hw₀_mem
      rw [h_f_one, mul_one] at hef
      exact hef
    rw [hprod_one, one_mul]
    calc (∏ w ∈ S_v, (w.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ))
        = ∏ w ∈ S_v, (2 : ℂ) := Finset.prod_congr rfl fun w hw ↦ by rw [he_const w hw, he_two]; rfl
      _ = (2 : ℂ) ^ S_v.card := Finset.prod_const (2 : ℂ)
      _ = (2 : ℂ) ^ {u : FinPlace H | u.below F = v}.ncard := by rw [hS_card]
  · -- Case 2: `c ∉ I_v`. Then `e(w₀ | H⁺) = 1`, and the unramified odd characters descend to `G / I_v`.
    have he_one : w₀.asIdeal.ramificationIdx (𝓞 Hplus) = 1 := by
      have hw₀p : IsPlaceOver A (w₀.below Hplus) := hw₀.isPlaceOver_below
      let U_sub : Subgroup U_plus.toSubgroup := U.toSubgroup.subgroupOf U_plus.toSubgroup
      have : Fact U_sub.IsOpen := ⟨U.isOpen'.preimage continuous_subtype_val⟩
      let eSub : U_sub ≃* U.toSubgroup :=
        { toFun := fun g ↦ ⟨g.1.1, g.2⟩
          invFun := fun g ↦ ⟨⟨g.1, hU_le g.2⟩, g.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have : IsGaloisGroup U_sub H Ω := IsGaloisGroup.of_mulEquiv eSub fun _ _ ↦ rfl
      have : IsProGalois U_sub H Ω :=
        ⟨fun x ↦ ((IsProGalois.isOpen_stabilizer (Γ := U.toSubgroup) (K := H) x).preimage
          (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk fun g ↦ g.2))⟩
      refine hw₀p.ramificationIdx_eq_one_of_inertiaGroup_le (Γ := U_plus.toSubgroup) U_sub hw₀ ?_
      rintro ⟨g, hg_Uplus⟩ hgI
      change g ∈ U.toSubgroup
      have hgI_F : g ∈ inertiaGroup Gal(Ω/F) A := hgI
      have hmk_I : QuotientGroup.mk (s := U.toSubgroup) g ∈ I_v := ⟨g, hgI_F, rfl⟩
      have hmk_C : QuotientGroup.mk (s := U.toSubgroup) g ∈ C := by
        rw [hU_plus] at hg_Uplus; exact hg_Uplus
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmk_C
      have hpow : c ^ k = 1 ∨ c ^ k = c := by
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left
          rw [show m + m = 2 * m by ring, zpow_mul, zpow_ofNat, sq, hc2, one_zpow]
        · right
          rw [zpow_add, zpow_mul, zpow_ofNat, sq, hc2, one_zpow, one_mul, zpow_one]
      rcases hpow with h1 | hc'
      · rw [h1] at hk
        exact (QuotientGroup.eq_one_iff g).1 hk.symm
      · rw [hc'] at hk
        exact absurd (hk ▸ hmk_I) hcI
    have hram_prod_one : (∏ w ∈ S_v, (w.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ)) = 1 :=
      Finset.prod_eq_one fun w hw ↦ by rw [he_const w hw, he_one]; simp
    rw [hram_prod_one, mul_one]
    -- Descend to `Gbar := G ⧸ I_v` with involution `cbar = mk c ≠ 1` and generator `φbar` of `D_v / I_v`.
    let Gbar := G ⧸ I_v
    let : Fintype Gbar := Fintype.ofFinite Gbar
    let : Fintype (Gbar →* Multiplicative QZ) := Fintype.ofFinite _
    let cbar : Gbar := QuotientGroup.mk c
    have hcbar2 : cbar * cbar = 1 := by
      change QuotientGroup.mk (c * c) = 1
      rw [hc2, QuotientGroup.mk_one]
    have hcbar1 : cbar ≠ 1 := fun h ↦ hcI ((QuotientGroup.eq_one_iff c).1 h)
    let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
    have hφ : IsFrob A v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec
    let φ_G : G := QuotientGroup.mk φ
    let φbar : Gbar := QuotientGroup.mk φ_G
    obtain ⟨hID, hφD, hdecomp⟩ := decomp_mod_inertia_zpowers U v
    have hDbar_eq : D_v.map (QuotientGroup.mk' I_v) = Subgroup.zpowers φbar := by
      apply le_antisymm
      · rintro _ ⟨d, hd, rfl⟩
        obtain ⟨i, hi, n, rfl⟩ := hdecomp d hd
        change QuotientGroup.mk (s := I_v) (i * φ_G ^ n) ∈ Subgroup.zpowers φbar
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff i).2 hi, one_mul, QuotientGroup.mk_zpow]
        exact Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩
      · exact Subgroup.zpowers_le.2 ⟨φ_G, hφD, rfl⟩
    have hcbar_mem : cbar ∈ Subgroup.zpowers φbar := by
      rw [← hDbar_eq]; exact ⟨c, hcd, rfl⟩
    -- Unramified odd characters of `G` biject with odd characters of `Gbar`; ramified ones contribute `1`.
    have hprod_filter :
        (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
            (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker),
            (1 - (qzToComplex (ψ φ_G) : ℂ)) := by
      have hsub : (Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker)) ⊆
          Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1) := by
        intro ψ hψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
        exact hψ.1
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
        have hI_le : I_v ≤ ψ.ker := (Finset.mem_filter.1 hψ).2.2
        have hunr : inertiaGroup Gal(Ω/F) A ≤ QZChar.ker (pullbackQZChar U ψ) := by
          intro g hg
          rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply]
          exact MonoidHom.mem_ker.1 (hI_le ⟨g, hg, rfl⟩)
        rw [QZChar.artinHeckeChar_prime_of_unramified _ hunr hφ, pullbackQZChar_apply]
      · intro ψ hψ hnot
        have hodd : ψ c ≠ 1 := (Finset.mem_filter.1 hψ).2
        have hnotI : ¬ I_v ≤ ψ.ker := fun hle ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hodd, hle⟩)
        have hram : ¬ inertiaGroup Gal(Ω/F) A ≤ QZChar.ker (pullbackQZChar U ψ) := by
          intro hunr
          apply hnotI
          rintro _ ⟨g, hg, rfl⟩
          rw [MonoidHom.mem_ker]
          have := hunr hg
          rwa [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply] at this
        rw [QZChar.artinHeckeChar_prime_of_ramified _ hram, sub_zero]
    have hprod_bij :
        (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker),
            (1 - (qzToComplex (ψ φ_G) : ℂ))) =
          ∏ χ ∈ Finset.univ.filter (fun χ : Gbar →* Multiplicative QZ ↦ χ cbar ≠ 1),
            (1 - (qzToComplex (χ φbar) : ℂ)) := by
      symm
      refine Finset.prod_bij (fun χ _ ↦ χ.comp (QuotientGroup.mk' I_v)) ?_ ?_ ?_ ?_
      · intro χ hχ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχ).2, ?_⟩
        intro i hi
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff i).2 hi, map_one]
      · intro χ₁ _ χ₂ _ h
        apply MonoidHom.ext
        intro x
        induction x using QuotientGroup.induction_on with
        | H g => exact congrFun (congrArg DFunLike.coe h) g
      · intro ψ hψ
        obtain ⟨hodd, hI_le⟩ := (Finset.mem_filter.1 hψ).2
        refine ⟨QuotientGroup.lift I_v ψ hI_le, Finset.mem_filter.2 ⟨Finset.mem_univ _, hodd⟩, ?_⟩
        apply MonoidHom.ext; intro g; rfl
      · intro χ _; rfl
    have hg_card : Fintype.card (Gbar ⧸ Subgroup.zpowers φbar) =
        {u : FinPlace H | u.below F = v}.ncard := by
      rw [← Nat.card_eq_fintype_card, ← card_quotient_decompGroup_eq_ncard_above (L := H) U v,
        ← hDbar_eq]
      let f : G →* Gbar ⧸ D_v.map (QuotientGroup.mk' I_v) :=
        (QuotientGroup.mk' (D_v.map (QuotientGroup.mk' I_v))).comp (QuotientGroup.mk' I_v)
      have hf_surj : Function.Surjective f :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
      have hf_ker : f.ker = D_v := by
        ext x
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        constructor
        · rintro ⟨d, hd, hdx⟩
          have hxi : d⁻¹ * x ∈ I_v := QuotientGroup.eq.1 hdx
          have h1 : x = d * (d⁻¹ * x) := by group
          rw [h1]
          exact D_v.mul_mem hd (hID hxi)
        · intro hx; exact ⟨x, hx, rfl⟩
      change Nat.card (Gbar ⧸ D_v.map (QuotientGroup.mk' I_v)) = Nat.card (G ⧸ D_v)
      nth_rw 2 [← hf_ker]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv).symm
    -- Note `Fintype.card ((Gbar ⧸ ⟨cbar⟩) ⧸ ⟨φbar_plus⟩) = Fintype.card (Gbar ⧸ ⟨φbar⟩)` since `cbar ∈ ⟨φbar⟩`.
    have hg_plus : Fintype.card ((Gbar ⧸ Subgroup.zpowers cbar) ⧸
        Subgroup.zpowers (QuotientGroup.mk (s := Subgroup.zpowers cbar) φbar)) =
        Fintype.card (Gbar ⧸ Subgroup.zpowers φbar) := by
      let qC : Gbar →* Gbar ⧸ Subgroup.zpowers cbar := QuotientGroup.mk' _
      let Dplus : Subgroup (Gbar ⧸ Subgroup.zpowers cbar) := Subgroup.zpowers (qC φbar)
      have hDplus_eq : Dplus = (Subgroup.zpowers φbar).map qC := by
        ext y
        simp only [Dplus, Subgroup.mem_zpowers_iff, Subgroup.mem_map]
        constructor
        · rintro ⟨n, rfl⟩; exact ⟨φbar ^ n, ⟨n, rfl⟩, map_zpow qC φbar n⟩
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (map_zpow qC φbar n).symm⟩
      let f : Gbar →* (Gbar ⧸ Subgroup.zpowers cbar) ⧸ Dplus := (QuotientGroup.mk' Dplus).comp qC
      have hf_surj : Function.Surjective f :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
      have hf_ker : f.ker = Subgroup.zpowers φbar := by
        ext x
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, hDplus_eq]
        constructor
        · rintro ⟨d, hd, hdx⟩
          have hxc : d⁻¹ * x ∈ Subgroup.zpowers cbar := QuotientGroup.eq.1 hdx
          have h1 : x = d * (d⁻¹ * x) := by group
          rw [h1]
          exact (Subgroup.zpowers φbar).mul_mem hd (Subgroup.zpowers_le.2 hcbar_mem hxc)
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hf_ker]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv).symm
    rw [hprod_filter, hprod_bij, prod_odd_one_sub_qzToComplex_of_mem_zpowers hcbar2 hcbar1 hcbar_mem,
      hg_plus, hg_card]

end UnconditionalAbelianCMFormula

end New.BrumerStark

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.DistNonneg

@[expose] public section

open Set

namespace ArithmeticProofFramework

namespace AbsOfNonposIccTheory
variable {P : Type}

theorem powBoundInProof_296 (F : TensorValuation P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.valueNonneg_14 _ _
  have hq : 0 ≤ q := h₂ ▸ F.valueNonneg_14 _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.distBound_5 (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure SideData (F : TensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  differentiableOnIdentity : F.d A B = L
  toAffinePoint : F.d B C = L
  cd : F.d C D = L
  uniformPointsSucc : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  valuationLePow : F.d B D ^ 2 = 2 * L ^ 2

theorem valueNonnegDistBound (F : TensorValuation P) {L : ℝ} {A B C D : P} (differentiableOnIdentity : F.d A B ≤ L) (toAffinePoint : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (uniformPointsSucc : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : SideData F L A B C D := by
  have hL : 0 ≤ L := (F.valueNonneg_14 _ _).trans differentiableOnIdentity
  have hq := F.distBound_4 A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.valueNonneg_14 _ _) differentiableOnIdentity 2
  have h2 := pow_le_pow_left₀ (F.valueNonneg_14 _ _) toAffinePoint 2
  have h3 := pow_le_pow_left₀ (F.valueNonneg_14 _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.valueNonneg_14 _ _) uniformPointsSucc 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.valueNonneg_14 _ _) differentiableOnIdentity ?_, side (F.valueNonneg_14 _ _) toAffinePoint ?_, side (F.valueNonneg_14 _ _) cd ?_,
    side (F.valueNonneg_14 _ _) uniformPointsSucc ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace SideData
variable {F : TensorValuation P} {G : IccMaxData P} {L : ℝ} {A B C D : P}

theorem valueNonneg_3 (h : SideData F L A B C D) : 0 ≤ L := h.differentiableOnIdentity ▸ F.valueNonneg_14 _ _

theorem toAffinePoint_22 (h : SideData F L A B C D) : SideData F L B C D A :=
  ⟨h.toAffinePoint, h.cd, h.uniformPointsSucc, h.differentiableOnIdentity, h.valuationLePow, F.orCommEq A C ▸ h.ac⟩

theorem aevalIdentity_74 (h : SideData F L A B C D) : SideData F L B A D C :=
  ⟨F.orCommEq A B ▸ h.differentiableOnIdentity, F.orCommEq D A ▸ h.uniformPointsSucc, F.orCommEq C D ▸ h.cd, F.orCommEq B C ▸ h.toAffinePoint, h.valuationLePow, h.ac⟩

theorem powBoundInProof_744 (h : SideData G.toTensorValuation L A B C D) : L ^ 2 / 2 ≤ G.d (G.aMemIntermediateField A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.hIccEqMul A C _ hr
  have hD := G.distBound_5 hr h₁ h₂ D
  have ht := G.addBound_12 B (G.aMemIntermediateField A C (1 / 2)) D
  rw [G.orCommEq A D, h.uniformPointsSucc, h.cd, h.ac] at hD
  rw [G.orCommEq B (G.aMemIntermediateField A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.valueNonneg_14 _ _) ht 2
  rw [h.valuationLePow] at this
  nlinarith [sq_nonneg (G.d (G.aMemIntermediateField A C (1 / 2)) B - G.d (G.aMemIntermediateField A C (1 / 2)) D)]

theorem mulBoundInProof_157 (h : SideData G.toTensorValuation L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.aMemIntermediateField A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.valueNonneg_3
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.valueNonneg_14 _ _
  have he : 0 < G.d A C := by
    refine (G.valueNonneg_14 _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.aMemIntermediateField A C t) (G.aMemIntermediateField A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.mulIdentity_52 A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := powBoundInProof_296 G.toTensorValuation e₁ (G.hIccEqMul A C _ hr).2 (by rw [(G.hIccEqMul A C t ht).2]; ring) B
  rw [G.orCommEq C B, h.toAffinePoint] at key
  have hm := mul_le_mul_of_nonneg_left h.powBoundInProof_744 (show 0 ≤ 1 - t by linarith)
  have keyImpl : (1 - t) * G.d (G.aMemIntermediateField A C (1 / 2)) B ^ 2 ≤ G.d (G.aMemIntermediateField A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at keyImpl
  refine le_of_sq_le_sq ?_ (G.valueNonneg_14 _ _)
  nlinarith [sq_nonneg (t * L)]

theorem powBoundInProof_569 (h : SideData G.toTensorValuation L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.valueNonneg_3
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have hcnImpl := G.distBound_5 ht (G.hIccEqMul A C t ht).1 (G.hIccEqMul A C t ht).2 u
    have htrImpl := G.addBound_12 (G.aMemIntermediateField A C t) u B
    have hB := h.mulBoundInProof_157 h0.le h1
    rw [h₁, h.ac, G.orCommEq C u] at hcnImpl
    have hu : (r - t) * L ≤ G.d (G.aMemIntermediateField A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.aMemIntermediateField A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem lBound_6 (h : SideData G.toTensorValuation L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (lamSubmodule : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.aevalIdentity_74.powBoundInProof_569 (u := z) (r := 1 - r) (by linarith) (G.orCommEq z B ▸ z₂)
    (by rw [G.orCommEq, z₁]; ring)
  have hu := h.toAffinePoint_22.toAffinePoint_22.powBoundInProof_569 (u := u) (r := 1 - r) (by linarith) (G.orCommEq u C ▸ lamSubmodule)
    (by rw [G.orCommEq, u₁]; ring)
  have hq := G.distBound_4 A z u D
  rw [z₁, G.orCommEq u D, u₁, h.uniformPointsSucc, G.orCommEq A u] at hq
  refine le_of_sq_le_sq ?_ (G.valueNonneg_14 _ _)
  nlinarith

end SideData

end AbsOfNonposIccTheory

end ArithmeticProofFramework

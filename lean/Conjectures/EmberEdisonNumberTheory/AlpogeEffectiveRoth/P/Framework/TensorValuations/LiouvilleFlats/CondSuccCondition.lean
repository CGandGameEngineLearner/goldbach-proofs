module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.SideData

@[expose] public section

open Set

namespace ArithmeticProofFramework

namespace AbsOfNonposIccTheory
variable {P : Type} {F : TensorValuation P} {G : IccMaxData P} {L : ℝ} {A B C D : P}

def sideData (G : IccMaxData P) (A B C D : P) (x y : ℝ) : P := G.aMemIntermediateField (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) y

theorem lBound_12 (toAffinePoint : G.d B C ≤ L) (uniformPointsSucc : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) ≤ L := by
  have h := G.addBound_94 A B D C hx
  rw [G.orCommEq A D] at h
  nlinarith [hx.1, hx.2]

theorem addBound_194 (differentiableOnIdentity : G.d A B ≤ L) (toAffinePoint : G.d B C ≤ L) (cd : G.d C D ≤ L) (uniformPointsSucc : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) (sideData G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.addBound_12 _ (sideData G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.addBound_94 (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) (G.aMemIntermediateField A B x') (G.aMemIntermediateField D C x') hy
    rw [G.mulIdentity_52 A B hx hx', G.mulIdentity_52 D C hx hx', G.orCommEq D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnIdentity (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold sideData
    linarith
  · rw [sideData, sideData, G.mulIdentity_52 _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (lBound_12 toAffinePoint uniformPointsSucc hx') (abs_nonneg _)

theorem powBoundInProof_768 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (hvImpl : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.aMemIntermediateField u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hcnImpl := G.distBound_5 hr (G.hIccEqMul u v r hr).1 (G.hIccEqMul u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left hvImpl hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure CondSuccCondition (F : TensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace SideData

theorem lIdentity_16 (h : SideData G.toTensorValuation L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) = L := by
  have supportEqUpdate : G.d D C = L := G.orCommEq C D ▸ h.cd
  refine le_antisymm (lBound_12 h.toAffinePoint.le h.uniformPointsSucc.le hx) (h.lBound_6 hx.2 ?_ ?_ ?_ ?_)
  exacts [h.differentiableOnIdentity ▸ (G.hIccEqMul A B x hx).1, h.differentiableOnIdentity ▸ (G.hIccEqMul A B x hx).2, supportEqUpdate ▸ (G.hIccEqMul D C x hx).1,
    supportEqUpdate ▸ (G.hIccEqMul D C x hx).2]

theorem powBoundInProof_913 (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := powBoundInProof_768 h.valueNonneg_3 h.differentiableOnIdentity.ge hx hp.a hp.b
  have h₂ := powBoundInProof_768 h.valueNonneg_3 (G.orCommEq C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact powBoundInProof_768 h.valueNonneg_3 (h.lIdentity_16 hx).ge hy h₁ h₂

theorem sideData_5 (h : SideData F L A B C D) : CondSuccCondition F L A B C D A 0 0 :=
  ⟨by simp [F.valueEqZero_35], by simp [F.orCommEq B A, h.differentiableOnIdentity], by rw [F.orCommEq, h.ac]; linarith, by simp [h.uniformPointsSucc]⟩

theorem sideData_3 (h : SideData F L A B C D) : CondSuccCondition F L A B C D B 1 0 :=
  ⟨by simp [h.differentiableOnIdentity], by simp [F.valueEqZero_35], by simp [F.orCommEq C B, h.toAffinePoint], by rw [F.orCommEq, h.valuationLePow]; linarith⟩

theorem sideData_2 (h : SideData F L A B C D) : CondSuccCondition F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.toAffinePoint], by simp [F.valueEqZero_35], by simp [F.orCommEq D C, h.cd]⟩

theorem sideData_4 (h : SideData F L A B C D) : CondSuccCondition F L A B C D D 0 1 :=
  ⟨by simp [F.orCommEq A D, h.uniformPointsSucc], by rw [h.valuationLePow]; linarith, by simp [h.cd], by simp [F.valueEqZero_35]⟩

theorem powBoundTransEq (h : SideData G.toTensorValuation L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    CondSuccCondition G.toTensorValuation L A B C D (sideData G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.orCommEq]
  · exact (h.powBoundInProof_913 h.sideData_5 hx hy).trans_eq (by ring)
  · exact (h.powBoundInProof_913 h.sideData_3 hx hy).trans_eq (by ring)
  · exact (h.powBoundInProof_913 h.sideData_2 hx hy).trans_eq (by ring)
  · exact (h.powBoundInProof_913 h.sideData_4 hx hy).trans_eq (by ring)

theorem lBound_11 (h : SideData G.toTensorValuation L A B C D) :
    L ≤ G.d (sideData G A B C D 0 (1 / 2)) (sideData G A B C D 1 (1 / 2)) := by
  have hL := h.valueNonneg_3
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.powBoundTransEq (left_mem_Icc.2 zero_le_one) hm
  have hr := h.powBoundTransEq (right_mem_Icc.2 zero_le_one) hm
  have mulMemOfReal : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu hvImpl => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq hvImpl (by positivity)
    have h₃ := G.addBound_12 u m v
    rw [G.orCommEq v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := mulMemOfReal h.uniformPointsSucc (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := mulMemOfReal (G.orCommEq B C ▸ h.toAffinePoint) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.toAffinePoint_22.toAffinePoint_22.toAffinePoint_22.lBound_6 (by norm_num) l₁ l₂ r₁ r₂

theorem powBoundInProof_537 (h : SideData G.toTensorValuation L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (sideData G A B C D x (1 / 2)) (sideData G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.orCommEq, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := addBound_194 h.differentiableOnIdentity.le h.toAffinePoint.le h.cd.le h.uniformPointsSucc.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := addBound_194 h.differentiableOnIdentity.le h.toAffinePoint.le h.cd.le h.uniformPointsSucc.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.addBound_12 (sideData G A B C D 0 (1 / 2)) (sideData G A B C D x (1 / 2)) (sideData G A B C D 1 (1 / 2))
  have t₂ := G.addBound_12 (sideData G A B C D x (1 / 2)) (sideData G A B C D x' (1 / 2)) (sideData G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.valueNonneg_3 (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (sideData G A B C D x (1 / 2)) (sideData G A B C D x' (1 / 2)) by linarith [h.lBound_11]) 2
  linarith

theorem powBoundInProof_683 (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (sideData G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (sideData G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (sideData G A B C D x s) (sideData G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [sideData, sideData, G.mulIdentity_52 _ _ hs ht, h.lIdentity_16 hx]
  rcases h.valueNonneg_3.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, hidImpl⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := powBoundInProof_296 G.toTensorValuation (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have keyImpl : (s + 1 / 2) * G.d (sideData G A B C D x (1 / 2)) p ^ 2 ≤ G.d (sideData G A B C D x y) p ^ 2 / 2 +
      s * G.d (sideData G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.powBoundInProof_913 hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) hidImpl
  beta_reduce at h₆
  linarith

theorem powBoundInProof_899 (h : SideData G.toTensorValuation L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (sideData G A B C D x y) (sideData G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.powBoundInProof_683 (h.powBoundTransEq hx' hy') hx hy ?_
  have := h.powBoundInProof_683 (h.powBoundTransEq hx hm) hx' hy' (by simpa using h.powBoundInProof_537 hx' hx)
  rw [G.orCommEq]
  linarith

theorem powIdentity_135 (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.powBoundInProof_913 hp hx hy) ((h.powBoundInProof_899 hx hy hξ hη).trans (pow_le_pow_left₀ (G.valueNonneg_14 _ _) ?_ 2))
  have h0 : G.d (sideData G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.powBoundInProof_913 hp hξ hη) (sq_nonneg _))
  have := G.addBound_12 (sideData G A B C D x y) p (sideData G A B C D ξ η)
  rwa [G.orCommEq p, h0, add_zero] at this

end SideData

end AbsOfNonposIccTheory

end ArithmeticProofFramework

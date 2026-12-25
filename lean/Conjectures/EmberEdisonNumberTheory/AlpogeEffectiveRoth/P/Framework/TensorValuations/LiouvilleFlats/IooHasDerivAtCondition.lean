module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.CosEqK

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.ComputableIrreducibleCondition

variable {P : Type} (G : IccMaxData P)

def IooHasDerivAtCondition_2 : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.aMemIntermediateField a b r) →
    HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem IooHasDerivAtCondition_2.maxBound_31 (h : IooHasDerivAtCondition_2 G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.aMemIntermediateField a b s)) r) :
    G.d q (G.aMemIntermediateField a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.valueNonneg_14 q (G.aMemIntermediateField a b r)).eq_or_lt with h0 | h0
  · have h1 := G.addBound_12 a q (G.aMemIntermediateField a b r)
    rw [(G.hIccEqMul a b r (Set.Ioo_subset_Icc_self hr)).1, G.orCommEq a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := valueNeZero_24 G hab hd
  have ht := mvPolynomialBound_10 (G.convexOnGt_2 a b q) hr hk
  simp only [leftMemIccZeroLeOneEq, rightMemIccZeroLeOneEq] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem IooHasDerivAtCondition_2.cardGt_2 (h : IooHasDerivAtCondition_2 G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aMemIntermediateField a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.valueNonneg_14 a b).eq_or_lt with hab | hab
  · have h1 := G.addBound_12 q a (G.aMemIntermediateField a b s)
    rw [(G.hIccEqMul a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hAddLeOne⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.differentiableAtGt a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have hIooIdentity_2 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.addBound_12 q (G.aMemIntermediateField a b r) (G.aMemIntermediateField a b s)
  rw [G.mulIdentity_52 a b (Set.Ioo_subset_Icc_self hIooIdentity_2) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.maxBound_31 a b q hIooIdentity_2 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem IooHasDerivAtCondition_2.distBound_43 (h : IooHasDerivAtCondition_2 G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.addBound_12 p a b
  have hbpImpl := G.addBound_12 p b a
  rw [G.orCommEq b a] at hbpImpl
  obtain ⟨s, hs, hLocEqPos⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.valueNonneg_14 a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.cardGt_2 a b p hs
  rw [← hLocEqPos, max_self] at hp
  have hpq := G.addBound_12 p (G.aMemIntermediateField a b s) q
  rw [G.orCommEq (G.aMemIntermediateField a b s) q] at hpq
  rw [G.orCommEq a p, G.orCommEq b q, G.orCommEq a q]
  rcases le_max_iff.1 (h.cardGt_2 a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem notForallNotLe (h : ¬IooHasDerivAtCondition_2 G) {O : MemConstMaxMaxData} (hG : G.distLeAdd O) : FlatCondition_2 O := by
  simp only [IooHasDerivAtCondition_2, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := cosEqK hk
  obtain ⟨F, -, hF, -⟩ := G.distNonneg a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end ArithmeticProofFramework.ComputableIrreducibleCondition

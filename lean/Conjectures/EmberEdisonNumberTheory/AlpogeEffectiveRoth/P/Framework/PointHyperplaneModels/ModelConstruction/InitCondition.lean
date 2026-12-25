module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.IcoIsAlgClosed

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

section initInProof_6
variable {p : ℕ} [Fact p.Prime]
theorem tLeMul {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ BoundedWeight.logbPrime_2 p t μ ∧ BoundedWeight.logbPrime_2 p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [BoundedWeight.logbPrime_2, ite_eq_right ht.ne']
  constructor <;> linarith
theorem icoCoeToNNReal (γ : BoundedWeight (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.primeLogbPrime.1 μ : ℝ) = BoundedWeight.logbPrime_2 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [BoundedWeight.logbPrime_2]
  split_ifs <;> positivity
theorem exactsInl (γ : BoundedWeight (p := p)) : icoIsAlgClosed γ.primeLogbPrime := fun μ hμ => by
  have h := icoCoeToNNReal γ hμ
  rw [BoundedWeight.logbPrime_2] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem icoSmul (γ : BoundedWeight (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.primeLogbPrime.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.primeLogbPrime.1 μ := by
  rw [mulIdentity_129]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.primeLogbPrime.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [icoCoeToNNReal γ hμ, h, BoundedWeight.logbPrime_2]; simp)
    simp [h, h₀]
  · have h₁ := tLeMul (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← icoCoeToNNReal γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end initInProof_6

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {B : SpectralRepresentation X}
theorem constInProof_11 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p B.m l) : ∀ᵐ μ ∂B.m,
    (BoundedWeight.const (p := p) l).primeLogbPrime.1 μ < ((BoundedWeight.const (p := p) l).smul p).1 μ ∧
      ((BoundedWeight.const (p := p) l).smul p).1 μ < p * (BoundedWeight.const (p := p) l).primeLogbPrime.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [icoMembership B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hNeInProof
  have h₁ := tLeMul (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := icoCoeToNNReal (BoundedWeight.const (p := p) l) hμ
  change _ = BoundedWeight.logbPrime_2 p l μ at h₂
  have h₃ : (l : ℝ) < (BoundedWeight.const (p := p) l).primeLogbPrime.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm hNeInProof)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def existsSubmoduleAnalyticAt (a : Action (eventuallyFixingGL p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.smul (onePointZMod_29 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem matrixIdentity_836 (W : PointHyperplaneModel a) (s) : conePairing (existsSubmoduleAnalyticAt a z₀ s) (W.F (pointVector s)) = conePairing z₀ (W.f 0) ∧
    conePairing (existsSubmoduleAnalyticAt a z₀ s) (W.F (evalEqZero_13 s)) = conePairing z₀ (W.f 1) ∧ conePairing (existsSubmoduleAnalyticAt a z₀ s) (W.H (pointCovector s)) = conePairing z₀ (W.h 1) := by
  rw [← onePointZModEq, ← onePointZModEq_2, ← finsuppLapplyIdentity_8, ← W.smul_F _ _ (valueNeZero_3 0), ← W.smul_F _ _ (valueNeZero_3 1),
    ← W.smul_H _ _ (eventuallyGtAtTopMono 1)]
  exact ⟨matrixIdentity_20 _ _ _ _, matrixIdentity_20 _ _ _ _, matrixIdentity_20 _ _ _ _⟩
def InitCondition (B : SpectralRepresentation X) (z₀ : M.F) : Prop := ∀ δ, conePairing z₀ ((B.ofWeight δ).f 1) = 0 ∧ conePairing z₀ ((B.ofWeight δ).h 1) = 0
theorem InitCondition.onePointInfinite (h : InitCondition B z₀) : OnePointZModCondition B (existsSubmoduleAnalyticAt a z₀) := fun δ s =>
  ⟨(matrixIdentity_836 _ s).2.1.trans (h δ).1, (matrixIdentity_836 _ s).2.2.trans (h δ).2⟩
theorem InitCondition.initEqAdd (h : InitCondition B z₀) (c ψ) : setoidSmul (existsSubmoduleAnalyticAt a z₀) c (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)) ψ =
    (p + 1) * (conePairing z₀ ((B.ofWeight ψ).f 0) - pairing (B.ofWeight ψ) (B.ofWeight c)) := by
  have h₁ := fun s => h.onePointInfinite.topSetoidMembershipEq (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)) ψ s
  have h₂ : ∀ s, conePairing ((MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)).d.mapFiltration (existsSubmoduleAnalyticAt a z₀ s))
      ((MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)).d.mapFiltration ((B.ofWeight ψ).F (pointVector s))) = conePairing z₀ ((B.ofWeight ψ).f 0) := fun s => by
    rw [MvPolynomialSmallAevalIsLeftData.initEqX, MvPolynomialSmallAevalIsLeftData.initEqX]
    exact (matrixIdentity_836 (B.ofWeight ψ) s).1
  rw [setoidSmul, cardOnePoint, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, onePointIdentity, mul_sub]
theorem powIdentity_98 (c) : linearIndependentInProof B (existsSubmoduleAnalyticAt a z₀) c =
    ((p + 1) ^ 2 * radius z₀ ^ 2 - matrixInProof_54 (existsSubmoduleAnalyticAt a z₀) ^ 2) / 2 - p * radius ((B.ofWeight c).f 0) ^ 2 := by
  have h : ∀ s, radius (existsSubmoduleAnalyticAt a z₀ s) = radius z₀ := fun s => coneIdentity_4 _ (a.rank_hom_app _ Unit) _
  simp only [linearIndependentInProof, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, onePointIdentity]
  ring

variable [IsAlgClosed K] (hM : M.mass = 1) (h : InitCondition B z₀)
include hM h
theorem InitCondition.exactsInlIcoSmul (γ : BoundedWeight (p := p)) :
    p * ((p + 1) * (conePairing z₀ ((B.ofWeight γ).f 0) - pairing (B.ofWeight γ) (B.ofWeight γ.primeLogbPrime))) ≤ linearIndependentInProof B (existsSubmoduleAnalyticAt a z₀) γ.primeLogbPrime := by
  have h₁ := icoLinearIndependent_2 hM h.onePointInfinite (exactsInl γ) (icoSmul γ) (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B))
  rwa [setoidSmulIdentity, h.initEqAdd, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : LogbPrimePrimeCondition p B.m l) {E : ℝ}
  (hE : E ≤ conePairing z₀ ((B.ofWeight (.const l)).f 0) - pairing (B.ofWeight (.const l)) (B.ofWeight (BoundedWeight.const l).primeLogbPrime))
  (hcap : linearIndependentInProof B (existsSubmoduleAnalyticAt a z₀) (BoundedWeight.const l).primeLogbPrime ≤ p * ((p + 1) * E))
include hl hE hcap
theorem InitCondition.eNonpos : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((icoLinearIndependent hM h.onePointInfinite (exactsInl _) (icoSmul (.const l)) (constInProof_11 hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have htlImpl : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((BoundedWeight.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [htlImpl]; ring, abs_of_pos hε₀]) (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B))
  rw [setoidSmulIdentity, h.initEqAdd, show η / l * ε = t * η by rw [htlImpl]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem InitCondition.constNonneg :
    0 ≤ setoidSmul (existsSubmoduleAnalyticAt a z₀) (BoundedWeight.const l).primeLogbPrime (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)) (BoundedWeight.const l).primeLogbPrime := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((icoLinearIndependent hM h.onePointInfinite (exactsInl _) (icoSmul (.const l)) (constInProof_11 hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have htlImpl : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (BoundedWeight.const (p := p) l).primeLogbPrime with hc
  set matrixInProof_953 := (BoundedWeight.const (p := p) l).smul p with hEvalEqZero_2
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ matrixInProof_953.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (icoSmul _ μ hμ).1
  have h₁ := (hε (matrixInProof_953.logbPrime (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (icoSmul _ μ hμ).1
    rw [icoMeasurable, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, mulIdentity_129, NNReal.coe_mul,
      abs_of_nonneg (by positivity), htlImpl]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).eNNRealBound
    (icoBoxCondition B (ψ := matrixInProof_953) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B))
  rw [hEvalEqZero_2, setoidSmulIdentity, setoidSmulIdentity, h.initEqAdd _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [htlImpl, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem InitCondition.constEqZero_5 :
    radius ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 0) ^ 2 ≤ conePairing z₀ ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.constNonneg hM hl hE hcap
  have h₂ := icoLinearIndependent_2 hM h.onePointInfinite (exactsInl (.const l)) (ψ := (BoundedWeight.const l).primeLogbPrime)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.initEqAdd, pairing, matrixEqPow] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.eNonpos hM hl hE hcap) h₃⟩

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory

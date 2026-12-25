module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial2

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace MemSupportedPoleTheory
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def torZMod (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (wyImpl p i0 v : ℤ) - ∑ i, (e i : ℤ) * (finsuppStrictBound i v : ℤ)

theorem finsuppIdentity_78 (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (torZMod p e i0) a =
      (Finsupp.weight (wyImpl p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBound i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, torZMod, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem torZModIdentity_2 (e : Fin n → ℕ) (i0 i : Fin n) : torZMod p e i0 (i, 0) = -(e i : ℤ) := by
  simp [torZMod, wyImpl, finsuppStrictBound]

theorem torZModIdentity (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hvImpl : v.2 ≠ 0) :
    torZMod p e i0 v = (wyImpl p i0 v : ℤ) := by
  have : ∀ i : Fin n, finsuppStrictBound i v = 0 := fun i => by
    simp only [finsuppStrictBound]; rw [if_neg]; rintro rfl; exact hvImpl rfl
  simp [torZMod, this]

theorem centerInvariant {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : MulCompatibleAddSubgroups K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : elimInProof_2 B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtCondition Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtCondition Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtCondition Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (arithmeticActionImpl (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hyjImpl, htrImpl⟩ := wittVectorIdentity_27 hΦ he hE hZImpl hZ0 hS hS0 hη
  rw [evalIdentity_5 hP.supp (z' := arithmeticActionImpl (B' b) (chartImpl p e i0 y))
    (fun i => wittVectorIdentity_7 (B' b) (z := fun i => Z ^ e i * S i + η i) htrImpl i)]
  set Q := ev k (arithmeticActionImpl (B' b) (chartImpl p e i0 (X : V n → MvPolynomial (V n) k))) P with hQEqAdd
  have h1 : ev k (arithmeticActionImpl (B' b) (chartImpl p e i0 y)) P = aeval y Q := by
    rw [hQEqAdd, subfieldIdentity]
    congr 2
    funext i
    rw [wittVectorEqArithmeticAction]
    congr 2
    funext i'
    rw [chartIdentity]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    arithmeticActionMemSupported (fun i => mvPolynomialMemSupported m e i0 i) (B' b) hP.supp
  refine MulCompatibleAddSubgroups.mvPolynomialLeSupport Φ hΦ.mono hk (torZMod p e i0) y _ Q ?_ ?_
  · intro v hvImpl
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) hvImpl
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [torZModIdentity_2]; exact hy0 i
    · rw [torZModIdentity e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact hyjImpl i j hj hvm
  · intro a ha
    rw [finsuppIdentity_78]
    have valuationWithZero_4 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (finsuppStrictBound i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have hScIdentity_5 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBound i) a : ℤ) := by
      exact_mod_cast hlo
    have hFinsuppEqBy_2 : (Finsupp.weight (wyImpl p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast valuationWithZero_4
    rw [Nat.cast_sub hM]
    linarith

end MemSupportedPoleTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WittVectorDegrees

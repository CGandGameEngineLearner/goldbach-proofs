import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart7

/- Local algebraic specializations of the two-point argument.
   The arithmetic at a Grid 2 fibre uses only the explicit two-point bound. -/
noncomputable section
open scoped Classical
open Polynomial Finset UniqueFactorizationMonoid

namespace TwoPoint

section MobiusEquiv

variable {F : Type} [Field F]

/-- Mathlib's `UniqueFactorizationMonoid.moebius` on `F[X]` equals the `normalizedFactors`-based
Möbius function `GFG.mu` used in D-B3. -/
theorem moebius_eq_normalizedFactors (f : F[X]) :
    (UniqueFactorizationMonoid.moebius f : ℝ) =
      if Squarefree f then (-1 : ℝ) ^ (normalizedFactors f).card else 0 := by
  unfold UniqueFactorizationMonoid.moebius
  split_ifs with hs
  · rw [normalizedFactors, Multiset.card_map]
    push_cast
    rfl
  · simp

end MobiusEquiv
section TrivialRanges

variable {F : Type} [Field F] [Fintype F]

def lowPoly (L : ℕ) (c : Fin L → F) : F[X] :=
  ∑ i : Fin L, Polynomial.monomial i.val (c i)

def targetSum (L : ℕ) (a₁ b₁ a₂ b₂ D : F[X]) : ℝ :=
  ∑ c : Fin L → F,
    let f₁ := a₁ * lowPoly L c + b₁
    let f₂ := a₂ * lowPoly L c + b₂
    if IsCoprime f₁ D ∧ IsCoprime f₂ D then
      (UniqueFactorizationMonoid.moebius f₁ : ℝ) * (UniqueFactorizationMonoid.moebius f₂ : ℝ)
    else 0
end TrivialRanges
end TwoPoint
end

noncomputable section
open scoped Classical
open Polynomial Finset GFG GFGStep
namespace TwoPoint

section AffineDataSection

variable {F E : Type} [Field F] [Field E]

/-- Exact hypotheses of the frozen affine two-point Möbius problem. -/
structure AffineData (L : ℕ) (a₁ b₁ a₂ b₂ D : F[X]) : Prop where
  hL : 1 ≤ L
  ha₁ : a₁ ≠ 0
  ha₂ : a₂ ≠ 0
  hD : D ≠ 0
  hb₁ : b₁.Monic
  hb₂ : b₂.Monic
  hdeg₁ : a₁.natDegree + L ≤ b₁.natDegree
  hdeg₂ : a₂.natDegree + L ≤ b₂.natDegree
  hcop₁₂ : IsCoprime a₁ a₂
  hcopD : IsCoprime (a₁ * a₂) D
  hdet : a₁ * b₂ - a₂ * b₁ = D

namespace AffineData

variable {L : ℕ} {a₁ b₁ a₂ b₂ D : F[X]}

theorem extend (h : AffineData L a₁ b₁ a₂ b₂ D) (ι : F →+* E) :
    AffineData L (a₁.map ι) (b₁.map ι) (a₂.map ι) (b₂.map ι) (D.map ι) := by
  let φ := Polynomial.mapRingHom ι
  refine ⟨h.hL, Polynomial.map_ne_zero h.ha₁, Polynomial.map_ne_zero h.ha₂,
    Polynomial.map_ne_zero h.hD, h.hb₁.map ι, h.hb₂.map ι, ?_, ?_,
    h.hcop₁₂.map φ, ?_, ?_⟩
  · simpa only [natDegree_map] using h.hdeg₁
  · simpa only [natDegree_map] using h.hdeg₂
  · simpa only [φ, Polynomial.coe_mapRingHom, Polynomial.map_mul] using h.hcopD.map φ
  · rw [← h.hdet, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]

theorem copD₁ (h : AffineData L a₁ b₁ a₂ b₂ D) : IsCoprime a₁ D :=
  (IsCoprime.mul_left_iff.mp h.hcopD).1

theorem copD₂ (h : AffineData L a₁ b₁ a₂ b₂ D) : IsCoprime a₂ D :=
  (IsCoprime.mul_left_iff.mp h.hcopD).2

theorem det_at (h : AffineData L a₁ b₁ a₂ b₂ D) (w : F[X]) :
    a₁ * (a₂ * w + b₂) - a₂ * (a₁ * w + b₁) = D := by
  linear_combination h.hdet

def normD (D : F[X]) : F[X] := C D.leadingCoeff⁻¹ * D


theorem isCoprime_normD_iff (h : AffineData L a₁ b₁ a₂ b₂ D) (f : F[X]) :
    IsCoprime f (normD D) ↔ IsCoprime f D := by
  have hlc : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h.hD
  have hcu : IsCoprime f (C D.leadingCoeff⁻¹) :=
    ⟨0, C D.leadingCoeff, by rw [zero_mul, zero_add, ← C_mul, mul_inv_cancel₀ hlc, C_1]⟩
  unfold normD
  rw [IsCoprime.mul_right_iff, and_iff_right hcu]

theorem dvd_f₁_iff_dvd_f₂ (h : AffineData L a₁ b₁ a₂ b₂ D) (w P : F[X]) (hP : P ∣ D) :
    P ∣ a₁ * w + b₁ ↔ P ∣ a₂ * w + b₂ := by
  constructor
  · intro hf₁
    have hcopP : IsCoprime P a₁ := IsCoprime.of_isCoprime_of_dvd_left h.copD₁.symm hP
    apply hcopP.dvd_of_dvd_mul_left
    have heq : a₁ * (a₂ * w + b₂) = D + a₂ * (a₁ * w + b₁) := by
      linear_combination h.det_at w
    rw [heq]
    exact dvd_add hP (dvd_mul_of_dvd_right hf₁ a₂)
  · intro hf₂
    have hcopP : IsCoprime P a₂ := IsCoprime.of_isCoprime_of_dvd_left h.copD₂.symm hP
    apply hcopP.dvd_of_dvd_mul_left
    have heq : a₂ * (a₁ * w + b₁) = a₁ * (a₂ * w + b₂) - D := by
      linear_combination -(h.det_at w)
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hf₂ a₁) hP

theorem copD_one_iff_both (h : AffineData L a₁ b₁ a₂ b₂ D) (w : F[X]) :
    IsCoprime (a₁ * w + b₁) D ↔ (IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D) := by
  constructor
  · intro h1
    refine ⟨h1, IsRelPrime.isCoprime fun P hp2 hpD => ?_⟩
    exact h1.isRelPrime ((h.dvd_f₁_iff_dvd_f₂ w P hpD).mpr hp2) hpD
  · exact And.left

theorem targetSum_eq_affineSum [Fintype F] (h : AffineData L a₁ b₁ a₂ b₂ D) :
    targetSum L a₁ b₁ a₂ b₂ D = affineSum L (normD D) a₁ (-a₂) b₁ b₂ true := by
  unfold targetSum affineSum GFG.box
  rw [Finset.sum_image (polyOf_inj L).injOn]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlow : lowPoly L c = GFG.polyOf L c := rfl
  rw [hlow, add_comm b₁, sub_eq_add_neg, neg_mul, neg_neg, add_comm b₂,
    h.isCoprime_normD_iff, h.copD_one_iff_both]
  simp only [ite_true, moebius_eq_normalizedFactors]
  rfl

end AffineData
end AffineDataSection
end TwoPoint
end

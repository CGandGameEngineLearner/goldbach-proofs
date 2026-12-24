import Conjectures.Goldbach.DswStepGammaProgression.Finish
-- SPDX-License-Identifier: Apache-2.0

/-!
At mark zero the only monic divisor being marked is one. This specializes the
registered Goldbach gamma progression estimate, including its public proof
for the remaining parameter range.
The two normalizing sets of units differ by translation by the modulus.
-/

noncomputable section
open Polynomial Finset GammaBezoutAux GammaProg
open scoped Classical

namespace ActaZeroMark
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def lower (k : ℕ) (c : Fin k → F) : F[X] := ∑ i : Fin k, C (c i) * X ^ i.val

def poly (k : ℕ) (c : Fin k → F) : F[X] := X ^ k + lower k c

omit [Fintype F] [DecidableEq F] in
theorem lower_inj (k : ℕ) : Function.Injective (lower (F := F) k) := by
  intro a b h
  funext i
  have e := congrArg (fun p : F[X] => p.coeff i.val) h
  simpa only [lower, polyOfVec_coeff, i.isLt, dite_true] using e

theorem sum_mon (n : ℕ) (P : F[X] → Prop) [DecidablePred P] (z : F[X] → ℝ) :
    (∑ y ∈ (mon n).filter P, z y) =
      ∑ c : Fin n → F, if P (poly n c) then z (poly n c) else 0 := by
  rw [sum_filter, mon_eq F]
  apply sum_image
  intro a _ b _ e
  exact lower_inj n (add_left_cancel e)

theorem phi_eq {m : ℕ} {g : F[X]} (hg : g.Monic) (hd : g.natDegree = m) :
    phi g = ((univ : Finset (Fin m → F)).filter (fun r => IsCoprime (lower m r) g)).card := by
  have dg : g.degree = m := by rw [degree_eq_natDegree hg.ne_zero, hd]
  have e : unitsAt g = ((low m).filter (fun u => IsCoprime u g)).image (fun u => g+u) := by
    ext y
    rw [unitsAt, hd, mem_filter, mem_mon_iff, mem_image]
    constructor
    · rintro ⟨⟨hy,dy⟩,c⟩
      have ey : y.degree = m := by rw [degree_eq_natDegree hy.ne_zero, dy]
      refine ⟨y-g, mem_filter.mpr ⟨mem_low_iff_degree_lt.mpr ?_, ?_⟩, by abel⟩
      · exact (degree_sub_lt_left (ey.trans dg.symm) hy.ne_zero
          (hy.leadingCoeff.trans hg.leadingCoeff.symm)).trans_eq ey
      · simpa only [mul_neg_one, sub_eq_add_neg] using c.add_mul_left_left (-1)
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,hc⟩ := mem_filter.mp hx
      have dx := (mem_low_iff_degree_lt.mp hx).trans_eq dg.symm
      refine ⟨⟨hg.add_of_left dx, (natDegree_add_eq_left_of_degree_lt dx).trans hd⟩, ?_⟩
      simpa only [mul_one, add_comm x g] using hc.add_mul_left_left 1
  rw [phi, e, card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  change (((univ : Finset (Fin m → F)).image (lower m)).filter _).card = _
  rw [filter_image, card_image_of_injective _ (lower_inj m)]

omit [Fintype F] [DecidableEq F] in
theorem sign_eq (y : F[X]) : mu y = (UniqueFactorizationMonoid.moebius y : ℝ) := by
  simp [mu, UniqueFactorizationMonoid.moebius, UniqueFactorizationMonoid.normalizedFactors]

theorem zero_mark (y : F[X]) : G 0 y = (UniqueFactorizationMonoid.moebius y : ℝ) := by
  rw [G, mon_eq F]
  simp [sign_eq, sum_filter]

theorem scale (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (q ^ n) = q ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hq, mul_one_div]

end ActaZeroMark

open ActaZeroMark in
theorem Conjectures.TwinPrimes.FqsawinActaMobiusProgression : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      ∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then (mu (mkM N Y) : ℝ) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then (mu (mkM N Y) : ℝ) else 0
        let C1 : ℝ := ((N + m - 2).choose (2 * m - 2) : ℝ)
        let C2 : ℝ := ((N + m - 2).choose (2 * m - 3) : ℝ)
        |atRes - totCop / phi| ≤ 2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) := by
  classical
  intro F _ _ _
  dsimp only
  intro N m g a hm hn hg hs hd ha
  have H := GammaProg.complete_except GammaProg.Small.remaining hm hn (d := 0) (by omega)
    (mem_mon_iff.mpr ⟨hg, hd⟩) hs ha
  rw [prog, mean, total, sum_mon N, sum_mon N, phi_eq hg hd, budget, scale _ (by positivity)] at H
  simp only [zero_mark, Nat.choose_zero_right, Nat.cast_one, one_mul,
    mul_comm (Real.sqrt _)] at H
  exact H


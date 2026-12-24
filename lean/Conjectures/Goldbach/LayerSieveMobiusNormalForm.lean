import Mathlib
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.FrozenLayerDecomposition
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.LeastFactorArithmetic
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.BjsFixedSQuotientSieve
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientClassImage
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientMovingAPBridge
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.MovingAPReindex
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.ActualLayerPrimeFactorSlotCertificate
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.ActualLayerSieveEquiv
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientMobiusWeightBridge
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.MovingAPSieveBridge

open MobiusFrozenLayer20261215 MobiusActualLayerSieveEquiv20261218
  MobiusMovingAPSieveBridge20261218 MobiusQuotientClassImage20261218
  MobiusQuotientMobiusWeightBridge20261218 MobiusMovingAPRound4

/-!
  Group E normal form: the least-prime-factor layer equals the product-sieved
  central primes, its quotient image is the moving-AP product-sieved set, and
  its signed Moebius sum has both the alternating quotient-class count form
  and the moving-AP Moebius-sum form.
-/

theorem Conjectures.Goldbach.LayerSieveMobiusNormalForm :
    (∀ (N s K r : ℕ), N = s * K + r → r < s →
  s ∈ (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N) →
  let I : Finset ℕ := ((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)
  let L : Finset ℕ := I.filter (fun p => (N - p).minFac = s)
  let sieve : Finset ℕ := I.filter (fun p => s.Prime ∧ s ∣ N - p ∧ ∀ q ∈ Finset.range s, q.Prime → ¬ (s * q) ∣ (N - p))
  let coord : ℕ → ℕ := fun p => (N - p) / s
  let cls : ℕ → Finset ℕ := fun j => (L.image coord).filter (fun b => Squarefree (s * b) ∧ ArithmeticFunction.cardFactors b = j)
  let out : ℕ → ℕ := fun b => s * (K - b) + r
  let Q : Finset ℕ := (Finset.range (K + 1)).filter (fun b => out b ∈ sieve)
  let M : Finset ℕ := (Finset.range (K + 1)).filter (fun b => out b ∈ L ∧ Squarefree (s * b))
  L = sieve ∧ L.image coord = Q ∧
    -(∑ p ∈ L, (ArithmeticFunction.moebius (N - p) : ℝ)) = -((cls 1).card : ℝ) + ((cls 2).card : ℝ) - ((cls 3).card : ℝ) + ((cls 4).card : ℝ) ∧
    -(∑ p ∈ L, (ArithmeticFunction.moebius (N - p) : ℝ)) = ∑ b ∈ M, (ArithmeticFunction.moebius b : ℝ)) := by
  intro N s K r hN hr hs I L sieve coord cls out Q M
  classical
  have hstrip : s ∈ stripF N := hs
  have h_sieve : sieve = productSievedCentralPrimes N s := by
    ext p
    simp only [sieve, productSievedCentralPrimes, Finset.mem_filter]
    simp only [productSieveCondition]
    constructor
    · rintro ⟨hpI, hsp, hdvd, hq⟩
      exact ⟨hpI, hsp, hdvd, fun q hqp hqlt =>
        hq q (Finset.mem_range.mpr hqlt) hqp⟩
    · rintro ⟨hpI, hsp, hdvd, hq⟩
      exact ⟨hpI, hsp, hdvd, fun q hqm hqp =>
        hq q hqp (Finset.mem_range.mp hqm)⟩
  have hL : L = layer N s := rfl
  have hQ : L.image coord = Q := by
    have hQ' : Q = movingAPProductSievedQuotients N s K r := by
      apply Finset.filter_congr
      intro b _
      simp only [out, shiftedOutput]
      rw [h_sieve]
    rw [hQ']
    exact layer_quotient_image_eq_movingAPProductSievedQuotients N s K r hN hr hstrip
  have hAlt : -(∑ p ∈ L, (ArithmeticFunction.moebius (N - p) : ℝ)) =
      -((cls 1).card : ℝ) + ((cls 2).card : ℝ) - ((cls 3).card : ℝ) +
        ((cls 4).card : ℝ) :=
    layer_signed_sum_eq_alternating_quotient_counts N s hstrip
  have hMob : -(∑ p ∈ L, (ArithmeticFunction.moebius (N - p) : ℝ)) =
      ∑ b ∈ M, (ArithmeticFunction.moebius b : ℝ) :=
    layerSignedSum_eq_movingAP_mobius_sum N s K r hN hr hstrip
  exact ⟨hL.trans ((layer_eq_productSievedCentralPrimes N s).trans h_sieve.symm),
    hQ, hAlt, hMob⟩


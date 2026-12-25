import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvInitP269ErhPrimeTarget.Selection

/- Transport the verified prime excess theorem to the BSD copy of the scale data.
The Chebotarev estimate takes a band as input, while the excess theorem produces
bands as part of a regular scale. In both directions we keep the partition. -/

noncomputable section

open Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Conjectures.Bsd.PrimeExcessTransport

private def band (B : Primes.Band) : Band := { B with }

private def params (P : Primes.ScaleParams) : ScaleParams := { P with }

private def scale {q : ℕ} {P : Primes.ScaleParams} (s : Primes.Scale q P) :
    Scale q (params P) :=
  { s with
    L := band s.L
    core := band s.core
    H := band s.H
    regL := { s.regL with fundamental := { s.regL.fundamental with } }
    regH := { s.regH with } }

private theorem large_scale (q : ℕ) (P : Primes.ScaleParams) :
    Tendsto scale (Primes.Scale.large q P) (Scale.large q (params P)) :=
  tendsto_comap_iff.mpr (tendsto_comap (f := Primes.Scale.b))

private theorem chebotarev {K : Type} [Field K] [NumberField K]
    (h : Primes.Chebotarev K) : Chebotarev K where
  band g B _ hc := h.band g { B with } hc
  auxPrime := h.auxPrime

end Conjectures.Bsd.PrimeExcessTransport

open Conjectures.Bsd.PrimeExcessTransport in
theorem Conjectures.Bsd.ShaAvInitP269ErhPrimeTarget :
    (Conjectures.Bsd.ShaAvInitialBaseV1.BlockErhPrimeTarget) := by
  intro h
  obtain ⟨K, hK, hN, hG, hC, ex⟩ := Primes.primeTarget h
  refine ⟨K, hK, hN, hG, chebotarev hC, ?_⟩
  intro q hq
  obtain ⟨g, P, hs⟩ := ex q hq
  exact ⟨g, params P, Tendsto.frequently_map scale (large_scale q P) (fun _ he => he) hs⟩

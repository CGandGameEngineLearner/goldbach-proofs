-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.CanonicalDivisor

set_option autoImplicit false

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

class HasCanonicalDivisor : Prop where
  exists_divisor : ∀ omegaSym : Ω[F⁄K], omegaSym ≠ 0 → ∃ D : Divisor K F,
    ∀ v : Place K F, D v = v.ordDifferential omegaSym

def canonicalDivisorOf [HasCanonicalDivisor (K := K) (F := F)]
    {omegaSym : Ω[F⁄K]} (hω : omegaSym ≠ 0) : Divisor K F :=
  (HasCanonicalDivisor.exists_divisor omegaSym hω).choose

theorem canonicalDivisorOf_apply [HasCanonicalDivisor (K := K) (F := F)]
    {omegaSym : Ω[F⁄K]} (hω : omegaSym ≠ 0) (v : Place K F) :
    canonicalDivisorOf hω v = v.ordDifferential omegaSym :=
  (HasCanonicalDivisor.exists_divisor omegaSym hω).choose_spec v

def canonicalClass (K F : Type*) [Field K] [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)] : Pic K F :=
  letI := Classical.propDecidable
  if h : ∃ omegaSym : Ω[F⁄K], omegaSym ≠ 0 then QuotientAddGroup.mk (canonicalDivisorOf h.choose_spec)
  else 0

def genus (K F : Type*) [Field K] [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)] : ℕ :=
  letI := Classical.propDecidable
  if h : ∃ omegaSym : Ω[F⁄K], omegaSym ≠ 0
  then (Divisor.degree (canonicalDivisorOf h.choose_spec) + 2).toNat / 2
  else 0

end AlgebraicCurve

end

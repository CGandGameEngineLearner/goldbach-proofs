import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Products
import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Arithmetic
import Conjectures.Bsd.PortErStripZeroFree.RationalEuler
-- SPDX-License-Identifier: Apache-2.0

/-! Return to the Hasse-Weil L-series with its arithmetic normalization.
The local evaluation in pair_eval uses the calculation in
Conjectures.Bsd.PortErStripZeroFree.L106, adapted from constantterm/gln
9924a353b78b2920c20fdf585ae0e302d6206451, anonymous, Apache-2.0.
-/
noncomputable section
namespace HWContinuation
open Filter NumberField GaussianFoundations
open Polynomial hiding factor
open Ideles (Place)
open ModelCorollaries.Statement (factor)
open SlidingFunctions SlidingFunctions.Elliptic
open EllipticCurves (angle IsGood)
open Maass.Legs (primesAbove)

variable {K : Type*} {k : Type} [Field K] [NumberField K] [Field k] [NumberField k]

theorem factor_meromorphic (v : Place k) (β : Multiset ℂ) :
    Meromorphic (factor v β) := by
  have pos : (v.asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (one_lt_norm v).ne_bot
  have a : Differentiable ℂ (fun s : ℂ => (v.asIdeal.absNorm : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (.inl pos)
  induction β using Multiset.induction_on with
  | empty => exact fun _ => analyticAt_const.meromorphicAt
  | cons z β ih =>
    have d := (differentiable_const (1 : ℂ)).sub (a.const_mul z)
    intro x
    unfold factor
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (d.analyticAt x).meromorphicAt.fun_inv.fun_mul (ih x)

theorem packet_meromorphic (α : Place k → Multiset ℂ) (p : Nat.Primes) :
    Meromorphic (packet α p) :=
  fun x => MeromorphicAt.fun_prod (F := fun v => factor v (α v)) fun v _ =>
    factor_meromorphic v (α v) x

theorem pair_eval (E : WeierstrassCurve K) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (w : Place k)
    (norm : w.asIdeal.absNorm = v.asIdeal.absNorm) (u z : ℂ)
    (fac : (EllipticCurves.factor E v).map (Int.castRingHom ℂ) =
      (1 - C (√v.asIdeal.absNorm * u) * X) * (1 - C (√v.asIdeal.absNorm * z) * X)) (s : ℂ) :
    factor w {u, z} s =
      (aeval ((v.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2))) (EllipticCurves.factor E v))⁻¹ := by
  have shift : (v.asIdeal.absNorm : ℂ) ^ (-s) =
      √v.asIdeal.absNorm * (v.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by simp), Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ (mod_cast (one_lt_norm v).ne_bot)]
    simp
  rw [factor, norm, shift, ← eval_map_algebraMap, algebraMap_int_eq, fac]
  generalize (v.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2)) = x
  simp
  ring

theorem compare_series (E : WeierstrassCurve K) [E.IsElliptic]
    (t : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ≃ Place k)
    (norm : ∀ v, (t v).asIdeal.absNorm = v.asIdeal.absNorm)
    (a : Continues (packet fun w => symAngles 1 (angle E (t.symm w)))) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s := by
  choose u z _ _ same fac using Elliptic.Encyclopedia.exists_roots E
  let β := fun w => ({u (t.symm w), z (t.symm w)} : Multiset ℂ)
  have b : Continues (packet β) :=
    packet_congr a ((t.symm.injective.tendsto_cofinite.eventually (eventually_good E)).mono
      fun w g => (same _ g).symm)
  obtain ⟨F, mF, hp⟩ := b.complete (packet_meromorphic β)
  refine ⟨F ∘ (fun s => s - 1 / 2),
    fun s => (mF _).comp_analyticAt (by fun_prop), fun s hs => ?_⟩
  let r := s - 1 / 2
  have hr : 1 < r.re := by simp [r]; linarith
  have add : r + 1 / 2 = s := sub_add_cancel _ _
  refine (hp r hr).unique (group_places (f := fun w => factor w (β w) r) ?_)
  refine (t.symm.hasProd_iff.2 (HWEuler.euler E s hs).2).congr_fun fun w => ?_
  have n : w.asIdeal.absNorm = (t.symm w).asIdeal.absNorm := by
    simpa using norm (t.symm w)
  have eq := pair_eval E (t.symm w) w n _ _ (fac (t.symm w)) r
  rw [add] at eq
  exact eq

end HWContinuation

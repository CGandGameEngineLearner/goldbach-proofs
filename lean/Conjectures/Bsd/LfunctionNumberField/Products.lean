import GaussianModel.Corollaries.Primes.EulerProducts
import GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes
-- SPDX-License-Identifier: Apache-2.0

/-! Continuation of Euler products up to finitely many rational primes.

It suffices to know the product of auxiliary factors with a continuation.
Finitely many replacements can then be made simultaneously on the entire
half-plane of convergence, with a single meromorphic correction.
-/
noncomputable section
namespace NFContinuation
open Filter GaussianFoundations GaussianFoundations.Ideles
open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove)
open ModelCorollaries.Statement (factor)

abbrev EulerFamily := Nat.Primes → ℂ → ℂ

def Continues (f : EulerFamily) : Prop :=
  ∃ (b : EulerFamily) (F : ℂ → ℂ), (∀ p, Meromorphic (b p)) ∧
    (∀ (p) (s : ℂ), 1 < s.re → b p s ≠ 0) ∧
    Meromorphic F ∧ (∀ s : ℂ, 1 < s.re → HasProd (fun p => b p s) (F s)) ∧
    ∀ᶠ p in cofinite, b p = f p

namespace Continues
variable {f g : EulerFamily}

theorem one : Continues 1 :=
  ⟨1, 1, fun _ _ => analyticAt_const.meromorphicAt, fun _ _ _ => one_ne_zero,
    fun _ => analyticAt_const.meromorphicAt, fun _ _ => hasProd_one, .of_forall fun _ => rfl⟩

theorem mul (hf : Continues f) (hg : Continues g) : Continues (f * g) := by
  obtain ⟨b, F, mb, nb, mF, hp, eb⟩ := hf
  obtain ⟨c, G, mc, nc, mG, hq, ec⟩ := hg
  exact ⟨b*c, F*G, fun p => (mb p).mul (mc p),
    fun p s hs => mul_ne_zero (nb p s hs) (nc p s hs), mF.mul mG,
    fun s hs => (hp s hs).mul (hq s hs),
    (eb.and ec).mono fun _ e => congrArg₂ (· * ·) e.1 e.2⟩

theorem congr (hf : Continues f) (e : ∀ᶠ p in cofinite, f p = g p) : Continues g := by
  obtain ⟨b, F, mb, nb, mF, hp, eb⟩ := hf
  exact ⟨b, F, mb, nb, mF, hp, (eb.and e).mono fun _ h => h.1.trans h.2⟩

theorem complete (hf : Continues f) (mf : ∀ p, Meromorphic (f p)) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun p => f p s) (F s) := by
  classical
  obtain ⟨b, F, mb, nb, mF, hp, eb⟩ := hf
  let T := (eventually_cofinite.1 eb).toFinset
  let c := fun p => (b p)⁻¹ * f p
  refine ⟨F * ∏ p ∈ T, c p, mF.mul fun x => MeromorphicAt.prod
    (fun p _ => ((mb p).inv.mul (mf p)) x), fun s hs => ?_⟩
  have hc : HasProd (fun p => c p s) (∏ p ∈ T, c p s) := by
    apply hasProd_prod_of_ne_finset_one
    intro p h
    have e : b p = f p := by simpa [T] using h
    change (b p s)⁻¹ * f p s = 1
    rw [← e, inv_mul_cancel₀ (nb p s hs)]
  rw [Pi.mul_apply, Finset.prod_apply]
  refine ((hp s hs).mul hc).congr_fun (fun p => ?_)
  change f p s = b p s * ((b p s)⁻¹ * f p s)
  rw [mul_inv_cancel_left₀ (nb p s hs)]

end Continues

variable {K : Type} [Field K] [NumberField K]

def packet (α : Place K → Multiset ℂ) : EulerFamily := fun p s =>
  ∏ v ∈ primesAbove K p, factor v (α v) s

theorem packet_zero : packet (fun _ : Place K => 0) = 1 := by
  ext p s
  simp [packet, factor]

theorem packet_add (α β : Place K → Multiset ℂ) :
    packet (fun v => α v + β v) = packet α * packet β := by
  funext p s
  simp [packet, factor, Multiset.map_add, Multiset.prod_add, Finset.prod_mul_distrib]

theorem packet_congr {α β : Place K → Multiset ℂ} (h : Continues (packet α))
    (e : ∀ᶠ v in cofinite, α v = β v) : Continues (packet β) := by
  refine h.congr ?_
  filter_upwards [eventually_primesAbove.2 e] with p eq
  exact funext fun s => Finset.prod_congr rfl fun v m => by rw [eq v m]

/-- Regroup an unconditional Euler product by the rational prime under each place. -/
theorem group_places {f : Place K → ℂ} {z : ℂ} (h : HasProd f z) :
    HasProd (fun p => ∏ v ∈ primesAbove K p, f v) z := by
  choose p pr hp using (SlidingFunctions.Consequences.existsUnique_under (k := K))
  let q : Place K → Nat.Primes := fun v => ⟨p v, pr v⟩
  have eq (r : Nat.Primes) : {v | q v = r} = (primesAbove K r : Set (Place K)) :=
    Set.ext fun v => (Subtype.ext_iff.trans ((hp v r.1 r.2).symm.trans mem_primesAbove.symm))
  refine ((Equiv.sigmaFiberEquiv q).hasProd_iff.2 h).sigma fun r => ?_
  change HasProd (f ∘ @Subtype.val _ (fun v => q v = r)) _
  exact (show HasProd (f ∘ @Subtype.val _ (· ∈ {v | q v = r})) _ from by
    rw [eq r]
    exact (primesAbove K r).hasProd f)

end NFContinuation

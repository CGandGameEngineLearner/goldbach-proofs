import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part046
import Conjectures.Erdos.P388.Part054
import Conjectures.Erdos.P388.Part055
import Conjectures.Erdos.P388.Part056
import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part065
import Mathlib.RingTheory.Localization.Away.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.DecodeFromPair
section FileDecodeFromPair
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K ι Λ : Type} [Field K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
    {p m T J : ℕ} [Fact p.Prime] [CharP K p]
    {v : σ → ℝ} {Γ g c b ρ : ℝ}
    {Z : Set (σ → W p (m+1) K)} {z : ι → σ → W p (m+1) K} {target : Λ → ι}
    {F G : WP σ (m+1) K} {q : MvPolynomial σ K}

theorem from_pair
    (plan : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hf : Fintype.card σ ≤ T) (hJ : J = ⌊ρ*T⌋₊)
    (hq : Deg v c q) (hz : ∀ i, z i ∈ Z)
    (pair : Detect.Pair v Z (z ∘ target) q (Γ-8*g) c c c F G)
    (hx : Separated (fun l => center (z (target l))) v b) :
    SimCert z (fun i => probe J (sets hv Γ g c T) (multiplier q T J) (center (z i)))
      false target ((c+3)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  obtain ⟨_,hjt,hl,_⟩ := plan.sizes hT hJ
  refine SimCert.mono (decode (F := F) (G := G) (J := J) (T := T) (fun i => (hv i).le)
    hv' plan.cost_nn plan.low_nn (by omega) hf pair.left.deg pair.right.deg
    pair.left.en pair.right.en hq pair.dvd (fun i => pair.jet _ (hz i))
    (fun l => (pair.hit l).2) hx (plan.cover hv hT hJ)) ?_ ?_
  · rw [mul_assoc]
    exact le_rfl
  · exact mul_le_mul_of_nonneg_right hl (P_nonneg (p := p) (s := m+1))

theorem fixed_from_pair
    {i₀ : σ} {B N : ℕ} {μ : ι → W p (m+1) K}
    (plan : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hf : Fintype.card σ ≤ T) (hJ : J = ⌊ρ*T⌋₊)
    (hq : Deg v c q) (hz : ∀ i, z i ∈ Z)
    (pair : Detect.Pair v Z (z ∘ target) q (Γ-8*g) c c c F G)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hμ : ∀ i, W.base (μ i) ≠ 0) (hone : ∀ l, μ (target l) = 1)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hm : ∀ t, ∀ e ∈ sets hv Γ g c T t, e i₀ < N*T) :
    SimCert (fun i => lift (μ i) (z i))
      (fun i => Fibre.binomialProbe i₀ B N T J J
        (sets hv Γ g c T) (multiplier q T J) (center (z i)))
      false target ((((m:ℝ)+3)*(c+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  have hcert := from_pair plan hv hv' hT hf hJ hq hz pair hx
  have hT' : 0 < T := Nat.lt_of_not_ge fun h => by
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hT
    exact one_pos.not_ge hT
  have hb := binomial_cert (J₀ := J) hv (budget Γ g c T) _ hB hN hT' hm hcert
  have hc := plan.cost_nn
  refine SimCert.mono (hb.projective (by positivity) hμ hone) ?_ le_rfl
  push_cast
  have hf' : ρ/2 ≤ 1 := by linarith [plan.rho_le]
  linear_combination (T:ℝ)*(p:ℝ)^m*hf'

end Consecutive.Decode
end
end
end FileDecodeFromPair

-- Runs.DecodeMap
section FileDecodeMap
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Fibre

variable {σ τ R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L]
  [DecidableEq τ]

theorem map_probe (f : R →+* S) (J : ℕ) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ R) (x : σ → R) (b : τ) :
    (probe J I h x b).map f = probe J I (fun t => map f (h t)) (f ∘ x) b := by
  ext r k
  simp only [Matrix.map_apply, probe, Matrix.of_apply]
  split
  · rw [← coeff_map, map_translate, map_mul, map_monomial, map_one]
  · exact map_zero f

theorem map_lift (f : K →+* L) (q : σ) (P : Polynomial K) :
    map f (liftUniv q P) = liftUniv q (P.map f) := by
  rw [liftUniv, liftUniv, Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := map f)
    (by ext; simp [algebraMap_eq]), map_X]

theorem map_basis (f : K →+* L) (q : σ) (B T : ℕ) (m : σ →₀ ℕ) :
    map f (basisMonomial K q B T m) = basisMonomial L q B T m := by
  rw [basisMonomial, basisMonomial, map_mul, map_lift, map_basisPoly,
    map_monomial, map_one]

theorem map_binomialProbe (f : K →+* L) (q : σ) (B N T J j : ℕ)
    (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    (binomialProbe q B N T J j I h x b).map f =
    binomialProbe q B N T J j I (fun t => map f (h t)) (f ∘ x) b := by
  ext r k
  simp only [Matrix.map_apply, binomialProbe, Matrix.of_apply]
  split
  · rw [map_mul, map_pow, map_natCast, ← coeff_map, map_translate, map_mul, map_basis]
  · exact map_zero f

theorem map_multiplier (f : K →+* L) (Q : MvPolynomial σ K) (T J : ℕ) (b : Bool) :
    map f (Decode.multiplier Q T J b) = Decode.multiplier (map f Q) T J b := by
  cases b <;> simp [Decode.multiplier]

theorem map_fixed (f : K →+* L) (q : σ) (B n b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    map f (Fibre.multiplier K q B n b m D Y) = Fibre.multiplier L q B n b m D Y := by
  have h : f.comp (Int.castRingHom K) = Int.castRingHom L := Subsingleton.elim ..
  simp only [Fibre.multiplier, shiftedFactor, map_mul, map_pow, map_map,
    h, map_lift, Polynomial.map_comp, map_binomialPoly, Polynomial.map_add,
    Polynomial.map_X, Int.cast_one, map_one, Polynomial.map_one]

theorem map_coupled (f : K →+* L) (q : σ) (B N T J j : ℕ)
    (I : Bool → Finset (σ →₀ ℕ)) (P : MvPolynomial σ K) (x : σ → K) (b : Bool) (a c : ℕ) :
    (coupledProbe q B N T J j I P x b a c).map f =
    coupledProbe q B N T J j I (map f P) (f ∘ x) b a c := by
  ext r k
  simp only [Matrix.map_apply, coupledProbe, Matrix.of_apply, probeEntry, freeProduct, tag]
  split
  · rw [map_mul, map_pow, map_natCast, ← coeff_map, map_translate]
    simp only [map_mul, map_pow, map_basis, map_lift, map_basisPoly]
  · exact map_zero f

end Consecutive.Decode
end
end
end FileDecodeMap

-- Runs.DecodeRing
section FileDecodeRing
section
noncomputable section

namespace Consecutive.Decode.Local

open Consecutive.Fibre MvPolynomial

variable {σ R K : Type*} [CommRing R] [Field K]
  {T B N a c i n b m J j : ℕ}

def bin (R : Type*) [CommRing R] (B n : ℕ) : Polynomial R :=
  Polynomial.C ((basisFactor B n : R)*Ring.inverse (n.factorial : R)) * ascPochhammer R n

def balanced (R : Type*) [CommRing R] (B T a : ℕ) : Polynomial R :=
  bin R B (a/T)^(T-a % T) * bin R B (a/T+1)^(a % T)

def lift (q : σ) (P : Polynomial R) : MvPolynomial σ R :=
  Polynomial.aeval (X q) P

def factor (R : Type*) [CommRing R] (q : σ) (B n b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    MvPolynomial σ R :=
  map (Int.castRingHom R) D ^ b *
    (lift q ((bin R B n).comp (Polynomial.X + 1)) * map (Int.castRingHom R) Y ^ m)

def products (R : Type*) [CommRing R] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) (a c : ℕ) :
    MvPolynomial σ R :=
  lift q (balanced R B T (i q)) * monomial (i.erase q) 1 *
    (lift q (balanced R B T a) * lift q (balanced R B T c))

def entry (q : σ) (B N T J : ℕ) (x : σ → R) (u : σ →₀ ℕ)
    (P : MvPolynomial σ R) (i : σ →₀ ℕ) (a c : ℕ) : R :=
  (N.lcmUpto : R)^J * coeff u (translate x (P * products R q B T i a c))

theorem map_lift (f : R →+* K) (q : σ) (P : Polynomial R) :
    map f (lift q P) = liftUniv q (P.map f) := by
  rw [lift, liftUniv, Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := map f)
    (by ext; simp [algebraMap_eq]), map_X]

theorem map_inverse (f : R →+* K) {x : R} (hx : IsUnit x) :
    f (Ring.inverse x) = (f x)⁻¹ := by
  have hi := congrArg f (Ring.inverse_mul_cancel x hx)
  rw [map_mul, map_one] at hi
  exact (eq_inv_of_mul_eq_one_left hi)

theorem map_bin (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hn : n ≤ N) (B : ℕ) :
    (bin R B n).map f = binomialPoly K B n := by
  have ht : IsUnit (n.factorial : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hn)) hN
  simp [bin, binomialPoly, map_inverse f ht, div_eq_mul_inv]

theorem map_balanced (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hT : 0 < T)
    (ha : a < N*T) (B : ℕ) :
    (balanced R B T a).map f = basisPoly K B T a := by
  have he : a / T < N := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [balanced, basisPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
    map_bin f hN he.le, map_bin f hN he]

theorem map_factor (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hn : n ≤ N)
    (q : σ) (B b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    map f (factor R q B n b m D Y) = Fibre.multiplier K q B n b m D Y := by
  have h : f.comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim ..
  simp only [factor, Fibre.multiplier, shiftedFactor, map_mul, map_pow, map_map,
    h, map_lift, Polynomial.map_comp, map_bin f hN hn, Polynomial.map_add,
    Polynomial.map_X, Int.cast_one, map_one, Polynomial.map_one]

theorem map_products (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hT : 0 < T)
    {q : σ} {i : σ →₀ ℕ} (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T) (B : ℕ) :
    map f (products R q B T i a c) = freeProduct K q B T i a c := by
  simp only [products, freeProduct, basisMonomial, tag, map_mul, map_lift, map_monomial,
    map_one, map_balanced f hN hT hi, map_balanced f hN hT ha, map_balanced f hN hT hc]

theorem map_entry (f : R →+* K) (hN : IsUnit (N.factorial : R))
    (hn : n ≤ N) (hT : 0 < T) {q : σ} {i : σ →₀ ℕ}
    (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T)
    (B J b m : ℕ) (D Y : MvPolynomial σ ℤ) (x : σ → R) (u : σ →₀ ℕ) (e : ℕ) :
    f (entry q B N T J x u (factor R q B n b m D Y ^ e) i a c) =
    probeEntry q B N T J (f ∘ x) u (Fibre.multiplier K q B n b m D Y ^ e) i a c := by
  rw [entry, probeEntry, map_mul, map_pow, map_natCast, ← coeff_map, map_translate, map_mul,
    map_pow, map_factor f hN hn, map_products f hN hT hi ha hc]

end Consecutive.Decode.Local
end
end
end FileDecodeRing

-- Runs.DecodeReduction
section FileDecodeReduction
section
noncomputable section

namespace Consecutive.Decode

open Consecutive.Fibre MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction

variable {σ R K L : Type*} [CommRing R] [Field K] [Field L]
    {T B N a c i n b m J j : ℕ}

abbrev Localized (R : Type*) [CommRing R] (N : ℕ) := Localization.Away (N.factorial : R)

theorem lift_injective {f : R →+* K} {u : R}
    (hf : Function.Injective f) (hu : IsUnit (f u)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away u) u hu) := by
  unfold IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  constructor
  · intro he
    simpa only [IsLocalization.Away.lift_eq] using
      congrArg (IsLocalization.Away.lift (S := Localization.Away u) u hu) he
  · exact fun he => congrArg _ (hf he)

theorem natural_unit {f : R →+* K} (hN : (N.factorial : K) ≠ 0) :
    IsUnit (f (N.factorial : R)) := by
  rw [map_natCast]
  exact isUnit_iff_ne_zero.mpr hN

theorem lift_entry {f : R →+* K} (hN : (N.factorial : K) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) {q : σ} {i : σ →₀ ℕ}
    (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T)
    (B J b m : ℕ) (D Y : MvPolynomial σ ℤ) (x : σ → R) (u : σ →₀ ℕ) (e : ℕ) :
    IsLocalization.Away.lift (S := Localized R N) (N.factorial : R)
      (natural_unit (f := f) hN)
      (Local.entry q B N T J (algebraMap R (Localized R N) ∘ x) u
        (Local.factor _ q B n b m D Y ^ e) i a c) =
    probeEntry q B N T J (f ∘ x) u (Fibre.multiplier K q B n b m D Y ^ e) i a c := by
  have hu : IsUnit (N.factorial : Localized R N) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit
      (S := Localized R N) (N.factorial : R)
  rw [Local.map_entry _ hu hn hT hi ha hc]
  have hx : IsLocalization.Away.lift (S := Localized R N) (N.factorial : R)
      (natural_unit (f := f) hN) ∘ (algebraMap R (Localized R N) ∘ x) = f ∘ x := by
    funext i
    exact IsLocalization.Away.lift_eq _ _ (x i)
  rw [hx]

theorem reduce_entry {f : R →+* K} (g : R →+* L) (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hN' : (N.factorial : L) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) {q : σ} {i : σ →₀ ℕ}
    (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T)
    {D Y : MvPolynomial σ ℤ} {x : σ → R} {u : σ →₀ ℕ} {e : ℕ} {r : R}
    (hr : f r = probeEntry q B N T J (f ∘ x) u
      (Fibre.multiplier K q B n b m D Y ^ e) i a c) :
    g r = probeEntry q B N T J (g ∘ x) u
      (Fibre.multiplier L q B n b m D Y ^ e) i a c := by
  rw [← lift_entry (f := f) hN hn hT hi ha hc] at hr
  rw [← lift_entry (f := g) hN' hn hT hi ha hc]
  have h := lift_injective hf (natural_unit hN) ((IsLocalization.Away.lift_eq
    (S := Localized R N) _ (natural_unit (f := f) hN) r).trans hr)
  rw [← h, IsLocalization.Away.lift_eq]

theorem reduce_coupled {f : R →+* K} (g : R →+* L) (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hN' : (N.factorial : L) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) {q : σ} {I : Bool → Finset (σ →₀ ℕ)}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T) (ha : a < N*T) (hc : c < N*T)
    {D Y : MvPolynomial σ ℤ} {x : σ → R} {t : Bool} {r : Matrix (Row I) (Mon σ j) R}
    (hr : r.map f = coupledProbe q B N T J j I (Fibre.multiplier K q B n b m D Y)
      (f ∘ x) t a c) :
    r.map g = coupledProbe q B N T J j I (Fibre.multiplier L q B n b m D Y)
      (g ∘ x) t a c := by
  ext i u
  have he := congrArg (fun M => M i u) hr
  simp only [Matrix.map_apply,coupledProbe,Matrix.of_apply] at he ⊢
  split
  · exact reduce_entry g hf hN hN' hn hT (hi _ _ i.2.property) ha hc
      (x := x) ((he.trans (ite_eq_left ‹_›)))
  · rw [ite_eq_right ‹_›] at he
    rw [hf (he.trans (map_zero f).symm), map_zero]

theorem coupled_zero (q : σ) (B N T J j : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (P : MvPolynomial σ K) (x : σ → K) (t : Bool) :
    coupledProbe q B N T J j I P x t 0 0 =
    binomialProbe q B N T J j I (Decode.multiplier P T J) x t := by
  have he : (fun t => P ^ blockExponent T J t) = Decode.multiplier P T J := by
    funext t
    cases t <;> simp [blockExponent,Decode.multiplier]
  rw [coupledProbe_zero, he]

theorem reduce_binomial {f : R →+* K} (g : R →+* L) (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hN' : (N.factorial : L) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) (hpos : 0 < N) {q : σ} {I : Bool → Finset (σ →₀ ℕ)}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T)
    {D Y : MvPolynomial σ ℤ} {x : σ → R} {t : Bool} {r : Matrix (Row I) (Mon σ j) R}
    (hr : r.map f = binomialProbe q B N T J j I
      (Decode.multiplier (Fibre.multiplier K q B n b m D Y) T J) (f ∘ x) t) :
    r.map g = binomialProbe q B N T J j I
      (Decode.multiplier (Fibre.multiplier L q B n b m D Y) T J) (g ∘ x) t := by
  rw [← coupled_zero] at hr ⊢
  have hp : 0 < N*T := Nat.mul_pos hpos hT
  exact reduce_coupled g hf hN hN' hn hT hi hp hp (x := x) hr

end Consecutive.Decode
end
end
end FileDecodeReduction

-- Runs.DecodeTransfer
section FileDecodeTransfer
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K R ι Λ Υ : Type} [CommRing R] [Field K] [DecidableEq σ]
    [DecidableEq Λ] {p s T B N n b m J : ℕ} [Fact p.Prime] [NeZero s]
    {x : ι → σ → R} {target : Λ → ι} {z : ι → Υ → W p s (ZMod p)}
    {I : Bool → Finset (σ →₀ ℕ)}
    {r : ι → Bool → Matrix (Row I) (Mon σ J) R} {d ρ : ℝ}

omit [DecidableEq σ] in
theorem center_map (φ : R →+* W p s (ZMod p)) (y : σ → R) :
    center (φ ∘ y) = W.base.comp φ ∘ y := by
  funext i
  simp only [center, Function.comp_apply, RingHom.comp_apply, ZMod.pow_card_pow]

theorem SimCert.binomial_reduction {f : R →+* K} (φ : R →+* W p s (ZMod p))
    (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hp : N < p) (hn : n ≤ N)
    (hT : 0 < T) (hpos : 0 < N) {q : σ}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T)
    {D Y : MvPolynomial σ ℤ}
    (hr : ∀ i t, (r i t).map f = Fibre.binomialProbe q B N T J J I
      (multiplier (Fibre.multiplier K q B n b m D Y) T J) (f ∘ x i) t)
    (h : SimCert z
      (fun i => Fibre.binomialProbe q B N T J J I
        (multiplier (Fibre.multiplier (ZMod p) q B n b m D Y) T J) (center (φ ∘ x i)))
      false target d ρ) :
    SimCert z (fun i t => (r i t).map (W.base.comp φ)) false target d ρ := by
  have hN' : (N.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff _ p, (Fact.out : p.Prime).dvd_factorial]
    exact hp.not_ge
  have he (i : ι) (t : Bool) :
      (r i t).map (W.base.comp φ) = Fibre.binomialProbe q B N T J J I
        (multiplier (Fibre.multiplier (ZMod p) q B n b m D Y) T J)
        (center (φ ∘ x i)) t := by
    rw [center_map]
    exact reduce_binomial _ hf hN hN' hn hT hpos hi (x := x i) (hr i t)
  simp only [he]
  exact h

theorem SimCert.probe_reduction (φ : R →+* W p s (ZMod p))
    {h : Bool → MvPolynomial σ R}
    (cert : SimCert z
      (fun i => probe J I (fun a => map (W.base.comp φ) (h a)) (center (φ ∘ x i)))
      false target d ρ) :
    SimCert z (fun i t => (probe J I h (x i) t).map (W.base.comp φ)) false target d ρ := by
  simp only [map_probe]
  simp only [center_map] at cert
  exact cert

end Consecutive.Decode
end
end
end FileDecodeTransfer

-- Runs.DecodeCertified
section FileDecodeCertified
section
noncomputable section

namespace Consecutive.Decode

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.Transcendence.PolyAction
open NumberField Filter
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Consecutive.Price.Readout

variable {Γ A H O σ ι Λ : Type}
variable [Fintype H] [DecidableEq O] [DecidableEq Λ]
    {p s m T : ℕ} {d r : ℝ}

theorem SimCert.pull [Fact p.Prime] {F : Type} [Field F]
    {z : ι → σ → W p s F} {S : ι → A → Matrix H O F}
    {first : A} {target : Λ → ι}
    (h : SimCert z S first target d r) (f : Γ → ι) (g : Λ → Γ)
    (hg : ∀ l, f (g l) = target l) :
    SimCert (z ∘ f) (S ∘ f) first g d r := by
  obtain ⟨G,hG,hA,hB⟩ := h
  refine ⟨G,hG,fun i a c k => hA (f i) a c k, ?_⟩
  intro l c k
  rw [Function.comp_apply, Function.comp_apply, hg]
  exact hB l c k

variable {P : ProbeParameters} {K : Type} [Field K] [DecidableEq P.Target]
  {z : P.I × P.Target → σ → 𝓞 K} {S : Rows P H O (𝓞 K)}

theorem certified_of_eventual
    (hs : P.s = m+1)
    (hd : d ≤ P.σ.Cstar) (hr : P.σ.rho ≤ r)
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p (m+1) (ZMod p)),
      SimCert (fun i => φ ∘ z i) (rowsMap S (W.base.comp φ)) false (Prod.mk P.star)
        (d*T*(p:ℝ)^m) (r*T*(p:ℝ)^m)) :
    Certified T S z := by
  unfold Certified
  have ht (s : ℕ) [NeZero s] (e : s = m+1) :
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)),
        SimCert (fun i => φ ∘ z i) (rowsMap S (W.base.comp φ)) false (Prod.mk P.star)
          (P.σ.Cstar*T*(p:ℝ)^(s-1)) (P.σ.rho*T*(p:ℝ)^(s-1)) := by
    subst s
    filter_upwards [h] with p hp
    intro _ φ
    exact (hp φ).mono (by simp only [Nat.add_sub_cancel]; gcongr)
      (by simp only [Nat.add_sub_cancel]; gcongr)
  exact ht _ hs

def castRows (R : Type) [CommRing R] (S : Rows P H O ℤ) : Rows P H O R :=
  fun i a => (S i a).map (Int.castRingHom R)

def intRows (K : Type) [Field K] (S : Rows P H O ℤ) : Rows P H O (𝓞 K) :=
  castRows (𝓞 K) S

def intPoints (K : Type) [Field K] (z : P.I × P.Target → σ → ℤ) :
    P.I × P.Target → σ → 𝓞 K :=
  fun i => Int.castRingHom (𝓞 K) ∘ z i

theorem certified_of_integer {z : P.I × P.Target → σ → ℤ} {S : Rows P H O ℤ}
    (K : Type) [Field K] (hs : P.s = m+1)
    (hd : d ≤ P.σ.Cstar) (hr : P.σ.rho ≤ r)
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      SimCert (fun i j => (z i j : W p (m+1) (ZMod p)))
        (castRows (ZMod p) S) false (Prod.mk P.star)
        (d*T*(p:ℝ)^m) (r*T*(p:ℝ)^m)) :
    Certified T (intRows K S) (intPoints K z) := by
  apply certified_of_eventual hs hd hr
  filter_upwards [h] with p hp
  intro inst φ
  have hz : (fun i => φ ∘ intPoints K z i) =
      (fun i j => (z i j : W p (m+1) (ZMod p))) := by
    funext i j
    exact map_intCast _ _
  have hS : rowsMap (intRows K S) (W.base.comp φ) =
      castRows (ZMod p) S := by
    funext i a
    ext j k
    exact map_intCast (W.base.comp φ) (S i a j k)
  rw [hz,hS]
  exact hp

end Consecutive.Decode

namespace Consecutive.Price.Readout

open OAI.NumberTheory.ABC.Witt NumberField Filter
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

theorem Certified.compensate {P : ProbeParameters} {K : Type} [Field K] [DecidableEq P.Target]
    {σ H O : Type} [Fintype H] [DecidableEq O] [Finite O] {T : ℕ}
    {S : Rows P H O (𝓞 K)} {z : P.I × P.Target → σ → 𝓞 K} (cert : Certified T S z)
    {S' : Rows P H O (𝓞 K)} (u : O → ℕ) (hu : ∀ k, 0 < u k)
    (he : ∀ i a t k, (u k : 𝓞 K) * S' i a t k = S i a t k) :
    Certified T S' z := by
  have hlarge : ∀ᶠ p : ℕ in atTop, ∀ k, u k < p :=
    eventually_all.mpr fun k => eventually_gt_atTop _
  unfold Certified at *
  filter_upwards [hlarge,cert] with p hp hs
  intro inst φ
  apply Rank.compensate_cert (hs φ) (fun k => (u k : ZMod p))
  · intro k
    rw [ne_eq, CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt (hu k) (hp k)
  intro i a t k
  have hr := congrArg (W.base.comp φ) (he i a t k)
  rw [map_mul,map_natCast] at hr
  exact hr

end Consecutive.Price.Readout
end
end
end FileDecodeCertified

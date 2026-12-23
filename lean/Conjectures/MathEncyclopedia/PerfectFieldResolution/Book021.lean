import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.RingTheory.Algebraic.Integral
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book020

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring
section
/-!
# Polynomial and Tate subrings of bounded power series

The bounded series whose coefficients tend to zero form the closure of the
polynomial subring. Both subrings are stable under Hölder maps on coefficients
with positive integral exponent. In particular they are stable under powers of
Frobenius.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

open OAI.RingTheory
open Filter
open scoped Topology

section Tate

/-! ### Polynomial series -/

/-- The embedding of polynomials as series with finite support. -/
def ofPolynomial : Polynomial R →+* BoundedSeries R :=
  ofTate.toRingHom.comp (Tate.ofPolynomial 1).toRingHom

theorem ofPolynomial_eq (p : Polynomial R) : ofPolynomial p = ofTate (Tate.ofPolynomial _ p) := rfl

@[simp] theorem toPowerSeries_ofPolynomial (p : Polynomial R) :
    toPowerSeries (ofPolynomial p) = p := rfl

@[simp] theorem coeff_ofPolynomial (i : ℕ) (p : Polynomial R) :
    coeff i (ofPolynomial p) = p.coeff i :=
  Polynomial.coeff_coe ..

theorem constantCoeff_ofPolynomial (p : Polynomial R) :
    constantCoeff (ofPolynomial p) = p.coeff 0 := by
  rw [← coeff_zero_eq, coeff_ofPolynomial]

theorem ofPolynomial_injective : Function.Injective (ofPolynomial (R := R)) :=
  fun _ _ h => Polynomial.coe_injective R (congrArg toPowerSeries h)

@[simp] theorem ofPolynomial_C (a : R) : ofPolynomial (Polynomial.C a) = C a := by
  apply toPowerSeries_injective; simp

@[simp] theorem ofPolynomial_X : ofPolynomial Polynomial.X = (X : BoundedSeries R) := by
  apply toPowerSeries_injective; simp

@[simp] theorem ofPolynomial_monomial (i : ℕ) (a : R) :
    ofPolynomial (Polynomial.monomial i a) = monomial i a := by
  apply toPowerSeries_injective; simp

@[simp] theorem map_ofPolynomial (φ :ContractiveHom R S) (p : Polynomial R) :
    map φ (ofPolynomial p) = ofPolynomial (p.map φ.toRingHom) := ext (by simp)

theorem ofPolynomial_eq_aeval (p : Polynomial R) : ofPolynomial p = Polynomial.aeval X p := by
  have : ofPolynomial = (Polynomial.aeval (X : BoundedSeries R)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; rw [ofPolynomial_C]; simp; rfl
    · simp
  exact DFunLike.congr_fun this p

theorem hom_ofPolynomial {A : Type*} [CommRing A] (φ : BoundedSeries R →+* A) (p : Polynomial R) :
    φ (ofPolynomial p) = Polynomial.eval₂ (φ.comp C.toRingHom) (φ X) p := by
  have : φ.comp ofPolynomial = Polynomial.eval₂RingHom (φ.comp C.toRingHom) (φ X) := by
    apply Polynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun this p

theorem reparam_ofPolynomial {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (p : Polynomial R) :
    reparam x (ofPolynomial p) = Polynomial.aeval x p := by
  have : (reparam x).toRingHom.comp ofPolynomial = (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [reparam_X hx hx']
    intro; rfl
  exact DFunLike.congr_fun this p

/-- Series with finite support, as a subring of the bounded series. -/
def polynomialSubring : Subring (BoundedSeries R) := ofPolynomial.range

/-- A bounded series comes from a polynomial. -/
def IsPolynomial (f : BoundedSeries R) : Prop := ∃ p, ofPolynomial p = f

theorem mem_polynomialSubring {f : BoundedSeries R} : f ∈ polynomialSubring ↔ IsPolynomial f := .rfl

theorem isPolynomial_iff {f : BoundedSeries R} : IsPolynomial f ↔ ∃ p, ofPolynomial p = f := .rfl

@[simp] theorem isPolynomial_toPowerSeries {f : BoundedSeries R} :
    PowerSeries.IsPolynomial (toPowerSeries f) ↔ IsPolynomial f :=
  ⟨fun ⟨p,h⟩ => ⟨p,toPowerSeries_injective h⟩, by rintro ⟨p,rfl⟩; exact ⟨p,rfl⟩⟩

theorem isPolynomial_iff_coeff {f : BoundedSeries R} :
    IsPolynomial f ↔ ∃ n : ℕ, ∀ m ≥ n, coeff m f = 0 := by
  rw [← isPolynomial_toPowerSeries, PowerSeries.isPolynomial_iff_coeff]
  rfl

theorem isPolynomial_iff_eventually {f : BoundedSeries R} :
    IsPolynomial f ↔ ∀ᶠ n in atTop, coeff n f = 0 :=
  isPolynomial_iff_coeff.trans eventually_atTop.symm

theorem isPolynomial_ofPolynomial (p : Polynomial R) : IsPolynomial (ofPolynomial p) := ⟨p,rfl⟩
theorem isPolynomial_C (a : R) : IsPolynomial (C a) := ⟨_, ofPolynomial_C a⟩
theorem isPolynomial_X : IsPolynomial (X : BoundedSeries R) := ⟨_, ofPolynomial_X⟩

theorem IsPolynomial.add {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f + g) :=
  polynomialSubring.add_mem hf hg

theorem IsPolynomial.mul {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f * g) :=
  polynomialSubring.mul_mem hf hg

theorem IsPolynomial.sub {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f - g) :=
  polynomialSubring.sub_mem hf hg

theorem IsPolynomial.neg {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (-f) :=
  polynomialSubring.neg_mem hf

theorem IsPolynomial.pow {f : BoundedSeries R} (hf : IsPolynomial f) (n : ℕ) :
    IsPolynomial (f ^ n) :=
  polynomialSubring.pow_mem hf n

theorem IsPolynomial.zero : IsPolynomial (0 : BoundedSeries R) :=
  polynomialSubring.zero_mem

theorem IsPolynomial.one : IsPolynomial (1 : BoundedSeries R) :=
  polynomialSubring.one_mem

theorem polynomialSubring_le {A : Subring (BoundedSeries R)} (hC : ∀ a, C a ∈ A) (hX : X ∈ A) :
    polynomialSubring ≤ A := by
  intro f hf
  obtain ⟨p,rfl⟩ := mem_polynomialSubring.mp hf
  clear hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ofPolynomial_C, map_pow, ofPolynomial_X]
    exact A.mul_mem (hC _) (A.pow_mem hX _)

theorem IsPolynomial.apply {f : BoundedSeries R} (hf : IsPolynomial f)
    (φ : BoundedSeries R →+* BoundedSeries S) (hC : ∀ a, IsPolynomial (φ (C a)))
    (hX : IsPolynomial (φ X)) :
    IsPolynomial (φ f) :=
  polynomialSubring_le (A := polynomialSubring.comap φ) hC hX hf

theorem IsPolynomial.map {f : BoundedSeries R} (hf : IsPolynomial f) (φ :ContractiveHom R S) :
    IsPolynomial (map φ f) := by
  obtain ⟨p,rfl⟩ := hf
  rw [map_ofPolynomial]
  exact isPolynomial_ofPolynomial _

theorem isPolynomial_map_iff {φ :ContractiveHom R S} (hφ : Function.Injective φ) (f) :
    IsPolynomial (map φ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, map_eq_zero_iff _ hφ]

theorem IsPolynomial.reparam {f x : BoundedSeries R} (hf : IsPolynomial f)
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hp : IsPolynomial x) : IsPolynomial (reparam x f) :=
  hf.apply (BoundedSeries.reparam x).toRingHom (by simp [isPolynomial_C])
    (by simpa [reparam_X hx hx'])

theorem IsPolynomial.translate {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (translate f) :=
  hf.apply BoundedSeries.translate.toRingHom (by simp [isPolynomial_C]) (by
    simp; exact isPolynomial_X.add (isPolynomial_C _))

theorem isPolynomial_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    IsPolynomial (reparam (X^q) f) ↔ IsPolynomial f := by
  rw [← isPolynomial_toPowerSeries, toPowerSeries_reparam_X_pow hq,
    ← PowerSeries.reparam_X_pow hq, PowerSeries.isPolynomial_reparam_X_pow hq, isPolynomial_toPowerSeries]

/-! ### Tate series -/

@[simp] theorem ofTate_C (a : R) : ofTate (Tate.C a) = C a := rfl

theorem norm_ofTate (f : Tate R 1) : ‖ofTate f‖ = ‖f‖ := MvBoundedSeries.norm_ofTate f

theorem isometry_ofTate : Isometry (ofTate (R := R)) := MvBoundedSeries.isometry_ofTate

/-- The image of the closed unit disc algebra in the bounded series. -/
def tateSubring : Subring (BoundedSeries R) := ofTate.toRingHom.range

/-- A bounded series belongs to the closed unit disc algebra. -/
def IsTate (f : BoundedSeries R) : Prop := ∃ g, ofTate g = f

theorem mem_tateSubring {f : BoundedSeries R} : f ∈ tateSubring ↔ IsTate f := .rfl

theorem isTate_iff {f : BoundedSeries R} : IsTate f ↔ ∃ g, ofTate g = f := .rfl

theorem IsPolynomial.isTate {f : BoundedSeries R} (hf : IsPolynomial f) : IsTate f := by
  obtain ⟨p,rfl⟩ := hf; exact ⟨_, (ofPolynomial_eq p).symm⟩

theorem polynomialSubring_le_tateSubring :
    polynomialSubring (R := R) ≤ tateSubring := fun _ => IsPolynomial.isTate

theorem isTate_ofTate (g : Tate R 1) : IsTate (ofTate g) := ⟨g,rfl⟩

theorem isTate_ofPolynomial (p : Polynomial R) :
    IsTate (ofPolynomial p) := (isPolynomial_ofPolynomial _).isTate
theorem isTate_C (a : R) : IsTate (C a) := (isPolynomial_C _).isTate
theorem isTate_X : IsTate (X : BoundedSeries R) := isPolynomial_X.isTate

theorem IsTate.add {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f + g) :=
  tateSubring.add_mem hf hg

theorem IsTate.mul {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f * g) :=
  tateSubring.mul_mem hf hg

theorem IsTate.sub {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f - g) :=
  tateSubring.sub_mem hf hg

theorem IsTate.neg {f : BoundedSeries R} (hf : IsTate f) :
    IsTate (-f) :=
  tateSubring.neg_mem hf

theorem IsTate.pow {f : BoundedSeries R} (hf : IsTate f) (n : ℕ) :
    IsTate (f ^ n) :=
  tateSubring.pow_mem hf n

theorem IsTate.zero : IsTate (0 : BoundedSeries R) :=
  tateSubring.zero_mem

theorem IsTate.one : IsTate (1 : BoundedSeries R) :=
  tateSubring.one_mem

theorem isTate_iff_norm {f : BoundedSeries R} :
    IsTate f ↔ Tendsto (fun n => ‖coeff n f‖) atTop (𝓝 0) := by
  constructor
  · rintro ⟨g,rfl⟩; simpa using Tate.tendsto_norm_coeff_mul_weight g
  · intro h
    exact ⟨Tate.ofPowerSeries (toPowerSeries f) (by simpa), rfl⟩

theorem isTate_iff_coeff {f : BoundedSeries R} :
    IsTate f ↔ Tendsto (fun n => coeff n f) atTop (𝓝 0) :=
  isTate_iff_norm.trans tendsto_zero_iff_norm_tendsto_zero.symm

theorem IsTate.norm_lt_iff {f : BoundedSeries R} (hf : IsTate f) {c : ℝ} :
    ‖f‖ < c ↔ ∀ n, ‖coeff n f‖ < c := by
  obtain ⟨g,rfl⟩ := hf
  rw [norm_ofTate, Tate.norm_lt_iff]
  simp

theorem IsTate.tail {f : BoundedSeries R} (hf : IsTate f) : IsTate (tail f) := by
  rw [isTate_iff_coeff] at hf ⊢
  simp only [coeff_tail]
  exact hf.comp (tendsto_add_atTop_nat 1)

theorem IsTate.approx {f : BoundedSeries R} (hf : IsTate f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist f (ofPolynomial p) < ε := by
  obtain ⟨g,rfl⟩ := hf
  obtain ⟨p,hp⟩ := Tate.denseRange_ofPolynomial.exists_dist_lt g hε
  exact ⟨p, by rw [ofPolynomial_eq, isometry_ofTate.dist_eq]; exact hp⟩

theorem isTate_iff_closure {f : BoundedSeries R} :
    IsTate f ↔ f ∈ closure (polynomialSubring (R := R) : Set (BoundedSeries R)) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨p,hp⟩ := h.approx hε
    exact ⟨_, isPolynomial_ofPolynomial _, hp⟩
  · intro h
    rw [isTate_iff_coeff, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g,hg,hfg⟩ := h _ hε
    rw [dist_eq_norm_sub] at hfg
    filter_upwards [isPolynomial_iff_eventually.mp hg] with n hn
    simpa [hn] using (norm_coeff_le _ n).trans_lt hfg

theorem tateSubring_eq_closure :
    (tateSubring (R := R) : Set (BoundedSeries R)) =
      closure (polynomialSubring (R := R) : Set (BoundedSeries R)) :=
  Set.ext (fun _ => isTate_iff_closure)

theorem isClosed_tateSubring : IsClosed (tateSubring (R := R) : Set (BoundedSeries R)) := by
  rw [tateSubring_eq_closure]; exact isClosed_closure

theorem tateSubring_le {A : Subring (BoundedSeries R)} (ha : IsClosed (A : Set (BoundedSeries R)))
    (hC : ∀ a, C a ∈ A) (hX : X ∈ A) : tateSubring ≤ A :=
  fun _ hf => closure_minimal (polynomialSubring_le hC hX) ha (isTate_iff_closure.mp hf)

theorem IsTate.apply_continuous {f : BoundedSeries R} (hf : IsTate f)
    (φ : BoundedSeries R →+* BoundedSeries S) (hc : Continuous φ)
    (hC : ∀ a, IsTate (φ (C a))) (hX : IsTate (φ X)) :
    IsTate (φ f) :=
  tateSubring_le (A := tateSubring.comap φ) (isClosed_tateSubring.preimage hc) hC hX hf

theorem IsTate.apply {f : BoundedSeries R} (hf : IsTate f)
    (φ :ContractiveHom (BoundedSeries R) (BoundedSeries S))
    (hC : ∀ a, IsTate (φ (C a))) (hX : IsTate (φ X)) :
    IsTate (φ f) :=
  hf.apply_continuous φ.toRingHom φ.continuous hC hX

theorem IsTate.map {f : BoundedSeries R} (hf : IsTate f) (φ :ContractiveHom R S) :
    IsTate (map φ f) :=
  hf.apply _ (by simp [isTate_C]) (by rw [map_X]; exact isTate_X)

theorem isTate_map_iff {φ :ContractiveHom R S} (hφ : Isometry φ) (f) :
    IsTate (map φ f) ↔ IsTate f := by
  simp [isTate_iff_norm, (AddMonoidHomClass.isometry_iff_norm _).mp hφ]

theorem IsTate.reparam {f x : BoundedSeries R} (hf : IsTate f)
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (ht : IsTate x) : IsTate (reparam x f) :=
  hf.apply _ (by simp [isTate_C]) (by rwa [reparam_X hx hx'])

theorem IsTate.translate {f : BoundedSeries R} (hf : IsTate f) : IsTate (translate f) :=
  hf.apply _ (by simp [isTate_C])
    (by rw [translate_X]; exact isTate_X.add (isTate_C _))

theorem isTate_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    IsTate (reparam (X^q) f) ↔ IsTate f := by
  constructor
  · rw [isTate_iff_coeff, isTate_iff_coeff]
    intro h
    have hm : Tendsto (fun n : ℕ => q*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hq)) tendsto_id
    simpa [Function.comp_def, coeff_reparam_X_pow hq,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)] using h.comp hm
  · intro h
    exact h.reparam (by simp [hq]) ((norm_pow_le' _ (Nat.pos_of_ne_zero hq)).trans
      (pow_le_one₀ (norm_nonneg _) norm_X_le)) (isTate_X.pow q)

theorem hom_ofTate [CompleteSpace S] (φ :ContractiveHom (BoundedSeries R) S) (hx : ‖φ X‖ ≤ 1)
    (f : Tate R 1) :
    φ (ofTate f) = Tate.eval₂ (φ.comp C) (φ X) hx f := by
  have : φ.comp ofTate = Tate.eval₂ (φ.comp C) (φ X) hx := by
    apply Tate.hom_ext <;> simp
  exact DFunLike.congr_fun this f

/-- Factor a ring homomorphism through the Tate subring. -/
def liftTateHom {A : Type*} [CommRing A] (φ : A →+* BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) : A →+* Tate R 1 :=
  Tate.lift (toPowerSeries.comp φ) (fun a => by simpa using isTate_iff_norm.mp (h a))

@[simp] theorem ofTate_liftTateHom {A : Type*} [CommRing A] (φ : A →+* BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) (a) :
    ofTate (liftTateHom φ h a) = φ a := rfl

/-- Factor a contractive homomorphism through the Tate subring. -/
def liftTate {A : Type*} [NormedCommRing A] (φ :ContractiveHom A (BoundedSeries R))
    (h : ∀ a, IsTate (φ a)) :ContractiveHom A (Tate R 1) :=
  ⟨liftTateHom φ.toRingHom h, fun a => by
    rw [← norm_ofTate]
    exact φ.norm_le a⟩

@[simp] theorem ofTate_liftTate {A : Type*} [NormedCommRing A] (φ :ContractiveHom A (BoundedSeries R))
    (h : ∀ a, IsTate (φ a)) (a) :
    ofTate (liftTate φ h a) = φ a := rfl

end Tate

section CoefficientMaps

/-! ### Hölder maps -/

section

variable {q : ℕ} (φ : R →+* S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)

/-- Map coefficients by φ, with boundedness from a Hölder estimate with exponent q. -/
def mapHolder : BoundedSeries R →+* BoundedSeries S where
  toFun f := ofPowerSeries (PowerSeries.map φ (toPowerSeries f)) ⟨‖f‖^q, fun n => by
    rw [PowerSeries.coeff_map, coeff_toPowerSeries]
    exact (hφ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_coeff_le ..) _)⟩
  map_one' := by apply toPowerSeries_injective; simp
  map_zero' := by apply toPowerSeries_injective; simp
  map_add' _ _ := by apply toPowerSeries_injective; simp
  map_mul' _ _ := by apply toPowerSeries_injective; simp

@[simp] theorem toPowerSeries_mapHolder (f) :
    toPowerSeries (mapHolder φ hφ f) = PowerSeries.map φ (toPowerSeries f) := rfl

@[simp] theorem coeff_mapHolder (i) (f) : coeff i (mapHolder φ hφ f) = φ (coeff i f) := rfl

@[simp] theorem constantCoeff_mapHolder (f) :
    constantCoeff (mapHolder φ hφ f) = φ (constantCoeff f) := rfl

@[simp] theorem mapHolder_C (a) : mapHolder φ hφ (C a) = C (φ a) := by
  apply toPowerSeries_injective; simp

@[simp] theorem mapHolder_X : mapHolder φ hφ X = X := by
  apply toPowerSeries_injective; simp

@[simp] theorem mapHolder_ofPolynomial (p : Polynomial R) :
    mapHolder φ hφ (ofPolynomial p) = ofPolynomial (p.map φ) := ext (by simp)

theorem norm_mapHolder_le (f) : ‖mapHolder φ hφ f‖ ≤ ‖f‖^q :=
  norm_le_iff.mpr (fun _ =>
    (hφ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_coeff_le ..) _))

theorem norm_mapHolder_le_one {f} (hf : ‖f‖ ≤ 1) : ‖mapHolder φ hφ f‖ ≤ 1 :=
  (norm_mapHolder_le ..).trans (pow_le_one₀ (norm_nonneg _) hf)

theorem norm_mapHolder (hq : q ≠ 0) (he : ∀ x, ‖φ x‖ = ‖x‖^q) (f) :
    ‖mapHolder φ hφ f‖ = ‖f‖^q := by
  have : ‖f‖ ≤ ‖mapHolder φ hφ f‖^((q : ℝ)⁻¹) := by
    refine norm_le_iff.mpr fun i => ?_
    rw [← Real.pow_rpow_inv_natCast (norm_nonneg (coeff i f)) hq, ← he, ← coeff_mapHolder φ hφ]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_coeff_le ..) (by positivity)
  exact le_antisymm (norm_mapHolder_le ..)
    ((pow_le_pow_left₀ (norm_nonneg _) this _).trans_eq
      (Real.rpow_inv_natCast_pow (norm_nonneg _) hq))

theorem continuous_mapHolder (hq : q ≠ 0) : Continuous (mapHolder φ hφ) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply squeeze_zero_norm (norm_mapHolder_le φ hφ)
  simpa [hq] using! ((continuous_id' (X := BoundedSeries R)).norm.pow q).tendsto 0

theorem IsPolynomial.mapHolder {f} (hf : IsPolynomial f) : IsPolynomial (mapHolder φ hφ f) := by
  obtain ⟨p,rfl⟩ := hf
  rw [mapHolder_ofPolynomial]
  exact isPolynomial_ofPolynomial _

theorem IsTate.mapHolder {f} (hf : IsTate f) (hq : q ≠ 0) : IsTate (mapHolder φ hφ f) :=
  hf.apply_continuous _ (continuous_mapHolder φ hφ hq) (by simp [isTate_C]) (by simp [isTate_X])

theorem isPolynomial_mapHolder_iff (he : Function.Injective φ) (f) :
    IsPolynomial (mapHolder φ hφ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, map_eq_zero_iff _ he]

theorem isTate_mapHolder_iff (hq : q ≠ 0) (he : ∀ x, ‖φ x‖ = ‖x‖^q) (f) :
    IsTate (mapHolder φ hφ f) ↔ IsTate f := by
  constructor
  · rw [isTate_iff_norm, isTate_iff_norm]
    intro h
    simp only [coeff_mapHolder, he] at h
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    filter_upwards [h _ (pow_pos hε q)] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hi ⊢
    exact lt_of_not_ge fun hh => hi.not_ge (pow_le_pow_left₀ hε.le hh q)
  · intro h
    exact h.mapHolder φ hφ hq

theorem mapHolder_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    mapHolder φ hφ (reparam x f) = reparam (mapHolder φ hφ x) (mapHolder φ hφ f) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam (x := mapHolder φ hφ x) (by simp [hx]) (norm_mapHolder_le_one _ _ hx'),
    toPowerSeries_mapHolder, toPowerSeries_reparam hx hx',
    PowerSeries.map_reparam φ (show PowerSeries.constantCoeff (toPowerSeries x) = 0 from hx)]
  rfl

theorem mapHolder_translate (f) :
    mapHolder (mapHolder φ hφ) (norm_mapHolder_le φ hφ) (translate f) =
      translate (mapHolder φ hφ f) :=
  ext fun _ => ext (by simp [coeff_coeff_translate])

end

/-! ### Frobenius twist -/

variable (p : ℕ) [Fact p.Prime] [CharP R p]

private theorem prime_pow_ne_zero (n : ℕ) : p^n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

omit [IsUltrametricDist R] in
theorem norm_iterateFrobenius_le (n : ℕ) (x : R) :
    ‖iterateFrobenius R p n x‖ ≤ ‖x‖^(p^n) := by
  rw [iterateFrobenius_def]
  exact norm_pow_le' _ (Nat.pos_of_ne_zero (prime_pow_ne_zero p n))

/-- Apply the `n`-fold Frobenius to each coefficient, keeping the variable fixed. -/
def mapFrobenius (n : ℕ) : BoundedSeries R →+* BoundedSeries R :=
  mapHolder _ (norm_iterateFrobenius_le p n)

variable (n : ℕ)

@[simp] theorem toPowerSeries_mapFrobenius (f : BoundedSeries R) :
    toPowerSeries (mapFrobenius p n f) =
      PowerSeries.map (iterateFrobenius R p n) (toPowerSeries f) := rfl

@[simp] theorem coeff_mapFrobenius (i) (f : BoundedSeries R) :
    coeff i (mapFrobenius p n f) = coeff i f ^ (p^n) :=
  iterateFrobenius_def ..

@[simp] theorem constantCoeff_mapFrobenius (f : BoundedSeries R) :
    constantCoeff (mapFrobenius p n f) = constantCoeff f ^ (p^n) :=
  iterateFrobenius_def ..

@[simp] theorem mapFrobenius_C (a : R) : mapFrobenius p n (C a) = C (a^(p^n)) := by
  rw [mapFrobenius, mapHolder_C, iterateFrobenius_def]

@[simp] theorem mapFrobenius_X : mapFrobenius p n (X : BoundedSeries R) = X := mapHolder_X ..

@[simp] theorem mapFrobenius_ofPolynomial (f : Polynomial R) :
    mapFrobenius p n (ofPolynomial f) = ofPolynomial (f.map (iterateFrobenius R p n)) :=
  mapHolder_ofPolynomial ..

theorem norm_mapFrobenius_le (f : BoundedSeries R) : ‖mapFrobenius p n f‖ ≤ ‖f‖^(p^n) :=
  norm_mapHolder_le ..

theorem norm_mapFrobenius_le_one {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) : ‖mapFrobenius p n f‖ ≤ 1 :=
  norm_mapHolder_le_one _ _ hf

theorem continuous_mapFrobenius : Continuous (mapFrobenius (R := R) p n) :=
  continuous_mapHolder _ _ (prime_pow_ne_zero p n)

theorem IsPolynomial.mapFrobenius {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (mapFrobenius p n f) := hf.mapHolder ..

theorem IsTate.mapFrobenius {f : BoundedSeries R} (hf : IsTate f) : IsTate (mapFrobenius p n f) :=
  hf.mapHolder _ _ (prime_pow_ne_zero p n)

theorem mapFrobenius_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    mapFrobenius p n (reparam x f) = reparam (mapFrobenius p n x) (mapFrobenius p n f) :=
  mapHolder_reparam _ _ hx hx' f

theorem reparam_X_pow_mapFrobenius [NormOneLeOne R] (f : BoundedSeries R) :
    reparam (X^(p^n)) (mapFrobenius p n f) = f^(p^n) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam_X_pow (prime_pow_ne_zero p n), map_pow, toPowerSeries_mapFrobenius,
    ← PowerSeries.reparam_X_pow, PowerSeries.reparam_map_iterateFrobenius]

theorem coeff_pow_prime_pow (f : BoundedSeries R) (i) :
    coeff i (f^(p^n)) =
      if p^n ∣ i then coeff (i / p^n) f ^ (p^n) else 0 := by
  rw [← coeff_toPowerSeries, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_iterate,
    coeff_toPowerSeries]

@[simp] theorem mapFrobenius_zero : mapFrobenius (R := R) p 0 = RingHom.id _ :=
  RingHom.ext fun _ => ext (by simp)

theorem mapFrobenius_add (m : ℕ) (f : BoundedSeries R) :
    mapFrobenius p (n+m) f = mapFrobenius p n (mapFrobenius p m f) :=
  ext (by simp [pow_add, pow_mul'])

theorem mapFrobenius_commutes [CharP S p] (φ :ContractiveHom R S) (f) :
    map φ (mapFrobenius p n f) = mapFrobenius p n (map φ f) :=
  ext (by simp)

variable [NormMulClass R]

omit [IsUltrametricDist R] in
private theorem norm_iterateFrobenius (x : R) :
    ‖iterateFrobenius R p n x‖ = ‖x‖^(p^n) := by
  rw [iterateFrobenius_def]
  suffices ∀ m : ℕ, ‖x^(m+1)‖ = ‖x‖^(m+1) by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (prime_pow_ne_zero p n)
    rw [hm]; exact this m
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, norm_mul, ih, pow_succ _ (m+1)]

@[simp] theorem norm_mapFrobenius (f : BoundedSeries R) : ‖mapFrobenius p n f‖ = ‖f‖^(p^n) :=
  norm_mapHolder _ _ (prime_pow_ne_zero p n) (norm_iterateFrobenius p n) f

theorem mapFrobenius_injective : Function.Injective (mapFrobenius (R := R) p n) :=
  (injective_iff_map_eq_zero _).mpr fun f hf => by
    by_contra hn
    have : ‖mapFrobenius p n f‖ ≠ 0 := (norm_mapFrobenius _ _ _).trans_ne
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    exact this (by rw [hf, norm_zero])

theorem isTate_mapFrobenius_iff (f : BoundedSeries R) : IsTate (mapFrobenius p n f) ↔ IsTate f :=
  isTate_mapHolder_iff _ _ (prime_pow_ne_zero p n) (norm_iterateFrobenius p n) f

theorem isPolynomial_mapFrobenius_iff (f : BoundedSeries R) :
    IsPolynomial (mapFrobenius p n f) ↔ IsPolynomial f := by
  apply isPolynomial_mapHolder_iff
  intro a b h
  have : C a = C b := (mapFrobenius_injective p n) (by
    rw [mapFrobenius, mapHolder_C, mapHolder_C, h])
  exact MvBoundedSeries.C_injective this

end CoefficientMaps

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction
section
/-!
# Coefficientwise reduction of bounded series

Coefficientwise reduction (`reduceCoeff`) takes values in formal power series over
the residue ring. On integral Tate series, it induces the same congruence as reduction
in the Banach ring of series (`residue`).
-/

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

open OAI.RingTheory
namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-! ### One variable -/

section

/-- Coefficientwise reduction. Zero outside the unit ball. -/
def reduceCoeff (f : BoundedSeries R) : PowerSeries (ResidueRing R) := residueSeries (residue f)

variable {f g : BoundedSeries R}

@[simp] theorem reduceCoeff_zero : reduceCoeff (0 : BoundedSeries R) = 0 := by simp [reduceCoeff]

@[simp] theorem reduceCoeff_one : reduceCoeff (1 : BoundedSeries R) = 1 := by simp [reduceCoeff]

@[simp] theorem reduceCoeff_neg (f : BoundedSeries R) : reduceCoeff (-f) = -reduceCoeff f := by
  simp [reduceCoeff]

theorem reduceCoeff_add (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f + g) = reduceCoeff f + reduceCoeff g := by simp [reduceCoeff, residue_add hf hg]

theorem reduceCoeff_sub (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f - g) = reduceCoeff f - reduceCoeff g := by simp [reduceCoeff, residue_sub hf hg]

theorem reduceCoeff_mul (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f * g) = reduceCoeff f * reduceCoeff g := by simp [reduceCoeff, residue_mul hf hg]

theorem reduceCoeff_pow (hf : ‖f‖ ≤ 1) (n : ℕ) : reduceCoeff (f ^ n) = reduceCoeff f ^ n := by
  simp [reduceCoeff, residue_pow hf]

theorem reduceCoeff_sum {ι : Type*} {s : Finset ι} {x : ι → BoundedSeries R}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    reduceCoeff (∑ i ∈ s, x i) = ∑ i ∈ s, reduceCoeff (x i) := by simp [reduceCoeff, residue_sum hx]

theorem coeff_reduceCoeff (hf : ‖f‖ ≤ 1) (i : ℕ) :
    PowerSeries.coeff i (reduceCoeff f) = residue (coeff i f) := by
  rw [reduceCoeff, residue_of_le hf, coeff_reductionSeries_mk,
    residue_of_le ((norm_coeff_le ..).trans hf)]
  rfl

theorem constantCoeff_reduceCoeff (hf : ‖f‖ ≤ 1) :
    PowerSeries.constantCoeff (reduceCoeff f) = residue (constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_reduceCoeff hf, coeff_zero_eq]

@[simp] theorem reduceCoeff_C (a : R) : reduceCoeff (C a) = PowerSeries.C (residue a) := by
  rw [reduceCoeff, residue_map_of_isometry C, reductionSeries_map_C]
  exact (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

@[simp] theorem reduceCoeff_X : reduceCoeff (X : BoundedSeries R) = PowerSeries.X := by
  rw [reduceCoeff, residue_of_le norm_X_le]
  exact reductionSeries_mk_XBall

theorem reduceCoeff_map (φ :ContractiveHom R S) (hf : ‖f‖ ≤ 1) :
    reduceCoeff (map φ f) = PowerSeries.map (ResidueRing.map φ) (reduceCoeff f) := by
  rw [reduceCoeff, residue_map _ hf, reductionSeries_map]; rfl

theorem reduceCoeff_mapHolder {q : ℕ} (φ : R →+* S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)
    (ψ : ResidueRing R →+* ResidueRing S) (hψ : ∀ x, ‖x‖ ≤ 1 → residue (φ x) = ψ (residue x))
    (hf : ‖f‖ ≤ 1) :
    reduceCoeff (mapHolder φ hφ f) = PowerSeries.map ψ (reduceCoeff f) := by
  ext i
  rw [coeff_reduceCoeff (norm_mapHolder_le_one _ _ hf), coeff_mapHolder, PowerSeries.coeff_map,
    coeff_reduceCoeff hf]
  exact hψ _ ((norm_coeff_le ..).trans hf)

theorem reduceCoeff_mapFrobenius (p : ℕ) [Fact p.Prime] [CharP R p] [CharP (ResidueRing R) p]
    (n : ℕ) (hf : ‖f‖ ≤ 1) :
    reduceCoeff (mapFrobenius p n f) =
      PowerSeries.map (iterateFrobenius (ResidueRing R) p n) (reduceCoeff f) := by
  apply reduceCoeff_mapHolder _ _ _ _ hf
  intro x hx
  simp [iterateFrobenius_def, residue_pow hx]

/-! ### Congruence and Tate series -/

theorem reduceCoeff_of_lt (hf : ‖f‖ < 1) : reduceCoeff f = 0 := by
  rw [reduceCoeff, (residue_eq_zero hf.le).mpr hf, map_zero]

theorem reduceCoeff_of_gt (hf : 1 < ‖f‖) : reduceCoeff f = 0 := by
  rw [reduceCoeff, residue_of_gt hf, map_zero]

theorem norm_eq_of_reduceCoeff_ne_zero (hf : reduceCoeff f ≠ 0) : ‖f‖ = 1 :=
  residue_ne_zero.mp (fun h => hf (by rw [reduceCoeff, h, map_zero]))

theorem reduceCoeff_eq_zero (hf : ‖f‖ ≤ 1) :
    reduceCoeff f = 0 ↔ ∀ i, ‖coeff i f‖ < 1 := by
  rw [PowerSeries.ext_iff]
  exact forall_congr' fun i => by
    rw [map_zero, coeff_reduceCoeff hf, residue_eq_zero ((norm_coeff_le ..).trans hf)]

theorem reduceCoeff_eq_reduceCoeff (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ∀ i, ‖coeff i f - coeff i g‖ < 1 := by
  rw [PowerSeries.ext_iff]
  exact forall_congr' fun i => by
    rw [coeff_reduceCoeff hf, coeff_reduceCoeff hg]
    exact residue_eq_residue ((norm_coeff_le ..).trans hf) ((norm_coeff_le ..).trans hg)

theorem reduceCoeff_eq_of_norm_sub_lt (h : ‖f - g‖ < 1) : reduceCoeff f = reduceCoeff g := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · have hg : ‖g‖ ≤ 1 := by
      nth_rw 1 [show g = f + -(f - g) by abel]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le hf (by simpa only [norm_neg] using h.le))
    exact congrArg residueSeries ((residue_eq_residue hf hg).mpr h)
  · have hg : 1 < ‖g‖ := by
      by_contra! hn
      apply hf.not_ge
      rw [← sub_add_cancel f g]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le hn)
    rw [reduceCoeff_of_gt hf, reduceCoeff_of_gt hg]

theorem IsTate.reduceCoeff_eq_zero (ht : IsTate f) (hf : ‖f‖ ≤ 1) :
    reduceCoeff f = 0 ↔ ‖f‖ < 1 := by rw [BoundedSeries.reduceCoeff_eq_zero hf, ht.norm_lt_iff]

theorem IsTate.reduceCoeff_ne_zero (ht : IsTate f) :
    reduceCoeff f ≠ 0 ↔ ‖f‖ = 1 :=
  ⟨norm_eq_of_reduceCoeff_ne_zero, fun h hz => (ht.reduceCoeff_eq_zero h.le).mp hz |>.ne h⟩

theorem IsTate.reduceCoeff_eq_reduceCoeff (ht : IsTate f) (hu : IsTate g)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ‖f - g‖ < 1 := by
  simp [BoundedSeries.reduceCoeff_eq_reduceCoeff hf hg, (ht.sub hu).norm_lt_iff]

theorem reduceCoeff_ofTate {g : Tate R 1} (hg : ‖g‖ ≤ 1) :
    reduceCoeff (ofTate g) =
      (Tate.reductionEquiv zero_lt_one (residue g) : PowerSeries (ResidueRing R)) := by
  rw [reduceCoeff, residue_map _ hg, reductionSeries_ofTate zero_lt_one]

theorem IsTate.reduceCoeff (ht : IsTate f) : PowerSeries.IsPolynomial (reduceCoeff f) := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · obtain ⟨g,rfl⟩ := ht
    rw [norm_ofTate] at hf
    rw [reduceCoeff_ofTate hf]
    exact PowerSeries.isPolynomial_coe _
  · rw [reduceCoeff_of_gt hf]
    exact .zero

theorem IsPolynomial.reduceCoeff (ht : IsPolynomial f) : PowerSeries.IsPolynomial (reduceCoeff f) :=
  ht.isTate.reduceCoeff

/-! ### Lifting -/

theorem exists_reduceCoeff_support (g : PowerSeries (ResidueRing R)) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧
      ∀ i, PowerSeries.coeff i g = 0 → coeff i f = 0 := by
  have (i : ℕ) : ∃ x, ‖x‖ ≤ 1 ∧ residue x = PowerSeries.coeff i g ∧
      (PowerSeries.coeff i g = 0 → x = 0) := by
    by_cases h : PowerSeries.coeff i g = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨x,hx,hx'⟩ := exists_residue (PowerSeries.coeff i g)
    exact ⟨x, hx, hx', fun h' => (h h').elim⟩
  choose a ha hb hc using this
  let f := ofCoeff a ⟨_, ha⟩
  have hf : ‖f‖ ≤ 1 := norm_le_iff.mpr (by simpa [f])
  refine ⟨f,hf,PowerSeries.ext fun i => ?_, by simpa [f]⟩
  rw [coeff_reduceCoeff hf, coeff_ofCoeff, hb]

theorem exists_reduceCoeff (g : PowerSeries (ResidueRing R)) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g := by
  obtain ⟨f,hf,hg,_⟩ := exists_reduceCoeff_support g
  exact ⟨f,hf,hg⟩

theorem exists_reduceCoeff_isPolynomial {g : PowerSeries (ResidueRing R)} (hg : PowerSeries.IsPolynomial g) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ IsPolynomial f := by
  obtain ⟨f,hf,hfg,h⟩ := exists_reduceCoeff_support g
  exact ⟨f, hf, hfg, isPolynomial_iff_eventually.mpr
    ((PowerSeries.isPolynomial_iff_eventually.mp hg).mono h)⟩

end

/-! ### Naturality for substitutions -/

/-- Induced map of a motion. -/
def reduceCoeffHom (φ :ContractiveHom R (BoundedSeries S)) :
    ResidueRing R →+* PowerSeries (ResidueRing S) :=
  residueSeries.comp (ResidueRing.map φ)

theorem reduceCoeffHom_residue (φ :ContractiveHom R (BoundedSeries S)) {a} (ha : ‖a‖ ≤ 1) :
    reduceCoeffHom φ (residue a) = reduceCoeff (φ a) := by rw [reduceCoeff, residue_map _ ha]; rfl

@[simp] theorem reduceCoeffHom_C :
    reduceCoeffHom C = (PowerSeries.C : ResidueRing R →+* _) :=
  RingHom.ext (reductionSeries_map_C)

theorem reduction_hom_ext {T : Type*} [CommRing T] {F G : ResidueRing (BoundedSeries R) →+* T}
    (h : PowerSeries.AdicallySeparated (F (residue X)))
    (hC : ∀ a, ‖a‖ ≤ 1 → F (residue (C a)) = G (residue (C a)))
    (hX : F (residue X) = G (residue X)) :
    F = G := by
  refine PowerSeries.hom_ext_of_adic_expansion _ (fun a : UnitBall R => residue (C a.val)) ?_ h
    (fun a => hC _ a.norm_le) hX
  intro z
  obtain ⟨f,hf,rfl⟩ := exists_residue z
  refine ⟨residue (tail f), ⟨_, (constantCoeff.norm_le f).trans hf⟩, ?_⟩
  have ht := (tail_norm_le f).trans hf
  rw [← residue_mul norm_X_le ht, ← residue_add]
  · exact congrArg residue (eq_X_mul_tail_add_C f)
  · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans norm_X_le)
  · exact (C.norm_le _).trans ((constantCoeff.norm_le _).trans hf)

theorem reduceCoeff_natural_aux {T : Type*} [CommRing T]
    (ψ : ResidueRing S →+* T) (F :ContractiveHom (BoundedSeries R) S)
    (G : PowerSeries (ResidueRing R) →+* T)
    (h : PowerSeries.AdicallySeparated (G PowerSeries.X))
    (hC : ∀ a, ‖a‖ ≤ 1 → ψ (residue (F (C a))) = G (PowerSeries.C (residue a)))
    (hX : ψ (residue (F X)) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    ψ (residue (F f)) = G (reduceCoeff f) := by
  have : G.comp residueSeries = ψ.comp (ResidueRing.map F) := by
    apply reduction_hom_ext
    · change PowerSeries.AdicallySeparated (G (reduceCoeff X))
      rwa [reduceCoeff_X]
    · intro a ha
      rw [RingHom.comp_apply, RingHom.comp_apply, ← residue_map F ((C.norm_le _).trans ha)]
      rw [hC a ha, ← reduceCoeff_C]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, ← residue_map F norm_X_le, hX, ← reduceCoeff_X]
      rfl
  rw [residue_map _ hf]
  exact DFunLike.congr_fun this.symm _

theorem reduceCoeff_natural
    (F :ContractiveHom (BoundedSeries R) (BoundedSeries S))
    (G : PowerSeries (ResidueRing R) →+* PowerSeries (ResidueRing S))
    (h : PowerSeries.constantCoeff (G PowerSeries.X) = 0)
    (hC : ∀ a, ‖a‖ ≤ 1 → reduceCoeff (F (C a)) = G (PowerSeries.C (residue a)))
    (hX : reduceCoeff (F X) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (F f) = G (reduceCoeff f) :=
  reduceCoeff_natural_aux residueSeries F G (PowerSeries.adicallySeparated_of_constantCoeff h) hC hX hf

theorem reduceCoeff_reparam₂ (φ :ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (reparam₂ φ x f) =
      PowerSeries.reparam₂ (reduceCoeffHom φ) (reduceCoeff x) (reduceCoeff f) := by
  refine reduceCoeff_natural _ _ (by simp) ?_ ?_ hf
  · intro a ha; simp [reduceCoeffHom_residue φ ha]
  · rw [reparam₂_X φ hx hx', PowerSeries.reparam₂_X]
    simp [constantCoeff_reduceCoeff hx', hx]

theorem reduceCoeff_reparam {x : BoundedSeries R} (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (reparam x f) = PowerSeries.reparam (reduceCoeff x) (reduceCoeff f) := by
  rw [reparam, reduceCoeff_reparam₂ _ hx hx' hf, reduceCoeffHom_C]; rfl

theorem reduceCoeff_extend (φ :ContractiveHom R (BoundedSeries S))
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (extend φ f) =
      PowerSeries.reparam₂ (reduceCoeffHom φ) PowerSeries.X (reduceCoeff f) := by
  rw [extend, reduceCoeff_reparam₂ φ constantCoeff_X norm_X_le hf, reduceCoeff_X]

theorem IsReversible.isUnit_reduceCoeff {x : BoundedSeries R} (h : IsReversible x) :
    IsUnit (PowerSeries.coeff 1 (reduceCoeff x)) := by
  obtain ⟨y, hy, hxy⟩ := h.linear
  rw [coeff_reduceCoeff h.norm_le]
  apply IsUnit.of_mul_eq_one (residue y)
  rw [← residue_mul ((norm_coeff_le ..).trans h.norm_le) hy, hxy, residue_one]

theorem reduceCoeff_compInverse {x : BoundedSeries R} (h : IsReversible x) :
    reduceCoeff (compInverse x) = PowerSeries.compInverse (reduceCoeff x) := by
  have hx : PowerSeries.constantCoeff (reduceCoeff x) = 0 := by
    simp [constantCoeff_reduceCoeff h.norm_le, h.constantCoeff_eq]
  apply PowerSeries.eq_compInverse_of_reparam_left hx h.isUnit_reduceCoeff
  rw [← reduceCoeff_reparam h.constantCoeff_eq h.norm_le (norm_compInverse_le _),
    reparam_compInverse_left h, reduceCoeff_X]

/-! ### Two variables -/

/-- Reduce the coefficients in both variables of an iterated series. -/
def residueSeries₂ :
    ResidueRing (BoundedSeries (BoundedSeries R)) →+* PowerSeries (PowerSeries (ResidueRing R)) :=
  (PowerSeries.map residueSeries).comp residueSeries

/-- Take the coefficientwise residue of an integral iterated series. -/
def reduceCoeff₂ (f : BoundedSeries (BoundedSeries R)) : PowerSeries (PowerSeries (ResidueRing R)) :=
  PowerSeries.map residueSeries (reduceCoeff f)

theorem reduceCoeff₂_eq (f : BoundedSeries (BoundedSeries R)) :
    reduceCoeff₂ f = residueSeries₂ (residue f) := rfl

variable {f g : BoundedSeries (BoundedSeries R)}

@[simp] theorem reduceCoeff₂_zero : reduceCoeff₂ (0 : BoundedSeries (BoundedSeries R)) = 0 := by
  simp [reduceCoeff₂_eq]

@[simp] theorem reduceCoeff₂_one : reduceCoeff₂ (1 : BoundedSeries (BoundedSeries R)) = 1 := by
  simp [reduceCoeff₂_eq]

@[simp] theorem reduceCoeff₂_neg (f : BoundedSeries (BoundedSeries R)) :
    reduceCoeff₂ (-f) = -reduceCoeff₂ f := by simp [reduceCoeff₂_eq]

theorem reduceCoeff₂_add (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f + g) =
      reduceCoeff₂ f + reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_add hf hg]

theorem reduceCoeff₂_sub (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f - g) =
      reduceCoeff₂ f - reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_sub hf hg]

theorem reduceCoeff₂_mul (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f * g) =
      reduceCoeff₂ f * reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_mul hf hg]

theorem reduceCoeff₂_pow (hf : ‖f‖ ≤ 1) (n : ℕ) : reduceCoeff₂ (f ^ n) = reduceCoeff₂ f ^ n := by
  simp [reduceCoeff₂_eq, residue_pow hf]

theorem coeff_reduceCoeff₂ (hf : ‖f‖ ≤ 1) (i : ℕ) :
    PowerSeries.coeff i (reduceCoeff₂ f) = reduceCoeff (coeff i f) := by
  rw [reduceCoeff₂, PowerSeries.coeff_map, coeff_reduceCoeff hf]; rfl

theorem constantCoeff_reduceCoeff₂ (hf : ‖f‖ ≤ 1) :
    PowerSeries.constantCoeff (reduceCoeff₂ f) = reduceCoeff (constantCoeff f) := by
  rw [reduceCoeff₂, PowerSeries.constantCoeff_map_series, constantCoeff_reduceCoeff hf]; rfl

@[simp] theorem reduceCoeff₂_C (x : BoundedSeries R) :
    reduceCoeff₂ (C x) = PowerSeries.C (reduceCoeff x) := by simp [reduceCoeff₂]; rfl

@[simp] theorem reduceCoeff₂_X :
    reduceCoeff₂ (X : BoundedSeries (BoundedSeries R)) = PowerSeries.X := by simp [reduceCoeff₂]

theorem reduceCoeff₂_reparam {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (reparam x f) = PowerSeries.reparam (reduceCoeff₂ x) (reduceCoeff₂ f) := by
  rw [reduceCoeff₂, reduceCoeff_reparam hx hx' hf, PowerSeries.map_reparam]
  · rfl
  · simp [constantCoeff_reduceCoeff hx', hx]

theorem reduceCoeff₂_natural
    (F :ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries S)))
    (G : PowerSeries (ResidueRing R) →+* PowerSeries (PowerSeries (ResidueRing S)))
    (h : PowerSeries.constantCoeff (PowerSeries.constantCoeff (G PowerSeries.X)) = 0)
    (hC : ∀ a, ‖a‖ ≤ 1 → reduceCoeff₂ (F (C a)) = G (PowerSeries.C (residue a)))
    (hX : reduceCoeff₂ (F X) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (F f) = G (reduceCoeff f) :=
  reduceCoeff_natural_aux residueSeries₂ F G
    (PowerSeries.adicallySeparated_powerSeries (PowerSeries.adicallySeparated_of_constantCoeff h)) hC hX hf

theorem reduceCoeff₂_translate {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (translate f) = PowerSeries.translate (reduceCoeff f) := by
  apply reduceCoeff₂_natural _ _ (by simp) (by simp) _ hf
  simp [reduceCoeff₂_add norm_X_le ((C.norm_le _).trans norm_X_le)]

theorem reduceCoeff₂_map (φ :ContractiveHom R (BoundedSeries S)) {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (map φ f) = PowerSeries.map (reduceCoeffHom φ) (reduceCoeff f) := by
  apply reduceCoeff₂_natural _ _ (by simp) _ (by simp) hf
  intro a ha; simp [reduceCoeffHom_residue φ ha]

theorem reduceCoeff₂_map_C {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (map C f) =
      PowerSeries.map PowerSeries.C (reduceCoeff f) := by simp [reduceCoeff₂_map C hf]

theorem reduceCoeff₂_mapHolder {q : ℕ} (φ : R →+* BoundedSeries S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)
    (ψ : ResidueRing R →+* PowerSeries (ResidueRing S))
    (hψ : ∀ x, ‖x‖ ≤ 1 → reduceCoeff (φ x) = ψ (residue x))
    {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (mapHolder φ hφ f) = PowerSeries.map ψ (reduceCoeff f) :=
  PowerSeries.ext fun i => by
    rw [coeff_reduceCoeff₂ (norm_mapHolder_le_one _ _ hf), coeff_mapHolder, PowerSeries.coeff_map,
      coeff_reduceCoeff hf]
    exact hψ _ ((norm_coeff_le ..).trans hf)

/-! ## Triviality on reduction -/

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- On each element of the unit ball, the series reduces coefficientwise to the
constant series given by its residue. Positive-degree coefficient norms can
still have supremum one. -/
def HasTrivialReduction (τ :ContractiveHom E (BoundedSeries E)) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → reduceCoeff (τ x) = PowerSeries.C (residue x)

/-- Uniform distance less than one from the constant embedding implies trivial reduction. -/
theorem HasTrivialReduction.of_dist_lt_one {τ :ContractiveHom E (BoundedSeries E)} (h : dist τ C < 1) :
    HasTrivialReduction τ := by
  intro x hx
  rw [← reduceCoeff_C]
  apply reduceCoeff_eq_of_norm_sub_lt
  exact (τ.norm_sub_le C x).trans_lt ((mul_le_of_le_one_right dist_nonneg hx).trans_lt h)

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.FractionField
section
/-!
# Orthonormal p-bases in the completed fraction field of bounded series

The formal variable extends an orthonormal p-basis of the coefficient field to
one of the completed fraction field. `exists_complete_extension_with_pBasis` also keeps
track of the orthogonality of the basis under a bounded motion.

In that extension, `approximateAdditiveRelation_of_algebraic` produces an
additive polynomial relation with controlled error for a series close to an
algebraic element.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

universe u

/-- An approximate relation for a series: an additive polynomial in it,
with polynomial-in-X coefficients of aggregate norm 1, has norm ≤ 1. -/
def ApproximateAdditiveRelation {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (z : BoundedSeries K) : Prop :=
  ∃ (s : Finset ℕ) (P : ℕ → BoundedSeries K), (∀ j ∈ s, ‖P j‖ ≤ 1 ∧ (P j).IsPolynomial) ∧
    (∃ j ∈ s, ‖P j‖ = 1) ∧ ‖∑ j ∈ s, P j * z ^ (p ^ j)‖ ≤ 1

/-!
## p-bases and bounded series

An orthonormal p-basis remains an orthonormal p-basis in bounded
series after appending `X`. Follows by looking at individual
coefficients, including to control the norm (sup needn't be attained).

We also show orthonormality for a family of integral series given
orthonormality of their constant coefficients.
-/

section

variable {ι K : Type*} [Finite ι]
  [NormedField K] [IsUltrametricDist K]
  {p : ℕ} {b : ι → K}

private lemma coeff_pSum_C
    (d : (Option ι → Fin p) → K) (n : ℕ) :
    coeff n (pSum p (Option.elim' X (fun i => C (b i))) (fun e => C (d e)))
      = if h : n < p then
          pSum p b (fun e => d (Option.elim' (⟨n, h⟩ : Fin p) e))
        else 0 := by
  rw [pSum_option_elim', map_sum]
  have term (i : Fin p) :
      coeff n (pSum p (fun j => C (b j)) (fun e => C (d (Option.elim' i e))) * X ^ i.val)
        = if n = i.val then pSum p b (fun e => d (Option.elim' i e)) else 0 := by
    rw [← map_pSum C p b (fun e => d (Option.elim' i e))]
    exact PowerSeries.coeff_C_mul_X_pow ..
  split
  next hn =>
    rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin p)]
    · rw [term, ite_eq_left rfl]
    · intro i _ hi
      rw [term, ite_eq_right (fun h => hi (Fin.ext h.symm))]
    · simp
  next hn =>
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [term, ite_eq_right]
    exact (i.isLt.trans_le (le_of_not_gt hn)).ne'

variable [IsFrobeniusExponent (BoundedSeries K) p]

private lemma tail_pSum (x : ι → BoundedSeries K) (c : (ι → Fin p) → BoundedSeries K) :
    pSum p x c =
      X ^ p * pSum p x (fun e => tail (c e)) +
      pSum p x (fun e => C (coeff 0 (c e))) := by
  rw [← pSum_smul, ← pSum_add]
  congr 1
  funext e
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_zero_eq, ← eq_X_mul_tail_add_C]

private lemma coeff_X_pow_mul (f : BoundedSeries K) (n d : ℕ) :
    coeff d (X ^ n * f) = if n ≤ d then coeff (d - n) f else 0 :=
  PowerSeries.coeff_X_pow_mul' ..

/-- Coefficient formula for a p-expansion in bounded series. -/
lemma coeff_pSum
    (c : (Option ι → Fin p) → BoundedSeries K) (n : ℕ) (i : Fin p) :
    coeff (p * n + i.val) (pSum p (Option.elim' X (fun j => C (b j))) c)
      = pSum p b (fun e => coeff n (c (Option.elim' i e))) := by
  induction n generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, tail_pSum, map_add,
      coeff_X_pow_mul, ite_eq_right (not_le.mpr i.isLt), zero_add,
      coeff_pSum_C (fun e => coeff 0 (c e)), dite_eq_left i.isLt]
  | succ n ih =>
    have h : p ≤ p * (n + 1) + i.val := by rw [Nat.mul_succ]; omega
    rw [tail_pSum, map_add, coeff_X_pow_mul, ite_eq_left h,
      coeff_pSum_C (fun e => coeff 0 (c e)), dite_eq_right (not_lt.mpr h), add_zero,
      show p * (n + 1) + i.val - p = p * n + i.val by rw [Nat.mul_succ]; omega, ih]
    simp only [coeff_tail]

omit [IsFrobeniusExponent (BoundedSeries K) p] in
private lemma pow_norm_le {f : BoundedSeries K} {r : ℝ}
    (h : ∀ n, ‖coeff n f‖ ^ p ≤ r) : ‖f‖ ^ p ≤ r := by
  have hsup : IsLUB (Set.range fun n => ‖coeff n f‖) ‖f‖ :=
    isLUB_iff_le_iff.mpr fun b => norm_le_iff.trans (by
      constructor
      · rintro h _ ⟨n, rfl⟩
        exact h n
      · exact fun h n => h ⟨n, rfl⟩)
  have hc : IsClosed {x : ℝ | x ^ p ≤ r} :=
    isClosed_le (continuous_id.pow p) continuous_const
  exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact h n)
    hc (hsup.mem_closure (Set.range_nonempty _))

/-- Orthonormality estimate in bounded series. -/
lemma norm_pow_le_norm_pSum (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1)
    (c : (Option ι → Fin p) → BoundedSeries K) (e : Option ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p (Option.elim' X (fun i => C (b i))) c‖ := by
  apply pow_norm_le
  intro n
  refine le_trans ?_ (norm_coeff_le _ (p * n + (e none).val))
  rw [coeff_pSum]
  simpa only [Option.elim'_none_some] using
    le_norm_pSum hu hb (fun f => coeff n (c (Option.elim' (e none) f))) (e ∘ some)

/-- Adjoining X to an orthonormal p-basis. -/
lemma isPBasis_adjoin_X [NeZero p] (hx : IsPBasis p b)
    (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1) :
    IsPBasis p (Option.elim' X (fun i => C (b i))) := by
  refine ⟨(isPIndependent_iff _ _).mpr ?_, ?_⟩
  · intro c hc
    funext e
    change c e = 0
    by_contra h
    have hi := norm_pow_le_norm_pSum hb hu c e
    rw [hc, norm_zero] at hi
    exact (pow_pos (norm_pos_iff.mpr h) p).not_ge hi
  intro z
  let g (e : Option ι → Fin p) (n : ℕ) :=
    hx.coeff (coeff (p * n + (e none).val) z) (e ∘ some)
  have h (e : Option ι → Fin p) : ∃ r, ∀ n, ‖g e n‖ ≤ r := by
    refine ⟨max 1 ‖z‖, fun n => ?_⟩
    rcases le_total ‖g e n‖ 1 with h | h
    · exact le_max_of_le_left h
    have h' := le_norm_pSum hu hb (hx.coeff (coeff (p * n + (e none).val) z)) (e ∘ some)
    rw [hx.pSum_coeff] at h'
    exact le_max_of_le_right
      ((le_self_pow₀ h (NeZero.ne p)).trans (h'.trans (norm_coeff_le ..)))
  refine ⟨fun e => ofCoeff (g e) (h e), BoundedSeries.ext fun d => ?_⟩
  obtain ⟨n, i, rfl⟩ : ∃ (n : ℕ) (i : Fin p), d = p * n + i.val :=
    ⟨_, ⟨_, Nat.mod_lt d (NeZero.pos _)⟩, (Nat.div_add_mod ..).symm⟩
  simp only [coeff_pSum, coeff_ofCoeff]
  exact hx.pSum_coeff (coeff (p * n + i.val) z)

private lemma norm_le_mul_X_pow (f : BoundedSeries K) (k : ℕ) :
    ‖f‖ ≤ ‖X ^ k * f‖ := by simp [norm_mul, norm_pow]

/-- If a family of integral series forms an orthonormal family at degree
zero (for Frobenius), it also does in bounded series. -/
lemma norm_pow_le_norm_pSum_of_constantCoeff (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1)
    (x : ι → BoundedSeries K) (hx : ∀ i, constantCoeff (x i) = b i) (hx' : ∀ i, ‖x i‖ ≤ 1)
    (c : (ι → Fin p) → BoundedSeries K) (e : ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p x c‖ := by
  have hzero (c : (ι → Fin p) → BoundedSeries K) (e : ι → Fin p) :
      ‖coeff 0 (c e)‖ ^ p ≤ ‖pSum p x c‖ := by
    rw [coeff_zero_eq]
    refine le_trans ?_ (constantCoeff.norm_le (pSum p x c))
    rw [map_pSum, funext hx]
    exact le_norm_pSum hu hb (fun e => constantCoeff (c e)) e
  apply pow_norm_le
  intro n
  induction n generalizing c with
  | zero => exact hzero c e
  | succ n ih =>
    rw [← coeff_tail]
    refine ((ih (fun e => tail (c e))).trans (norm_le_mul_X_pow _ p)).trans ?_
    rw [eq_sub_iff_add_eq.mpr (tail_pSum x c).symm]
    refine Ultrametric.sub le_rfl ?_
    let := Fintype.ofFinite (ι → Fin p)
    rw [pSum_eq]
    apply Ultrametric.sum (norm_nonneg _)
    intro e' _
    rw [← map_pow, ← mul_one ‖pSum p x c‖]
    apply Ultrametric.mul
    · exact (C.norm_le _).trans ((norm_pow _ _).trans_le (hzero c e'))
    · exact (norm_pMonomial_le (r := 1) norm_one.le hx' e').trans_eq (pMonomial_one _)

end

/-!
## Complete fraction field of bounded series

If K has an orthonormal p-basis, then the complete fraction field of
its bounded series has such a basis given by adjoining X to that of K.
And the original basis remains orthonormal even after a contractive
deformation into bounded series.
-/

section

variable {ι : Type*} [Finite ι]

section

variable {R F : Type*} [CommRing R] [Field F] (f : R →+* F)

private lemma clear_one {x : F} (hx : ∃ a b, x = f a / f b) :
    ∃ a b, f b ≠ 0 ∧ f a = f b * x := by
  obtain ⟨a, b, rfl⟩ := hx
  by_cases hb : f b = 0
  · exact ⟨0, 1, by simp [hb]⟩
  · exact ⟨a, b, hb, (mul_div_cancel₀ _ hb).symm⟩

/-- Clear denominators simultaneously for a finite family of fractions. -/
private lemma exists_common_denominator (c : ι → F) (hc : ∀ i, ∃ a b, c i = f a / f b) :
    ∃ (b : R) (d : ι → R), f b ≠ 0 ∧ ∀ i, f (d i) = f b * c i := by
  let := Fintype.ofFinite ι
  choose a b hb ha using fun i => clear_one f (hc i)
  let t := ∏ i, b i
  have hd (i : ι) : ∃ d, f d = f t * c i := by
    obtain ⟨s, hs⟩ : b i ∣ t := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [mul_comm] at hs
    exact ⟨s * a i, by rw [hs, map_mul, map_mul, mul_assoc, ha]⟩
  choose d hd using hd
  refine ⟨t, d, ?_, hd⟩
  unfold t
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i

end

variable {p : ℕ}

section

variable {R F : Type*} [NormedCommRing R] [NormedField F]
  {x : ι → R} (f : R →+* F)
  (hdiv : ∀ z : F, ∃ a b, z = f a / f b)
include hdiv

private lemma spanning_frac [NeZero p] (hs : IsPSpanning p x) :
    IsPSpanning p (fun i => f (x i)) := by
  intro z
  obtain ⟨a, b, hb, ha⟩ := clear_one f (hdiv z)
  obtain ⟨c, hc⟩ := hs (b ^ (p - 1) * a)
  refine ⟨(f b)⁻¹ • (fun e => f (c e)), ?_⟩
  rw [pSum_smul, ← map_pSum, hc, map_mul, map_pow, ha, ← mul_assoc _ (f b),
    ← pow_succ, Nat.sub_add_cancel (NeZero.pos p), inv_pow, inv_mul_cancel_left₀]
  exact pow_ne_zero p hb

private lemma bound_frac (hf : ∀ a, ‖f a‖ = ‖a‖) (hu : ∀ i, ‖x i‖ = 1)
    (hb : ∀ c e, ‖c e‖ ^ p ≤ ‖pSum p x c‖) :
    PMonomialBound p (fun i => f (x i)) 1 := by
  intro c e
  have hunit : (fun i => ‖f (x i)‖) = 1 := funext fun i => (hf _).trans (hu i)
  rw [one_mul, norm_mul, norm_pow, norm_pMonomial, hunit, pMonomial_one, mul_one]
  obtain ⟨b, d, hb0, hd⟩ := exists_common_denominator f c (fun i => hdiv _)
  have h := hb d e
  rw [← hf, hd, norm_mul, mul_pow, ← hf (pSum ..), map_pSum] at h
  rw [show (fun e => f (d e)) = f b • c from funext hd,
    pSum_smul, norm_mul, norm_pow] at h
  exact le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr hb0) p)

end

open UniformSpace
open scoped NNReal

private lemma exists_dense_isometric_embedding (F : Type u) [NormedField F] [IsUltrametricDist F] :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M) (_ : CompleteSpace M)
      (g : F →+* M), (∀ a, ‖g a‖ = ‖a‖) ∧ DenseRange g :=
  ⟨Completion F, inferInstance, inferInstance, inferInstance,
    Completion.coeRingHom, Completion.norm_coe, Completion.denseRange_coe⟩

/-- Isometrically embed bounded series in a complete field. Adjoining the
variable to the constant p-basis gives an orthonormal p-basis there, and
the images of the basis through `τ` remain orthonormal. -/
theorem exists_complete_extension_with_pBasis
    [Fact p.Prime] {K : Type u} [NormedField K] [IsUltrametricDist K] [CharP K p]
    {b : ι → K} (hx : IsOrthonormalPBasis p b)
    (τ :ContractiveHom K (BoundedSeries K)) (hτ : ∀ x, constantCoeff (τ x) = x) :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M)
      (_ : CharP M p) (_ : CompleteSpace M) (j :ContractiveHom (BoundedSeries K) M),
      let y := fun i => j (Option.elim' X (fun i => C (b i)) i)
      (∀ f, ‖j f‖ = ‖f‖) ∧ IsOrthonormalPBasis p y ∧
        PMonomialBound p (fun i => j (τ (b i))) 1 := by
  have hb := hx.bound
  have hu := hx.unit
  -- Fraction field.
  let v : Valuation (BoundedSeries K) ℝ≥0 :=
    { nnnormHom with
      map_zero' := nnnorm_zero
      map_add_le_max' := IsUltrametricDist.isNonarchimedean_nnnorm }
  obtain ⟨F, _, _, f, hf, hdiv⟩ := exists_normedField_of_valuation v
  change ∀ x, ‖f x‖ = ‖x‖ at hf
  let x := Option.elim' X (fun i => C (b i))
  have xu (i) : ‖x i‖ = 1 := by
    cases i with
    | none => exact norm_X
    | some i => exact (C.norm_map (b i)).trans (hu i)
  have xb := bound_frac f hdiv hf xu (norm_pow_le_norm_pSum hb hu)
  have xs := spanning_frac f hdiv (isPBasis_adjoin_X hx.pBasis hb hu).spanning
  have τu (i) : ‖τ (b i)‖ = 1 := (τ.norm_map _).trans (hu i)
  have τb := bound_frac f hdiv hf (x := fun i => τ (b i)) τu
    (norm_pow_le_norm_pSum_of_constantCoeff hb hu _ (fun i => hτ (b i)) (fun i => (τu i).le))
  -- Completion.
  obtain ⟨M, _, _, _, g, hg, hd⟩ := exists_dense_isometric_embedding F
  have hj (x) : ‖(g.comp f) x‖ = ‖x‖ := (hg _).trans (hf x)
  let j :ContractiveHom (BoundedSeries K) M := ⟨g.comp f, fun x => (hj x).le⟩
  have : CharP M p :=
    charP_of_injective_ringHom (j.comp τ).toRingHom.injective p
  refine ⟨M, _, inferInstance, this, inferInstance, j, hj,
    ⟨?_, xb.map g hg hd, fun i => (hj _).trans (xu i)⟩, τb.map g hg hd⟩
  refine ⟨(xb.map g hg hd).independent ?_, xs.map_of_denseRange g hd⟩
  intro i
  exact norm_pos_iff.mp (zero_lt_one.trans_eq ((hj _).trans (xu i)).symm)

end

/-!
## Approximate additive relations

Algebraicity yields an additive relation by linear dependence. Here we
clear denominators, normalize by a scalar and pass to the ball of radius 1.
-/

section

variable {p : ℕ} {M : Type*} [NormedField M] {H : Subfield M}

private lemma powers_dep (p : ℕ) {z : M} (hz : IsAlgebraic H z) :
    ¬ LinearIndependent H (fun i : ℕ => z ^ (p ^ i)) := by
  intro h
  obtain ⟨s, hs⟩ := hz.isIntegral.fg_adjoin_singleton
  refine @not_finite ℕ _ (h.finite_of_le_span_finite _ (s : Set M) ?_)
  rintro _ ⟨i, rfl⟩
  rw [hs]
  exact (Algebra.adjoin H ({z} : Set M)).pow_mem (Algebra.subset_adjoin rfl) _

private lemma normalized_relation (p : ℕ) {R : Type*} [CommRing R] (f : R →+* M)
    (hH : H ≤ Subfield.closure (Set.range f))
    (hrad : ∀ r : ℝ, 0 < r → ∃ a, ‖f a‖ = r)
    {z : M} (hz : IsAlgebraic H z) :
    ∃ (s : Finset ℕ) (d : ℕ → R), (∀ i ∈ s, ‖f (d i)‖ ≤ 1) ∧
      (∃ i ∈ s, ‖f (d i)‖ = 1) ∧ ∑ i ∈ s, f (d i) * z ^ (p ^ i) = 0 := by
  obtain ⟨s, c, hc, i, hi, hi'⟩ := not_linearIndependent_iff.mp (powers_dep (H := H) (z := z) p hz)
  have hd (j : ℕ) : ∃ a b, (c j : M) = f a / f b := by
    obtain ⟨_, ha, _, hb, e⟩ := Subfield.mem_closure_iff.mp (hH (c j).property)
    have le : Subring.closure (Set.range f) ≤ f.range :=
      Subring.closure_le.mpr Set.Subset.rfl
    obtain ⟨a, rfl⟩ := le ha
    obtain ⟨b, rfl⟩ := le hb
    exact ⟨_, _, e.symm⟩
  obtain ⟨b, d, hb, hd⟩ := exists_common_denominator f
    (fun j : s => (c j : M)) (fun j => hd j)
  obtain ⟨j, hj, hj'⟩ := s.exists_max_image (fun i => ‖f b * c i‖) ⟨i, hi⟩
  have hpos : 0 < ‖f b * c j‖ := lt_of_lt_of_le
    (norm_pos_iff.mpr (mul_ne_zero hb (by exact_mod_cast hi'))) (hj' i hi)
  obtain ⟨a, ha⟩ := hrad _ (inv_pos.mpr hpos)
  let d' (k : ℕ) := if hk : k ∈ s then a * d ⟨k, hk⟩ else 0
  have hd' (k) (hk : k ∈ s) : f (d' k) = f a * (f b * c k) := by
    unfold d'
    rw [dite_eq_left hk, map_mul, hd]
  refine ⟨s, d', ?_, ⟨j, hj, ?_⟩, ?_⟩
  · intro k hk
    rw [hd' k hk, norm_mul, ha]
    exact (inv_mul_le_one₀ hpos).mpr (hj' k hk)
  · rw [hd' j hj, norm_mul, ha, inv_mul_cancel₀ hpos.ne']
  · calc
      _ = (f a * f b) * ∑ k ∈ s, c k • z ^ (p ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hd' k hk, ← mul_assoc (f a), mul_assoc]
        rfl
      _ = 0 := by rw [hc, mul_zero]

/-- A bounded series near an algebraic element of an extension field
satisfies an approximate relation. -/
theorem approximateAdditiveRelation_of_algebraic
    [Fact p.Prime] [IsUltrametricDist M] [CharP M p]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [AllRadii K]
    (j :ContractiveHom (BoundedSeries K) M) (hj : ∀ g, ‖j g‖ = ‖g‖)
    (hH : H ≤ Subfield.closure (Set.range (j.toRingHom.comp polynomialSubring.subtype)))
    {z : BoundedSeries K} {w : M} (hw : IsAlgebraic H w) (hz : ‖j z - w‖ ≤ 1) :
    ApproximateAdditiveRelation p z := by
  let f := j.toRingHom.comp polynomialSubring.subtype
  have hrad (r : ℝ) (hr : 0 < r) : ∃ a, ‖f a‖ = r := by
    obtain ⟨c, hc⟩ : ∃ c : K, ‖c‖ = r := AllRadii.exists_norm_eq _ hr
    exact ⟨⟨C c, isPolynomial_C _⟩, (hj _).trans ((norm_C _).trans hc)⟩
  obtain ⟨s, d, hd, ⟨i, hi, hi'⟩, h⟩ := normalized_relation p f hH hrad hw
  refine ⟨s, fun i => (d i : BoundedSeries K), fun k hk => ⟨(hj _).symm.trans_le (hd k hk), (d k).2⟩,
    ⟨i, hi, (hj _).symm.trans hi'⟩, ?_⟩
  rw [← hj, map_sum]
  simp only [map_mul, map_pow]
  change ‖∑ k ∈ s, f (d k) * j z ^ (p ^ k)‖ ≤ 1
  rw [← sub_zero (∑ k ∈ s, f (d k) * j z ^ (p ^ k)), ← h,
    ← Finset.sum_sub_distrib]
  refine Ultrametric.sum zero_le_one fun k hk => ?_
  rw [← mul_sub, ← sub_pow_char_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hd k hk)).trans
    (pow_le_one₀ (norm_nonneg _) hz)

end

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.FractionField


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.Perturbation
section
/-!
# Perturbing motions in the Tate algebra

Small changes of the images of a finite p-basis extend to a nearby motion
with the same constant term. If the coefficients can be approximated in another
ring, we obtain such a motion by lifting polynomials over that ring.
-/

section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

open OAI.RingTheory OAI.RingTheory.Frobenius Filter

variable {F M : Type*} [NormedField F] [NormedField M]
variable [IsUltrametricDist M] [CompleteSpace M]
variable {p : ℕ} [Fact p.Prime] [CharP F p] {ι : Type*} [Finite ι]
variable {x : ι → F} {a d : ℝ}

/-- A perturbation of the p-basis images in the Tate algebra that preserves their
constant terms and has relative error at most `d` extends to a perturbation of
operator distance at most `a * d`, provided `a ^ 2 * d < 1`. -/
theorem exists_tate_perturbation
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd₀ : 0 ≤ d) (hd : a ^ 2 * d < 1)
    {f :ContractiveHom F (BoundedSeries M)} (ht : ∀ z, IsTate (f z)) (Y : ι → BoundedSeries M)
    (hY : ∀ i, ‖Y i - f (x i)‖ ≤ d * ‖x i‖) (hYt : ∀ i, IsTate (Y i))
    (hYc : ∀ i, constantCoeff (Y i) = constantCoeff (f (x i))) :
    ∃ g :ContractiveHom F (BoundedSeries M), (∀ z, constantCoeff (g z) = constantCoeff (f z)) ∧
      (∀ i, g (x i) = Y i) ∧ (∀ z, IsTate (g z)) ∧ dist f g ≤ a * d ∧ dist f g < 1 := by
  have : CompleteSpace (tateSubring (R := M)) := isClosed_tateSubring.completeSpace_coe
  let f' := f.codRestrict tateSubring ht
  let j := ContractiveHom.subtype (tateSubring (R := M))
  obtain ⟨g, hc, he, hd₁, -, hd₂⟩ := hx.exists_contractive_perturbation_over ha f'
    (fun i => ⟨Y i, hYt i⟩) hY hd₀ hd (constantCoeff.comp j) hYc
  have hd' : dist f (j.comp g) ≤ dist g f' :=
    (dist_comm ..).trans_le (j.dist_postcomp_le g f')
  exact ⟨j.comp g, hc, fun i => congrArg Subtype.val (he i),
    fun z => (g z).property, hd'.trans hd₁, hd'.trans_lt hd₂⟩

/-- If the coefficients of the p-basis images can be approximated through `h`, a
nearby Tate motion lifts to a formal motion over `A` that is polynomial on the p-basis. -/
theorem exists_polynomial_tate_lift
    {A : Type*} [CommRing A] (j : F →+* A) (h : A →+* M)
    {f :ContractiveHom F (BoundedSeries M)} (ht : ∀ z, IsTate (f z))
    (hc : ∀ z, constantCoeff (f z) = h (j z))
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd₀ : 0 < d) (hd : a ^ 2 * d < 1)
    (happrox : ∀ i n, ∃ y, ‖h y - coeff n (f (x i))‖ ≤ d * ‖x i‖) :
    ∃ (g :ContractiveHom F (BoundedSeries M)) (α : F →+* PowerSeries A),
      (∀ z, constantCoeff (g z) = h (j z)) ∧ (∀ z, IsTate (g z)) ∧
      (∀ z, PowerSeries.constantCoeff (α z) = j z) ∧
      (∀ z, PowerSeries.map h (α z) = toPowerSeries (g z)) ∧
      (∀ i, PowerSeries.IsPolynomial (α (x i))) ∧ dist f g ≤ a * d ∧ dist f g < 1 := by
  have (i : ι) : ∃ y : Polynomial A, y.coeff 0 = j (x i) ∧
      ‖ofPolynomial (y.map h) - f (x i)‖ ≤ d * ‖x i‖ := by
    have hdx := mul_pos hd₀ (norm_pos_iff.mpr (hx.ne_zero i))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((isTate_iff_norm.mp (ht (x i))).eventually_lt_const hdx)
    choose y hy using happrox i
    refine ⟨PowerSeries.trunc (N+1)
      (PowerSeries.mk fun n => if n = 0 then j (x i) else y n),
      by simp [PowerSeries.coeff_trunc], norm_le_iff.mpr fun n => ?_⟩
    rw [map_sub, coeff_ofPolynomial, Polynomial.coeff_map, PowerSeries.coeff_trunc,
      PowerSeries.coeff_mk]
    split
    · split
      · next h => simpa [h, coeff_zero_eq, hc] using hdx.le
      · exact hy n
    · rw [map_zero, zero_sub, norm_neg]
      exact (hN n (by omega)).le
  choose y hy hy' using this
  obtain ⟨α, hα, hαy⟩ := (hx.existsUnique_powerSeriesLift j (fun i => ↑(y i)) (by simpa)).exists
  obtain ⟨g, hgc, hgy, hgt, hg, hg'⟩ :=
    exists_tate_perturbation hx ha hd₀.le hd ht _ hy' (fun _ => isTate_ofPolynomial _)
      (fun i => by rw [constantCoeff_ofPolynomial, Polynomial.coeff_map, hy, hc])
  simp only [hc] at hgc
  have he : (PowerSeries.map h).comp α = toPowerSeries.comp g.toRingHom := by
    apply hx.spanning.powerSeries_ext
    · intro z; simp [hgc, PowerSeries.constantCoeff_map_series, hα]
    · intro i; ext n; simp [hαy, hgy]
  exact ⟨g, α, hgc, hgt, hα, fun z => DFunLike.congr_fun he z,
    fun i => by rw [hαy]; exact PowerSeries.isPolynomial_coe _, hg, hg'⟩

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.Perturbation


-- >>> OAI.Analysis.Nonarchimedean.ContractiveRadius
section
/-!
# Maximal contractive radius of a formal motion

Let `σ` be a power series motion of a complete ultrametric field, based at the identity
and polynomial on a finite p-basis. Contractivity holds on a closed set of radii.
If it fails at `r > 0`, `ContractiveRadius.exists_greatest` gives a largest
contractive radius below `r`.
When the value group contains all positive real numbers, rescaling to this radius
gives a motion on the unit disc. Either some image fails to be a Tate series or
the operator distance from the constant motion is at least one.

The key step is to extend a strictly contractive perturbation with Tate images to
a larger disc. We approximate the images of a nearly orthogonal p-basis by
polynomials, enlarge the radius, and correct the images of the original p-basis.
The resulting contradiction yields `ContractiveRadius.exists_boundary_rescaling` and
`ContractiveRadius.exists_maximal_shift`.
-/

section

namespace OAI.Analysis.Nonarchimedean

open OAI.RingTheory OAI.RingTheory.Frobenius Filter Topology

/-- For nonnegative `r`, the formal motion `σ` does not increase norms when each
coefficient of degree `n` is weighted by `r ^ n`. -/
def ContractiveRadius {F : Type*} [NormedField F]
    (r : ℝ) (σ : F →+* PowerSeries F) : Prop :=
  ∀ x n, ‖PowerSeries.coeff n (σ x)‖ * r ^ n ≤ ‖x‖

namespace ContractiveRadius

section Radius

open PowerSeries OAI.RingTheory.PowerSeries

variable {F : Type*} [NormedField F]

section Weights

variable {r s : ℝ} {σ : F →+* PowerSeries F}

theorem mono (h : ContractiveRadius s σ) (hr₀ : 0 ≤ r) (hr : r ≤ s) : ContractiveRadius r σ :=
  fun x n => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hr n) (norm_nonneg _)).trans (h x n)

theorem isClosed (σ : F →+* PowerSeries F) :
    IsClosed {r | ContractiveRadius r σ} := by
  simp only [ContractiveRadius, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun n =>
    isClosed_le (by fun_prop) continuous_const

/-- A strict bound on all weighted coefficients persists near `r` if the
weighted coefficients are eventually bounded at a larger radius `s`. -/
theorem eventually_norm_coeff_mul_pow_lt (hr₀ : 0 ≤ r) (hrs : r < s)
    (f : PowerSeries F) {d b : ℝ} (hd : 0 < d)
    (hr : ∀ n, ‖coeff n f‖ * r ^ n < d)
    (hs : ∀ᶠ n in atTop, ‖coeff n f‖ * s ^ n ≤ b) :
    ∀ᶠ t in 𝓝 r, 0 ≤ t → ∀ n, ‖coeff n f‖ * t ^ n < d := by
  obtain ⟨c, hc, hcs⟩ := exists_between hrs
  have hc₀ := hr₀.trans_lt hc
  have hs₀ := hr₀.trans_lt hrs
  have htail : ∀ᶠ n in atTop, ‖coeff n f‖ * c ^ n < d := by
    have hdec := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hc₀.le hs₀.le) ((div_lt_one hs₀).mpr hcs)).const_mul b
    filter_upwards [hs, hdec.eventually_lt_const (by simpa using hd)] with n hn he
    have h := (mul_le_mul_of_nonneg_right hn (pow_nonneg (div_nonneg hc₀.le hs₀.le) n)).trans_lt he
    rwa [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hs₀.ne'] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  have hhead : ∀ᶠ t in 𝓝 r, ∀ n : Fin N, ‖coeff n f‖ * t ^ (n : ℕ) < d :=
    eventually_all.mpr fun n =>
      (continuous_const.mul (continuous_id'.pow _)).continuousAt.eventually_lt_const (hr n)
  filter_upwards [hhead, gt_mem_nhds hc] with t ht htc
  intro ht₀ n
  rcases lt_or_ge n N with hn' | hn'
  · exact ht ⟨n, hn'⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ htc.le n)
      (norm_nonneg _)).trans_lt (hN n hn')

end Weights

private theorem of_constant (r : ℝ) : ContractiveRadius r (C : F →+* PowerSeries F) := by
  intro z n
  cases n <;> simp [coeff_C]

variable {ι : Type*} [Finite ι] [IsUltrametricDist F] [CompleteSpace F]
variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : ι → F} {r : ℝ}
variable {σ τ : F →+* PowerSeries F}

omit [CompleteSpace F] in
/-- Contractivity beyond `r` persists under a small change of the p-basis images
to polynomials, with the constant term fixed. -/
private theorem extend_of_coeff_lt (hr₀ : 0 ≤ r)
    (hc : ∀ z, constantCoeff (σ z) = constantCoeff (τ z))
    (hτ : ∃ R, r < R ∧ ContractiveRadius R τ)
    (hx : IsPBasis p x) {a : ℝ} (ha : PMonomialBound p x a)
    (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i)))
    (hr : ∀ i n, ‖coeff n (σ (x i) - τ (x i))‖ * r ^ n < (a ^ 2)⁻¹ * ‖x i‖) :
    ∃ R, r < R ∧ ContractiveRadius R σ := by
  obtain ⟨R, hR, hb⟩ := hτ
  have hd : 0 < (a ^ 2)⁻¹ := inv_pos.mpr (pow_pos ha.pos _)
  have : ∀ᶠ t in 𝓝 r, ∀ i, 0 ≤ t → ∀ n,
      ‖coeff n (σ (x i) - τ (x i))‖ * t ^ n < (a ^ 2)⁻¹ * ‖x i‖ := by
    refine eventually_all.mpr fun i => eventually_norm_coeff_mul_pow_lt hr₀ hR _
      (mul_pos hd (norm_pos_iff.mpr (hx.ne_zero i))) (hr i) (b := ‖x i‖) ?_
    filter_upwards [isPolynomial_iff_eventually.mp (hxσ i)] with n hn
    rw [map_sub, hn, zero_sub, norm_neg]
    exact hb (x i) n
  obtain ⟨t, ht, he, htR⟩ := (this.and (gt_mem_nhds hR)).exists_gt
  have ht₀ := hr₀.trans ht.le
  have hb' := hb.mono ht₀ htR.le
  have ha₁ := mul_inv_cancel₀ (pow_ne_zero 2 ha.pos.ne')
  have ha₂ : a * (a ^ 2)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ ha.one_le (by decide)) hd.le).trans_eq ha₁
  refine ⟨t, ht, fun z n => ?_⟩
  have hh := hx.norm_coeff_sub_le ha ht₀ hd.le ha₁.le hb' (fun y => by
    simp only [map_sub, hc, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg ha.pos.le hd.le) (norm_nonneg _))
    (fun i j => (he i ht₀ j).le) z n
  rw [← sub_add_cancel (σ z) (τ z), map_add]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (pow_nonneg ht₀ n)).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg ht₀ n)]
  exact max_le (hh.trans (mul_le_of_le_one_left (norm_nonneg _) ha₂)) (hb' z n)

/-- A motion based at the identity and polynomial on a finite p-basis is
contractive at some positive radius. -/
theorem exists_pos (hc : ∀ z, constantCoeff (σ z) = z)
    (hx : IsPBasis p x) (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i))) :
    ∃ R, 0 < R ∧ ContractiveRadius R σ := by
  obtain ⟨a, ha⟩ := hx.independent.exists_pMonomialBound
  refine extend_of_coeff_lt le_rfl (τ := C) (fun z => by simp [hc])
    ⟨_, zero_lt_one, of_constant _⟩ hx ha hxσ ?_
  intro i n
  have : 0 < (a ^ 2)⁻¹ * ‖x i‖ :=
    mul_pos (inv_pos.mpr (pow_pos ha.pos _)) (norm_pos_iff.mpr (hx.ne_zero i))
  cases n <;> simpa [hc] using this

/-- If contractivity fails at a positive radius `r`, there is a largest
contractive radius, positive and strictly smaller than `r`. -/
theorem exists_greatest (hc : ∀ z, constantCoeff (σ z) = z) (hx : IsPBasis p x)
    (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i)))
    (hr : 0 < r) (h : ¬ ContractiveRadius r σ) :
    ∃ s, 0 < s ∧ s < r ∧ IsGreatest {t | ContractiveRadius t σ} s := by
  have hlt {s} (hs : ContractiveRadius s σ) : s < r :=
    lt_of_not_ge fun he => h (hs.mono hr.le he)
  obtain ⟨t, ht, htb⟩ := exists_pos hc hx hxσ
  obtain ⟨s, hs, hsm⟩ : ∃ s, IsGreatest {s | ContractiveRadius s σ} s :=
    ⟨_, (isClosed σ).isGreatest_csSup ⟨t, htb⟩ ⟨r, fun _ hx => (hlt hx).le⟩⟩
  exact ⟨s, ht.trans_le (hsm htb), hlt hs, hs, hsm⟩

section UnitRadius


variable {f g :ContractiveHom F (BoundedSeries F)}

omit [CompleteSpace F] in
private theorem extend_of_dist_lt
    (hc : ∀ z, BoundedSeries.constantCoeff (f z) = BoundedSeries.constantCoeff (g z))
    (hg : ∃ R, 1 < R ∧ ContractiveRadius R ((BoundedSeries.toPowerSeries.comp (ContractiveHom.toRingHom g))))
    (hx : IsPBasis p x) {a : ℝ} (ha : PMonomialBound p x a)
    (hf : ∀ i, (f (x i)).IsPolynomial)
    (hd : dist f g < (a ^ 2)⁻¹) :
    ∃ R, 1 < R ∧ ContractiveRadius R ((BoundedSeries.toPowerSeries.comp (ContractiveHom.toRingHom f))) := by
  refine extend_of_coeff_lt zero_le_one (τ := (BoundedSeries.toPowerSeries.comp (ContractiveHom.toRingHom g))) hc hg hx ha
    (fun i => BoundedSeries.isPolynomial_toPowerSeries.mpr (hf i)) fun i n => ?_
  rw [one_pow, mul_one]
  exact (BoundedSeries.norm_coeff_le (f (x i) - g (x i)) n).trans_lt
    ((f.norm_sub_le g (x i)).trans_lt
      (mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr (hx.ne_zero i))))

/-- A Tate motion at distance strictly below one from the constant motion extends
contractively beyond the unit disc if its p-basis images are polynomial. -/
private theorem extend_of_isTate
    (hc : ∀ z, BoundedSeries.constantCoeff (f z) = z)
    (hx : IsPBasis p x)
    (hf : ∀ i, (f (x i)).IsPolynomial)
    (hd : dist f BoundedSeries.C < 1)
    (ht : ∀ z, (f z).IsTate) :
    ∃ R, 1 < R ∧ ContractiveRadius R ((BoundedSeries.toPowerSeries.comp (ContractiveHom.toRingHom f))) := by
  obtain ⟨a, ha⟩ := hx.independent.exists_pMonomialBound
  obtain ⟨b, hb, hb'⟩ : ∃ b, 1 < b ∧ dist f BoundedSeries.C < (b ^ 2)⁻¹ := by
    have : ContinuousAt (fun b : ℝ => (b ^ 2)⁻¹) 1 :=
      (continuousAt_id.pow 2).inv₀ (by simp)
    exact (this.eventually_const_lt (by simpa using hd)).exists_gt
  obtain ⟨y, hy, hyb⟩ := exists_isPBasis_pMonomialBound hx.pRank_eq hb
  have : ∀ᶠ d in 𝓝 (0 : ℝ), b ^ 2 * d < 1 ∧ b * d < min (a ^ 2)⁻¹ (b ^ 2)⁻¹ := by
    have ha₀ := ha.pos
    have hb₀ := hyb.pos
    exact ((continuous_const.mul continuous_id').continuousAt.eventually_lt_const
      (by simp)).and ((continuous_const.mul continuous_id').continuousAt.eventually_lt_const
      (by simp only [Pi.mul_apply, mul_zero]; positivity))
  obtain ⟨d, hd₀, hd₁, hd₂⟩ := this.exists_gt
  obtain ⟨g, α, hgc, -, -, hα, hg, hgf, -⟩ :=
    BoundedSeries.exists_polynomial_tate_lift (RingHom.id F) (RingHom.id F) ht hc hy hyb hd₀ hd₁
      (fun i n => ⟨BoundedSeries.coeff n (f (y i)), by
        simp only [RingHom.id_apply, sub_self, norm_zero]; positivity⟩)
  simp only [RingHom.id_apply] at hgc
  obtain ⟨hgfa, hgfb⟩ := lt_min_iff.mp (hgf.trans_lt hd₂)
  refine extend_of_dist_lt (fun z => by rw [hc, hgc]) ?_ hx ha hf hgfa
  refine extend_of_dist_lt (g := BoundedSeries.C) (fun z => by simp [hgc]) ?_ hy hyb ?_ ?_
  · obtain ⟨R, hR⟩ := exists_gt (1 : ℝ)
    exact ⟨R, hR, fun z n => by simpa using of_constant (F := F) R z n⟩
  · intro i
    rw [← BoundedSeries.isPolynomial_toPowerSeries, ← hα]
    exact (hg i).map _
  · rw [dist_comm] at hgfb
    exact (IsUltrametricDist.dist_triangle_max g f _).trans_lt (max_lt hgfb hb')

end UnitRadius

/-- Rescale `σ` to the unit disc by a scalar whose norm is the largest
contractive radius. We may impose a condition `P` on the scalar if every positive
norm is attained by an element satisfying `P`. At the boundary, some image lies
outside the Tate algebra or the distance from the constant motion is at least one. -/
theorem exists_boundary_rescaling (hc : ∀ z, constantCoeff (σ z) = z) (hx : IsPBasis p x)
    (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i)))
    (P : F → Prop) (hP : ∀ s : ℝ, 0 < s → ∃ c, P c ∧ ‖c‖ = s)
    (hr : 0 < r) (h : ¬ ContractiveRadius r σ) :
    ∃ (c : F) (g :ContractiveHom F (BoundedSeries F)), P c ∧ c ≠ 0 ∧ ‖c‖ < r ∧
      IsGreatest {t | ContractiveRadius t σ} ‖c‖ ∧
      (∀ z, BoundedSeries.constantCoeff (g z) = z) ∧
      (∀ z, BoundedSeries.toPowerSeries (g z) = rescale c (σ z)) ∧
      (∀ i, (g (x i)).IsPolynomial) ∧
      (dist g BoundedSeries.C < 1 → (∀ z, (g z).IsTate) → False) := by
  obtain ⟨s, hs₀, hsr, hs, hsm⟩ := exists_greatest hc hx hxσ hr h
  obtain ⟨c, hcP, rfl⟩ := hP s hs₀
  change ContractiveRadius ‖c‖ σ at hs
  let g := BoundedSeries.mkHom ((rescale c).comp σ) (by
    intro z n
    rw [RingHom.comp_apply, coeff_rescale, norm_mul, norm_pow, mul_comm]
    exact hs z n)
  have hge (z : F) : BoundedSeries.toPowerSeries (g z) = rescale c (σ z) := rfl
  have hgc (z : F) : BoundedSeries.constantCoeff (g z) = z := by
    change constantCoeff (BoundedSeries.toPowerSeries (g z)) = z
    rw [← coeff_zero_eq_constantCoeff, hge, coeff_rescale]
    simp [hc]
  have hgpoly (i) : (g (x i)).IsPolynomial := by
    rw [BoundedSeries.isPolynomial_iff_eventually]
    filter_upwards [isPolynomial_iff_eventually.mp (hxσ i)] with n hn
    rw [← BoundedSeries.coeff_toPowerSeries, hge, coeff_rescale, hn, mul_zero]
  refine ⟨c, g, hcP, norm_pos_iff.mp hs₀, hsr, ⟨hs, hsm⟩, hgc, hge, hgpoly, ?_⟩
  intro hd hT
  obtain ⟨R, hR, hb⟩ := extend_of_isTate hgc hx hgpoly hd hT
  have hb' : ContractiveRadius (‖c‖ * R) σ := by
    intro z n
    specialize hb z n
    change ‖coeff n (rescale c (σ z))‖ * R ^ n ≤ ‖z‖ at hb
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm _ ‖_‖, mul_assoc] at hb
    simpa only [mul_pow] using hb
  exact (hsm hb').not_gt (lt_mul_of_one_lt_right hs₀ hR)

end Radius

section Shift

open BoundedSeries

variable {ι F : Type*} [Finite ι] [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : ι → F}

/-- Scale a nonzero direction `y` on the p-basis to obtain a contractive line
shift. Either its operator distance from the constant motion is at least one
or some image lies outside the Tate algebra. -/
theorem exists_maximal_shift
    (hx : IsPBasis p x) (y : ι → F) (hy : ∃ i, y i ≠ 0)
    (P : F → Prop) (hP : ∀ s : ℝ, 0 < s → ∃ c, P c ∧ ‖c‖ = s) :
    ∃ (c : F) (τ :ContractiveHom F (BoundedSeries F)), P c ∧ c ≠ 0 ∧
      (∀ z, constantCoeff (τ z) = z) ∧
      (∀ i, τ (x i) = C (x i) + C (c * y i) * X) ∧
      (dist τ C < 1 → (∀ z, (τ z).IsTate) → False) := by
  obtain ⟨σ, hc, he⟩ := (hx.existsUnique_powerSeriesLift (RingHom.id F)
    (fun i => PowerSeries.C (x i) + PowerSeries.C (y i) * PowerSeries.X)
    (fun i => by simp)).exists
  have hpoly (i) : PowerSeries.IsPolynomial (σ (x i)) := by
    rw [PowerSeries.isPolynomial_iff_eventually]
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [he, PowerSeries.coeff_X, PowerSeries.coeff_C, hn.ne', (Nat.zero_lt_of_lt hn).ne']
  obtain ⟨i, hi⟩ := hy
  obtain ⟨r, hri⟩ := exists_gt (‖x i‖ / ‖y i‖)
  have hr := (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans_lt hri
  have h : ¬ ContractiveRadius r σ := by
    intro hb
    apply ((div_lt_iff₀' (norm_pos_iff.mpr hi)).mp hri).not_ge
    simpa [he] using hb (x i) 1
  obtain ⟨c, τ, hcP, hc₀, -, -, hτ, hτ', -, hstrict⟩ :=
    exists_boundary_rescaling hc hx hpoly P hP hr h
  refine ⟨c, τ, hcP, hc₀, hτ, fun i => toPowerSeries_injective ?_, hstrict⟩
  rw [hτ', he]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 => simp

end Shift

end ContractiveRadius

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.ContractiveRadius

-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.StrictDisplacement
section
/-!
# Strict displacement of motions over a defect field

For motions on the rational field of a `DefectField`, constant reduction on
the markers and Tate images of the coordinates imply Tate images of the whole
field. The absence of potent arcs then forces the distance from the constant
motion to be strictly less than one.

We extend this bound to Frobenius-twisted motions over intermediate fields in
the ultrapower. The main steps are uniform approximation of the coefficients,
specialization at the largest contractive radius, and perturbation of a p-basis
with small distortion. The conclusion `exists_strict_bound_of_frobenius_twist`
bounds displacement uniformly and gives Tate images for the twisted motion.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory
open OAI.Analysis.Nonarchimedean BoundedSeries Reduction Topology
open Filter hiding map

/-! ## Uniform approximation of coefficients over a smaller field -/

section Approximation

/-- For a family of tests indexed by natural numbers, satisfying properties
analogous to testing the size of coefficients of convergent series,
on a finite dimensional space: some finite initial controls the rest.
Note we only require scalar multiplication to respect prefixes, so
e.g. it can act by multiplication by series. -/
private theorem prefix_controls (K : Type*) [NormedField K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (P : ℕ → V → ℝ → Prop)
    (zero : ∀ i d, 0 < d → P i 0 d)
    (mono : ∀ {i x d e}, P i x d → d ≤ e → P i x e)
    (sub : ∀ {i x y d}, P i x d → P i y d → P i (x - y) d)
    (tail : ∀ x d, 0 < d → ∀ᶠ i in atTop, P i x d)
    (scale : ∀ (a : K) {i x d}, 0 < d → (∀ j ≤ i, P j x d) → P i (a • x) (‖a‖ * d)) :
    ∃ n, ∀ x d, 0 < d → (∀ j ≤ n, P j x d) → ∀ i, P i x d := by
  classical
  let WoundReduction n x := ∀ d, 0 < d → (∀ j ≤ n, P j x d) → ∀ i, P i x d
  suffices h : ∀ S : Finset V, ∃ n, ∀ x ∈ Submodule.span K (S : Set V), WoundReduction n x by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K) (M := V)
    simpa [hS, WoundReduction] using h S
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot]
    rintro _ rfl d hd _ i
    exact zero i d hd
  | @insert v S _ ih =>
    let W := Submodule.span K (S : Set V)
    obtain ⟨n, hn⟩ := ih
    -- Extend to the new coset.
    have : ∃ m ≥ n, ∀ x, x + v ∈ W → WoundReduction m x := by
      by_cases h : ∀ x, x + v ∈ W → WoundReduction n x
      · exact ⟨n, le_rfl, h⟩
      unfold WoundReduction at h
      push Not at h
      obtain ⟨x, hx, d, hd, xp, j, xj⟩ := h
      obtain ⟨t, ht⟩ := eventually_atTop.1 (tail x d hd)
      let m := max n (max j t)
      refine ⟨m, le_max_left .., ?_⟩
      intro y hy e he yp i
      rcases le_or_gt i m with hi | hi
      · exact yp i hi
      have yp' k (hk : k ≤ n) := yp k (hk.trans (le_max_left ..))
      rcases le_total e d with h | h
      · have hmem : y - x ∈ W := by simpa using W.sub_mem hy hx
        have hyx := hn _ hmem d hd (fun k hk => sub (mono (yp' k hk) h) (xp k hk)) j
        exact (xj (by simpa using sub (mono (yp j (by unfold m; omega)) h) hyx)).elim
      · have hmem : x - y ∈ W := by simpa using W.sub_mem hx hy
        have hxy := hn _ hmem e he (fun k hk => sub (mono (xp k hk) h) (yp' k hk)) i
        simpa using sub (mono (ht i (by unfold m at hi; omega)) h) hxy
    obtain ⟨m, hm, hg⟩ := this
    -- And all scalar multiples.
    refine ⟨m, ?_⟩
    rw [Finset.coe_insert]
    intro x hx d hd xp i
    obtain ⟨a, hx⟩ := Submodule.mem_span_insert'.mp hx
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul, add_zero] at hx
      exact hn x hx d hd (fun k hk => xp k (hk.trans hm)) i
    have hx' : a⁻¹ • x + v ∈ W := by simpa [smul_add, ha] using W.smul_mem a⁻¹ hx
    have hd' : 0 < ‖a⁻¹‖ * d := mul_pos (norm_pos_iff.mpr (inv_ne_zero ha)) hd
    have h := hg _ hx' _ hd' fun k hk =>
      scale a⁻¹ hd (fun j hj => xp j (hj.trans hk))
    simpa [ha] using scale a (i := i) hd' fun k _ => h k

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

/-- Given a Tate movement which stays over L when applied to K, some initial
already controls the size of all coefficients modulo L. -/
private theorem horizontal_prefix
    {E : Type*} [NormedField E] (σ :ContractiveHom E (BoundedSeries M)) (ht : ∀ x, IsTate (σ x))
    (K : Subfield E) [Module.Finite K E] (L : Subfield M)
    (hK : ∀ (a : K) n, coeff n (σ a) ∈ L) :
    ∃ N : ℕ, ∀ x d, 0 < d →
      (∀ n ≤ N, ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ d) →
      ∀ n, ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ d := by
  apply prefix_controls K (fun n x d => ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ d)
  · exact fun i d hd => ⟨0, L.zero_mem, by simpa using hd.le⟩
  · rintro i x d e ⟨y, hy, hd⟩ h
    exact ⟨y, hy, hd.trans h⟩
  · rintro i x y d ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a-b, L.sub_mem ha hb, ?_⟩
    rw [map_sub, map_sub, sub_sub_sub_comm]
    exact Ultrametric.sub ha' hb'
  · intro x d hd
    filter_upwards [(isTate_iff_norm.mp (ht x)).eventually_lt_const hd] with i hi
    exact ⟨0, L.zero_mem, by simpa using hi.le⟩
  · intro a n x d hd h
    choose! y hy hy' using h
    have hle : ∀ i ∈ Finset.antidiagonal n, i.2 ≤ n := fun i hi =>
      (Nat.le_add_left ..).trans_eq (Finset.mem_antidiagonal.mp hi)
    refine ⟨∑ i ∈ Finset.antidiagonal n, coeff i.1 (σ a) * y i.2,
      sum_mem (fun i hi => L.mul_mem (hK ..) (hy _ (hle i hi))), ?_⟩
    rw [show a • x = ↑a * x from rfl, map_mul, coeff_mul, ← Finset.sum_sub_distrib]
    refine Ultrametric.sum (by positivity) (fun i hi => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul ((norm_coeff_le ..).trans (σ.norm_le a))
      (hy' _ (hle i hi)) (norm_nonneg _) (norm_nonneg _)

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

private theorem finite_over_iterateFrobenius
    {E : Type*} [Field E] [CharP E p] {b : ι → E} (hb : IsPBasis p b) (e : ℕ) :
    Module.Finite (iterateFrobenius E p e).fieldRange E := by
  have iff (f : E →+* E) : Module.Finite f.fieldRange E ↔ f.Finite := by
    rw [← RingHom.finite_algebraMap]
    let g := f.rangeRestrictFieldEquiv
    exact ⟨fun h => h.comp (.of_surjective _ g.surjective),
      fun h => RingHom.Finite.of_comp_finite (f := g.toRingHom) h⟩
  rw [iff]
  induction e with
  | zero => rw [iterateFrobenius_zero]; exact RingHom.Finite.id _
  | succ e ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one]
    exact ih.comp ((iff _).mp hb.spanning.finite_over_frobenius)

/-! ### Applying the initial principle -/

variable [CharP M p] {L : Subfield M}

/-- A lift back into L with pointwise coefficient errors below one
on an orthonormal p-basis gives a uniform bound below one on each initial.
Apply the known p-basis coefficient bound with radius very slightly below one,
to control the chosen initial without worrying about the infinite tail. -/
private theorem finite_error
    (σ :ContractiveHom L (BoundedSeries M)) (hc : ∀ x, constantCoeff (σ x) = x)
    {b : ι → L} (hb : IsOrthonormalPBasis p b)
    (hbσ : ∀ i n, ∃ y : L, ‖(y : M) - coeff n (σ (b i))‖ < 1)
    (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (x : L), ∀ n ≤ N,
      ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ r * ‖x‖ := by
  choose y hy using hbσ
  obtain ⟨α, hα, hαb⟩ := (hb.pBasis.existsUnique_powerSeriesLift (RingHom.id L)
    (fun i => PowerSeries.mk fun n => if n = 0 then b i else y i n)
    (by simp)).exists
  let g := (PowerSeries.map L.subtype).comp α
  let f := toPowerSeries.comp σ.toRingHom
  have he (i n) : ‖PowerSeries.coeff n (g (b i) - f (b i))‖ < 1 := by
    rw [map_sub, show g (b i) = PowerSeries.map L.subtype (α (b i)) from rfl,
      PowerSeries.coeff_map, hαb, PowerSeries.coeff_mk]
    split
    · next hn => subst n; simp [f, coeff_zero_eq, hc]
    · exact hy i n
  have : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i, ∀ n : Fin (N+1),
      ‖PowerSeries.coeff n (g (b i) - f (b i))‖ < r ^ (N+1) :=
    eventually_all.mpr fun i => eventually_all.mpr fun n =>
      (continuous_id'.pow _).continuousAt.eventually_const_lt (by simpa using he i n)
  obtain ⟨r, hr, hr₀, her⟩ := ((lt_mem_nhds zero_lt_one).and this).exists_lt
  have rp (n : ℕ) := pow_le_one₀ hr₀.le hr.le (n := n)
  have err : ∀ x n, ‖PowerSeries.coeff n (g x - f x)‖ * r ^ n ≤ 1 * r ^ (N+1) * ‖x‖ := by
    refine hb.pBasis.norm_coeff_sub_le hb.bound hr₀.le (pow_nonneg hr₀.le _)
      (by simpa using rp (N+1)) (fun x n => ?_) (fun x => ?_) (fun i n => ?_)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (rp n)).trans
        ((norm_coeff_le (σ x) n).trans (σ.norm_le x))
    · simp [f, g, PowerSeries.constantCoeff_map_series, hα, hc]
      exact mul_nonneg (pow_nonneg hr₀.le _) (norm_nonneg _)
    · rw [hb.unit, mul_one]
      rcases lt_or_ge n (N+1) with hn | hn
      · exact (mul_le_of_le_one_right (norm_nonneg _) (rp n)).trans (her i ⟨n,hn⟩).le
      · exact (mul_le_of_le_one_left (pow_nonneg hr₀.le n) (he i n).le).trans
          (pow_le_pow_of_le_one hr₀.le hr.le hn)
  refine ⟨r, hr₀, hr, fun x n hn => ⟨_, (PowerSeries.coeff n (α x)).property, ?_⟩⟩
  specialize err x n
  rw [map_sub, show g x = PowerSeries.map L.subtype (α x) from rfl,
    PowerSeries.coeff_map, one_mul] at err
  apply le_of_mul_le_mul_right _ (pow_pos hr₀ n)
  rw [mul_comm (r * ‖x‖), ← mul_assoc, ← pow_succ]
  exact err.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr₀.le hr.le (Nat.add_le_add_right hn 1)) (norm_nonneg _))

/-- For a movement over M with a Frobenius power descending to L,
a residual criterion on a p-basis of L ensures uniform approximate descent
on any subfield where the movement is Tate (and p-rank finite). -/
theorem exists_uniform_coeff_approximation
    (σ :ContractiveHom L (BoundedSeries M)) (hc : ∀ x, constantCoeff (σ x) = x)
    {b : ι → L} (hb : IsOrthonormalPBasis p b)
    (hbσ : ∀ i n, ∃ y : L, ‖(y : M) - coeff n (σ (b i))‖ < 1)
    (e : ℕ) (hpow : ∀ x n, coeff n (σ (x ^ p ^ e)) ∈ L)
    {E : Type*} [NormedField E] [CharP E p] (j :ContractiveHom E L)
    {κ : Type*} [Finite κ] {u : κ → E} (hu : IsPBasis p u)
    (ht : ∀ x, IsTate (σ (j x))) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ x n, ∃ y ∈ L, ‖y - coeff n (σ (j x))‖ ≤ d * ‖x‖ := by
  have := finite_over_iterateFrobenius hu e
  obtain ⟨N, hN⟩ := horizontal_prefix (σ.comp j) ht
    (iterateFrobenius E p e).fieldRange L (by
      rintro ⟨_, a, rfl⟩ n
      simpa [iterateFrobenius_def] using hpow (j a) n)
  obtain ⟨d, hd₀, hd, herr⟩ := finite_error σ hc hb hbσ N
  refine ⟨d, hd₀, hd, fun x n => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, L.zero_mem, by simp⟩
  exact hN x _ (mul_pos hd₀ (norm_pos_iff.mpr hx))
    (by simpa [j.norm_map] using herr (j x)) n

end Approximation

/-! ## From constant marker reduction to strict displacement -/

section Specialization

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

private theorem dist_le_of_coeff {F : Type*} [NormedField F]
    {j :ContractiveHom F M} {σ :ContractiveHom F (BoundedSeries M)}
    (hc : ∀ x, constantCoeff (σ x) = j x)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x i, i ≠ 0 → ‖coeff i (σ x)‖ ≤ d * ‖x‖) :
    dist σ (C.comp j) ≤ d := by
  refine (ContractiveHom.dist_le_iff hd).mpr fun x => norm_le_iff.mpr fun i => ?_
  cases i with
  | zero =>
    simp [coeff_zero_eq, hc]
    positivity
  | succ i =>
    simpa [coeff_C] using h x (i+1) (by simp)

variable {p n : ℕ} [Fact p.Prime]
  {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  (s : DefectField p n Z)

private def generator (i : Fin n) : s.rational := ⟨_, s.coordinates_mem i⟩

/-! ### The marker principle -/

section Marker

variable {j :ContractiveHom s.rational M} {σ :ContractiveHom s.rational (BoundedSeries M)}

private theorem marker_residue
    (hc : ∀ x, constantCoeff (σ x) = j x)
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (j (s.markers i)))) :
    ∀ x, ‖x‖ ≤ 1 → reduceCoeff (σ x) = PowerSeries.C (residue (j x)) := by
  have eqn : reduceCoeffHom σ = PowerSeries.C.comp (ResidueRing.map j) := by
    apply s.markers_pBasis.spanning.powerSeries_ext
    · intro z
      obtain ⟨x, hx, rfl⟩ := exists_residue z
      rw [reduceCoeffHom_residue σ hx, constantCoeff_reduceCoeff ((σ.norm_le _).trans hx),
        hc, residue_map j hx]
      simp
    · intro i
      have hx := (s.markers i).norm_le
      rw [show ResidueRing.mk (s.markers i) = residue (s.markers i :
        s.rational) from (residue_of_le hx).symm,
        reduceCoeffHom_residue σ hx, hμ, residue_map j hx]
      rfl
  intro x hx
  rw [← reduceCoeffHom_residue σ hx, eqn, residue_map j hx]
  rfl

private theorem unit_inverse [CompleteSpace M]
    {F : Type*} [NormedField F]
    (j :ContractiveHom F M) {σ :ContractiveHom F (BoundedSeries M)}
    {x : F} (hx : ‖x‖ = 1)
    (ht : IsTate (σ x))
    (hr : reduceCoeff (σ x) = PowerSeries.C (residue (j x))) :
    IsTate (σ x⁻¹) := by
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have hσ := (σ.norm_le x).trans hx.le
  have hj := (j.norm_le x).trans hx.le
  have hj' : ‖j x⁻¹‖ ≤ 1 := by rw [j.norm_map, norm_inv, hx, inv_one]
  have hC : ‖C (j x⁻¹)‖ ≤ 1 := (C.norm_le _).trans hj'
  have : CompleteSpace (tateSubring (R := M)) := isClosed_tateSubring.completeSpace_coe
  let f : tateSubring := ⟨σ x, ht⟩
  have : ‖f * ⟨C (j x⁻¹), isTate_C _⟩ - 1‖ < 1 := by
    change ‖σ x * C (j x⁻¹) - 1‖ < 1
    rw [← (ht.mul (isTate_C _)).reduceCoeff_eq_reduceCoeff .one
      ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hσ).trans hC)) norm_one_le,
      reduceCoeff_mul hσ hC, hr, reduceCoeff_C, ← map_mul, ← residue_mul hj hj',
      ← map_mul, mul_inv_cancel₀ hx₀]
    simp
  obtain ⟨g, hg⟩ := (Ultrametric.isUnit_of_approx_right_inverse this).1.exists_right_inv
  have hfg : σ x * g = 1 := congrArg Subtype.val hg
  rw [left_inv_eq_right_inv (b := σ x⁻¹) (by rw [← map_mul, inv_mul_cancel₀ hx₀, map_one]) hfg]
  exact g.property

/-- Based contractive movement: to check it is Tate, it suffices to know this
on generators and check trivial residue movement on the markers. -/
theorem isTate_of_marker_reduction [CompleteSpace M]
    (hc : ∀ x, constantCoeff (σ x) = j x)
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (j (s.markers i))))
    (hr : ∀ i, IsTate (σ ⟨_, s.coordinates_mem i⟩)) :
    ∀ x, IsTate (σ x) := by
  let i := Subfield.inclusion s.ground_le
  have := s.perfect
  have hk (a) : IsTate (σ (i a)) := by
    apply IsPolynomial.isTate
    rw [← isPolynomial_toPowerSeries]
    change PowerSeries.IsPolynomial ((toPowerSeries.comp σ.toRingHom) (i a))
    rw [powerSeries_apply_of_perfect p i]
    exact PowerSeries.isPolynomial_C _
  have hinv (x : s.rational) (h : IsTate (σ x)) : IsTate (σ x⁻¹) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using h
    obtain ⟨a, ha⟩ := AllRadii.exists_norm_eq (R := s.ground) ‖x‖⁻¹ (by positivity)
    change ‖i a‖ = _ at ha
    have hx' : ‖i a * x‖ = 1 := by rw [norm_mul, ha, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have ht := unit_inverse j hx' (by rw [map_mul]; exact (hk _).mul h)
      (marker_residue s hc hμ _ hx'.le)
    have hai : i a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; positivity)
    simpa [← map_mul, hai] using ht.mul (hk a)
  let T : Subfield s.rational := { tateSubring.comap σ.toRingHom with inv_mem' := hinv }
  have hT : IsClosed (T : Set s.rational) := isClosed_tateSubring.preimage σ.continuous
  have hE : IsClosed (s.rational : Set Z) := s.completedField_ground ▸ s.isClosed_completedField _
  have h : s.rational ≤ T.map s.rational.subtype := by
    refine s.completedField_ground.symm.trans_le (s.completedField_le s.ground ?_ ?_ ?_)
    · exact fun a ha => ⟨_, hk ⟨a, ha⟩, rfl⟩
    · exact fun j => ⟨_, hr j, rfl⟩
    · exact hE.isClosedEmbedding_subtypeVal.isClosedMap _ hT
  intro x
  obtain ⟨y, hy, he⟩ := h x.property
  exact (show y = x from Subtype.ext he) ▸ hy

end Marker

private theorem reduceCoeff_const_iff {g : BoundedSeries M} (hg : ‖g‖ ≤ 1) :
    reduceCoeff g = PowerSeries.C (residue (constantCoeff g)) ↔
      ∀ n, n ≠ 0 → ‖coeff n g‖ < 1 := by
  rw [← reduceCoeff_C, reduceCoeff_eq_reduceCoeff hg
    ((C.norm_le _).trans ((constantCoeff.norm_le _).trans hg))]
  apply forall_congr'
  intro n
  cases n <;> simp [coeff_C, coeff_zero_eq]

/-! ### Self movements -/

omit [Fact p.Prime] [CharP Z p] in
private theorem self_strict {σ :ContractiveHom s.rational (BoundedSeries s.rational)}
    (hc : ∀ x, constantCoeff (σ x) = x)
    (ht : ∀ x, IsTate (σ x)) :
    dist σ C < 1 := by
  by_contra! hd
  refine s.no_potent_arc ⟨toPowerSeries.comp σ.toRingHom, zero_lt_one, hc, ?_, ?_, ?_⟩
  · intro x k
    simpa using (norm_coeff_le (σ x) k).trans (σ.norm_le x)
  · intro x
    simpa using isTate_iff_norm.mp (ht x)
  · intro c hc₁
    by_contra! h
    have hdist := dist_le_of_coeff (j := ContractiveHom.id _) hc
      (le_max_left (0 : ℝ) c) (fun x k hk => by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 c) (norm_nonneg _))
        simpa using h x k hk)
    exact hd.not_gt (hdist.trans_lt (max_lt zero_lt_one hc₁))

variable [CompleteSpace Z]

/-- Testing boundedness on the markers. -/
private theorem contractiveRadius_of_marker_bound {σ : s.rational →+* PowerSeries s.rational}
    (hc : ∀ x, PowerSeries.constantCoeff (σ x) = x)
    (hr : ∀ i, PowerSeries.IsPolynomial (σ (generator s i)))
    {R : ℝ} (hR : 0 < R)
    (hμ : ∀ i k, k ≠ 0 → ‖PowerSeries.coeff k (σ (s.markers i))‖ * R ^ k < 1) :
    ContractiveRadius R σ := by
  by_contra hnot
  obtain ⟨c, g, -, -, hclt, -, hgc, he, hp, h⟩ :=
    ContractiveRadius.exists_boundary_rescaling hc s.pBasis hr (fun _ => True)
      (fun r hr => by simpa using AllRadii.exists_norm_eq (R := s.rational) r hr) hR hnot
  have ht : ∀ x, IsTate (g x) := by
    refine isTate_of_marker_reduction s (j := ContractiveHom.id _) hgc (fun i => ?_)
      (fun i => (hp i).isTate)
    rw [← show constantCoeff (g (s.markers i)) =
      ContractiveHom.id s.rational (s.markers i) from hgc _,
      reduceCoeff_const_iff ((g.norm_le _).trans (s.markers i).norm_le)]
    intro k hk
    rw [← coeff_toPowerSeries, he, PowerSeries.coeff_rescale,
      norm_mul, norm_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hclt.le k)
      (norm_nonneg _)).trans_lt (hμ i k hk)
  exact h (self_strict s hgc ht) ht

/-! ### Specialization -/

variable {A : Type*} [CommRing A]

omit [CompleteSpace Z] in
private theorem marker_polynomial (α : s.rational →+* PowerSeries A)
    (hr : ∀ i, PowerSeries.IsPolynomial (α (generator s i)))
    (i : Fin s.residueRank) : PowerSeries.IsPolynomial (α (s.markers i)) := by
  have h : s.CoordinateBasis s.coordinates s.rational := ⟨s.poweredCoordinates_self, s.coordinates_mem,
      s.pBasis, s.ground_le, s.rational_le⟩
  refine h.coordinateRing_ind (PowerSeries.polynomialSubring.comap α) ?_ ?_ _ (s.markers_mem i)
  · intro x hx
    change PowerSeries.IsPolynomial (α (Subfield.inclusion s.ground_le ⟨_, hx⟩))
    have := s.perfect
    rw [powerSeries_apply_of_perfect p (Subfield.inclusion s.ground_le)]
    exact PowerSeries.isPolynomial_C _
  · rintro x ⟨j, hj⟩
    exact (show generator s j = x from Subtype.ext hj) ▸ hr j


private theorem specialized_strict
    (f : ℕ → A →+* s.rational) (h : A →+* Z) (F : Filter ℕ) [F.NeBot]
    (lim : ∀ a, Tendsto (fun j => ‖f j a‖) F (𝓝 ‖h a‖))
    {σ :ContractiveHom s.rational (BoundedSeries Z)}
    (hc : ∀ x, constantCoeff (σ x) = (ContractiveHom.subtype s.rational) x)
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (s.marker i)))
    (α : s.rational →+* PowerSeries A)
    (hα : ∀ x, PowerSeries.map h (α x) = toPowerSeries (σ x))
    (hαc : ∀ j x, f j (PowerSeries.constantCoeff (α x)) = x)
    (hr : ∀ i, PowerSeries.IsPolynomial (α (generator s i))) :
    dist σ (C.comp (ContractiveHom.subtype s.rational)) < 1 := by
  -- Specialize the finite list of strict bounds, even at some larger radius.
  have ev : ∀ᶠ t in (𝓝 (1 : ℝ)) ×ˢ F, ∀ i k, k ≠ 0 →
      ‖f t.2 (PowerSeries.coeff k (α (s.markers i)))‖ * t.1 ^ k < 1 := by
    refine eventually_all.mpr fun i => ?_
    have hb := (reduceCoeff_const_iff ((σ.norm_le _).trans (s.markers i).norm_le)).mp
      (by rw [hc]; exact hμ i)
    obtain ⟨N, hN⟩ := PowerSeries.isPolynomial_iff_coeff.mp (marker_polynomial s α hr i)
    have : ∀ᶠ t in (𝓝 (1 : ℝ)) ×ˢ F, ∀ k ∈ Set.Ioo 0 N,
        ‖f t.2 (PowerSeries.coeff k (α (s.markers i)))‖ * t.1 ^ k < 1 := by
      refine (eventually_all_finite (Set.finite_Ioo _ _)).mpr fun k hk =>
        (((lim _).comp tendsto_snd).mul (tendsto_fst.pow k)).eventually_lt_const ?_
      rw [← PowerSeries.coeff_map, hα, coeff_toPowerSeries, one_pow, mul_one]
      exact hb k hk.1.ne'
    filter_upwards [this] with t ht k hk
    rcases lt_or_ge k N with hk' | hk'
    · exact ht k ⟨Nat.pos_of_ne_zero hk, hk'⟩
    · simp [hN k hk']
  obtain ⟨R, hR, hev⟩ := ev.curry.exists_gt
  have hR₀ := zero_lt_one.trans hR
  have hbd : ∀ᶠ j in F, ContractiveRadius R ((PowerSeries.map (f j)).comp α) := by
    filter_upwards [hev] with j hj
    exact contractiveRadius_of_marker_bound s
      (fun x => by simp [PowerSeries.constantCoeff_map_series, hαc])
      (fun i => (hr i).map _) hR₀ (fun i k hk => by simpa using hj i k hk)
  refine (dist_le_of_coeff hc (inv_nonneg.mpr hR₀.le) (fun x k hk => ?_)).trans_lt
    (inv_lt_one_of_one_lt₀ hR)
  rw [← coeff_toPowerSeries, ← hα, PowerSeries.coeff_map, le_inv_mul_iff₀' hR₀]
  refine le_of_tendsto ((lim _).mul_const _) ?_
  filter_upwards [hbd] with j hj
  refine le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hR.le hk) (norm_nonneg _)) ?_
  simpa using hj x k

/-- Choose a p-basis whose distortion preserves the strict error bound `d < 1`. -/
theorem exists_low_distortion_pBasis {d : ℝ} (hd : d < 1) :
    ∃ (x : Fin n → s.rational) (a : ℝ), IsPBasis p x ∧ PMonomialBound p x a ∧ a ^ 2 * d < 1 := by
  have : ∀ᶠ a in 𝓝 (1 : ℝ), a ^ 2 * d < 1 :=
    ((continuous_id'.pow 2).mul continuous_const).continuousAt.eventually_lt_const
      (by simpa using hd)
  obtain ⟨a, ha, h⟩ := this.exists_gt
  obtain ⟨x, hp, hb⟩ := exists_isPBasis_pMonomialBound
    (show pRank p s.rational = ↑n by simpa using s.pBasis.pRank_eq) ha
  exact ⟨x, a, hp, hb, h⟩

private theorem dist_trans {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    {x y z : X} {r : ℝ} (h : dist x y < r) (h' : dist y z < r) : dist x z < r :=
  (IsUltrametricDist.dist_triangle_max x y z).trans_lt (max_lt h h')

/-- A Tate motion with constant reduction on the markers has displacement
strictly below one if its coefficients are uniformly approximable in the ultrapower. -/
theorem dist_lt_one_of_approximation
    (σ :ContractiveHom s.rational (BoundedSeries Z))
    (hc : ∀ x, constantCoeff (σ x) = (ContractiveHom.subtype s.rational) x)
    (ht : ∀ x, IsTate (σ x))
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (s.marker i)))
    {d : ℝ} (hd₀ : 0 < d) (hd : d < 1)
    (happrox : ∀ x k, ∃ y ∈ s.ultrapower, ‖y - coeff k (σ x)‖ ≤ d * ‖x‖) :
    dist σ (C.comp (ContractiveHom.subtype s.rational)) < 1 := by
  obtain ⟨A, _, j, f, g, F, hg, hf, surj, hF, lim⟩ := s.isMetricUltrapower.hasNormApproximation
  let h := s.ultrapower.subtype.comp g
  have hj (x) : h (j x) = (ContractiveHom.subtype s.rational) x := by rw [show h _ = (g (j x) : Z) from rfl, hg]; rfl
  -- First adjustment: use liftability up to error d on a low-distortion p-basis.
  obtain ⟨x, a, hx, ha, had⟩ := exists_low_distortion_pBasis s hd
  obtain ⟨τ, β, hτc, hτt, -, hβ, -, -, hστ⟩ :=
    exists_polynomial_tate_lift j h ht (by simpa only [hj] using hc) hx ha hd₀ had (by
      intro i k
      obtain ⟨y, hy, hy'⟩ := happrox (x i) k
      obtain ⟨z, hz⟩ := surj ⟨y, hy⟩
      exact ⟨z, by simpa [h, hz] using hy'⟩)
  -- Adjust again, now with respect to the generator p-basis.
  obtain ⟨b, hb⟩ := s.pBasis.independent.exists_pMonomialBound
  have : ∀ᶠ t in 𝓝 (0 : ℝ), b ^ 2 * t < 1 :=
    (continuous_const.mul continuous_id').continuousAt.eventually_lt_const (by simp)
  obtain ⟨t, ht₀, hbt⟩ := this.exists_gt
  obtain ⟨σ', α, hc', -, hαc, hα, hr, -, hτσ⟩ :=
    exists_polynomial_tate_lift j h hτt hτc s.pBasis hb ht₀ hbt (by
      intro i k
      refine ⟨PowerSeries.coeff k (β ⟨_, s.coordinates_mem i⟩), ?_⟩
      rw [← PowerSeries.coeff_map, hβ, coeff_toPowerSeries, sub_self, norm_zero]
      positivity)
  have hdist := dist_trans hστ hτσ
  simp only [hj] at hc'
  refine dist_trans hdist (specialized_strict s f h F lim hc' (fun i => ?_)
    α hα (fun k x => by rw [hαc, hf]) hr)
  rw [← hμ]
  refine (reduceCoeff_eq_of_norm_sub_lt ?_).symm
  exact (σ.norm_sub_le σ' _).trans_lt ((mul_le_of_le_one_right dist_nonneg
    (s.markers i).norm_le).trans_lt hdist)

end Specialization

/-! ## Untwisting over an intermediate field in the ultrapower -/

section

variable {p n : ℕ} [Fact p.Prime] {Z : Type*}
  [NormedField Z] [IsUltrametricDist Z] [CharP Z p] [CompleteSpace Z]
  (s : DefectField p n Z) {L : Subfield Z}


private theorem dist_lt_one_of_descent
    (hEL : s.rational ≤ L) (hLΩ : L ≤ s.ultrapower)
    {b : Fin n → L} (hb : IsOrthonormalPBasis p b)
    (τ :ContractiveHom L (BoundedSeries Z)) (hc : ∀ x, constantCoeff (τ x) = x)
    (hbτ : ∀ i k, ∃ y : L, ‖(y : Z) - coeff k (τ (b i))‖ < 1)
    (hr : ∀ i, IsTate (τ ⟨_, hEL (s.coordinates_mem i)⟩))
    (hμ : ∀ i,
      reduceCoeff (τ (Subfield.inclusion hEL (s.markers i))) = PowerSeries.C (residue (s.marker i)))
    (e : ℕ) (hpow : ∀ x k, coeff k (τ (x ^ p ^ e)) ∈ L) :
    (∀ x, IsTate (τ x)) ∧ dist τ (C.comp (ContractiveHom.subtype L)) < 1 := by
  let j :ContractiveHom s.rational L := ⟨Subfield.inclusion hEL, fun _ => le_refl _⟩
  let τ₀ := τ.comp j
  let i := ContractiveHom.subtype s.rational
  have hc₀ (x) : constantCoeff (τ₀ x) = i x := hc (j x)
  have ht := isTate_of_marker_reduction s hc₀ hμ hr
  obtain ⟨d, hd₀, hd, h⟩ := exists_uniform_coeff_approximation τ hc hb hbτ e hpow j s.pBasis ht
  have hs : dist τ₀ (C.comp i) < 1 := by
    refine dist_lt_one_of_approximation s τ₀ hc₀ ht hμ hd₀ hd fun x k => ?_
    obtain ⟨y, hy, hy'⟩ := h x k
    exact ⟨y, hLΩ hy, hy'⟩

  -- Extend strictness along a low-distortion p-basis.
  obtain ⟨x, a, hx, ha, had⟩ := exists_low_distortion_pBasis s hs
  have ha' : PMonomialBound p (j ∘ x) a :=
    .of_map (Subfield.inclusion hLΩ) (fun _ => rfl)
      (s.isMetricUltrapower.hasNormApproximation.monomialBound ha)
  have hx' : IsPBasis p (j ∘ x) :=
    (ha'.independent (fun k => j.injective.ne (hx.ne_zero k) |>.trans_eq (map_zero j))).isPBasis
      hb.pBasis.pRank_eq.le
  let f := C.comp (ContractiveHom.subtype L)
  have hfc (z) : constantCoeff (f z) = z := by simp [f]
  obtain ⟨g, hgc, hg, hgt, -, hfg⟩ :=
    BoundedSeries.exists_tate_perturbation hx' ha' dist_nonneg had (f := f) (fun _ => isTate_C _)
      (fun k => τ₀ (x k))
      (fun k => τ₀.norm_sub_le (C.comp i) (x k)) (fun _ => ht _)
      (fun _ => by rw [hc₀, hfc]; rfl)
  have : τ = g :=
    hx'.spanning.boundedSeries_ext (fun z => by rw [hc, hgc, hfc]) (fun k => (hg k).symm)
  rw [this, dist_comm]
  exact ⟨hgt, hfg⟩

omit [CompleteSpace Z] in
private theorem untwist [IsAlgClosed Z]
    (e : ℕ) (σ : L →+* BoundedSeries L) (hσ : ∀ x, ‖σ x‖ ≤ ‖x‖ ^ p ^ e) :
    ∃ τ :ContractiveHom L (BoundedSeries Z), ∀ x, mapFrobenius p e (τ x) = map (ContractiveHom.subtype L) (σ x) := by
  have hq := pow_pos (Fact.out : p.Prime).pos e
  let F := iterateFrobenius Z p e
  let G := RingEquiv.ofBijective F ⟨F.injective, fun z => by
    simpa [F, iterateFrobenius_def] using IsAlgClosed.exists_pow_nat_eq z hq⟩
  let j := G.symm.toRingHom.comp L.subtype
  have hj (x) : j x ^ p ^ e = x := (iterateFrobenius_def ..).symm.trans (G.apply_symm_apply x)
  let g := (PowerSeries.map j).comp (toPowerSeries.comp σ)
  have hg (x k) : (PowerSeries.coeff k (g x)) ^ p ^ e = coeff k (σ x) := by simp [g, hj]
  have hb (x k) : ‖PowerSeries.coeff k (g x)‖ ≤ ‖x‖ := by
    apply le_of_pow_le_pow_left₀ hq.ne' (norm_nonneg _)
    rw [← norm_pow, hg]
    exact (norm_coeff_le ..).trans (hσ x)
  refine ⟨mkHom g hb, fun x => BoundedSeries.ext fun k => ?_⟩
  rw [coeff_mapFrobenius, coeff_map]
  exact hg x k

end

/-- A Frobenius-twisted motion with constant reduction on the markers and
descended p-basis coefficients is Tate valued. Its normalized displacement
from the constant Frobenius map has a uniform bound strictly below one. -/
theorem exists_strict_bound_of_frobenius_twist.{u} {p n : ℕ} [Fact p.Prime] {Z : Type u}
    [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
    [IsAlgClosed Z] [CompleteSpace Z]
    (s : DefectField p n Z)
    {L : Subfield Z} [CompleteSpace L]
    (hEL : s.rational ≤ L) (hLΩ : L ≤ s.ultrapower)
    {b : Fin n → L} (hb : IsOrthonormalPBasis p b)
    (e : ℕ) (σ : L →+* BoundedSeries L)
    (hσ : ∀ x, ‖σ x‖ ≤ ‖x‖ ^ p ^ e)
    (hσ0 : ∀ x, constantCoeff (σ x) = x ^ p ^ e)
    (hr : ∀ i, IsTate (σ ⟨s.coordinates i, hEL (s.coordinates_mem i)⟩))
    (hμ : ∀ i,
      let x : L := Subfield.inclusion hEL (s.markers i)
      reduceCoeff (σ x) = PowerSeries.C (residue x ^ p ^ e))
    (hbσ : ∀ i, ∃ f, PowerSeries.map (iterateFrobenius (ResidueRing L) p e) f =
      reduceCoeff (σ (b i))) :
      (∀ x, IsTate (σ x)) ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x, ‖σ x - C (x ^ p ^ e)‖ ≤ c * ‖x‖ ^ p ^ e := by
  let j := ContractiveHom.subtype L
  obtain ⟨τ, he⟩ := untwist e σ hσ
  change ∀ x, mapFrobenius p e (τ x) = map j (σ x) at he
  have hc (x) : constantCoeff (τ x) = x := by
    apply iterateFrobenius_inj Z p e
    rw [iterateFrobenius_def, iterateFrobenius_def, ← constantCoeff_mapFrobenius,
      he, constantCoeff_map, hσ0, map_pow]
    rfl
  have hpow (x k) : coeff k (τ (x ^ p ^ e)) ∈ L := by
    rw [map_pow, coeff_pow_prime_pow]
    split
    · rw [← coeff_mapFrobenius, he, coeff_map]
      exact (coeff _ (σ x)).property
    · exact L.zero_mem
  have ht (x) : IsTate (τ x) ↔ IsTate (σ x) := by
    rw [← isTate_mapFrobenius_iff p e, he, isTate_map_iff j.isometry]

  -- Untwist residual conditions.
  have reduction (x) (hx : ‖x‖ ≤ 1) (f : PowerSeries (ResidueRing L))
      (hf : PowerSeries.map (iterateFrobenius (ResidueRing L) p e) f = reduceCoeff (σ x)) :
      reduceCoeff (τ x) = PowerSeries.map (ResidueRing.map j) f := by
    apply PowerSeries.map_injective _ (iterateFrobenius_inj _ p e)
    rw [← reduceCoeff_mapFrobenius p e ((τ.norm_le x).trans hx), he,
      reduceCoeff_map _ ((hσ x).trans (pow_le_one₀ (norm_nonneg _) hx)), ← hf]
    ext
    simp [iterateFrobenius_def]
  have hμτ (i) :
      reduceCoeff (τ (Subfield.inclusion hEL (s.markers i))) =
        PowerSeries.C (residue (s.marker i)) := by
    let x := Subfield.inclusion hEL (s.markers i)
    have hx : ‖x‖ ≤ 1 := (s.markers i).norm_le
    change reduceCoeff (τ x) = PowerSeries.C (residue (j x))
    rw [reduction x hx (PowerSeries.C (residue x)), PowerSeries.map_C, residue_map j hx]
    rw [PowerSeries.map_C, iterateFrobenius_def]
    exact (hμ i).symm
  have hbτ (i k) : ∃ y : L, ‖(y : Z) - coeff k (τ (b i))‖ < 1 := by
    obtain ⟨f, hf⟩ := hbσ i
    obtain ⟨y, hy, hy'⟩ := exists_residue (PowerSeries.coeff k f)
    have hτ := (τ.norm_le _).trans (hb.unit i).le
    refine ⟨y, (residue_eq_residue ((j.norm_le _).trans hy)
      ((norm_coeff_le ..).trans hτ)).mp ?_⟩
    rw [← coeff_reduceCoeff hτ, reduction _ (hb.unit i).le f hf, PowerSeries.coeff_map,
      residue_map j hy, hy']

  obtain ⟨hT, hd⟩ := dist_lt_one_of_descent s hEL hLΩ hb τ hc hbτ
    (fun i => (ht _).mpr (hr i)) hμτ e hpow
  obtain ⟨c, hc, hc'⟩ := exists_between hd
  have hc₀ := dist_nonneg.trans_lt hc
  refine ⟨fun x => (ht x).mp (hT x), c ^ p ^ e, pow_pos hc₀ _,
    pow_lt_one₀ hc₀.le hc' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), fun x => ?_⟩
  have hj : Isometry (map j) := MvBoundedSeries.isometry_map j.isometry
  rw [← (AddMonoidHomClass.isometry_iff_norm (map j)).mp hj, map_sub, ← he, map_C,
    map_pow, ← mapFrobenius_C, ← map_sub, norm_mapFrobenius, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((τ.norm_sub_le (C.comp j) x).trans
    (mul_le_mul_of_nonneg_right hc.le (norm_nonneg _))) _

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.StrictDisplacement


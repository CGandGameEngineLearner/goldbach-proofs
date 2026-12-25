import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M06PlaceComplete
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Instances.ZMod
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.Finite.Basic

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.RankCircuits.XL.North.Prime
  - OAI.NumberTheory.RankCircuits.XL.North.Sky
  - OAI.NumberTheory.RankCircuits.XL.North.Pole
  - OAI.NumberTheory.RankCircuits.XL.North.Seal
  - OAI.NumberTheory.RankCircuits.XL.North.Axis
  - OAI.NumberTheory.RankCircuits.XL.North.Air
  - OAI.NumberTheory.RankCircuits.XL.North.Chill

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Prime -/

/-! XL indexed by primes of ℕ. -/

section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Sky -/

/-!
# Base fields for XL

Convenient choices of fields and embeddings, especially local-global
compatibility. No need for a topology/absolute value on the global
algebraic closure QB: use embeddings at places.
-/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

/-- Global Qbar. -/
def QB : Type := AlgebraicClosure ℚ

instance : Field QB := inferInstanceAs (Field (AlgebraicClosure ℚ))
instance : CharZero QB := inferInstanceAs (CharZero (AlgebraicClosure ℚ))
instance : IsAlgClosure ℚ QB := by
  convert! AlgebraicClosure.instIsAlgClosure ℚ
instance : IsAlgClosed QB := IsAlgClosure.isAlgClosed ℚ

open Cardinal in
instance : Countable QB := mk_le_aleph0_iff.mp <| by
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ QB

instance : Algebra QB ℂ := (IsAlgClosed.lift : QB →ₐ[ℚ] ℂ).toRingHom.toAlgebra

abbrev arch : QB →+* ℂ := algebraMap QB ℂ

/-- Algebraic closure of ℚp. -/
def QL (p : Nat.Primes) : Type := PadicAlgCl p

variable (p : Nat.Primes)

instance : NontriviallyNormedField (QL p) :=
  inferInstanceAs (NontriviallyNormedField (PadicAlgCl p))
instance : CharZero (QL p) := inferInstanceAs (CharZero (PadicAlgCl p))
instance : NormedAlgebra ℚ_[p] (QL p) :=
  inferInstanceAs (NormedAlgebra ℚ_[p] (PadicAlgCl p))
instance : IsAlgClosure ℚ_[p] (QL p) := inferInstanceAs (IsAlgClosure ℚ_[p] (PadicAlgCl p))
instance : IsAlgClosed (QL p) := IsAlgClosure.isAlgClosed ℚ_[p]
instance : IsUltrametricDist (QL p) := inferInstanceAs (IsUltrametricDist (PadicAlgCl p))

instance : Algebra ℤ_[p] (QL p) :=
  Algebra.compHom (QL p) (algebraMap ℤ_[p] ℚ_[p])

instance : IsScalarTower ℤ_[p] ℚ_[p] (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

open Cardinal Filter Topology

lemma mk_closure_le_pow {A B : Type} [MetricSpace B]
    (i : A → B) (hi : DenseRange i) : #B ≤ #A ^ ℵ₀ := by
  have (b : B) : ∃ s : ℕ → A, Tendsto (i ∘ s) atTop (𝓝 b) := by
    obtain ⟨t, h, ht⟩ := mem_closure_iff_seq_limit.mp (hi b)
    choose s hs using h
    exact ⟨s, by rw [show i ∘ s = t from funext hs]; exact ht⟩
  choose s hs using this
  have hinj : Function.Injective s :=
    fun x y h => tendsto_nhds_unique (hs x) (h.symm ▸ hs y)
  simpa using mk_le_of_injective hinj

lemma mk_padic : #ℚ_[p] = 𝔠 := by
  apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
  simpa using mk_closure_le_pow _ (Padic.denseRange_ratCast p)

lemma mk_QL : #(QL p) = 𝔠 := by
  apply le_antisymm
  · simpa only [mk_padic p, max_eq_left aleph0_lt_continuum.le] using
      Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (QL p)
  rw [← mk_padic p]
  exact mk_le_of_injective (algebraMap ℚ_[p] (QL p)).injective

lemma sky_isomorphism {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (h : #K = 𝔠) : Nonempty (ℂ ≃ₐ[ℚ] K) := by
  obtain ⟨e⟩ : Nonempty (ℂ ≃+* K) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simp [aleph0_lt_continuum]) (Cardinal.eq.mp (by simp [h]))
  exact ⟨{ e with commutes' := fun r => by simp }⟩

def beam : ℂ ≃ₐ[ℚ] QL p := (sky_isomorphism (mk_QL p)).some

instance : Algebra QB (QL p) :=
  ((beam p).toAlgHom.toRingHom.comp arch).toAlgebra

abbrev via : QB →+* QL p := algebraMap QB (QL p)

lemma beam_arch (x : QB) : beam p (arch x) = via p x := by rfl


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Pole -/

/-! # Global and local Galois choices for XL -/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Function Filter Topology

variable (p : Nat.Primes)

abbrev GQ := Gal(QB/ℚ)
abbrev GLoc := Gal(QL p/ℚ_[p])

def resC : Gal(ℂ/ℚ) →* GQ := AlgEquiv.restrictNormalHom QB

lemma arch_resC (g : Gal(ℂ/ℚ)) (x : QB) : arch (resC g x) = g (arch x) :=
  g.restrictNormal_commutes QB x

def loc : GLoc p →* GQ := (AlgEquiv.restrictNormalHom QB).comp (AlgEquiv.restrictScalarsHom ℚ)

lemma via_loc (g : GLoc p) (x : QB) : via p (loc p g x) = g (via p x) :=
  (g.restrictScalars ℚ).restrictNormal_commutes QB x

def conjInf : GQ := resC (Complex.conjAe.restrictScalars ℚ)

open scoped ComplexConjugate in
lemma arch_conjInf (x : QB) : arch (conjInf x) = conj (arch x) :=
  arch_resC (Complex.conjAe.restrictScalars ℚ) x

lemma conjInf_sq : conjInf ^ 2 = 1 := by
  ext x
  apply arch.injective
  simp [pow_two, arch_conjInf]

section Krull
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

lemma eventually_eval (g : Gal(L/K)) (x : L) : ∀ᶠ h : Gal(L/K) in 𝓝 g, h x = g x := by
  let S : Set Gal(L/K) := MulAction.stabilizer Gal(L/K) x
  have ho : IsOpen S := stabilizer_isOpen_of_isIntegral x
  have hj : g⁻¹ * g ∈ S := by rw [inv_mul_cancel]; exact Subgroup.one_mem _
  apply ((continuous_const.mul continuous_id).continuousAt.eventually (ho.eventually_mem hj)).mono
  intro h (he : g⁻¹ (h x) = x)
  simpa using congrArg g he

lemma locally_eval (x : L) : IsLocallyConstant (fun g : Gal(L/K) => g x) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => eventually_eval K g x)

end Krull

lemma norm_gloc {p : Nat.Primes} (g : GLoc p) (x : QL p) : ‖g x‖ = ‖x‖ := by
  simpa only [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] using (spectralNorm_eq_of_equiv g x).symm

open Polynomial in
lemma descends (K : Type*) {L : Type*} [Field K] [Field L] [IsAlgClosed K] [Algebra K L]
    {x : L} (h : IsAlgebraic K x) : ∃ y, algebraMap K L y = x := by
  obtain ⟨f, hf, he⟩ := h
  exact (IsAlgClosed.splits f).mem_range_of_isRoot hf (by simpa [IsRoot, eval_map, aeval_def] using he)

section zeta
open Real

private lemma zeta_exists (n : ℕ) : ∃ x, arch x = Complex.exp (2*π*Complex.I/n) := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨1, by simp⟩
  exact descends QB (((Complex.isPrimitiveRoot_exp n hn).isIntegral
    (Nat.pos_of_ne_zero hn)).tower_top).isAlgebraic

def zeta (n : ℕ) : QB := (zeta_exists n).choose

lemma arch_zeta (n : ℕ) : arch (zeta n) = Complex.exp (2*π*Complex.I/n) :=
  (zeta_exists n).choose_spec

lemma primitive_zeta {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ arch.injective
  rw [arch_zeta]
  exact Complex.isPrimitiveRoot_exp n hn

lemma zeta_pow {m : ℕ} (hm : m ≠ 0) (n : ℕ) : zeta (m*n) ^ m = zeta n := by
  apply arch.injective
  rw [map_pow, arch_zeta, arch_zeta, ← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  field_simp

end zeta

def cycl : GQ →* ℤ_[p]ˣ := (cyclotomicCharacter QB p).comp (MulSemiringAction.toRingAut GQ QB)

lemma continuous_cycl : Continuous (cycl p) := cyclotomicCharacter.continuous ..

lemma cycl_pow (g : GQ) {n : ℕ} {x : QB} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p g : ℤ_[p])).val :=
  by
    have (i : ℕ) : HasEnoughRootsOfUnity QB ((p : ℕ)^i) :=
      ⟨⟨_, primitive_zeta (pow_ne_zero i p.2.ne_zero)⟩, inferInstance⟩
    exact cyclotomicCharacter.spec p g x hx

def cycl₁ : GQ →* (ZMod p)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (cycl p)

lemma cycl₁_val (g : GQ) : (cycl₁ p g : ZMod p) = PadicInt.toZMod (cycl p g : ℤ_[p]) := by rfl

lemma continuous_gal {K L A : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [TopologicalSpace A] {f : A → Gal(L/K)}
    (h : ∀ (a : A) (x : L), ∀ᶠ b in 𝓝 a, f b x = f a x) : Continuous f := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let i (g : Gal(L/K)) : L → L := g
  have hi : IsEmbedding i :=
    ((continuous_pi fun x => (locally_eval K x).continuous).isClosedEmbedding
      DFunLike.coe_injective).isEmbedding
  exact hi.continuous_iff.mpr (continuous_pi fun x => ((IsLocallyConstant.iff_eventually_eq _).mpr
    (fun a => h a x)).continuous)

lemma continuous_loc : Continuous (loc p) := by
  apply continuous_gal
  intro g x
  filter_upwards [eventually_eval _ g (via p x)] with h hh
  exact (via p).injective (by rwa [via_loc, via_loc])

section reduction
variable {p : ℕ} [hp : Fact p.Prime]

lemma local_padic_image {R : Type*} [Ring R] (f : ℤ_[p] →+* R)
    (n : ℕ) (h : (p : R)^n = 0) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have : 0 < p := hp.out.pos
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (p : ℝ)^(-(n : ℤ)) by positivity)] with y hy
  rw [← sub_eq_zero, ← map_sub]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hy.le)
  rw [hz, map_mul, map_pow, map_natCast, h, zero_mul]

lemma continuous_toZMod : Continuous (PadicInt.toZMod (p := p)) :=
  (local_padic_image _ 1 (by simp)).continuous

lemma continuous_toZModPow (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) :=
  (local_padic_image _ n (by rw [← Nat.cast_pow]; simp)).continuous

end reduction

lemma continuous_cycl₁ : Continuous (cycl₁ p) :=
  (Units.continuous_map (f := PadicInt.toZMod.toMonoidHom) continuous_toZMod).comp (continuous_cycl p)

def cyclHat : GQ →* (∀ p : Nat.Primes, ℤ_[p]ˣ) where
  toFun g p := cycl p g
  map_one' := funext fun p => map_one (cycl p)
  map_mul' g h := funext fun p => map_mul (cycl p) g h

lemma cyclHat_apply (g : GQ) : cyclHat g p = cycl p g := by rfl

lemma continuous_cyclHat : Continuous cyclHat := continuous_pi continuous_cycl

section ram
variable (D : ℝ → Prop) (r : ℝ → ℝ) (hr : ∀ t, D t → 0 < r t)
include hr

private def shade : Subgroup (GLoc p) where
  carrier := {g | ∀ x : QL p, D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  one_mem' x h := by simpa using hr _ h
  mul_mem' := by
    intro g h hg hh x hx
    have hw := hg (h x) (by rwa [norm_gloc])
    rw [norm_gloc] at hw
    rw [AlgEquiv.mul_apply, ← sub_add_sub_cancel (g _) (h x) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hw (hh x hx))
  inv_mem' := by
    intro g hg x hx
    have hw := hg (g⁻¹ x) (by rwa [norm_gloc])
    rw [norm_sub_rev]
    simpa [norm_gloc] using hw

private lemma shade_normal : (shade p D r hr).Normal := by
  constructor
  intro g hg h x hx
  have hw := hg (h⁻¹ x) (by rwa [norm_gloc])
  rw [norm_gloc, ← norm_gloc h (_ - _)] at hw
  simpa using hw

private lemma shade_closed : IsClosed (shade p D r hr : Set (GLoc p)) := by
  change IsClosed {g : GLoc p | ∀ x, D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => ⟨locally_eval _ x {y | D ‖x‖ → ‖y - x‖ < r ‖x‖}ᶜ⟩

end ram

def inertia : Subgroup (GLoc p) := shade p (· ≤ 1) (fun _ => 1) (fun _ _ => one_pos)

lemma mem_inertia_iff {g : GLoc p} : g ∈ inertia p ↔ ∀ x, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  exact Iff.rfl

def wild : Subgroup (GLoc p) := shade p (0 < ·) id (fun _ h => h)

lemma mem_wild_iff {g : GLoc p} : g ∈ wild p ↔ ∀ x, x ≠ 0 → ‖g x - x‖ < ‖x‖ := by
  simpa only [norm_pos_iff] using
    (show g ∈ wild p ↔ ∀ x, 0 < ‖x‖ → ‖g x - x‖ < ‖x‖ from Iff.rfl)

instance : (inertia p).Normal := shade_normal ..

lemma isClosed_inertia : IsClosed (inertia p : Set (GLoc p)) := shade_closed ..

instance : CompactSpace (inertia p) := isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact

instance : (wild p).Normal := shade_normal ..

lemma isClosed_wild : IsClosed (wild p : Set (GLoc p)) := shade_closed ..

instance : CompactSpace (wild p) := isCompact_iff_compactSpace.mp (isClosed_wild p).isCompact

lemma wild_le_inertia : wild p ≤ inertia p := by
  intro g hg
  refine (mem_inertia_iff p).mpr fun x hx => ?_
  obtain rfl | h := eq_or_ne x 0
  · simp
  exact ((mem_wild_iff p).mp hg x h).trans_le hx

/-- Action on residue is arithmetic Frobenius. -/
def Froben (g : GLoc p) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → ‖g x - x ^ (p : ℕ)‖ < 1

/-- Choice properties, simultaneously for a Frobenius and a tame inertia generator. -/
structure PairSpec (f t : GLoc p) : Prop where
  froben : Froben p f
  mem : t ∈ inertia p
  period (x : QL p) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ (t ^ n) x = x
  root (n : ℕ) (hn : ¬(p : ℕ) ∣ n) (x : QL p) (hx : x ^ n = (p : ℕ)) :
    t x = via p (zeta n) * x
  comm : f * t = t ^ (p : ℕ) * f

private def pair : GLoc p × GLoc p :=
  Classical.epsilon fun z => PairSpec p z.1 z.2

def frob : GLoc p := (pair p).1

def tau : GLoc p := (pair p).2

lemma pair_spec_of_exists (h : ∃ f t, PairSpec p f t) : PairSpec p (frob p) (tau p) := by
  obtain ⟨f, t, ht⟩ := h
  exact Classical.epsilon_spec (show ∃ z : GLoc p × GLoc p, PairSpec p z.1 z.2 from ⟨(f,t), ht⟩)

/-- Exponent of tame action for inertia elements (zero outside inertia,
and at inadmissible levels). -/
def tame (n : ℕ) (g : GLoc p) : ZMod n := by
  classical
  exact if ¬(p : ℕ) ∣ n ∧ g ∈ inertia p then
    Classical.epsilon fun a : ZMod n =>
      ∀ x : QL p, x ^ n = (p : ℕ) → g x = via p (zeta n) ^ a.val * x
  else 0

/-- A Chebotarev interface: conjugates of Frobenii away from any finite set are dense. -/
class Chebot : Prop where
  often (g : GQ) (S : Set GQ) (h : S ∈ 𝓝 g) (n : ℕ) :
    ∃ p : Nat.Primes, n < (p : ℕ) ∧ ∃ τ : GQ, τ * loc p (frob p) * τ⁻¹ ∈ S


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Seal -/

/-! # Integers and residue -/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Function Filter Topology

variable (p : Nat.Primes)

private def ice : ValuationSubring (QL p) :=
  { carrier := {x | ‖x‖ ≤ 1}, zero_mem' := by simp, add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy),
    neg_mem' := by simp, one_mem' := by simp,
    mul_mem' := by
      intro x y hx hy
      rw [Set.mem_ofPred_eq, norm_mul]
      exact mul_le_one₀ hx (norm_nonneg _) hy,
    mem_or_inv_mem' := fun x => by
      change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      exact (le_total _ _).imp_right fun h => by rw [norm_inv]; exact inv_le_one_of_one_le₀ h }

/-- Integers in QL. -/
def OL : Type := ice p

instance : NormedCommRing (OL p) := inferInstanceAs (NormedCommRing (ice p).toSubring)
instance : IsDomain (OL p) := inferInstanceAs (IsDomain (ice p))
instance : ValuationRing (OL p) := inferInstanceAs (ValuationRing (ice p))
instance : Algebra (OL p) (QL p) := inferInstanceAs (Algebra (ice p) (QL p))
instance : IsFractionRing (OL p) (QL p) := inferInstanceAs (IsFractionRing (ice p) (QL p))
instance : Coe (OL p) (QL p) := ⟨algebraMap (OL p) (QL p)⟩

lemma norm_ratQL (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (QL p) x‖ = ‖x‖ := by
  rw [norm_algebraMap, norm_one, mul_one]

lemma norm_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], norm_ratQL]
  rfl

lemma bound_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ ≤ 1 := by
  rw [norm_intQL]
  apply PadicInt.norm_le_one

lemma norm_p : ‖((p : ℕ) : QL p)‖ = ((p : ℕ) : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL, Padic.norm_p]

lemma norm_p_lt_one : ‖((p : ℕ) : QL p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL]
  exact Padic.norm_p_lt_one

instance : NormSMulClass ℤ_[p] (QL p) :=
  ⟨fun _ _ => by rw [Algebra.smul_def, norm_mul, norm_intQL]⟩

instance : Algebra ℤ_[p] (OL p) :=
  ((algebraMap ℤ_[p] (QL p)).codRestrict (ice p).toSubring (bound_intQL p)).toAlgebra

instance : IsScalarTower ℤ_[p] (OL p) (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

namespace OL
variable {p}

def mk (x : QL p) (h : ‖x‖ ≤ 1) : OL p := ⟨x,h⟩

lemma coe_mk (x : QL p) (h : ‖x‖ ≤ 1) : (mk x h : QL p) = x := by rfl

lemma coe_injective : Function.Injective ((↑) : OL p → QL p) := Subtype.val_injective

lemma ext {x y : OL p} : (x : QL p) = y → x = y := fun h => coe_injective h

lemma norm_coe (x : OL p) : ‖(x : QL p)‖ = ‖x‖ := by rfl

lemma bound (x : OL p) : ‖(x : QL p)‖ ≤ 1 := x.2

lemma norm_le_one (x : OL p) : ‖x‖ ≤ 1 := x.2

lemma coe_int (x : ℤ_[p]) :
    (algebraMap _ (OL p) x : QL p) = algebraMap ℤ_[p] (QL p) x := by rfl

instance : CharZero (OL p) := by
  constructor
  intro m n h
  simpa using congrArg (algebraMap (OL p) (QL p)) h

instance : IsUltrametricDist (OL p) := inferInstanceAs (IsUltrametricDist (ice p))

instance : NormMulClass (OL p) :=
  ⟨fun x y => norm_mul (x : QL p) y⟩

instance : NormSMulClass ℤ_[p] (OL p) := ⟨fun a x => by
  rw [Algebra.smul_def, norm_mul, ← norm_coe (algebraMap _ _ a), coe_int, norm_intQL]⟩

instance : NormSMulClass (OL p) (QL p) :=
  ⟨fun a x => norm_mul (a : QL p) x⟩

lemma isometry_coe : Isometry ((↑) : OL p → QL p) :=
  AddMonoidHomClass.isometry_of_norm _ norm_coe

lemma dvd_iff {x y : OL p} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) t.norm_le_one
  intro h
  obtain rfl | hx := eq_or_ne x 0
  · simp_all
  have hx' : (x : QL p) ≠ 0 := (map_ne_zero_iff _ coe_injective).mpr hx
  refine ⟨mk ((y : QL p) / x) ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hx'), norm_coe, norm_coe]
    exact h
  · exact coe_injective (by rw [map_mul, coe_mk, mul_div_cancel₀ _ hx'])

instance : NormOneClass (OL p) := NormMulClass.toNormOneClass

lemma isUnit_iff {x : OL p} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, norm_one, x.norm_le_one.ge_iff_eq]

end OL

open IsLocalRing

/-- Residue field. -/
def kL : Type := ResidueField (OL p)

instance : Field (kL p) := inferInstanceAs (Field (ResidueField (OL p)))
instance : TopologicalSpace (kL p) := ⊥
instance : DiscreteTopology (kL p) := ⟨rfl⟩

instance : Algebra (OL p) (kL p) := (residue (OL p)).toAlgebra

abbrev red : OL p →+* kL p := algebraMap (OL p) (kL p)

lemma red_surjective : Surjective (red p) := residue_surjective

lemma red_zero_iff {x : OL p} : red p x = 0 ↔ ‖x‖ < 1 := by
  refine (residue_eq_zero_iff x).trans ?_
  change ¬IsUnit x ↔ _
  rw [OL.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.norm_le_one)).symm

lemma red_eq_iff {x y : OL p} : red p x = red p y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, red_zero_iff]

instance : CharP (kL p) p := by
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (red p), red_zero_iff, ← OL.norm_coe, map_natCast]
  exact norm_p_lt_one p

instance : Algebra (ZMod p) (kL p) := ZMod.algebra _ _

lemma locally_red : IsLocallyConstant (red p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rwa [red_eq_iff, ← dist_eq_norm]

lemma continuous_red : Continuous (red p) := (locally_red p).continuous

lemma red_int (x : ℤ_[p]) :
    red p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_red p).comp (continuous_algebraMap ..))
      (continuous_of_discreteTopology.comp continuous_toZMod)
  · simp

instance : ContinuousSMul (OL p) (kL p) := continuousSMul_of_algebraMap _ _ (continuous_red p)

/-- Reduction (zero on nonintegers). -/
def small (x : QL p) : kL p := if h : ‖x‖ ≤ 1 then red p (OL.mk x h) else 0

lemma small_coe (x : OL p) : small p x = red p x := by
  simp only [small, dite_eq_left x.bound]
  rfl

lemma small_of_bound {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = red p (OL.mk x hx) :=
  dite_eq_left hx

lemma small_out {x : QL p} (hx : ¬‖x‖ ≤ 1) : small p x = 0 := dite_eq_right hx

lemma small_zero_iff {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = 0 ↔ ‖x‖ < 1 := by
  rw [small_of_bound p hx, red_zero_iff]
  rfl

lemma small_ne_zero {x : QL p} : small p x ≠ 0 ↔ ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [Ne, small_zero_iff p hx, not_lt, hx.ge_iff_eq]
  · simp [small_out p hx, (lt_of_not_ge hx).ne']

lemma small_eq_iff {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p x = small p y ↔ ‖x - y‖ < 1 := by
  rw [small_of_bound p hx, small_of_bound p hy, red_eq_iff]
  rfl

lemma small_int (x : ℤ_[p]) :
    small p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  rw [← OL.coe_int, small_coe, red_int]

lemma small_zero : small p 0 = 0 := by simpa using small_int p 0
lemma small_one : small p 1 = 1 := by simpa using small_int p 1
lemma small_natCast (n : ℕ) : small p n = n := by simpa using small_int p n
lemma small_intCast (n : ℤ) : small p n = n := by simpa using small_int p n

lemma small_add {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x+y) = small p x + small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_add, small_coe, small_coe, small_coe, map_add]

lemma small_sub {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x-y) = small p x - small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_sub, small_coe, small_coe, small_coe, map_sub]

lemma small_mul {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x*y) = small p x * small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_mul, small_coe, small_coe, small_coe, map_mul]

lemma small_neg (x : QL p) : small p (-x) = -small p x := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa [small_zero] using small_sub p (by simp : ‖(0 : QL p)‖ ≤ 1) hx
  rw [small_out p (by simpa using hx), small_out p hx, neg_zero]

lemma small_pow (x : QL p) (n : ℕ) : small p (x^n) = small p x ^ n := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, ← map_pow, small_coe, small_coe, map_pow]
  obtain rfl | hn := eq_or_ne n 0
  · simp [small_one]
  have : 1 < ‖x^n‖ := by rw [norm_pow]; exact one_lt_pow₀ (lt_of_not_ge hx) hn
  rw [small_out p this.not_ge, small_out p hx, zero_pow hn]

lemma small_inv (x : QL p) : small p x⁻¹ = (small p x)⁻¹ := by
  by_cases hx : ‖x‖ = 1
  · apply eq_inv_of_mul_eq_one_left
    rw [← small_mul p (by simp [hx]) hx.le, inv_mul_cancel₀, small_one]
    intro h; simp [h] at hx
  have h (x : QL p) : ‖x‖ ≠ 1 → small p x = 0 := by simpa using (small_ne_zero p (x := x)).not.mpr
  rw [h _ hx, h _ (by simpa using hx), inv_zero]

lemma small_of_close {x y : QL p} (h : ‖x - y‖ < 1) : small p x = small p y := by
  have trans (x y : QL p) (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (x-y) y).trans (max_le h.le hy)
  by_cases hy : ‖y‖ ≤ 1
  · exact (small_eq_iff p (trans x y h hy) hy).mpr h
  rw [small_out p (mt (trans y x (by rwa [norm_sub_rev])) hy), small_out p hy]

lemma locally_small : IsLocallyConstant (small p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact small_of_close p (by rwa [← dist_eq_norm])

instance : IsLocalHom (red p) :=
  inferInstanceAs (IsLocalHom (residue (OL p)))

lemma OL.norm_int (x : ℤ_[p]) : ‖algebraMap _ (OL p) x‖ = ‖x‖ := norm_intQL p x

instance : IsLocalHom (algebraMap ℤ_[p] (OL p)) where
  map_nonunit x := by rw [OL.isUnit_iff, OL.norm_int, PadicInt.isUnit_iff]; exact id

open Polynomial

instance : IsIntegrallyClosed (OL p) := inferInstanceAs (IsIntegrallyClosed (ice p))

lemma integral_iff (x : QL p) : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have : IsIntegral (OL p) x := h.tower_top
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact y.bound
  intro hx
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have h := (spectralValue_le_one_iff hm).mp (show spectralNorm ℚ_[p] (QL p) x ≤ 1 by
    rwa [← NormedAlgebra.norm_eq_spectralNorm])
  have hl : minpoly ℚ_[p] x ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, he, _, hf⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨f, hf, ?_⟩
  change aeval x f = 0
  rw [← aeval_map_algebraMap ℚ_[p], he, minpoly.aeval]

instance : Algebra.IsIntegral ℤ_[p] (OL p) :=
  ⟨fun x => (isIntegral_algebraMap_iff).mp ((integral_iff p _).mpr x.bound)⟩

instance : IsAlgClosed (kL p) := by
  refine IsAlgClosed.of_exists_root _ ?_
  intro f hf hir
  have hl : f ∈ lifts (red p) := (lifts_iff_coeff_lifts _).mpr fun _ => red_surjective p _
  obtain ⟨g, he, hd, hg⟩ := lifts_and_degree_eq_and_monic hl hf
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (k := QL p) OL.coe_injective g
    (by rw [hd]; exact hir.degree_pos.ne')
  have hint : IsIntegral (OL p) x := ⟨g, hg, hx⟩
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hx0 : g.eval x = 0 := by simpa using hx
  exact ⟨red p x, by rw [← he, eval_map, eval₂_at_apply, hx0, map_zero]⟩

instance : IsAlgClosure (ZMod p) (kL p) := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact (IsIntegral.map_of_comp_eq PadicInt.toZMod (red p)
    (RingHom.ext fun x => (red_int p x).symm)
    (Algebra.IsIntegral.isIntegral x)).isAlgebraic


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Axis -/

/-! # Cyclotomic actions -/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Function Filter Topology

variable (p : Nat.Primes)

section exponent
variable {M : Type*} [Monoid M] {x : M} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma root_nat (hx : x ^ n = 1) (i : ℕ) : x ^ (i : ZMod n).val = x ^ i := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod i hx]

lemma root_add (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a+b).val = x ^ a.val * x ^ b.val := by
  simpa using (root_nat hx (a.val+b.val)).trans (pow_add ..)

lemma root_mul (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a*b).val = (x ^ a.val) ^ b.val := by
  simpa using (root_nat hx (a.val*b.val)).trans (pow_mul ..)

omit [NeZero n] in
lemma root_cast (hx : x ^ n = 1) {m : ℕ} [NeZero m] (d : n ∣ m) (b : ZMod m) :
    x ^ (ZMod.castHom d (ZMod n) b).val = x ^ b.val := by
  convert root_nat hx b.val using 3
  simp

end exponent

lemma root_injective {M : Type*} [CommMonoid M] {x : M} {n : ℕ} [NeZero n]
    (hx : IsPrimitiveRoot x n) : Injective (fun a : ZMod n => x ^ a.val) :=
  fun _ _ h => ZMod.val_injective n (hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma root_neg {M : Type*} [GroupWithZero M] {x : M} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← root_add hx]; simp)

lemma root_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) : x ^ (1 : ZMod n).val = x := by simpa using root_nat hx 1

lemma zeta_conj (n : ℕ) : conjInf (zeta n) = (zeta n)⁻¹ := by
  apply arch.injective
  rw [arch_conjInf, map_inv₀, arch_zeta, ← Complex.exp_neg, ← Complex.exp_conj]
  simp [neg_div, map_ofNat]

lemma cycl_ext (g : GQ) (c : ℤ_[p])
    (h : ∀ n : ℕ, g (zeta ((p : ℕ)^n)) = zeta ((p : ℕ)^n) ^ (PadicInt.toZModPow n c).val) :
    (cycl p g : ℤ_[p]) = c := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have hz := primitive_zeta (pow_ne_zero n p.2.ne_zero)
  exact root_injective hz ((cycl_pow p g hz.pow_eq_one).symm.trans (h n))

lemma cycl_conjInf : cycl p conjInf = -1 := by
  refine Units.ext (cycl_ext p _ (-1) fun n => ?_)
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  rw [zeta_conj, map_neg, map_one, root_neg hz, root_one hz]

lemma cycl₁_conjInf : cycl₁ p conjInf = -1 := by
  ext
  rw [cycl₁_val, cycl_conjInf]
  simp

lemma cast_toZModPow_one (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self _ (by decide : (1:ℕ) ≠ 0)) (ZMod p) (PadicInt.toZModPow 1 x) =
      PadicInt.toZMod x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_of_discreteTopology).comp (continuous_toZModPow _)) continuous_toZMod) ?_
  intro n
  simp

lemma cycl₁_pow (g : GQ) {x : QB} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p g : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow p g (by simpa using hx)

lemma via_primitive (q : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (via q (zeta n)) n :=
  (primitive_zeta hn).map_of_injective (via q).injective

lemma via_contains {n : ℕ} (hn : n ≠ 0) (x : QL p) (hx : x ^ n = 1) :
    ∃ y, via p y = x := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, _, hi⟩ := (via_primitive p hn).eq_pow_of_pow_eq_one hx
  exact ⟨zeta n ^ i, by rw [map_pow, hi]⟩

lemma cycl_pow_loc (q : Nat.Primes) (g : GLoc q) {n : ℕ} {x : QL q} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p (loc q g) : ℤ_[p])).val := by
  obtain ⟨x, rfl⟩ := via_contains q (pow_ne_zero n p.2.ne_zero) x hx
  rw [← via_loc, ← map_pow]
  exact congrArg _ (cycl_pow p _ ((via q).injective (by rw [map_pow, hx, map_one])))

lemma cycl₁_pow_loc (q : Nat.Primes) (g : GLoc q) {x : QL q} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p (loc q g) : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow_loc p q g (by simpa using hx)


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Air -/

/-! # Residue action and unramified quotient -/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Function Filter Topology

variable (p : Nat.Primes)

instance : IsGalois (ZMod p) (kL p) := ⟨⟩

/-- Restriction of a ring map to integral codomain. -/
def OL.restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) : R →+* OL p where
  toFun x := OL.mk (f x) (hf x)
  map_zero' := OL.coe_injective (by simp [OL.coe_mk])
  map_one' := OL.coe_injective (by simp [OL.coe_mk])
  map_add' x y := OL.coe_injective (by simp [OL.coe_mk])
  map_mul' x y := OL.coe_injective (by simp [OL.coe_mk])

lemma OL.coe_restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) (x : R) :
    (OL.restrict p f hf x : QL p) = f x := OL.coe_mk _ _

def OL.act (g : GLoc p) : OL p →+* OL p :=
  restrict p (g.toAlgHom.toRingHom.comp (algebraMap _ _))
    (fun x => by change ‖g _‖ ≤ 1; rw [norm_gloc]; exact x.bound)

lemma OL.coe_act (g : GLoc p) (x : OL p) : (OL.act p g x : QL p) = g x := OL.coe_mk _ _

private def gust (g : GLoc p) : kL p →+* kL p :=
  (red p).liftOfSurjective (red_surjective p) ⟨(red p).comp (OL.act p g), by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, red_zero_iff, ← OL.norm_coe, OL.coe_act,
      norm_gloc, OL.norm_coe, ← red_zero_iff]
    exact hx⟩

private lemma gust_red (g : GLoc p) (x : OL p) :
    gust p g (red p x) = red p (OL.act p g x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma small_surjective : Surjective (small p) := by
  intro x
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact ⟨x, small_coe p x⟩

private lemma gust_small (g : GLoc p) (x : QL p) :
    gust p g (small p x) = small p (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, small_coe, gust_red, ← OL.coe_act, small_coe]
  rw [small_out p hx, small_out p (by rwa [norm_gloc]), map_zero]

private def galOf (e : kL p ≃+* kL p) : Gal(kL p/ZMod p) :=
  { e with
    commutes' := fun a => by
      change e _ = _
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast] }

def air : GLoc p →* Gal(kL p/ZMod p) where
  toFun g := galOf p
    { gust p g with
      invFun := gust p g⁻¹
      left_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small]
      right_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small] }
  map_one' := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    exact gust_small _ _ _
  map_mul' g h := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    change gust _ _ _ = gust _ _ (gust _ _ _)
    simp [gust_small]

lemma air_red (g : GLoc p) (x : OL p) :
    air p g (red p x) = red p (OL.act p g x) := gust_red p g x

lemma air_small (g : GLoc p) (x : QL p) :
    air p g (small p x) = small p (g x) := gust_small p g x

lemma continuous_air : Continuous (air p) := by
  apply continuous_gal
  intro g x
  obtain ⟨x, rfl⟩ := small_surjective p x
  filter_upwards [eventually_eval _ g x] with h hh
  rw [air_small, air_small, hh]

def drift : Gal(kL p/ZMod p) := galOf p (frobeniusEquiv _ p)

lemma drift_apply (x : kL p) : drift p x = x ^ (p : ℕ) := by rfl

lemma air_eq_one {g : GLoc p} : air p g = 1 ↔ g ∈ inertia p := by
  rw [mem_inertia_iff]
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1) hx).mp
    rw [← air_small, h]; rfl
  · intro h
    ext x
    obtain ⟨x, rfl⟩ := red_surjective p x
    rw [air_red, AlgEquiv.one_apply, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act]
    exact h _ x.bound

lemma inertia_ker : inertia p = (air p).ker := Subgroup.ext fun _ => (air_eq_one p).symm

lemma air_eq_drift {g : GLoc p} : air p g = drift p ↔ Froben p g := by
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx : ‖x ^ (p : ℕ)‖ ≤ 1)).mp
    rw [← air_small, h, drift_apply, small_pow]
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := red_surjective p x
    rw [air_red, drift_apply, ← map_pow, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act, map_pow]
    exact h _ x.bound

lemma small_inertia {g : GLoc p} (hg : g ∈ inertia p) (x : QL p) :
    small p (g x) = small p x := by
  rw [← air_small, (air_eq_one p).mpr hg]; rfl

lemma Froben.small_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (x : QL p) :
    small p (f x) = small p x ^ (p : ℕ) := by
  rw [← air_small, (air_eq_drift p).mpr hf, drift_apply]

section roots
variable {n : ℕ}

lemma norm_of_root (hn : n ≠ 0) {x : QL p} (hx : x ^ n = 1) : ‖x‖ = 1 :=
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp (by rw [← norm_pow, hx, norm_one, one_pow])

lemma root_small_one {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = 1) : x = 1 := by
  let a := OL.mk x ((small_ne_zero p).mp (h ▸ one_ne_zero)).le
  have ha : red p a = 1 := by rw [← small_coe, OL.coe_mk, h]
  have hm : a ^ n = 1 := OL.coe_injective (by rw [map_pow, map_one]; simpa [a, OL.coe_mk] using hx)
  have he := geom_sum_mul a n
  rw [hm, sub_self] at he
  rcases mul_eq_zero.mp he with h0 | h1
  · have hh : (n : kL p) = 0 := by simpa [ha] using congrArg (red p) h0
    exact (hn ((CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hh)).elim
  · simpa [a, OL.coe_mk] using congrArg (algebraMap (OL p) (QL p)) (sub_eq_zero.mp h1)

lemma eq_root {x y : QL p} (hx : x ^ n = 1) (hy : y ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = small p y) : x = y := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have uy := norm_of_root p hn' hy
  have y0 : y ≠ 0 := by intro e; simp [e] at uy
  rw [← div_eq_one_iff_eq y0, div_eq_mul_inv]
  refine root_small_one p (by rw [mul_pow, hx, inv_pow, hy]; simp) hn ?_
  rw [small_mul p (norm_of_root p hn' hx).le (by simp [uy]), small_inv, h,
    mul_inv_cancel₀ ((small_ne_zero p).mpr uy)]

lemma primitive_small {x : QL p} (hx : IsPrimitiveRoot x n) (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p x) n where
  pow_eq_one := by rw [← small_pow, hx.pow_eq_one, small_one]
  dvd_of_pow_eq_one i hi := hx.dvd_of_pow_eq_one i (root_small_one p
    (by rw [pow_right_comm, hx.pow_eq_one, one_pow]) hn (by rwa [small_pow]))

lemma inertia_root {g : GLoc p} (hg : g ∈ inertia p) {x : QL p}
    (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : g x = x :=
  eq_root p (by rw [← map_pow,hx,map_one]) hx hn (small_inertia p hg x)

lemma Froben.root_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f)
    {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : f x = x ^ (p : ℕ) :=
  eq_root p (by rw [← map_pow,hx,map_one])
    (by rw [pow_right_comm,hx,one_pow]) hn (by rw [hf.small_action,small_pow])

lemma lift_root {a : kL p} (ha : a ^ n = 1) (hn : ¬(p : ℕ) ∣ n) :
    ∃ x, small p x = a ∧ x ^ n = 1 := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  have hz := via_primitive p (NeZero.ne n)
  obtain ⟨i,_,rfl⟩ := (primitive_small p hz hn).eq_pow_of_pow_eq_one ha
  exact ⟨via p (zeta n) ^ i, small_pow .., by rw [pow_right_comm,hz.pow_eq_one,one_pow]⟩

end roots

section gal
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

lemma finite_gal_range (x : L) : (Set.range fun g : Gal(L/K) => g x).Finite := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  exact (isCompact_range (locally_eval K x).continuous).finite_of_discrete

lemma gal_period (g : Gal(L/K)) (x : L) : ∃ d : ℕ, 0 < d ∧ (g ^ d) x = x := by
  have := (finite_gal_range K x).to_subtype
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => Set.rangeFactorization (fun g : Gal(L/K) => g x) (g^i))
  replace e : (g ^ a) x = (g ^ b) x := congrArg Subtype.val e
  wlog h : a < b generalizing a b
  · exact this b a (Ne.symm ne) e.symm (by omega)
  refine ⟨b-a, by omega, (g ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le h.le, e]

lemma whole_of_fixed (H : Subgroup Gal(L/K)) (hc : IsClosed (H : Set Gal(L/K)))
    (h : ∀ x : L, (∀ g ∈ H, g x = x) → ∃ k, algebraMap K L k = x) : H = ⊤ := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H,hc⟩ : ClosedSubgroup Gal(L/K))
  change (IntermediateField.fixedField H).fixingSubgroup = H at e
  have hf : IntermediateField.fixedField H = ⊥ :=
    bot_unique fun x hx => IntermediateField.mem_bot.mpr (h x ((IntermediateField.mem_fixedField_iff _ _).mp hx))
  rw [hf, IntermediateField.fixingSubgroup_bot] at e
  exact e.symm

end gal

lemma drift_pow (n : ℕ) (x : kL p) : (drift p ^ n) x = x ^ (p : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, drift_apply, pow_succ (p : ℕ), pow_mul]

lemma tame_degree {d : ℕ} (hd : 0 < d) : ¬(p : ℕ) ∣ (p : ℕ)^d - 1 := by
  intro h
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  have := Nat.dvd_sub (dvd_pow_self _ hd.ne') h
  rw [Nat.sub_sub_self hpos.le] at this
  exact p.2.not_dvd_one this

lemma residue_torsion {a : kL p} (ha : a ≠ 0) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ a ^ n = 1 := by
  obtain ⟨d,hd,e⟩ := gal_period _ (drift p) a
  rw [drift_pow] at e
  refine ⟨_, tame_degree p hd, mul_right_cancel₀ ha ?_⟩
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  rw [← pow_succ, Nat.sub_add_cancel hpos.le, e, one_mul]

lemma gloc_fixed {x : QL p} (h : ∀ g : GLoc p, g x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)

lemma gloc_fixed_int {x : QL p} (h : ∀ g : GLoc p, g x = x) (hx : ‖x‖ ≤ 1) :
    ∃ y, algebraMap ℤ_[p] (QL p) y = x := by
  obtain ⟨y,rfl⟩ := gloc_fixed p h
  rw [norm_ratQL] at hx
  exact ⟨⟨y,hx⟩, IsScalarTower.algebraMap_apply _ ℚ_[p] _ _⟩

lemma surjective_air : Surjective (air p) := by
  rw [← MonoidHom.range_eq_top]
  refine whole_of_fixed _ _ (isCompact_range (continuous_air p)).isClosed ?_
  intro a h
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, map_zero _⟩
  obtain ⟨n,hn,he⟩ := residue_torsion p ha
  obtain ⟨x,rfl,hx⟩ := lift_root p he hn
  have hx' : ‖x‖ = 1 := (small_ne_zero p).mp ha
  obtain ⟨y,rfl⟩ := gloc_fixed_int p (fun g => eq_root p (by rw [← map_pow,hx,map_one]) hx hn
    (by rw [← air_small]; exact h _ ⟨g,rfl⟩)) hx'.le
  exact ⟨_, (small_int p y).symm⟩

lemma exists_froben : ∃ f, Froben p f := by
  obtain ⟨f,h⟩ := surjective_air p (drift p)
  exact ⟨f, (air_eq_drift p).mp h⟩

lemma drift_generates (H : Subgroup Gal(kL p/ZMod p))
    (hc : IsClosed (H : Set Gal(kL p/ZMod p))) (hf : drift p ∈ H) : H = ⊤ := by
  refine whole_of_fixed _ _ hc ?_
  intro a h
  have ha : a ∈ (⊥ : Subfield (kL p)) :=
    (Subfield.mem_bot_iff_pow_eq_self _ p).mpr ((drift_apply p _).symm.trans (h _ hf))
  exact (show (⊥ : Subfield (kL p)) ≤ (algebraMap (ZMod p) (kL p)).fieldRange from bot_le) ha

theorem Froben.generates {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (H : Subgroup (GLoc p))
    (hc : IsClosed (H : Set (GLoc p))) (hi : inertia p ≤ H) (h : f ∈ H) : H = ⊤ := by
  have hall := drift_generates p (H.map (air p)) (hc.isCompact.image (continuous_air p)).isClosed
    ⟨f,h,(air_eq_drift p).mpr hf⟩
  apply top_unique
  intro g _
  obtain ⟨v,hv,e⟩ := show air p g ∈ H.map (air p) by rw [hall]; trivial
  have hgv : g*v⁻¹ ∈ inertia p := (air_eq_one p).mp (by rw [map_mul, map_inv,e,mul_inv_cancel])
  simpa using H.mul_mem (hi hgv) hv

lemma Froben.fixed {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) {x : QL p}
    (hi : ∀ g ∈ inertia p, g x = x) (h : f x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x := by
  have he := hf.generates (MulAction.stabilizer (GLoc p) x)
    (isClosed_eq (locally_eval _ x).continuous continuous_const) (fun g hg => hi g hg) h
  exact gloc_fixed p fun g => show g ∈ MulAction.stabilizer (GLoc p) x by rw [he]; trivial


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Chill -/

/-! # Norms in unramified extensions

If inertia fixes x and f^d fixes x, resolve over the d-th unramified field
using the traces of x times powers of roots of unity. Fourier inversion
using a primitive (p^d-1)-st root. An exact norm witness over ℚp drops out.
Here f is any arithmetic Frobenius. -/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Function Filter Topology

variable (p : Nat.Primes)

variable {p}
open IsUltrametricDist

def chill (f : GLoc p) (d : ℕ) (x : QL p) : QL p :=
  ∑ i ∈ Finset.range d, (f ^ i) x

lemma norm_chill (f : GLoc p) (d : ℕ) (x : QL p) : ‖chill f d x‖ ≤ ‖x‖ := by
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (norm_gloc _ x).le

variable {f : GLoc p} {d : ℕ} {x : QL p}

lemma inertia_fixed_map (h : ∀ g ∈ inertia p, g x = x) (k : GLoc p) :
    ∀ g ∈ inertia p, g (k x) = k x := by
  intro g hg
  simpa using congrArg k (h _ (Subgroup.Normal.conj_mem' inferInstance g hg k))

lemma Froben.chill_mem (hf : Froben p f) (hi : ∀ g ∈ inertia p, g x = x) (h : (f ^ d) x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = chill f d x := by
  apply hf.fixed
  · intro g hg
    rw [chill, map_sum]
    exact Finset.sum_congr rfl fun _ _ => inertia_fixed_map hi _ g hg
  rw [chill, map_sum]
  simpa only [pow_zero, AlgEquiv.one_apply, add_left_inj, AlgEquiv.mul_apply, Finset.sum_range_succ, h, pow_succ'] using
    (Finset.sum_range_succ' (fun i : ℕ => (f ^ i) x) d).symm

/-- Fourier inversion, avoiding any division by d. -/
lemma chill_resolve (hd : 0 < d) {n : ℕ} {z : QL p}
    (hz : z ^ n = 1) (hz' : z ≠ 0)
    (hm : ∀ i < d, i ≠ 0 → (f ^ i) z ≠ z) (x : QL p) :
    ∑ j ∈ Finset.range n, chill f d (x * z ^ j) * z⁻¹ ^ j = x * n := by
  simp only [chill, Finset.sum_mul, map_mul, map_pow, mul_assoc, ← mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp [hz']
  · intro i hi hi'
    have he : (f ^ i) z * z⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq hz']; exact hm _ (Finset.mem_range.mp hi) hi'
    rw [geom_sum_eq he, mul_pow, ← map_pow, inv_pow, hz, map_one, inv_one, one_mul,
      sub_self, zero_div, mul_zero]

lemma Froben.root_iter (hf : Froben p f) {n : ℕ} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) (i : ℕ) :
    (f ^ i) x = x ^ (p : ℕ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hf.root_action hx hn, map_pow, ih,
      pow_succ, pow_mul]

lemma Froben.cycle (hf : Froben p f) (hd : 0 < d) (hx : IsPrimitiveRoot x ((p : ℕ)^d - 1)) :
    (f ^ d) x = x ∧ ∀ i < d, i ≠ 0 → (f ^ i) x ≠ x := by
  have hgt (i : ℕ) (hi : i ≠ 0) : 1 < (p : ℕ)^i := one_lt_pow₀ p.2.one_lt hi
  constructor
  · rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)]
    nth_rw 1 [← Nat.sub_add_cancel (hgt d hd.ne').le]
    rw [pow_succ, hx.pow_eq_one, one_mul]
  intro i hi hi' h
  rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)] at h
  have h₁ := pow_lt_pow_right₀ p.2.one_lt hi
  have h₂ := hgt i hi'
  exact (by omega : ¬ (p : ℕ)^d - 1 ≤ (p : ℕ)^i - 1)
    (Nat.le_of_dvd (by omega) (hx.dvd_of_pow_eq_one _ (by
      apply mul_right_cancel₀ (hx.ne_zero (by omega))
      rw [← pow_succ, Nat.sub_add_cancel h₂.le, h, one_mul])))

lemma norm_nat_unit (p : Nat.Primes) {n : ℕ} (hn : ¬(p : ℕ) ∣ n) : ‖(n : QL p)‖ = 1 := by
  rw [← small_ne_zero, small_natCast]
  exact mt (CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hn

lemma unram_norm (h : ∀ g ∈ inertia p, g x = x) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖ := by
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨d,hd,e⟩ := gal_period _ f x
  let n := (p : ℕ)^d - 1
  have ht : ¬(p : ℕ) ∣ n := tame_degree p hd
  have hn : n ≠ 0 := mt (fun e => e.symm ▸ dvd_zero _) ht
  let z := via p (zeta n)
  have hz : IsPrimitiveRoot z n := via_primitive p hn
  obtain ⟨hp,hm⟩ := hf.cycle hd hz
  have hz1 := norm_of_root p hn hz.pow_eq_one
  obtain ⟨j,_,hj⟩ := exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hn) (fun j => chill f d (x * z^j) * z⁻¹^j)
  rw [chill_resolve hd hz.pow_eq_one (hz.ne_zero hn) hm, norm_mul, norm_nat_unit p ht, mul_one,
    norm_mul, norm_pow, norm_inv, hz1, inv_one, one_pow, mul_one] at hj

  have hi : ∀ g ∈ inertia p, g (x*z^j) = x*z^j := by
    intro g hg
    rw [map_mul, map_pow, h g hg, inertia_root p hg hz.pow_eq_one ht]
  obtain ⟨y,hy⟩ := hf.chill_mem hi (d := d) (by rw [map_mul, map_pow, e, hp])
  refine ⟨y, ?_⟩
  rw [← norm_ratQL p, hy]
  exact le_antisymm hj ((norm_chill ..).trans (by simp [hz1]))

lemma norm_p_pos (p : Nat.Primes) : 0 < ‖((p : ℕ) : QL p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma unram_zpow (hx : x ≠ 0) (h : ∀ g ∈ inertia p, g x = x) :
    ∃ n : ℤ, ‖x‖ = ‖((p : ℕ) : QL p)‖ ^ n := by
  obtain ⟨y,hy⟩ := unram_norm h
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy ▸ norm_pos_iff.mpr hx)
  exact ⟨y.valuation, by rw [hy, Padic.norm_eq_zpow_neg_valuation hy0, zpow_neg, norm_p, inv_zpow]⟩

lemma unram_bound (h : ∀ g ∈ inertia p, g x = x) (hx : ‖x‖ < 1) :
    ‖x‖ ≤ ‖((p : ℕ) : QL p)‖ := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨n,hn⟩ := unram_zpow h0 h
  have ha := zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)
  have : 0 < n := by
    by_contra! hn'
    apply hx.not_ge
    simpa [hn] using ha.antitone hn'
  simpa [hn] using ha.antitone (show 1 ≤ n by omega)

lemma finite_orbit (H : Subgroup (GLoc p)) (x : QL p) :
    (Set.range fun g : H => (g : GLoc p) x).Finite :=
  (finite_gal_range ℚ_[p] x).subset (Set.range_subset_iff.mpr fun _ => ⟨_,rfl⟩)

lemma unram_orbit_norm (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ ^ (Set.range fun g : inertia p => (g : GLoc p) x).ncard = ‖((p : ℕ) : QL p)‖ ^ n := by
  classical
  let hs := finite_orbit (inertia p) x
  let s := hs.toFinset
  let y := ∏ z ∈ s, z
  have normz (z) (hz : z ∈ s) : ‖z‖ = ‖x‖ := by
    obtain ⟨g,rfl⟩ := hs.mem_toFinset.mp hz
    exact norm_gloc _ _
  have hy : ‖y‖ = ‖x‖ ^ s.card := by
    rw [show y = ∏ z ∈ s, z from rfl, norm_prod, Finset.prod_congr rfl normz, Finset.prod_const]
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact pow_pos (norm_pos_iff.mpr hx) _)

  rw [Set.ncard_eq_toFinset_card _ hs, ← hy]
  apply unram_zpow hy0
  intro g hg
  dsimp [y]
  rw [map_prod]
  refine Finset.prod_bijective g g.bijective (fun z => ?_) (fun _ _ => rfl)
  rw [hs.mem_toFinset, hs.mem_toFinset]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨g*a,Subgroup.mul_mem _ hg a.2⟩,rfl⟩
  rintro ⟨a,ha⟩
  change (a : GLoc p) x = g z at ha
  exact ⟨⟨g⁻¹*a,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) a.2⟩,
    show g⁻¹ ((a : GLoc p) x) = z by rw [ha]; simp⟩

lemma norm_rational (hx : x ≠ 0) :
    ∃ (d : ℕ) (m : ℤ), 0 < d ∧ ‖x‖^d = ‖((p : ℕ) : QL p)‖^m := by
  obtain ⟨m,hm⟩ := unram_orbit_norm hx
  exact ⟨_,m,(Set.range_nonempty _).ncard_pos (finite_orbit _ _),hm⟩

lemma orbit_lower {d : ℕ} (hx : ‖x‖^d = ‖((p : ℕ) : QL p)‖) :
    d ≤ (Set.range fun g : inertia p => (g : GLoc p) x).ncard := by
  obtain rfl | hd := eq_or_ne d 0
  · exact Nat.zero_le _
  have h0 : x ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_pow hd] at hx
    exact (norm_p_pos p).ne hx
  obtain ⟨m,hm⟩ := unram_orbit_norm h0

  let c := (Set.range fun g : inertia p => (g : GLoc p) x).ncard
  have hc : (c : ℤ) = m * d := by
    apply (zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective
    dsimp only
    rw [zpow_mul, zpow_natCast, zpow_natCast, ← hm, pow_right_comm, hx]
  apply Nat.le_of_dvd ((Set.range_nonempty _).ncard_pos (finite_orbit _ _))
  exact_mod_cast show (d : ℤ) ∣ c from hc ▸ dvd_mul_left _ _


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North

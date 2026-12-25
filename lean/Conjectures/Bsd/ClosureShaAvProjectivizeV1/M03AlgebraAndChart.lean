import Mathlib.RingTheory.Polynomial.RationalRoot
import Conjectures.Bsd.ClosureShaAvProjectivizeV1.M01ChartAndSpec
import Conjectures.Bsd.ClosureShaAvProjectivizeV1.M02PvHelpers
import Mathlib.Data.Finite.Sigma
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Data.Finsupp.Lex
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.IsField
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section

open MvPolynomial hiding X
namespace Conjectures.Bsd.ShaAvProjectivizeV1
open scoped Conjectures.Bsd.ShaAvProjectivizeV1.SAV

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Box.lean -/

/-!
# Finite coefficient boxes

Each nonzero polynomial vector admits a primitive representative of its line.
Using only the monomials in that representative as our box of coefficients,
the line condition forces uniqueness up to scalar (in the base field).
-/

section


namespace SAV.Projectivize


variable {J σ R K : Type*} [CommRing R] [Field K]

/-- Cross multiplication. -/
def Cross (u v : J → R) : Prop := ∀ i j, u i * v j = u j * v i

namespace Cross

variable {u v w : J → R}

lemma symm (h : Cross u v) : Cross v u :=
  fun i j => by rw [mul_comm, h j i, mul_comm]

lemma of_mul (r : R) (e : ∀ i, v i = u i * r) : Cross u v :=
  fun i j => by rw [e i, e j, mul_left_comm]

lemma trans [IsDomain R] (h : Cross u v) (g : Cross v w) (hv : v ≠ 0) : Cross u w := by
  obtain ⟨k, hk : v _ ≠ 0⟩ := Function.ne_iff.mp hv
  intro i j
  apply mul_left_cancel₀ hk
  calc
    v k * (u i * w j)
        = u i * (v j * w k) := by rw [mul_left_comm, g]
    _ = u j * (v i * w k) := by rw [← mul_assoc, h, mul_assoc]
    _ = v k * (u j * w i) := by rw [g, mul_left_comm]

lemma scale {u v : J → K} (h : Cross u v) (hu : u ≠ 0) :
    ∃ r, ∀ i, v i = u i * r := by
  obtain ⟨k, hk : u _ ≠ 0⟩ := Function.ne_iff.mp hu
  refine ⟨v k / u k, fun i => ?_⟩
  rw [← mul_div_assoc, eq_div_iff hk, mul_comm, h]

end Cross

/-- A primitive vector on a line. -/
structure Primitive (p : J → R) : Prop where
  ne : p ≠ 0
  factor (q : J → R) : Cross p q → ∃ h : R, ∀ j, q j = p j * h

private lemma primitive_gcd [Fintype J] [IsDomain R] [UniqueFactorizationMonoid R]
    (r : J → R) (hr : r ≠ 0) : ∃ p, Cross p r ∧ Primitive p := by
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨j, hj : r _ ≠ 0⟩ := Function.ne_iff.mp hr
  obtain ⟨p, he, hp⟩ := Finset.extract_gcd r ⟨j, Finset.mem_univ j⟩
  simp only [Finset.mem_univ, forall_true_left] at he
  rw [he] at hj
  have hpj := right_ne_zero_of_mul hj
  refine ⟨p, .of_mul _ (fun i => (he i).trans (mul_comm ..)),
    Function.ne_iff.mpr ⟨j, hpj⟩, fun q h => ?_⟩
  have hd : p j ∣ Finset.univ.gcd fun i => p i * q j :=
    Finset.dvd_gcd fun i _ => by rw [h]; exact dvd_mul_right ..
  replace hd := hd.trans (Finset.univ.gcd_mul_right' p (q j)).dvd
  rw [hp, one_mul] at hd
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, fun i => mul_left_cancel₀ hpj ?_⟩
  rw [h, ha, mul_left_comm]

lemma exists_poly_primitive [Finite J] (r : J → MvPolynomial σ K) (hr : r ≠ 0) :
    ∃ p, Cross p r ∧ Primitive p := by
  cases nonempty_fintype J
  exact primitive_gcd r hr

lemma Primitive.unique_up_to_const {p q : J → MvPolynomial σ K}
    (hp : Primitive p) (h : Cross p q)
    (hs : ∀ j, (q j).support ⊆ (p j).support) :
    ∃ a, ∀ j, q j = C a * p j := by
  obtain ⟨f, e⟩ := hp.factor q h
  have hdeg : f.totalDegree = 0 := by
    rcases eq_or_ne f 0 with rfl | hn
    · simp
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp.ne
    have hle := totalDegree_le_of_support_subset (hs j)
    rw [e, totalDegree_mul_of_isDomain hj hn] at hle
    omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hdeg] at e
  exact ⟨_, fun j => (e j).trans (mul_comm ..)⟩

/-- A finite box of coefficients (when J is finite). -/
structure Box (J σ : Type*) where
  terms : J → Finset (σ →₀ ℕ)

namespace Box

variable (t : Box J σ)

abbrev Index := (j : J) × ↥(t.terms j)

/-- Assemble a polynomial tuple from coefficients. -/
def form (v : t.Index → R) (j : J) : MvPolynomial σ R :=
  ∑ n ∈ (t.terms j).attach, monomial n.val (v ⟨j, n⟩)

lemma coeff_form_mem (v : t.Index → R) {j n} (hn : n ∈ t.terms j) :
    (t.form v j).coeff n = v ⟨j, n, hn⟩ := by
  classical
  rw [form, coeff_sum, Finset.sum_eq_single_of_mem ⟨n, hn⟩ (Finset.mem_attach ..)]
  · rw [coeff_monomial, if_pos rfl]
  · intro m _ hm
    rw [coeff_monomial, if_neg (fun e => hm (Subtype.ext e))]

lemma coeff_form_notMem (v : t.Index → R) {j n} (hn : n ∉ t.terms j) :
    (t.form v j).coeff n = 0 := by
  classical
  rw [form, coeff_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_monomial, if_neg (fun (e : m.val = n) => hn (e ▸ m.2))]

lemma support_form (v : t.Index → R) (j) : (t.form v j).support ⊆ t.terms j :=
  fun _ hn => by_contra fun h => mem_support_iff.mp hn (t.coeff_form_notMem v h)

lemma form_map {S : Type*} [CommRing S] (f : R →+* S) (v : t.Index → R) (j) :
    t.form (f ∘ v) j = map f (t.form v j) := by
  simp only [form, map_sum, map_monomial, Function.comp_apply]

lemma form_smul (a : R) (v : t.Index → R) (j) :
    t.form (a • v) j = C a * t.form v j := by
  ext n
  rw [coeff_C_mul]
  by_cases hn : n ∈ t.terms j
  · rw [coeff_form_mem _ _ hn, coeff_form_mem _ _ hn]
    rfl
  · rw [coeff_form_notMem _ _ hn, coeff_form_notMem _ _ hn, mul_zero]

lemma form_ne {v : t.Index → R} (hv : v ≠ 0) : t.form v ≠ 0 := by
  obtain ⟨⟨j, n, hn⟩, hv⟩ := Function.ne_iff.mp hv
  intro h
  exact hv (by rw [← coeff_form_mem t v hn, h, Pi.zero_apply]; rfl)

/-- Use exactly the monomials of a given tuple. -/
def ofTuple (p : J → MvPolynomial σ R) : Box J σ := ⟨fun j => (p j).support⟩

def vec (p : J → MvPolynomial σ R) (i : (ofTuple p).Index) : R :=
  (p i.1).coeff i.2.val

lemma form_vec (p : J → MvPolynomial σ R) (j) :
    (ofTuple p).form (vec p) j = p j := by
  ext n
  by_cases h : n ∈ (ofTuple p).terms j
  · rw [coeff_form_mem _ _ h]; rfl
  · rw [coeff_form_notMem _ _ h]
    exact (notMem_support_iff.mp h).symm

lemma vec_of_cross {p : J → MvPolynomial σ K} (hp : Primitive p)
    {v : (ofTuple p).Index → K} (h : Cross p ((ofTuple p).form v)) :
    ∃ a : K, v = a • vec p := by
  obtain ⟨a, e⟩ := hp.unique_up_to_const h (support_form (ofTuple p) v)
  refine ⟨a, funext ?_⟩
  rintro ⟨j, n, hn⟩
  rw [← coeff_form_mem _ v hn, e, coeff_C_mul]
  rfl

end Box

end SAV.Projectivize
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/FracAt.lean -/

/-!
# Fractions of functions

Given some ring of scalar-valued functions, consider functions locally
representable as fractions from it, at a specified point. We use this
device repeatedly in regularity proofs.
-/

section

namespace SAV.Projectivize

open Filter

variable {X R K : Type*} [CommRing R] [Field K]

/-- Locally a fraction: `q(x) ≠ 0` and locally `q * f = p`.
Use a filter `l` whose sets contain `x`. -/
def FracAt (φ : R →+* X → K) (x : X) (l : Filter X) (f : X → K) : Prop :=
  ∃ p q, φ q x ≠ 0 ∧ ∀ᶠ y in l, φ q y * f y = φ p y

namespace FracAt

variable {φ : R →+* X → K} {x : X} {l : Filter X} {f g : X → K}

theorem base (a : R) : FracAt φ x l (φ a) := by
  refine ⟨a, 1, by simp, ?_⟩
  simp

theorem congr (hf : FracAt φ x l f) (h : f =ᶠ[l] g) : FracAt φ x l g := by
  obtain ⟨p, q, hq, e⟩ := hf
  refine ⟨p, q, hq, ?_⟩
  filter_upwards [e, h] with y e h
  exact h ▸ e

theorem zero : FracAt φ x l 0 := map_zero φ ▸ base 0

theorem one : FracAt φ x l 1 := map_one φ ▸ base 1

theorem add (hf : FracAt φ x l f) (hg : FracAt φ x l g) :
    FracAt φ x l (f + g) := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  refine ⟨p*s+q*r, q*s, by simpa using mul_ne_zero hq hs, ?_⟩
  filter_upwards [e, d] with y e d
  simp only [map_add, map_mul, Pi.mul_apply, Pi.add_apply, ← e, ← d]
  ring

theorem mul (hf : FracAt φ x l f) (hg : FracAt φ x l g) :
    FracAt φ x l (f * g) := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  refine ⟨p*r, q*s, by simpa using mul_ne_zero hq hs, ?_⟩
  filter_upwards [e, d] with y e d
  simp only [map_mul, Pi.mul_apply, ← e, ← d]
  ring

theorem cancel (hx : pure x ≤ l) (hf : FracAt φ x l f) (hf0 : f x ≠ 0)
    (hg : FracAt φ x l (f * g)) : FracAt φ x l g := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  have hp : φ p x ≠ 0 := (show _ = φ p x from hx e) ▸ mul_ne_zero hq hf0
  refine ⟨q*r, p*s, by simpa using mul_ne_zero hp hs, ?_⟩
  filter_upwards [e, d] with y e d
  simp only [map_mul, Pi.mul_apply, ← e, ← d]
  ring

theorem clear {ι : Type*} [Finite ι] {f : X → ι → K}
    (hf : ∀ i, FracAt φ x l (fun y => f y i)) :
    ∃ (p : ι → R) (q : R), φ q x ≠ 0 ∧ ∀ᶠ y in l, ∀ i, φ q y * f y i = φ (p i) y := by
  classical
  cases nonempty_fintype ι
  choose p q hq e using hf
  refine ⟨fun i => ((Finset.univ.erase i).prod q) * p i, ∏ i, q i, ?_, ?_⟩
  · rw [map_prod, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [e i] with y e
    rw [← Finset.prod_erase_mul _ q (Finset.mem_univ i), map_mul, map_mul, Pi.mul_apply,
        Pi.mul_apply, mul_assoc, e]

end FracAt


variable {ι : Type*}

/-- Polynomial functions via coordinates. -/
noncomputable def poly (c : X → ι → K) : MvPolynomial ι K →+* X → K :=
  RingHom.pi fun x => eval (c x)

@[simp]
theorem poly_apply (c : X → ι → K) (p : MvPolynomial ι K) (x : X) :
    poly c p x = eval (c x) p := rfl

namespace FracAt

variable {c : X → ι → K} {x : X} {l : Filter X}

theorem const (a : K) : FracAt (poly c) x l (fun _ => a) :=
  (base (C a)).congr (.of_forall fun _ => eval_C _)

theorem var (i : ι) : FracAt (poly c) x l (fun y => c y i) :=
  (base _).congr (.of_forall fun _ => eval_X _)

theorem evals {J : Type*} {d : X → J → K}
    (h : ∀ j, FracAt (poly c) x l (fun y => d y j)) (p : MvPolynomial J K) :
    FracAt (poly c) x l (fun y => eval (d y) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using const a
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p j hp => simpa only [map_mul, eval_X] using! hp.mul (h j)

end FracAt

end SAV.Projectivize
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Gauss.lean -/

/-!
# A Gauss lemma for integral elements

For polynomials `p`, `q` over a field, every product of two coefficients
(one from `p` and one from `q`) is integral over any subring containing the
coefficients of `p*q`.
-/

namespace SAV.Projectivize


variable {σ K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private lemma coeff_max [LinearOrder σ] (v : Valuation K Γ)
    (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ a, 0 < v (p.coeff a) ∧
      (∀ i, v (p.coeff i) ≤ v (p.coeff a)) ∧
      ∀ i, toLex a < toLex i → v (p.coeff i) < v (p.coeff a) := by
  obtain ⟨a, ha, h⟩ := p.support.exists_max_image
    (fun i => toLex (v (p.coeff i), toLex i)) (support_nonempty.mpr hp)
  have hpos := v.pos_iff.mpr (mem_support_iff.mp ha)
  have h' (i) : v (p.coeff i) < v (p.coeff a) ∨
      v (p.coeff i) = v (p.coeff a) ∧ toLex i ≤ toLex a := by
    by_cases hi : p.coeff i = 0
    · rw [hi, map_zero]; exact .inl hpos
    exact Prod.Lex.toLex_le_toLex.mp (h i (mem_support_iff.mpr hi))
  exact ⟨a, hpos, fun i => (h' i).elim le_of_lt (fun e => e.1.le),
    fun i hi => (h' i).resolve_right (fun e => hi.not_ge e.2)⟩

private lemma coeff_prod_le_one (v : Valuation K Γ)
    (p q : MvPolynomial σ K) (h : ∀ k, v ((p*q).coeff k) ≤ 1) (m n : σ →₀ ℕ) :
    v (p.coeff m * q.coeff n) ≤ 1 := by
  classical
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  rcases eq_or_ne p 0 with rfl|hp
  · simp
  rcases eq_or_ne q 0 with rfl|hq
  · simp
  obtain ⟨a, ha, ha₁, ha₂⟩ := coeff_max v p hp
  obtain ⟨b, hb, hb₁, hb₂⟩ := coeff_max v q hq
  have lead : v ((p*q).coeff (a+b)) = v (p.coeff a * q.coeff b) := by
    rw [coeff_mul]
    apply v.map_sum_eq_of_lt (j := (a,b)) (by simp)
    rintro ⟨i, j⟩ hij
    simp only [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton] at hij
    have e : toLex i + toLex j = toLex a + toLex b := by simpa only [toLex_add] using congrArg toLex hij.1
    simp only [map_mul]
    rcases lt_trichotomy (toLex a) (toLex i) with hi|hi|hi
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (hb₁ j))
        (mul_lt_mul_of_pos_right (ha₂ i hi) hb)
    · rw [hi] at e
      exact (hij.2 (Prod.ext (toLex.injective hi.symm)
        (toLex.injective (add_left_cancel e)))).elim
    · have hj : toLex b < toLex j := lt_of_not_ge fun hj =>
        (add_lt_add_of_lt_of_le hi hj).ne e
      exact lt_of_le_of_lt (mul_le_mul' (ha₁ i) le_rfl)
        (mul_lt_mul_of_pos_left (hb₂ j hj) ha)
  specialize h (a+b)
  rw [lead, map_mul] at h
  rw [map_mul]
  exact (mul_le_mul' (ha₁ m) (hb₁ n)).trans h

lemma coeff_prod_integral (R : Subring K) (p q : MvPolynomial σ K)
    (h : ∀ k, (p*q).coeff k ∈ R) (m n : σ →₀ ℕ) :
    IsIntegral R (p.coeff m * q.coeff n) := by
  change _ ∈ (integralClosure R K).toSubring
  have e := iInf_valuationSubring_superset (s := (R : Set K))
  rw [Subring.closure_eq] at e
  rw [← e, Subring.mem_iInf]
  rintro ⟨V, hV⟩
  exact (V.valuation_le_one_iff _).mp (coeff_prod_le_one _ p q
    (fun k => (V.valuation_le_one_iff _).mpr (hV (h k))) m n)

end SAV.Projectivize

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Coordinates.lean -/

/-!
# Projective coordinate data

An intermediary in the construction. We will infer closed image, irreducibility,
regularity of operations, once we have coordinates going in both directions.
-/

section

namespace SAV.Projectivize.Chart


variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

structure Coordinates (B : Chart G) where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  e : G → I → ℂ
  norm (x) : PV.Normalized (e x)
  equivariant {σ : ℂ ≃+* ℂ} {g : G ≃+ G} :
    B.Compatible σ g → ∀ x, e (g x) = σ ∘ e x
  inj : Function.Injective e
  /-- Giving the projective embedding via chart polynomials. -/
  panel (x a) : x+a ∈ B.U → ∃ P : I → MvPolynomial B.ι ℂ,
    (fun i => eval (B.c (x+a)) (P i)) ≠ 0 ∧
    ∀ y, y+a ∈ B.U → Cross (e y) (fun i => eval (B.c (y+a)) (P i))
  /-- Conversely, recovering chart coordinates. -/
  decode (x) : ∃ a, x+a ∈ B.U ∧ ∀ i, ∃ p q : MvPolynomial I ℂ,
    eval (e x) q ≠ 0 ∧
    ∀ y, y+a ∈ B.U → ∀ c : ℂ, eval (c • e y) q * B.c (y+a) i = eval (c • e y) p

instance {G : Type} [AddCommGroup G] [TopologicalSpace G] {B : Chart G} (C : B.Coordinates) : Fintype C.I := C.fin
instance {G : Type} [AddCommGroup G] [TopologicalSpace G] {B : Chart G} (C : B.Coordinates) : LinearOrder C.I := C.ord

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Regular.lean -/

/-!
# Regular functions on a charted group
-/

section


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

/-- Filter of dense opens. -/
def generic : Filter G where
  sets := {s | (interior s).Nonempty}
  univ_sets := by simp
  sets_of_superset h hs := Set.Nonempty.mono (interior_mono hs) h
  inter_sets {s t} hs ht := by
    haveI := B.irred
    change (interior (s ∩ t)).Nonempty
    rw [interior_inter]
    exact nonempty_preirreducible_inter isOpen_interior isOpen_interior hs ht

instance : B.generic.NeBot :=
  Filter.neBot_iff.mpr fun h => by
    have : (interior (∅ : Set G)).Nonempty := empty_mem_iff_bot.mpr h
    simp at this

lemma generic_le (x : G) : B.generic ≤ 𝓝 x :=
  fun _ h => ⟨x, mem_interior_iff_mem_nhds.mpr h⟩

lemma gen {x : G} {p : G → Prop} (h : ∀ᶠ y in 𝓝 x, p y) : ∀ᶠ y in B.generic, p y :=
  B.generic_le x h

lemma tendsto_generic {f : G → G} (hf : Continuous f) (hs : Function.Surjective f) :
    Tendsto f B.generic B.generic := by
  rintro s ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hs y
  exact B.generic_le x (hf.continuousAt (mem_interior_iff_mem_nhds.mp hy))

include B in
lemma continuous_translate (a : G) : Continuous (· + a) := by
  apply ((B.continuous_sub_left a).comp (B.continuous_sub_left 0)).congr
  intro x
  change a - (0 - x) = _
  abel

lemma tendsto_translate (a : G) : Tendsto (· + a) B.generic B.generic :=
  B.tendsto_generic (B.continuous_translate a) (fun y => ⟨y-a, sub_add_cancel ..⟩)

lemma tendsto_leftSub (a : G) : Tendsto (a - ·) B.generic B.generic :=
  B.tendsto_generic (B.continuous_sub_left a) (fun y => ⟨a-y, sub_sub_cancel ..⟩)

lemma generic_U : ∀ᶠ y in B.generic, y ∈ B.U := by
  obtain ⟨x, hx⟩ := B.nonempty
  exact B.gen (B.isOpen.mem_nhds hx)

lemma move (x : G) : ∃ a, x + a ∈ B.U := by
  obtain ⟨y, hy⟩ := B.nonempty
  exact ⟨-x + y, by simpa⟩

/-- Regularity at `x`: locally presentable as a rational function
in the coordinates, for any translate of the chart containing the point. -/
def Reg (x : G) (f : G → ℂ) : Prop :=
  ∀ a, x + a ∈ B.U → FracAt (poly fun y => B.c (y + a)) x (𝓝 x) f

variable {B} {x : G} {f g : G → ℂ}

lemma Reg.congr (hf : B.Reg x f) (he : f =ᶠ[𝓝 x] g) : B.Reg x g :=
  fun a ha => (hf a ha).congr he

lemma Reg.const (c : ℂ) : B.Reg x (fun _ => c) := fun _ _ => FracAt.const c

lemma Reg.zero : B.Reg x 0 := .const 0

lemma Reg.one : B.Reg x 1 := .const 1

lemma Reg.add (hf : B.Reg x f) (hg : B.Reg x g) : B.Reg x (fun y => f y + g y) :=
  fun a ha => (hf a ha).add (hg a ha)

lemma Reg.mul (hf : B.Reg x f) (hg : B.Reg x g) : B.Reg x (fun y => f y * g y) :=
  fun a ha => (hf a ha).mul (hg a ha)

lemma Reg.neg (hf : B.Reg x f) : B.Reg x (fun y => -f y) := by
  simpa only [neg_one_mul] using (Reg.const (-1)).mul hf

lemma Reg.sub (hf : B.Reg x f) (hg : B.Reg x g) : B.Reg x (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Reg.eval {J : Type*} {d : G → J → ℂ}
    (h : ∀ j, B.Reg x (fun y => d y j)) (p : MvPolynomial J ℂ) :
    B.Reg x (fun y => MvPolynomial.eval (d y) p) :=
  fun a ha => FracAt.evals (fun j => h j a ha) p

lemma Reg.cancel (hf : B.Reg x f) (h : f x ≠ 0) (hfg : B.Reg x (fun y => f y * g y)) :
    B.Reg x g :=
  fun a ha => FracAt.cancel (pure_le_nhds x) (hf a ha) h (hfg a ha)

variable (B)

lemma poly_eventually {a : G} (ha : x + a ∈ B.U) {p : MvPolynomial B.ι ℂ}
    (hp : eval (B.c (x + a)) p ≠ 0) :
    ∀ᶠ y in 𝓝 x, y + a ∈ B.U ∧ eval (B.c (y + a)) p ≠ 0 :=
  (B.continuous_translate a).continuousAt ((B.open_poly p).mem_nhds ⟨ha, hp⟩)

variable {B}

lemma Reg.eventually_ne (hf : B.Reg x f) (hn : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨p, q, hq, e⟩ := hf a ha
  simp only [poly_apply] at hq e
  have hp := e.self_of_nhds ▸ mul_ne_zero hq hn
  filter_upwards [B.poly_eventually ha hp, e] with y hp e
  exact right_ne_zero_of_mul (e.symm ▸ hp.2)

lemma Reg.eq (hf : B.Reg x f) (hg : B.Reg x g) (e : f =ᶠ[B.generic] g) : f x = g x := by
  by_contra h
  obtain ⟨y, hy, hn⟩ := (e.and (B.gen ((hf.sub hg).eventually_ne (sub_ne_zero.mpr h)))).exists
  exact hn (sub_eq_zero.mpr hy)

lemma Reg.inv (hf : B.Reg x f) (hn : f x ≠ 0) : B.Reg x (fun y => (f y)⁻¹) := by
  apply hf.cancel hn
  apply Reg.one.congr
  filter_upwards [hf.eventually_ne hn] with y hy
  exact (mul_inv_cancel₀ hy).symm

lemma Reg.div (hf : B.Reg x f) (hg : B.Reg x g) (hn : g x ≠ 0) :
    B.Reg x (fun y => f y / g y) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

lemma Reg.translate (a : G) (hf : B.Reg (x + a) f) : B.Reg x (fun y => f (y + a)) := by
  intro b hb
  have e (y : G) : y + a + (b - a) = y + b := by abel
  obtain ⟨p, q, hq, h⟩ := hf (b - a) (by rwa [e])
  simp only [poly_apply, e] at hq
  refine ⟨p, q, hq, ?_⟩
  filter_upwards [(B.continuous_translate a).continuousAt.eventually h] with y h
  simpa only [poly_apply, e] using h

variable (B)

/-- Subtraction preserves fraction-presentability of coordinates, provided
all coordinates in question are valid near the point. -/
lemma sub_frac {S J : Type*} {s : S} {l : Filter S} (hs : pure s ≤ l)
    {c : S → J → ℂ} {u v w : S → G} (hu : ∀ᶠ t in l, u t ∈ B.U)
    (hv : ∀ᶠ t in l, v t ∈ B.U) (hw : ∀ᶠ t in l, w t ∈ B.U)
    (a : G) (he : ∀ t, w t = u t - v t + a)
    (fu : ∀ i, FracAt (poly c) s l (fun t => B.c (u t) i))
    (fv : ∀ i, FracAt (poly c) s l (fun t => B.c (v t) i)) (i : B.ι) :
    FracAt (poly c) s l (fun t => B.c (w t) i) := by
  obtain ⟨p, q, hq, h⟩ := B.sub_local (u s) (v s) a (hs hu) (hs hv)
    (by rw [← he]; exact hs hw) i
  let d (t : S) := Sum.elim (B.c (u t)) (B.c (v t))
  have fd (j) : FracAt (poly c) s l (fun t => d t j) := by
    cases j with
    | inl j => exact fu j
    | inr j => exact fv j
  -- Multiply the local identity by q so it holds also where q = 0.
  apply FracAt.cancel hs (FracAt.evals fd q) hq
  apply FracAt.cancel hs (FracAt.evals fd q) hq
  apply ((FracAt.evals fd q).mul (FracAt.evals fd p)).congr
  filter_upwards [hu, hv, hw] with t hu hv hw
  simp only [Pi.mul_apply]
  by_cases hz : eval (d t) q = 0
  · simp [hz]
  rw [he] at hw ⊢
  exact congrArg _ (h _ hu _ hv hw hz).symm

lemma reg_c (hx : x ∈ B.U) (i : B.ι) : B.Reg x (fun y => B.c y i) := by
  intro a ha
  exact B.sub_frac (u := (· + a)) (v := fun _ => x) (w := id) (pure_le_nhds x)
    ((B.continuous_translate a).continuousAt (B.isOpen.mem_nhds ha))
    (.of_forall fun _ => hx) (B.isOpen.mem_nhds hx) (x - a)
    (by intro y; dsimp; abel) FracAt.var (fun _ => FracAt.const _) i

lemma reg_translate {a : G} (ha : x + a ∈ B.U) (i : B.ι) :
    B.Reg x (fun y => B.c (y + a) i) :=
  (B.reg_c ha i).translate a

lemma reg_leftSub {a : G} (ha : a - x ∈ B.U) (i : B.ι) :
    B.Reg x (fun y => B.c (a - y) i) := by
  intro b hb
  exact B.sub_frac (u := fun _ => a - x) (v := (· + b)) (w := (a - ·)) (pure_le_nhds x)
    (.of_forall fun _ => ha) ((B.continuous_translate b).continuousAt (B.isOpen.mem_nhds hb))
    ((B.continuous_sub_left a).continuousAt (B.isOpen.mem_nhds ha)) (x + b)
    (by intro y; abel) (fun _ => FracAt.const _) FracAt.var i

lemma reg_of_frac {a : G} (ha : x + a ∈ B.U)
    (hf : FracAt (poly fun y => B.c (y + a)) x (𝓝 x) f) : B.Reg x f := by
  obtain ⟨p, q, hq, e⟩ := hf
  apply (Reg.eval (B.reg_translate ha) q).cancel hq
  exact (Reg.eval (B.reg_translate ha) p).congr (e.mono fun _ h => h.symm)

variable {B}

lemma Reg.eventually (hf : B.Reg x f) : ∀ᶠ y in 𝓝 x, B.Reg y f := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨p, q, hq, e⟩ := hf a ha
  rw [poly_apply] at hq
  filter_upwards [B.poly_eventually ha hq, eventually_eventually_nhds.mpr e] with y h e
  exact B.reg_of_frac h.1 ⟨p, q, h.2, e⟩

lemma Reg.frac (hf : B.Reg x f) (hx : x ∈ B.U) : FracAt (poly B.c) x (𝓝 x) f := by
  simpa only [add_zero] using hf 0 (by rwa [add_zero])

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/FunctionField.lean -/


/-!
# Function field

The function field and its specialization relation. Constructed using germs.
-/


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] (B : Chart G)

def ratSubring : Subring (Germ B.generic ℂ) where
  carrier := {u | ∃ f : G → ℂ, ↑f = u ∧ ∀ᶠ x in B.generic, B.Reg x f}
  zero_mem' := ⟨0, rfl, .of_forall fun _ => .zero⟩
  one_mem' := ⟨1, rfl, .of_forall fun _ => .one⟩; add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f+g, rfl, (hf.and hg).mono fun _ h => h.1.add h.2⟩
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    exact ⟨-f, rfl, hf.mono fun _ h => h.neg⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f*g, rfl, (hf.and hg).mono fun _ h => h.1.mul h.2⟩

lemma ratField : IsField B.ratSubring where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨_, f, rfl, hf⟩ hn
    obtain ⟨x, hx, hx'⟩ : ∃ x, B.Reg x f ∧ f x ≠ 0 := by
      by_contra! h
      exact hn (Subtype.ext (Germ.coe_eq.mpr (hf.mono h)))
    refine ⟨⟨_, (fun y => (f y)⁻¹), rfl, B.gen (hx.inv hx').eventually⟩, ?_⟩
    exact Subtype.ext (Germ.coe_eq.mpr
      ((B.gen (hx.eventually_ne hx')).mono fun _ h => mul_inv_cancel₀ h))

section

/-- Function field. -/
def K : Type := B.ratSubring

instance : Field B.K := B.ratField.toField

instance : Algebra ℂ B.K :=
  let φ : ℂ →+* B.K :=
    { toFun := fun a => ⟨_, (fun _ => a), rfl, .of_forall fun _ => .const a⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  φ.toAlgebra

/-- Specialization at a point. -/
def Sp (x : G) (u : B.K) (a : ℂ) : Prop :=
  ∃ f : G → ℂ, ↑f = u.1 ∧ B.Reg x f ∧ f x = a

namespace Sp

variable {B} {x : G} {u v : B.K} {a b : ℂ}

lemma const (a : ℂ) : B.Sp x (algebraMap ℂ B.K a) a := ⟨_, rfl, .const a, rfl⟩

lemma zero : B.Sp x 0 0 := const 0

lemma one : B.Sp x 1 1 := const 1

lemma add (hu : B.Sp x u a) (hv : B.Sp x v b) : B.Sp x (u + v) (a + b) := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  obtain ⟨g, eg, hg, rfl⟩ := hv
  exact ⟨f+g, congrArg₂ (· + ·) ef eg, hf.add hg, rfl⟩

lemma neg (hu : B.Sp x u a) : B.Sp x (-u) (-a) := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  exact ⟨-f, congrArg Neg.neg ef, hf.neg, rfl⟩

lemma sub (hu : B.Sp x u a) (hv : B.Sp x v b) : B.Sp x (u - v) (a - b) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

lemma mul (hu : B.Sp x u a) (hv : B.Sp x v b) : B.Sp x (u * v) (a * b) := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  obtain ⟨g, eg, hg, rfl⟩ := hv
  exact ⟨f*g, congrArg₂ (· * ·) ef eg, hf.mul hg, rfl⟩

lemma unique (ha : B.Sp x u a) (hb : B.Sp x u b) : a = b := by
  obtain ⟨f, ef, hf, rfl⟩ := ha
  obtain ⟨g, eg, hg, rfl⟩ := hb
  exact hf.eq hg (Germ.coe_eq.mp (ef.trans eg.symm))

lemma ne (hu : B.Sp x u a) (ha : a ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact ha (hu.unique .zero)

lemma inv (hu : B.Sp x u a) (ha : a ≠ 0) : B.Sp x u⁻¹ a⁻¹ := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  have hv := hf.inv ha
  let v : B.K := ⟨_, _, rfl, B.gen hv.eventually⟩
  have h : u * v = 1 := by
    apply Subtype.ext
    change u.1 * v.1 = 1
    rw [← ef]
    exact Germ.coe_eq.mpr ((B.gen (hf.eventually_ne ha)).mono fun _ hn => mul_inv_cancel₀ hn)
  rw [inv_eq_of_mul_eq_one_right h]
  exact ⟨_, rfl, hv, rfl⟩

lemma local_reg (hu : B.Sp x u a) :
    ∃ f, B.Reg x f ∧ ∀ᶠ y in 𝓝 x, B.Sp y u (f y) := by
  obtain ⟨f, ef, hf, -⟩ := hu
  exact ⟨f, hf, hf.eventually.mono fun _ h => ⟨f, ef, h, rfl⟩⟩

end Sp

lemma generic_sp (u : B.K) : ∀ᶠ x in B.generic, ∃ a, B.Sp x u a := by
  obtain ⟨f, ef, hf⟩ := u.2
  exact hf.mono fun _ h => ⟨_, f, ef, h, rfl⟩

lemma sp_ext {u v : B.K} (h : ∀ᶠ x in B.generic, ∃ a, B.Sp x u a ∧ B.Sp x v a) : u = v := by
  obtain ⟨f, ef, hf⟩ := u.2
  obtain ⟨g, eg, hg⟩ := v.2
  apply Subtype.ext
  rw [← ef, ← eg]
  apply Germ.coe_eq.mpr
  filter_upwards [hf, hg, h] with x hf hg h
  obtain ⟨a, ha, hb⟩ := h
  exact (ha.unique ⟨f, ef, hf, rfl⟩).symm.trans (hb.unique ⟨g, eg, hg, rfl⟩)

open Classical in
/-- The germ (junk value if not regular anywhere). -/
def germ (f : G → ℂ) : B.K :=
  if h : ∀ᶠ x in B.generic, B.Reg x f then ⟨_, f, rfl, h⟩ else 0

lemma Reg.sp {B : Chart G} {x : G} {f : G → ℂ} (hf : B.Reg x f) :
    B.Sp x (B.germ f) (f x) := by
  have hg : B.germ f = ⟨(f : Germ B.generic ℂ), f, rfl, B.gen hf.eventually⟩ := by
    unfold germ
    exact dif_pos (B.gen hf.eventually)
  exact ⟨f, congrArg Subtype.val hg.symm, hf, rfl⟩

lemma exists_translate (a : G) (u : B.K) :
    ∃ v, ∀ x z, B.Sp (x + a) u z → B.Sp x v z := by
  obtain ⟨f, ef, hf⟩ := u.2
  refine ⟨⟨_, fun x => f (x+a), rfl,
    ((B.tendsto_translate a).eventually hf).mono fun _ h => h.translate a⟩, ?_⟩
  rintro x _ ⟨g, eg, hg, rfl⟩
  refine ⟨_, ?_, hg.translate a, rfl⟩
  exact Germ.coe_eq.mpr ((B.tendsto_translate a).eventually
    (Germ.coe_eq.mp (eg.trans ef.symm)))

end

end SAV.Projectivize.Chart

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Specialization.lean -/

/-!
# Specialization calculus
-/

section


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

lemma sp_zero {u : B.K} (h : ∀ᶠ x in B.generic, B.Sp x u 0) : u = 0 :=
  B.sp_ext (h.mono fun _ h => ⟨_, h, .zero⟩)

lemma generic_sp_ne {u : B.K} (hu : u ≠ 0) :
    ∀ᶠ x in B.generic, ∃ a, B.Sp x u a ∧ a ≠ 0 := by
  filter_upwards [B.generic_sp u, B.generic_sp u⁻¹] with x ha hb
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have h := ha.mul hb
  rw [mul_inv_cancel₀ hu] at h
  exact ⟨a, ha, left_ne_zero_of_mul ((h.unique .one).symm ▸ one_ne_zero)⟩

/-- The local ring as a subring of the function field. -/
def O (x : G) : Subalgebra ℂ B.K where
  carrier := {u | ∃ a, B.Sp x u a}
  algebraMap_mem' a := ⟨_, .const a⟩; add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.add g⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.mul g⟩

namespace Sp

variable {B} {x : G} {u : B.K} {a : ℂ}

lemma mem (hu : B.Sp x u a) : u ∈ B.O x := ⟨_, hu⟩

lemma eventually (hu : B.Sp x u a) : ∀ᶠ y in 𝓝 x, ∃ z, B.Sp y u z := by
  obtain ⟨f, -, h⟩ := hu.local_reg
  exact h.mono fun _ h => ⟨_, h⟩

lemma eventually_ne (hu : B.Sp x u a) (ha : a ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ z, B.Sp y u z ∧ z ≠ 0 := by
  obtain ⟨f, hf, h⟩ := hu.local_reg
  filter_upwards [h, hf.eventually_ne ((hu.unique h.self_of_nhds) ▸ ha)] with y h hn
  exact ⟨_, h, hn⟩

lemma sum {ι : Type*} (s : Finset ι) {f : ι → B.K} {g : ι → ℂ}
    (h : ∀ i, B.Sp x (f i) (g i)) : B.Sp x (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

lemma poly {ι : Type*} {f : ι → B.K} {g : ι → ℂ} (h : ∀ i, B.Sp x (f i) (g i))
    (p : MvPolynomial ι ℂ) : B.Sp x (aeval f p) (eval g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eval_C]; exact .const a
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, eval_X]; exact hp.mul (h i)

end Sp

/-- Generic coordinates. -/
def coord (i : B.ι) : B.K := B.germ (fun x => B.c x i)

lemma sp_coord {x : G} (hx : x ∈ B.U) (i : B.ι) : B.Sp x (B.coord i) (B.c x i) :=
  (B.reg_c hx i).sp

lemma sp_coord_poly {x : G} (hx : x ∈ B.U) (p : MvPolynomial B.ι ℂ) :
    B.Sp x (aeval B.coord p) (eval (B.c x) p) :=
  .poly (B.sp_coord hx) p

lemma frac_local {x : G} (hx : x ∈ B.U) {u : B.K} (hu : u ∈ B.O x) :
    ∃ p q : MvPolynomial B.ι ℂ, eval (B.c x) q ≠ 0 ∧
      aeval B.coord q * u = aeval B.coord p := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨f, hf, hs⟩ := hu.local_reg
  obtain ⟨p, q, hq, e⟩ := hf.frac hx
  refine ⟨p, q, hq, B.sp_ext ?_⟩
  simp only [poly_apply] at e
  filter_upwards [B.generic_U, B.gen hs, B.gen e] with y hy hs e
  exact ⟨_, (B.sp_coord_poly hy q).mul hs, e.symm ▸ B.sp_coord_poly hy p⟩

lemma frac (u : B.K) :
    ∃ p q : MvPolynomial B.ι ℂ, aeval B.coord q ≠ 0 ∧
      aeval B.coord q * u = aeval B.coord p := by
  obtain ⟨x, hx, hu⟩ := (B.generic_U.and (B.generic_sp u)).exists
  obtain ⟨p, q, hq, e⟩ := B.frac_local hx hu
  exact ⟨p, q, (B.sp_coord_poly hx q).ne hq, e⟩

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Frame.lean -/

/-!
# A monomial frame for the function field
-/

section


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

/-- A subfamily of coordinates over which the function field is finite, and
a basis of monomials in coordinates. -/
structure Frame where
  σ : Type
  coord : σ → B.ι
  F : IntermediateField ℂ B.K
  φ : MvPolynomial σ ℂ →ₐ[ℂ] F
  eval_field (p) : (φ p : B.K) = aeval (B.coord ∘ coord) p
  inj : Function.Injective φ
  frac (a : F) : ∃ p q, φ q ≠ 0 ∧ φ q * a = φ p
  I : Type
  [fin : Fintype I]
  basis : Module.Basis I F B.K
  word : I → List B.ι
  basis_eq (i) : basis i = ((word i).map B.coord).prod

instance {G : Type} [AddCommGroup G] [TopologicalSpace G] {B : Chart G} (F : B.Frame) : Fintype F.I := F.fin

private lemma coord_span (F : IntermediateField ℂ B.K) :
    IntermediateField.adjoin F (Set.range B.coord) = ⊤ := by
  let L := IntermediateField.adjoin F (Set.range B.coord)
  apply top_unique
  intro x _
  have le : Algebra.adjoin ℂ (Set.range B.coord) ≤ L.toSubalgebra.restrictScalars ℂ :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin F _)
  rw [Algebra.adjoin_range_eq_range_aeval] at le
  obtain ⟨p, q, hq, e⟩ := B.frac x
  have he : x = aeval B.coord p / aeval B.coord q :=
    (eq_div_iff hq).mpr ((mul_comm ..).trans e)
  rw [he]
  exact L.div_mem (le ⟨p, rfl⟩) (le ⟨q, rfl⟩)

private lemma words_basis (F : IntermediateField ℂ B.K)
    (h : ∀ x ∈ Set.range B.coord, IsAlgebraic F x) :
    ∃ (I : Type) (_ : Finite I) (b : Module.Basis I F B.K) (w : I → List B.ι),
      ∀ i, b i = ((w i).map B.coord).prod := by
  have h1 := IntermediateField.finiteDimensional_adjoin (fun x hx => (h x hx).isIntegral)
  rw [B.coord_span] at h1
  have hfin : Module.Finite F B.K := .equiv IntermediateField.topEquiv.toLinearEquiv
  have hstep : ∀ (a : Algebra F B.K),
      @Module.Finite F B.K _ _ a.toModule →
      @Submodule.span F B.K _ _ a.toModule (Submonoid.closure (Set.range B.coord) : Set B.K) = ⊤ →
      ∃ (I : Type) (_ : Finite I) (b : @Module.Basis I F B.K _ _ a.toModule) (w : I → List B.ι),
        ∀ i, b i = ((w i).map B.coord).prod := by
    intro a hfa hcl
    letI : Module F B.K := a.toModule
    haveI : Module.Finite F B.K := hfa
    obtain ⟨s, hs, hspan, hli⟩ := @exists_linearIndependent (↥F) B.K _ _ a.toModule
      (Submonoid.closure (Set.range B.coord) : Set B.K)
    have hsp : Submodule.span (↥F) s = ⊤ := hspan.trans hcl
    have aux (x) (hx : x ∈ Submonoid.closure (Set.range B.coord)) :
        ∃ w : List B.ι, x = (w.map B.coord).prod := by
      induction hx using Submonoid.closure_induction with
      | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact ⟨[i], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul _ _ _ _ ha hb =>
        obtain ⟨a, rfl⟩ := ha
        obtain ⟨b, rfl⟩ := hb
        exact ⟨a ++ b, by simp⟩
    choose w hw using fun i : s => aux i (hs i.2)
    have hge : (⊤ : @Submodule (↥F) B.K _ _ a.toModule) ≤
        @Submodule.span (↥F) B.K _ _ a.toModule (Set.range ((↑) : s → B.K)) := by
      rw [Subtype.range_val, hsp]
    let b : @Module.Basis s (↥F) B.K _ _ a.toModule :=
      @Module.Basis.mk s (↥F) B.K _ _ a.toModule _ hli hge
    have hfin_s : Finite s := by
      classical
      obtain ⟨t, ht⟩ := hfa.fg_top
      let u : Finset s := t.biUnion fun x => (b.repr x).support
      have hu : ∀ i : s, i ∈ u := by
        intro i
        have hmem : b i ∈ @Submodule.span (↥F) B.K _ _ a.toModule (t : Set B.K) := by
          rw [ht]; trivial
        have hsub : ∀ x ∈ @Submodule.span (↥F) B.K _ _ a.toModule (t : Set B.K),
            ∀ j, (b.repr x) j ≠ 0 → j ∈ u := by
          intro x hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · intro y hy j hj
            exact Finset.mem_biUnion.mpr ⟨y, hy, Finsupp.mem_support_iff.mpr hj⟩
          · intro j hj; simp at hj
          · intro x y _ _ hx hy j hj
            rw [map_add, Finsupp.add_apply] at hj
            by_cases h1 : (b.repr x) j = 0
            · exact hy j (by simpa [h1] using hj)
            · exact hx j h1
          · intro c x _ hx j hj
            rw [b.repr.map_smul, Finsupp.smul_apply, smul_eq_mul] at hj
            exact hx j (right_ne_zero_of_mul hj)
        exact hsub (b i) hmem i (by simp [b.repr_self])
      exact Finite.of_surjective (fun x : u => (x : s)) (fun i => ⟨⟨i, hu i⟩, rfl⟩)
    refine ⟨s, hfin_s, b, w, fun i => ?_⟩
    exact (@Module.Basis.mk_apply s (↥F) B.K _ _ a.toModule _ hli hge i).trans (hw i)
  refine hstep inferInstance hfin ?_
  rw [← Algebra.adjoin_eq_span,
      ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic h,
      B.coord_span]
  rfl

private lemma exists_base :
    ∃ s : Set B.ι, AlgebraicIndepOn ℂ B.coord s ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℂ (B.coord '' s)) (B.coord i) := by
  obtain ⟨s, hs, hm⟩ :=
    {s | AlgebraicIndepOn ℂ B.coord s}.toFinite.exists_maximal
      ⟨∅, algebraicIndependent_empty_type⟩
  change AlgebraicIndepOn ℂ B.coord s at hs
  refine ⟨s, hs, fun i => ?_⟩
  by_contra hi
  have his : i ∈ s :=
    hm (hs.insert hi) (Set.subset_insert i s) (Set.mem_insert i s)
  exact hi (isAlgebraic_algebraMap
    (⟨_, Algebra.subset_adjoin (Set.mem_image_of_mem _ his)⟩ :
      Algebra.adjoin ℂ (B.coord '' s)))

lemma frame : Nonempty (Frame B) := by
  obtain ⟨s, hs, hm⟩ := B.exists_base
  let y := fun i : s => B.coord i
  change AlgebraicIndependent ℂ y at hs
  let F := IntermediateField.adjoin ℂ (Set.range y)
  have le : Algebra.adjoin ℂ (Set.range y) ≤ F.toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℂ _)
  have h : ∀ x ∈ Set.range B.coord, IsAlgebraic F x := by
    have e : Set.range y = B.coord '' s := by
      change Set.range (B.coord ∘ (Subtype.val : s → _)) = _
      rw [Set.range_comp, Subtype.range_val]
    rw [← e] at hm
    rintro _ ⟨i, rfl⟩
    exact (hm i).tower_top_of_subalgebra_le le
  obtain ⟨I, hI, b, w, hw⟩ := B.words_basis F h
  cases nonempty_fintype I
  rw [Algebra.adjoin_range_eq_range_aeval] at le
  let φ : MvPolynomial s ℂ →ₐ[ℂ] F :=
    (aeval y).codRestrict F.toSubalgebra (fun p => le ⟨p, rfl⟩)
  refine ⟨{
    σ := s
    coord := Subtype.val
    F := F
    φ := φ
    eval_field := fun _ => rfl
    inj := fun _ _ e => hs (congrArg (fun z : F => z.val) e)
    frac := ?_
    I := I
    basis := b
    word := w
    basis_eq := hw
  }⟩
  intro a
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℂ y _).mp a.2
  have e' : a = φ p / φ q := Subtype.ext e
  by_cases hq : φ q = 0
  · rw [e', hq, div_zero]
    exact ⟨0, 1, by simp, by simp⟩
  exact ⟨p, q, hq, (mul_comm ..).trans ((eq_div_iff hq).mp e')⟩

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Normal.lean -/

/-!
# Normality of the chart local rings

The chart coordinate ring is of finite type, hence its normalization is finite,
so contained in some local ring. Then that local ring is normal by localization,
and likewise all the others by translation.
-/

namespace SAV.Projectivize

open scoped nonZeroDivisors

private lemma normalization_step (A R K : Type*) [CommRing A] [CommRing R] [Field K]
    [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [CharZero A]
    [IsDomain R] [Algebra A R] [Module.Finite A R] [FaithfulSMul A R]
    [Algebra R K] [IsFractionRing R K] [Algebra A K] [IsScalarTower A R K] :
    Module.Finite R (integralClosure R K) := by
  have := FaithfulSMul.trans A R K
  letI := FractionRing.liftAlgebra A K
  have : Module.IsTorsionFree A R := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have : Module.Finite (FractionRing A) K := .of_isLocalization A R A⁰
  have : IsIntegralClosure (integralClosure R K) A K := by
    refine ⟨Subtype.val_injective, ?_⟩
    intro x
    exact ⟨fun h => ⟨⟨x, h.tower_top⟩, rfl⟩, by
      rintro ⟨⟨_, h⟩, rfl⟩; exact isIntegral_trans (A := R) _ h⟩
  have := IsIntegralClosure.finite A (FractionRing A) K (integralClosure R K)
  exact Module.Finite.of_restrictScalars_finite A _ _

private lemma normalization_finite (k R K : Type*) [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Module.Finite R (integralClosure R K) := by
  obtain ⟨n, f, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  have hIC : IsIntegrallyClosed (MvPolynomial (Fin n) k) := by
    classical
    letI : UniqueFactorizationMonoid (MvPolynomial (Fin n) k) :=
      MvPolynomial.uniqueFactorizationMonoid (Fin n)
    exact @UniqueFactorizationMonoid.instIsIntegrallyClosed (MvPolynomial (Fin n) k) _ _ inferInstance
  have hN : IsNoetherianRing (MvPolynomial (Fin n) k) := inferInstance
  have hCZ : CharZero (MvPolynomial (Fin n) k) := inferInstance
  have hD : IsDomain (MvPolynomial (Fin n) k) := inferInstance
  have hT : @IsScalarTower (MvPolynomial (Fin n) k) R K
      f.toRingHom.toAlgebra.toSMul inferInstance
      ((algebraMap R K).comp f.toRingHom).toAlgebra.toSMul :=
    @IsScalarTower.of_algebraMap_eq' (MvPolynomial (Fin n) k) R K _ _ _
      f.toRingHom.toAlgebra inferInstance ((algebraMap R K).comp f.toRingHom).toAlgebra rfl
  have hF : @FaithfulSMul (MvPolynomial (Fin n) k) R f.toRingHom.toAlgebra.toSMul :=
    (@faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin n) k) R _ _ f.toRingHom.toAlgebra).mpr hinj
  exact @normalization_step (MvPolynomial (Fin n) k) R K
    inferInstance inferInstance inferInstance
    hD hIC hN hCZ inferInstance
    f.toRingHom.toAlgebra hfin hF
    inferInstance inferInstance ((algebraMap R K).comp f.toRingHom).toAlgebra hT

namespace Chart

open Filter

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] (B : Chart G)

private lemma exists_normal :
    ∃ x, ∀ u : B.K, IsIntegral (B.O x) u → u ∈ B.O x := by
  let R := (aeval (R := ℂ) B.coord).range
  have : Algebra.FiniteType ℂ R :=
    .of_surjective _ (aeval (R := ℂ) B.coord).rangeRestrict_surjective
  have : IsFractionRing R B.K := by
    refine .of_field _ _ fun z => ?_
    obtain ⟨p, q, hq, e⟩ := B.frac z
    exact ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩, (eq_div_iff hq).mpr ((mul_comm ..).trans e)⟩
  have := normalization_finite ℂ R B.K
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := (integralClosure R B.K))
  have h : ∀ᶠ x in B.generic, ∀ i, (f i : B.K) ∈ B.O x :=
    eventually_all.mpr fun i => B.generic_sp _
  obtain ⟨x, hx, h⟩ := (B.generic_U.and h).exists
  let S := B.O x
  have hRS : R ≤ S := by rintro _ ⟨p, rfl⟩; exact (B.sp_coord_poly hx p).mem
  have hnorm (u : B.K) (hu : IsIntegral R u) : u ∈ S := by
    let v : integralClosure R B.K := ⟨u, hu⟩
    have hv : v ∈ Submodule.span R (Set.range f) := hf.symm ▸ Submodule.mem_top
    change (v : B.K) ∈ S
    clear_value v
    induction hv using Submodule.span_induction with
    | mem _ h' => obtain ⟨i, rfl⟩ := h'; exact h i
    | zero => exact S.zero_mem
    | add _ _ _ _ ha hb => exact S.add_mem ha hb
    | smul c _ _ ha => exact S.mul_mem (hRS c.2) ha
  -- S is a localization.
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  have : IsScalarTower R S B.K := .of_algebraMap_eq' rfl
  let M := (IsUnit.submonoid S).comap (algebraMap R S)
  have : IsLocalization M S := by
    refine ⟨⟨fun m => m.2, ?_, ?_⟩⟩
    · intro z
      obtain ⟨p, q, hq, e⟩ := B.frac_local hx z.2
      have t := B.sp_coord_poly hx q
      refine ⟨(⟨_, p, rfl⟩, ⟨⟨_, q, rfl⟩, ?_⟩), Subtype.ext ((mul_comm ..).trans e)⟩
      exact isUnit_iff_exists_inv.mpr
        ⟨⟨_, (t.inv hq).mem⟩, Subtype.ext (mul_inv_cancel₀ (t.ne hq))⟩
    · intro a b e
      have : a = b := Subtype.ext (congrArg (fun z : S => z.1) e)
      exact ⟨1, by rw [this]⟩
  refine ⟨x, fun u (hu : IsIntegral S u) => ?_⟩
  obtain ⟨m, hm⟩ := hu.exists_multiple_integral_of_isLocalization M u
  obtain ⟨s, e⟩ := (IsLocalization.map_units S m).exists_left_inv
  have he : (s : B.K) * (m.val : B.K) = 1 := congrArg Subtype.val e
  have hmem : (s : B.K) * ((m.val : B.K) * u) ∈ S := S.mul_mem s.2 (hnorm _ hm)
  rwa [← mul_assoc, he, one_mul] at hmem

lemma normal (x : G) (u : B.K) (hu : IsIntegral (B.O x) u) : u ∈ B.O x := by
  obtain ⟨y, hy⟩ := B.exists_normal
  choose T hT using B.exists_translate
  let a := -y + x
  have e : y + a = x := by simp [a]
  let φ : B.K →+* B.K :=
    { toFun := T a
      map_zero' := B.sp_ext (.of_forall fun _ => ⟨_, hT _ _ _ _ .zero, .zero⟩)
      map_one' := B.sp_ext (.of_forall fun _ => ⟨_, hT _ _ _ _ .one, .one⟩)
      map_add' := by
        intro r s
        apply B.sp_ext
        filter_upwards [(B.tendsto_translate a).eventually
          ((B.generic_sp r).and (B.generic_sp s))] with z h
        obtain ⟨⟨_, hr⟩, ⟨_, hs⟩⟩ := h
        exact ⟨_, hT _ _ _ _ (hr.add hs), (hT _ _ _ _ hr).add (hT _ _ _ _ hs)⟩
      map_mul' := by
        intro r s
        apply B.sp_ext
        filter_upwards [(B.tendsto_translate a).eventually
          ((B.generic_sp r).and (B.generic_sp s))] with z h
        obtain ⟨⟨_, hr⟩, ⟨_, hs⟩⟩ := h
        exact ⟨_, hT _ _ _ _ (hr.mul hs), (hT _ _ _ _ hr).mul (hT _ _ _ _ hs)⟩ }
  let ψ : B.O x →+* B.O y :=
    (φ.comp (algebraMap (B.O x) B.K)).codRestrict (B.O y) (by
      intro r
      obtain ⟨t, ht⟩ := r.2
      exact (hT a _ y t (by rw [e]; exact ht)).mem)
  obtain ⟨t, ht⟩ := hy (φ u) (hu.map_of_comp_eq ψ φ rfl)
  have e' : x + -a = y := by rw [← e, add_neg_cancel_right]
  have inv : u = T (-a) (φ u) := by
    apply B.sp_ext
    filter_upwards [B.generic_sp u] with z h
    obtain ⟨w, hw⟩ := h
    exact ⟨w, hw, hT _ _ _ _ (hT a _ _ _ (by simpa only [neg_add_cancel_right]))⟩
  rw [inv]
  exact (hT _ _ _ t (e'.symm ▸ ht)).mem

end Chart

end SAV.Projectivize

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Panels.lean -/

/-!
# Encoding a family of rational functions

Consider finitely many rational functions in `σ` variables (as a tuple,
say numerators together with a common denominator), parametrized regularly
by `G`. That is, near each point one can give the data as a nonzero tuple of
polynomials with coefficients regular on that neighborhood.

We select a finite box of monomials, such that the family can be presented
everywhere in those monomials, and **uniquely** up to scaling if one requires
regularity. Indeed, take the monomials appearing in a primitive tuple over
the function field. By normality and Gauss' lemma the primitive tuple is
itself regular everywhere (projectively).
-/

section


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable {J σ : Type}

variable (B : Chart G)

/-- Specialization coefficient-wise. -/
def SpPoly (x : G) (p : MvPolynomial σ B.K) (q : MvPolynomial σ ℂ) : Prop :=
  ∀ n, B.Sp x (p.coeff n) (q.coeff n)

namespace SpPoly

variable {B} {x : G} {p p' : MvPolynomial σ B.K} {q q' : MvPolynomial σ ℂ}

lemma add (h : B.SpPoly x p q) (h' : B.SpPoly x p' q') : B.SpPoly x (p+p') (q+q') := by
  intro n
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (h n).add (h' n)

lemma mul (h : B.SpPoly x p q) (h' : B.SpPoly x p' q') : B.SpPoly x (p*p') (q*q') := by
  classical
  intro n
  rw [coeff_mul, coeff_mul]
  exact .sum _ fun _ => (h _).mul (h' _)

lemma base (q : MvPolynomial σ ℂ) : B.SpPoly x (MvPolynomial.map (algebraMap ℂ B.K) q) q := by
  intro n
  rw [coeff_map]
  exact .const _

lemma const {u : B.K} {a : ℂ} (h : B.Sp x u a) :
    B.SpPoly (σ := σ) x (C u) (C a) := by
  classical
  intro n
  rw [coeff_C, coeff_C]
  split
  · exact h
  · exact .zero

lemma unique (h : B.SpPoly x p q) (h' : B.SpPoly x p q') : q = q' :=
  MvPolynomial.ext _ _ fun n => (h n).unique (h' n)

lemma form {t : Box J σ} {v : t.Index → B.K} {w : t.Index → ℂ}
    (h : ∀ i, B.Sp x (v i) (w i)) (j) :
    B.SpPoly x (t.form v j) (t.form w j) := by
  intro n
  by_cases hn : n ∈ t.terms j
  · rw [Box.coeff_form_mem _ _ hn, Box.coeff_form_mem _ _ hn]
    exact h _
  · rw [Box.coeff_form_notMem _ _ hn, Box.coeff_form_notMem _ _ hn]
    exact .zero

end SpPoly

variable (S : G → (J → MvPolynomial σ ℂ) → Prop)

/-- Generic solution. -/
def Solution (p : J → MvPolynomial σ B.K) : Prop :=
  ∀ᶠ x in B.generic, ∃ q, S x q ∧ ∀ j, B.SpPoly x (p j) (q j)

/-- A regularly varying line of solutions, over the field of rational
functions in `σ` variables. `S` should describe all polynomial tuples
on the line, including zero. -/
structure Moving : Prop where
  cross {x p q} : S x p → S x q → Cross p q
  saturated {x p q} : S x p → p ≠ 0 → Cross p q → S x q
  regular (x : G) : ∃ p, B.Solution S p ∧
    ∃ q, S x q ∧ q ≠ 0 ∧ ∀ j, B.SpPoly x (p j) (q j)

/-- A panel shows that a particular vector is allowable here; it must extend
as a solution vector across a translate of the chart. -/
def Shows (t : Box J σ) (x : G) (v : t.Index → ℂ) : Prop :=
  ∃ (a : G), x+a ∈ B.U ∧ ∃ P : t.Index → MvPolynomial B.ι ℂ,
    (∀ i, eval (B.c (x+a)) (P i) = v i) ∧
    ∀ y, y+a ∈ B.U → S y (t.form fun i => eval (B.c (y+a)) (P i))

/-- Panels yield well-defined projective coordinates on the whole group. -/
structure GoodBox (t : Box J σ) : Prop where
  cover (x a : G) : x+a ∈ B.U → ∃ P : t.Index → MvPolynomial B.ι ℂ,
    (fun i => eval (B.c (x+a)) (P i)) ≠ 0 ∧
    ∀ y, y+a ∈ B.U → S y (t.form fun i => eval (B.c (y+a)) (P i))
  unique {x v w} : B.Shows S t x v → B.Shows S t x w → Cross v w

namespace Moving

variable {B S}

lemma sol_cross (H : B.Moving S) {p p' : J → MvPolynomial σ B.K}
    (hp : B.Solution S p) (hp' : B.Solution S p') : Cross p p' := by
  intro i j
  ext n
  apply B.sp_ext
  filter_upwards [hp, hp'] with x h h'
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨r, hr, h'⟩ := h'
  refine ⟨_, (h i).mul (h' j) n, ?_⟩
  rw [H.cross hq hr i j]
  exact (h j).mul (h' i) n

/-- Pick a primitive vector spanning the generic solution line. -/
lemma choose_primitive [Finite J] (H : B.Moving S) :
    ∃ p, Primitive p ∧ ∀ q, B.Solution S q → Cross p q := by
  obtain ⟨r, hr, r₀, -, hne, he⟩ := H.regular 0
  have hn : r ≠ 0 := by
    rintro rfl
    apply hne
    funext j
    ext n
    specialize he j n
    simpa using he.unique (by rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact .zero)
  obtain ⟨p, hpr, hp⟩ := exists_poly_primitive r hn
  exact ⟨p, hp, fun _ h => hpr.trans (H.sol_cross hr h) hn⟩

/-- Any vector on the primitive line gives solutions wherever it specializes. -/
lemma specializes (H : B.Moving S) {r : J → MvPolynomial σ B.K}
    (hr : ∀ q, B.Solution S q → Cross r q)
    {x : G} {s : J → MvPolynomial σ ℂ} (hs : ∀ j, B.SpPoly x (r j) (s j)) : S x s := by
  obtain ⟨q, hq, q₀, hq₀, hn, he⟩ := H.regular x
  apply H.saturated hq₀ hn
  intro i j
  apply ((he i).mul (hs j)).unique
  rw [(hr q hq).symm i j]
  exact (he j).mul (hs i)

end Moving

/-- Clearing denominators: a vector of rational functions that specialize at
`x` can be represented up to scale on any chart containing `x`. -/
lemma clear {I : Type} [Finite I] {x a : G} (ha : x+a ∈ B.U)
    {u : I → B.K} {w : I → ℂ} (hw : w ≠ 0) (hu : ∀ i, B.Sp x (u i) (w i)) :
    ∃ (P : I → MvPolynomial B.ι ℂ) (s : B.K),
      (fun i => eval (B.c (x+a)) (P i)) ≠ 0 ∧
      ∀ y, y+a ∈ B.U → ∀ i, B.Sp y (s * u i) (eval (B.c (y+a)) (P i)) := by
  choose f hf he using fun i => (hu i).local_reg
  obtain ⟨P, q, hq, hP⟩ := FracAt.clear (f := fun y i => f i y) (fun i => hf i a ha)
  let e (p : MvPolynomial B.ι ℂ) := B.germ (fun y => eval (B.c (y+a)) p)
  have hs {y} (hy : y+a ∈ B.U) (p) : B.Sp y (e p) (eval (B.c (y+a)) p) :=
    (Reg.eval (B.reg_translate hy) p).sp
  simp only [poly_apply] at hq hP
  refine ⟨P, e q, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    dsimp
    rw [← hP.self_of_nhds i, ← (hu i).unique (he i).self_of_nhds]
    exact mul_ne_zero hq hi
  · intro y hy i
    have eq : e q * u i = e (P i) := by
      apply B.sp_ext
      filter_upwards [B.gen (he i), B.gen hP,
        (B.tendsto_translate a).eventually B.generic_U] with z hz hp ha
      exact ⟨_, (hs ha _).mul hz, (hp i).symm ▸ hs ha (P i)⟩
    rw [eq]
    exact hs hy _

namespace Moving

open Box

variable {B S} {p : J → MvPolynomial σ B.K}

/-- At each point a scalar multiple of the primitive vector specializes
and stays nonzero. -/
lemma rescale (H : B.Moving S) (hp : Primitive p)
    (h : ∀ q, B.Solution S q → Cross p q) (x : G) :
    ∃ (r : B.K) (w : (ofTuple p).Index → ℂ),
      w ≠ 0 ∧ ∀ i, B.Sp x (r * vec p i) (w i) := by
  classical
  obtain ⟨q, hq, q', -, hn, he⟩ := H.regular x
  obtain ⟨f, hf⟩ := hp.factor q (h q hq)
  -- Every coefficient of f works for regularity.
  have hmem (j a b) : f.coeff b * (p j).coeff a ∈ B.O x := by
    rw [mul_comm]
    exact B.normal _ _ (coeff_prod_integral (B.O x).toSubring (p j) f (fun n => by
      rw [← hf]
      exact (he j n).mem) a b)
  -- Some one must keep us nonzero.
  by_contra! bad
  have hz (j a b) : B.Sp x (f.coeff b * (p j).coeff a) 0 := by
    by_cases ha : a ∈ (p j).support
    · have hvec (i : (ofTuple p).Index) : ∃ z, B.Sp x (f.coeff b * vec p i) z := hmem _ _ _
      choose w hw using hvec
      have e : w = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := bad (f.coeff b) w hne
        exact hi (hw i)
      rw [e] at hw
      exact hw ⟨j, a, ha⟩
    · rw [notMem_support_iff.mp ha, mul_zero]
      exact .zero
  apply hn
  funext j
  ext n
  rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply (he j n).unique
  rw [hf, mul_comm, coeff_mul]
  simpa using Sp.sum (Finset.HasAntidiagonal.antidiagonal n) (fun ab => hz j ab.2 ab.1)

lemma panel_lift (hp : Primitive p) (h : ∀ q, B.Solution S q → Cross p q)
    {x : G} {v} (hv : B.Shows S (ofTuple p) x v) :
    ∃ s : B.K, ∀ i, B.Sp x (s * vec p i) (v i) := by
  obtain ⟨a, ha, P, e, hP⟩ := hv
  let u i := B.germ (fun y => eval (B.c (y+a)) (P i))
  have hu {y} (hy : y+a ∈ B.U) (i) : B.Sp y (u i) (eval (B.c (y+a)) (P i)) :=
    (Reg.eval (B.reg_translate hy) (P i)).sp
  have sol : B.Solution S ((ofTuple p).form u) :=
    ((B.tendsto_translate a).eventually B.generic_U).mono
      fun y hy => ⟨_, hP y hy, SpPoly.form (hu hy)⟩
  obtain ⟨s, hs⟩ := vec_of_cross hp (h _ sol)
  refine ⟨s, fun i => ?_⟩
  change B.Sp x ((s • vec p) i) (v i)
  rw [← hs, ← e]
  exact hu ha i

/-- Existence and uniqueness of panels for the right box. -/
theorem goodBox [Finite J] (H : B.Moving S) : ∃ t, B.GoodBox S t := by
  obtain ⟨p, hp, h⟩ := H.choose_primitive
  refine ⟨ofTuple p, ?_, ?_⟩
  · intro x a ha
    obtain ⟨r, w, hw, hr⟩ := H.rescale hp h x
    obtain ⟨P, s, hn, hP⟩ := B.clear ha hw hr
    refine ⟨P, hn, fun y hy => ?_⟩
    let u := s • r • vec p
    refine H.specializes (r := (ofTuple p).form u) ?_ (SpPoly.form (hP y hy))
    intro q hq i j
    simp only [u, form_smul, form_vec, mul_assoc]
    rw [h q hq i j]
  · intro x v w hv hw i j
    obtain ⟨r, hr⟩ := panel_lift hp h hv
    obtain ⟨s, hs⟩ := panel_lift hp h hw
    apply ((hr i).mul (hs j)).unique
    have e : r * vec p i * (s * vec p j) = r * vec p j * (s * vec p i) := by ac_rfl
    rw [e]
    exact (hr j).mul (hs i)

end Moving

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/LocalRat.lean -/

/-!
# Families with values in a rational function field

A criterion for `Moving`: near any given base point we can express the
coordinates as quotients with regular polynomial data and nonzero
denominators in the fiber.
-/

section


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable {σ F J : Type} [Field F] [Algebra ℂ F]
  (B : Chart G) (φ : MvPolynomial σ ℂ →ₐ[ℂ] F)

/-- Polynomial families near x. -/
def localPoly (x : G) : Subring (G → F) where
  carrier := {f | ∃ p, ∀ᶠ y in 𝓝 x, ∃ q, B.SpPoly y p q ∧ φ q = f y}
  zero_mem' := ⟨_, .of_forall fun _ => ⟨0, .base 0, map_zero φ⟩⟩
  one_mem' := ⟨_, .of_forall fun _ => ⟨1, .base 1, map_one φ⟩⟩; add_mem' := by
    rintro f g ⟨p, hf⟩ ⟨p', hg⟩
    refine ⟨p+p', ?_⟩
    filter_upwards [hf, hg] with y hf hg
    obtain ⟨q, h, e⟩ := hf
    obtain ⟨q', h', e'⟩ := hg
    exact ⟨_, h.add h', by rw [map_add, e, e']; rfl⟩
  neg_mem' := by
    rintro f ⟨p, hf⟩
    refine ⟨-p, ?_⟩
    filter_upwards [hf] with y hf
    obtain ⟨q, h, e⟩ := hf
    refine ⟨-q, fun n => ?_, by rw [map_neg, e]; rfl⟩
    rw [coeff_neg, coeff_neg]
    exact (h n).neg
  mul_mem' := by
    rintro f g ⟨p, hf⟩ ⟨p', hg⟩
    refine ⟨p*p', ?_⟩
    filter_upwards [hf, hg] with y hf hg
    obtain ⟨q, h, e⟩ := hf
    obtain ⟨q', h', e'⟩ := hg
    exact ⟨_, h.mul h', by rw [map_mul, e, e']; rfl⟩

/-- Local fractions in polynomial families. -/
abbrev LocalRat (x : G) : (G → F) → Prop :=
  FracAt (B.localPoly φ x).subtype x (𝓝 x)

lemma localRat_reg {x : G} {f : G → ℂ} (hf : B.Reg x f) :
    B.LocalRat φ x (fun y => algebraMap ℂ F (f y)) := by
  refine FracAt.base (φ := (B.localPoly φ x).subtype) ⟨_, C (B.germ f), ?_⟩
  filter_upwards [hf.eventually] with y hy
  exact ⟨C (f y), .const hy.sp, φ.commutes _⟩

lemma localRat_const (h : ∀ a, ∃ p q, φ q ≠ 0 ∧ φ q * a = φ p) (x : G) (a : F) :
    B.LocalRat φ x (fun _ => a) := by
  obtain ⟨p, q, hq, e⟩ := h a
  let u (r) : B.localPoly φ x :=
    ⟨fun _ => φ r, _, .of_forall fun _ => ⟨r, .base r, rfl⟩⟩
  exact ⟨u p, u q, hq, .of_forall fun _ => e⟩

lemma moving_of_localRat [Finite J] (hinj : Function.Injective φ)
    (s : G → J → F) (hne : ∀ x, s x ≠ 0)
    (hs : ∀ x j, B.LocalRat φ x (fun y => s y j)) :
    B.Moving (fun x p => Cross (s x) (φ ∘ p)) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro x p q hp hq i j
    apply hinj
    rw [map_mul, map_mul]
    exact hp.symm.trans hq (hne x) i j
  · intro x p q hp hn h
    refine hp.trans (w := φ ∘ q) ?_ ?_
    · intro i j
      exact (map_mul φ _ _).symm.trans ((congrArg φ (h i j)).trans (map_mul φ _ _))
    · intro e
      apply hn
      funext i
      exact hinj ((congrFun e i).trans (map_zero φ).symm)
  · obtain ⟨P, Q, hQ, h⟩ := FracAt.clear (hs x)
    choose p hp using fun j => (P j).property
    have hsol : ∀ᶠ y in 𝓝 x, ∃ q, Cross (s y) (φ ∘ q) ∧
        (Q.val y ≠ 0 → q ≠ 0) ∧ ∀ j, B.SpPoly y (p j) (q j) := by
      filter_upwards [eventually_all.mpr hp, h] with y hy h
      choose q hq eq using hy
      have e (j) : φ (q j) = s y j * Q.val y :=
        (eq j).trans (((h j).symm).trans (mul_comm ..))
      refine ⟨q, .of_mul _ e, fun hn he => ?_, hq⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hne y)
      exact mul_ne_zero hj hn ((e j).symm.trans (by rw [he, Pi.zero_apply, map_zero]))
    obtain ⟨q, hq, hn, he⟩ := hsol.self_of_nhds
    refine ⟨p, ?_, q, hq, hn hQ, he⟩
    filter_upwards [B.gen hsol] with y hy
    obtain ⟨r, hr, -, he⟩ := hy
    exact ⟨r, hr, he⟩

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Cramer.lean -/

/-!
# Passing to coordinates of a finite field extension
-/

namespace SAV.Projectivize.FracAt

open Module Filter

variable {X R F I : Type*} [CommRing R] [Field F] [Fintype I]
  {φ : R →+* X → F} {l : Filter X} {x : X}

private lemma det [DecidableEq I] {A : X → Matrix I I F}
    (h : ∀ i j, FracAt φ x l (fun y => A y i j)) :
    FracAt φ x l (fun y => (A y).det) := by
  let S : Subring (X → F) :=
    { carrier := {f | FracAt φ x l f}
      zero_mem' := zero
      one_mem' := one, add_mem' := add
      mul_mem' := mul
      neg_mem' := fun hf => by simpa using mul (base (-1)) hf }
  let M : Matrix I I S := Matrix.of fun i j => ⟨_, h i j⟩
  suffices (fun y => (A y).det) = M.det.val by rw [this]; exact M.det.property
  funext y
  exact (((Pi.evalRingHom (fun _ : X => F) y).comp S.subtype).map_det M).symm

private lemma cramer [DecidableEq I] (hx : pure x ≤ l) {A : X → Matrix I I F}
    {v w : X → I → F}
    (hA : ∀ i j, FracAt φ x l (fun y => A y i j)) (hd : (A x).det ≠ 0)
    (hw : ∀ i, FracAt φ x l (fun y => w y i))
    (he : ∀ᶠ y in l, (A y).mulVec (v y) = w y)
    (i) : FracAt φ x l (fun y => v y i) := by
  have h : FracAt φ x l (fun y => ((A y).updateCol i (w y)).det) := by
    refine det (A := fun y => (A y).updateCol i (w y)) (fun j k => ?_)
    by_cases e : k = i
    · simpa only [e, Matrix.updateCol_self] using hw j
    · simpa only [Matrix.updateCol_ne e] using hA j k
  apply cancel hx (det hA) hd
  refine h.congr ?_
  filter_upwards [he] with y e
  rw [← Matrix.cramer_apply, ← e, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- Given a quotient in an extension field, the coordinates stay representable
by fractions if the numerator and denominator coordinates are (also after
multiplication by constants). -/
lemma field_cramer {K : Type*} [Field K] [Algebra F K] (b : Basis I F K)
    (hx : pure x ≤ l) {f g r : X → K}
    (hg : ∀ i a, FracAt φ x l (fun y => b.coord i (g y * a))) (hn : g x ≠ 0)
    (hr : ∀ i a, FracAt φ x l (fun y => b.coord i (r y * a)))
    (he : ∀ᶠ y in l, g y * f y = r y) (i) :
    FracAt φ x l (fun y => b.coord i (f y)) := by
  classical
  let A (y : X) : Matrix I I F :=
    Matrix.of fun i j => b.coord i (g y * ((g x)⁻¹ * b j))
  have h : A x = 1 := by
    ext i j
    simp only [A, Matrix.of_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, Basis.coord_apply,
      Basis.repr_self_apply, Matrix.one_apply]
    rw [eq_comm (a := j)]
  refine cramer hx (A := A) (v := fun y i => b.repr (f y) i) (w := fun y i =>
    b.coord i (r y * (g x)⁻¹)) (fun i j => hg i _) (by simp [h]) (fun i => hr i _) ?_ i
  filter_upwards [he] with y e
  funext k
  change ∑ j, b.coord k (g y * ((g x)⁻¹ * b j)) * b.repr (f y) j = _
  have eq : r y * (g x)⁻¹ = g y * ((g x)⁻¹ * ∑ j, b.repr (f y) j • b j) := by
    rw [Basis.sum_repr, ← e]
    ac_rfl
  rw [eq, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

end SAV.Projectivize.FracAt

end Conjectures.Bsd.ShaAvProjectivizeV1

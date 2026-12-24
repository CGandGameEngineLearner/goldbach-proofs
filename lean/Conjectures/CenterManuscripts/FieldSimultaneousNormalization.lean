import Mathlib

/-!
Normal projective coordinates over a field of characteristic zero.
We will only need finite generation as a field. No hypothesis on plane
equations, geometric irreducibility or dimension will enter.

The motivating projective model is in Taoyu Zhu, Hilbert's Tenth Problem
in Two Variables, §2 (curves.tex, 53bd725dcc). See also Stacks 0BXR for
classical finite normalization. Here we work directly with equations for
affine generators to control the original charts and the covering ideal.
-/

noncomputable section
namespace ProjectiveAtlas

open scoped nonZeroDivisors

variable {K F : Type} [Field K] [Field F] [Algebra K F]

lemma fractions {U : Set F} (h : IntermediateField.adjoin K U = ⊤) :
    IsFractionRing (Algebra.adjoin K U) F := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a, ha, b, hb, he⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show x ∈ IntermediateField.adjoin K U by rw [h]; trivial)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, he⟩

/-- Finite normalization in a fraction field, via a polynomial subring
and separability of the resulting finite field extension. -/
lemma finite_normalization (K R : Type) [Field K] [CharZero K] [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] [Algebra R F] [IsFractionRing R F] :
    Module.Finite R (integralClosure R F) := by
  obtain ⟨n, g, hi, hf⟩ := exists_finite_inj_algHom_of_fg K R
  let A := MvPolynomial (Fin n) K
  let : Algebra A R := g.toRingHom.toAlgebra
  have : Module.Finite A R := hf
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hi
  let : Algebra A F := ((algebraMap R F).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    ((IsFractionRing.injective R F).comp hi)
  let : Algebra (FractionRing A) F := FractionRing.liftAlgebra A F
  have : IsScalarTower A (FractionRing A) F := by infer_instance
  have : FiniteDimensional (FractionRing A) F := Module.Finite.of_isLocalization A R A⁰
  let C := integralClosure R F
  let : Algebra A C := ((algebraMap R C).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A C F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegralClosure C A F := by
    refine ⟨Subtype.val_injective, ?_⟩
    intro x
    exact ⟨fun h => ⟨⟨x, h.tower_top⟩, rfl⟩,
      fun ⟨c, he⟩ => he ▸ isIntegral_trans (R := A) (A := R) (c : F) c.property⟩
  have : Module.Finite A C := IsIntegralClosure.finite A (FractionRing A) F C
  exact Module.Finite.of_restrictScalars_finite A R C

def normalize (R : Subalgebra K F) : Subalgebra K F :=
  (integralClosure R F).restrictScalars K

lemma mem_normalize {R : Subalgebra K F} {x : F} :
    x ∈ normalize R ↔ IsIntegral R x := Iff.rfl

lemma le_normalize (R : Subalgebra K F) : R ≤ normalize R :=
  fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

lemma normal (R : Subalgebra K F) (x : F) (h : IsIntegral (normalize R) x) :
    x ∈ normalize R := by
  change IsIntegral (integralClosure R F) x at h
  exact isIntegral_trans (R := R) (A := integralClosure R F) x h

lemma finite_generators [CharZero K] {U : Set F} (hU : U.Finite)
    (h : IntermediateField.adjoin K U = ⊤) :
    (normalize (Algebra.adjoin K U)).FG := by
  let R := Algebra.adjoin K U
  have : IsFractionRing R F := fractions h
  have hR : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite hU
  have : Module.Finite R (integralClosure R F) := finite_normalization K R
  apply (Subalgebra.fg_iff_finiteType _).mpr
  change Algebra.FiniteType K (integralClosure R F)
  exact Algebra.FiniteType.trans hR (by infer_instance)

open scoped Pointwise

variable (K) in
def chart (U : Set F) (a : F) : Subalgebra K F :=
  Algebra.adjoin K ((fun b => b / a) '' U)

lemma ratio {U : Set F} {a b : F} (hb : b ∈ U) : b / a ∈ chart K U a :=
  Algebra.subset_adjoin ⟨b, hb, rfl⟩

lemma finite_words {U : Set F} (hU : U.Finite) (D : ℕ) : (U ^ D).Finite := by
  induction D with
  | zero => rw [pow_zero, ← Set.singleton_one]; exact Set.finite_singleton 1
  | succ D ih =>
    rw [pow_succ]
    exact ih.mul hU

/-- The denominator of a polynomial in the ratios can be homogenized
to every sufficiently large degree, with no degree choice built into the chart. -/
lemma homogenize {U : Set F} {a x : F} (ha : a ∈ U) (ha0 : a ≠ 0)
    (hx : x ∈ chart K U a) :
    ∃ n : ℕ, ∀ D ≥ n, a^D * x ∈ Submodule.span K (U^D) := by
  change x ∈ Algebra.adjoin K _ at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    refine ⟨1, ?_⟩
    rintro (_|d) hd
    · omega
    rw [pow_succ a, mul_assoc, mul_div_cancel₀ _ ha0, pow_succ U]
    exact Submodule.subset_span (Set.mul_mem_mul (Set.pow_mem_pow ha) hb)
  | algebraMap c =>
    refine ⟨0, fun D _ => ?_⟩
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.pow_mem_pow ha))
  | add x y _ _ ih jh =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := jh
    refine ⟨max n m, fun D hD => ?_⟩
    rw [mul_add]
    exact Submodule.add_mem _ (hn D (by omega)) (hm D (by omega))
  | mul x y _ _ ih jh =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := jh
    refine ⟨n + m, fun D hD => ?_⟩
    rw [show D = n + (D - n) by omega, pow_add, pow_add, ← Submodule.span_mul_span,
      mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (hn n le_rfl) (hm _ (by omega))

section Monic
open Polynomial

/-- All nonleading coefficients are stored in the ambient field to make
changes of the chart ring independent of the polynomial coefficient type. -/
def Relation (x : F) {n : ℕ} (c : Fin n → F) : Prop :=
  x ^ n = ∑ i, c i * x ^ i.val

theorem relation_iff {R : Subalgebra K F} {x : F} :
    IsIntegral R x ↔ ∃ (n : ℕ) (c : Fin n → F), (∀ i, c i ∈ R) ∧ Relation x c := by
  constructor
  · rintro ⟨p, hp, hx⟩
    change eval₂ (algebraMap R F) x p = 0 at hx
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at hx
    refine ⟨p.natDegree, fun i => -((p.coeff i.val : R) : F),
      fun i => R.neg_mem (p.coeff i.val).property, ?_⟩
    unfold Relation
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [← Fin.sum_univ_eq_sum_range] at hx
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hx)
  · rintro ⟨n, c, hc, hx⟩
    let f (i : Fin n) := C (⟨c i, hc i⟩ : R) * X ^ i.val
    refine ⟨X^n - ∑ i, f i, monic_X_pow_sub ?_, ?_⟩
    · apply lt_of_le_of_lt (degree_sum_le _ _)
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (n : ℕ))).mpr
      exact fun i _ => lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr i.isLt)
    · change aeval x (X^n - ∑ i, f i) = 0
      simp only [f, map_sub, map_sum, map_pow, aeval_X, map_mul, aeval_C, sub_eq_zero]
      exact hx

theorem Relation.scale {n : ℕ} {c : Fin n → F} {x : F} (h : Relation x c) (d : F) :
    Relation (d*x) (fun i => d^(n-i.val) * c i) := by
  unfold Relation at *
  rw [mul_pow, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel i.isLt.le]

theorem scale_integral {R : Subalgebra K F} {n : ℕ} {c : Fin n → F} {x d : F}
    (h : Relation x c) (hd : d ∈ R) (hc : ∀ i, d * c i ∈ R) :
    IsIntegral R (d*x) := by
  refine relation_iff.mpr ⟨n, _, ?_, h.scale d⟩
  intro i
  rw [show n - i.val = n - i.val - 1 + 1 by omega, pow_succ, mul_assoc]
  exact R.mul_mem (R.pow_mem hd _) (hc i)
end Monic


lemma ratios_in_span {U : Set F} {b z : F} {S : Submodule K F}
    (h : ∀ u ∈ U, u / b ∈ S) (hz : z ∈ Submodule.span K U) : z / b ∈ S := by
  induction hz using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => simpa only [zero_div] using S.zero_mem
  | add x y _ _ hx hy => rw [add_div]; exact S.add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc, ← Algebra.smul_def]
    exact S.smul_mem c hx

lemma word_ratio {U : Set F} {b w : F} {D : ℕ} (hw : w ∈ U^D) :
    w / b^D ∈ chart K U b := by
  induction D generalizing w with
  | zero =>
    rw [pow_zero, Set.mem_one] at hw
    rw [hw, pow_zero, div_one]
    exact (chart K U b).one_mem
  | succ D ih =>
    rw [pow_succ, Set.mem_mul] at hw
    obtain ⟨v,hv,u,hu,rfl⟩ := hw
    rw [pow_succ, ← div_mul_div_comm]
    exact (chart K U b).mul_mem (ih hv) (ratio hu)

lemma span_ratio {U : Set F} {b w : F} {D : ℕ} (hw : w ∈ Submodule.span K (U^D)) :
    w / b^D ∈ chart K U b :=
  ratios_in_span (S := (chart K U b).toSubmodule) (fun _ h => word_ratio h) hw

lemma clear {U : Set F} {a x b : F} (ha : a ∈ U) (ha0 : a ≠ 0)
    (hx : x ∈ chart K U a) :
    ∃ n : ℕ, (a/b)^n * x ∈ chart K U b := by
  obtain ⟨n, hn⟩ := homogenize ha ha0 hx
  refine ⟨n, ?_⟩
  rw [div_pow, div_mul_eq_mul_div]
  exact span_ratio (hn n le_rfl)

def BoundedEquation (K : Type) [Field K] [Algebra K F]
    (U : Set F) (a g : F) (D : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → F), (∀ i, a^D * c i ∈ Submodule.span K (U^D)) ∧ Relation g c

lemma bounded_equation {U : Set F} {a g : F} (ha : a ∈ U) (ha0 : a ≠ 0)
    (hg : IsIntegral (chart K U a) g) :
    ∃ m : ℕ, ∀ D ≥ m, BoundedEquation K U a g D := by
  obtain ⟨n, c, hc, h⟩ := relation_iff.mp hg
  choose m hm using fun i => homogenize ha ha0 (hc i)
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  exact ⟨M, fun D hD => ⟨n, c, fun i => hm i D ((hM (Set.mem_range_self i)).trans hD), h⟩⟩

lemma integral_change {U : Set F} {a b g : F} {D : ℕ} (ha : a ∈ U)
    (h : BoundedEquation K U a g D) :
    IsIntegral (chart K U b) ((a/b)^D * g) := by
  obtain ⟨n, c, hc, hh⟩ := h
  apply scale_integral hh ((chart K U b).pow_mem (ratio ha) D)
  intro i
  rw [div_pow, div_mul_eq_mul_div]
  exact span_ratio (hc i)

def IsNormal (R : Subalgebra K F) : Prop := ∀ x : F, IsIntegral R x → x ∈ R

/-- Normality of one chart puts a power of its coordinate ratio into
the denominator ideal in every other chart. -/
theorem clear_integral {U : Set F} {a b x : F} (ha : a ∈ U) (ha0 : a ≠ 0)
    (hb : b ∈ U) (hb0 : b ≠ 0) (hN : IsNormal (chart K U b))
    (hx : IsIntegral (chart K U a) x) :
    ∃ m : ℕ, (b/a)^m * x ∈ chart K U a := by
  obtain ⟨n, hn⟩ := bounded_equation ha ha0 hx
  have hy := hN _ (integral_change ha (hn n le_rfl))
  obtain ⟨m, hm⟩ := clear (b := a) hb hb0 hy
  have h := (chart K U a).mul_mem ((chart K U a).pow_mem (ratio hb) n) hm
  refine ⟨m, ?_⟩
  rw [mul_left_comm, ← mul_assoc ((b/a)^n), ← mul_pow, div_mul_div_cancel₀ ha0,
    div_self hb0, one_pow, one_mul] at h
  exact h

/-- The ideal of denominators of x. -/
def denominators (R : Subalgebra K F) (x : F) : Ideal R := by
  refine ⟨⟨⟨{d : R | (d : F)*x ∈ R}, ?_⟩, ?_⟩, ?_⟩
  · intro a b ha hb
    change ((a : F) + b)*x ∈ R
    rw [add_mul]
    exact R.add_mem ha hb
  · change (0 : F)*x ∈ R
    rw [zero_mul]
    exact R.zero_mem
  · intro a b hb
    change ((a : F) * b)*x ∈ R
    rw [mul_assoc]
    exact R.mul_mem a.property hb

def patch (R : Subalgebra K F) (J : Ideal R) : Submodule K F :=
  (J.radical.restrictScalars K).map R.val.toLinearMap

lemma of_patch {R : Subalgebra K F} {J : Ideal R} {v : F} (h : v ∈ patch R J) : v ∈ R := by
  obtain ⟨x, _, rfl⟩ := h
  exact x.property

lemma in_patch {R : Subalgebra K F} {J : Ideal R} {v : R} :
    (v : F) ∈ patch R J ↔ v ∈ J.radical := by
  constructor
  · rintro ⟨x, hx, he⟩
    have h : x = v := Subtype.ext he
    exact h ▸ (show x ∈ J.radical from hx)
  · intro h
    exact ⟨v, h, rfl⟩

lemma patch_mul {R : Subalgebra K F} {J : Ideal R} {y z : F} (hy : y ∈ R)
    (hz : z ∈ patch R J) : y * z ∈ patch R J := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨⟨y, hy⟩ * w, J.radical.mul_mem_left _ hw, rfl⟩

lemma patch_pow {R : Subalgebra K F} {J : Ideal R} {y : F} {d : ℕ} (hy : y ∈ R)
    (h : y^d ∈ patch R J) : y ∈ patch R J := by
  let v : R := ⟨y, hy⟩
  exact (in_patch (v := v)).mpr (Ideal.mem_radical_of_pow_mem
    ((in_patch (v := v^d)).mp h))

/-- A mixed monomial vanishes in the radical if all the pure powers do:
take its D-th power and group the factors by letter. -/
lemma word_patch {U : Set F} {D : ℕ} {R : Subalgebra K F} {t : F} {J : Ideal R}
    (h : ∀ u ∈ U, u^D / t ∈ patch R J) {n : ℕ} {w : F} (hw : w ∈ U^n) :
    w^D / t^n ∈ R ∧ (0 < n → w^D / t^n ∈ patch R J) := by
  induction n generalizing w with
  | zero =>
    rw [pow_zero, Set.mem_one] at hw
    simp [hw]
  | succ n ih =>
    rw [pow_succ, Set.mem_mul] at hw
    obtain ⟨v, hv, u, hu, rfl⟩ := hw
    rw [mul_pow, pow_succ t, ← div_mul_div_comm]
    have e := patch_mul (ih hv).1 (h u hu)
    exact ⟨of_patch e, fun _ => e⟩

def Extra (K : Type) [Field K] [Algebra K F] (U : Set F) (D : ℕ) (t : F) : Prop :=
  ∃ a ∈ U, ∃ g, t = a^D * g ∧ BoundedEquation K U a g D

lemma pure_cover {U V : Set F} {D : ℕ} (hD : 0 < D)
    (base : U^D ⊆ V) (descr : ∀ t ∈ V, t ∈ U^D ∨ Extra K U D t)
    {t : F} (ht : t ∈ V) (ht0 : t ≠ 0) :
    Ideal.span {v : chart K V t | ∃ u ∈ U, (v : F) = u^D/t} = ⊤ := by
  let R := chart K V t
  let J := Ideal.span {v : R | ∃ u ∈ U, (v : F) = u^D/t}
  have h (u : F) (hu : u ∈ U) : u^D/t ∈ patch R J := by
    let r : R := ⟨u^D/t, ratio (base (Set.pow_mem_pow hu))⟩
    apply (in_patch (v := r)).mpr
    exact Ideal.le_radical (Ideal.subset_span ⟨u, hu, rfl⟩)
  suffices h1 : 1 ∈ patch R J by
    obtain ⟨n, hn⟩ := (in_patch (v := (1 : R))).mp h1
    apply (Ideal.eq_top_iff_one J).mpr
    simpa using hn
  have hw (w : F) (hw : w ∈ U^D) : w/t ∈ patch R J := by
    apply patch_pow (d := D) (ratio (base hw))
    rw [div_pow]
    exact (word_patch h hw).2 hD
  rcases descr t ht with hw' | ⟨a, ha, g, he, n, c, hc, hrel⟩
  · simpa only [div_self ht0] using hw t hw'
  · let d := a^D / t
    have hd : d ∈ R := of_patch (h a ha)
    have h1 : d*g = 1 := by
      dsimp [d]
      rw [div_mul_eq_mul_div, ← he, div_self ht0]
    have hh := hrel.scale d
    unfold Relation at hh
    rw [h1, one_pow] at hh
    rw [hh]
    apply Submodule.sum_mem
    intro i _
    simp only [one_pow, mul_one]
    rw [show n-i.val = n-i.val-1+1 by omega, pow_succ, mul_assoc]
    apply patch_mul (R.pow_mem hd _)
    dsimp only [d]
    rw [div_mul_eq_mul_div]
    exact ratios_in_span hw (hc i)

lemma chart_bound {U V : Set F} {D : ℕ}
    (descr : ∀ t ∈ V, t ∈ U^D ∨ Extra K U D t) (b : F) :
    chart K V (b^D) ≤ normalize (chart K U b) := by
  apply Algebra.adjoin_le
  rintro _ ⟨t, ht, rfl⟩
  rcases descr t ht with hw | ⟨a, ha, g, rfl, h⟩
  · exact le_normalize _ (word_ratio hw)
  · have hm := integral_change (b := b) ha h
    rwa [div_pow, div_mul_eq_mul_div] at hm

/-- A check on the distinguished charts and unit ideal certificates suffices
for any proposed finite model, regardless of how its coordinates were obtained. -/
theorem normal_of_cover {U V : Set F} {D : ℕ} (hD : 0 < D)
    (base : ∀ b ∈ U, b^D ∈ V)
    (full : ∀ b ∈ U, b ≠ 0 → IsNormal (chart K V (b^D)))
    {t : F} (ht : t ∈ V) (ht0 : t ≠ 0)
    (cover : Ideal.span {v : chart K V t | ∃ u ∈ U, (v : F) = u^D/t} = ⊤) :
    IsNormal (chart K V t) := by
  intro x hx
  let J := denominators (chart K V t) x
  have hs : ⊤ ≤ J.radical := by
    rw [← cover]
    apply Ideal.span_le.mpr
    rintro r ⟨b,hb,he⟩
    by_cases hb0 : b = 0
    · have hz : r = 0 := Subtype.ext (by simpa [hb0, zero_pow hD.ne'] using he)
      rw [hz]
      exact J.radical.zero_mem
    obtain ⟨m, hm⟩ := clear_integral ht ht0 (base b hb) (pow_ne_zero _ hb0) (full b hb hb0) hx
    exact ⟨m, show (r : F)^m * x ∈ chart K V t by rwa [he]⟩
  obtain ⟨n, hn⟩ := hs (show (1 : chart K V t) ∈ (⊤ : Ideal (chart K V t)) by trivial)
  change (1 : F)^n * x ∈ chart K V t at hn
  simpa using hn

lemma generate_ratios {U : Set F} (hu : (1 : F) ∈ U)
    (h : IntermediateField.adjoin K U = ⊤) {a : F} (ha : a ≠ 0) :
    IntermediateField.adjoin K ((fun b => b / a) '' U) = ⊤ := by
  apply top_unique
  conv_lhs => rw [← h]
  apply IntermediateField.adjoin_le_iff.mpr
  intro u hu'
  let L := IntermediateField.adjoin K ((fun b => b / a) '' U)
  have hin (v : F) (hv : v ∈ U) : v / a ∈ L :=
    IntermediateField.subset_adjoin K _ ⟨v, hv, rfl⟩
  have hm := L.div_mem (hin u hu') (hin 1 hu)
  change u ∈ L
  simpa only [div_div_div_cancel_right₀ ha, div_one] using hm

/-- A common degree for the integral generators on all standard charts. -/
theorem choose_sections [CharZero K] {U : Set F} (hU : U.Finite) (h1 : (1 : F) ∈ U)
    (h : IntermediateField.adjoin K U = ⊤) :
    ∃ (D : ℕ) (V : Set F), 0 < D ∧ V.Finite ∧ U^D ⊆ V ∧
      (∀ t ∈ V, t ∈ U^D ∨ Extra K U D t) ∧
      (∀ b ∈ U, b ≠ 0 → normalize (chart K U b) ≤ chart K V (b^D)) := by
  classical
  let B := {b : F | b ∈ U ∧ b ≠ 0}
  have : Finite B := (hU.sep (fun b => b ≠ 0)).to_subtype
  have hfg (b : B) : (normalize (chart K U b)).FG :=
    finite_generators (hU.image _) (generate_ratios h1 h b.property.2)
  choose G hG gen using fun b => Subalgebra.fg_def.mp (hfg b)
  have (b : B) : Finite (G b) := (hG b).to_subtype
  let I := Σ b : B, ↥(G b)
  have hg (i : I) : IsIntegral (chart K U i.1.val) i.2.val := by
    apply mem_normalize.mp
    rw [← gen i.1]
    exact Algebra.subset_adjoin i.2.property
  choose m hm using fun i : I =>
    bounded_equation i.1.property.1 i.1.property.2 (hg i)
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  let D := M+1
  let f (i : I) : F := i.1.val ^ D * i.2.val
  let V := U^D ∪ Set.range f
  refine ⟨D, V, Nat.succ_pos _, (finite_words hU D).union (Set.finite_range f),
    Set.subset_union_left, ?_, ?_⟩
  · rintro t (hw | ⟨i, rfl⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨i.1.val, i.1.property.1, i.2.val, rfl,
        hm i D ((hM (Set.mem_range_self i)).trans (Nat.le_succ _))⟩
  · intro b hb hb0
    let j : B := ⟨b, hb, hb0⟩
    change normalize (chart K U j.val) ≤ chart K V (b^D)
    rw [← gen j]
    apply Algebra.adjoin_le
    intro g hmem
    have hfg : b^D * g ∈ V := Or.inr ⟨⟨j, g, hmem⟩, rfl⟩
    have hh : b^D * g / b^D ∈ chart K V (b^D) := ratio hfg
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero D hb0)] at hh

lemma product_mem {U : Set F} {d : ℕ} (w : Fin d → F) (hw : ∀ i, w i ∈ U) :
    (∏ i, w i) ∈ U^d := by
  induction d with
  | zero => simp [Finset.prod_of_isEmpty]
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Set.mul_mem_mul (hw 0) (ih (fun i => w i.succ) (fun i => hw _))

lemma retains {U : Set F} (h1 : (1 : F) ∈ U) {d : ℕ} (hd : 0 < d) : U ⊆ U^d := by
  intro u hu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ]
  have hone : 1 ∈ U^m := by simpa only [one_pow] using Set.pow_mem_pow (n := m) h1
  simpa only [one_mul] using Set.mul_mem_mul hone hu

end ProjectiveAtlas
end

open ProjectiveAtlas

theorem Conjectures.CenterManuscripts.FieldSimultaneousNormalization : (by
  classical
  exact ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
      (U : Set F), U.Finite → 1 ∈ U → IntermediateField.adjoin K U = ⊤ →
    let A := fun (S : Set F) (b : F) => Algebra.adjoin K ((fun u => u / b) '' S)
    ∃ (D : ℕ) (V : Set F), 0 < D ∧ V.Finite ∧ U ⊆ V ∧
      (∀ w : Fin D → F, (∀ i, w i ∈ U) → (∏ i, w i) ∈ V) ∧
      (∀ a ∈ U, a ≠ 0 → ∀ x : F, (x ∈ A V (a^D) ↔ IsIntegral (A U a) x)) ∧
      ∀ t ∈ V, t ≠ 0 → (∀ x : F, IsIntegral (A V t) x → x ∈ A V t) ∧
        Ideal.span {v : A V t | ∃ a ∈ U, (v : F) = a^D/t} = ⊤) := by
  intro K F _ _ _ _ U hU h1 hgen A
  obtain ⟨D,V,hD,hV,base,descr,full⟩ := choose_sections hU h1 hgen
  have heq (b : F) (hb : b ∈ U) (hb0 : b ≠ 0) :
      chart K V (b^D) = normalize (chart K U b) :=
    le_antisymm (chart_bound descr b) (full b hb hb0)
  refine ⟨D,V,hD,hV,(retains h1 hD).trans base,
    fun w hw => base (product_mem w hw), ?_, ?_⟩
  · intro a ha ha0 x
    change x ∈ chart K V (a^D) ↔ IsIntegral (chart K U a) x
    rw [heq a ha ha0]
    exact mem_normalize
  · intro t ht ht0
    have hcov := pure_cover hD base descr ht ht0
    refine ⟨normal_of_cover hD (fun b hb => base (Set.pow_mem_pow hb)) ?_ ht ht0 hcov, hcov⟩
    intro b hb hb0
    rw [heq b hb hb0]
    exact normal _

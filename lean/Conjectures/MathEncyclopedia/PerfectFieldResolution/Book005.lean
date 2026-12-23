import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.Analysis.Nonarchimedean.BerkovichSpectrum.Idempotents
section
/-!
# Idempotents and clopen subsets of the Berkovich spectrum

We prove in characteristic `p` that absence of nontrivial idempotents implies
preconnectedness of the Berkovich spectrum, for a nonarchimedean Banach ring.
The spectrum `BerkovichSpectrum R` consists of multiplicative seminorms bounded above
by the given norm, with its usual topology. The main result is
`BerkovichSpectrum.preconnected`.

The proof is elementary, using Laurent covers and reduction.

1. Work algebraically. On a ring with prescribed upper bounds (closed under
   multiplication), if a function has absolute value strictly less than `1`
   for every seminorm respecting these bounds, then it has some `p`-power which
   is a sum of terms of prescribed bound strictly less than `1`. This follows
   by constructing the largest allowed submultiplicative seminorm, then computing
   the spectral radius.
2. A Laurent cover (inner/outer depending on the size of one function) amounts
   to adjoining a bound and/or an inverse. If two functions differ by something
   strictly small on the intersection, raise them to the same high `p`-power;
   then the difference can be split between the two pieces with strict bounds
   (by the previous step, splitting the Laurent powers by sign). Thus a binary
   partition which can be represented on each piece modulo strict errors can be
   represented globally modulo strict errors.
3. Using compactness and the definition of the topology, a binary clopen
   partition can be refined by a finite sequence of Laurent covers.
   Thus every such partition is cut out by one function modulo strict errors.
   By taking Frobenius powers and passing to the limit we obtain an idempotent.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace OAI.Analysis.Nonarchimedean

universe u

namespace BerkovichSpectrum

/-- A presentation by inequalities stable under product. -/
structure Bounds (R : Type u) [CommRing R] where
  cost : R → ℝ≥0 → Prop
  exists_cost (x : R) : ∃ r, cost x r
  one : cost 1 1
  mul {x y : R} {r s : ℝ≥0} : cost x r → cost y s → cost (x * y) (r * s)

variable {R : Type u} [CommRing R]

namespace Bounds

variable (G : Bounds R)

def Admits (v : Valuation R ℝ≥0) : Prop := ∀ x r, G.cost x r → v x ≤ r

/-! If every admissible seminorm takes value less than one on an element,
all sufficiently high powers are sums of terms whose prescribed bounds are less than one. -/

inductive Span (r : ℝ≥0) : R → Prop where
| zero : Span r 0
| term {x c} : G.cost x c → c ≤ r → Span r x
| sub {x y} : Span r x → Span r y → Span r (x - y)

variable {G} {r s : ℝ≥0} {x y : R}

lemma Span.mono (hx : G.Span r x) (h : r ≤ s) : G.Span s x := by
  induction hx with
  | zero => exact .zero
  | term a b => exact .term a (b.trans h)
  | sub _ _ a b => exact .sub a b

lemma Span.mul (hx : G.Span r x) (hy : G.Span s y) : G.Span (r * s) (x * y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | term a b =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | term c d => exact .term (G.mul a c) (mul_le_mul' b d)
    | sub _ _ c d => rw [mul_sub]; exact .sub c d
  | sub _ _ a b => rw [sub_mul]; exact .sub a b

theorem eventually_pow_mem_span {z : R} (hz : ∀ v, G.Admits v → v z < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ c < 1, G.Span c (z ^ n) := by
  let s (x : R) : Set ℝ≥0 := {r | G.Span r x}
  let f x := sInf (s x)
  have f_le {x r} (hx : G.Span r x) : f x ≤ r :=
    csInf_le (OrderBot.bddBelow (s x)) hx
  have lt {x r} (h : f x < r) : ∃ c < r, G.Span c x := by
    obtain ⟨c, hc⟩ := G.exists_cost x
    obtain ⟨a, ha, ha'⟩ := (csInf_lt_iff (OrderBot.bddBelow (s x))
      ⟨c, Span.term hc le_rfl⟩).mp h
    exact ⟨a, ha', ha⟩
  have gt {x r} (h : f x < r) : G.Span r x := by
    obtain ⟨_, hc, h⟩ := lt h
    exact h.mono hc.le
  have zero : f 0 = 0 := le_antisymm (f_le .zero) zero_le
  have sub x y : f (x - y) ≤ max (f x) (f y) :=
    le_of_forall_gt_imp_ge_of_dense fun _ hr ↦
      f_le (.sub (gt (max_lt_iff.mp hr).1) (gt (max_lt_iff.mp hr).2))
  have neg_le x : f (-x) ≤ f x := by simpa [zero] using sub 0 x
  have neg x : f (-x) = f x :=
    le_antisymm (neg_le x) (by simpa using neg_le (-x))
  have add x y : f (x + y) ≤ max (f x) (f y) := by simpa [neg] using sub x (-y)
  have mul x y : f (x * y) ≤ f x * f y := by
    have t x : Tendsto id (𝓝[>] (f x)) (𝓝 (f x)) := tendsto_id'.mpr nhdsWithin_le_nhds
    refine ge_of_tendsto ((t x).mul tendsto_const_nhds)
      (mem_of_superset self_mem_nhdsWithin fun a ha ↦ ?_)
    change f (x * y) ≤ a * f y
    exact ge_of_tendsto (tendsto_const_nhds.mul (t y))
      (mem_of_superset self_mem_nhdsWithin fun b hb ↦ f_le ((gt ha).mul (gt hb)))
  let g : AddGroupSeminorm R := {
    toFun x := f x
    map_zero' := by simp [zero]
    neg' x := by rw [neg]
  , add_le' x y := by
      rw [← NNReal.coe_add]
      exact NNReal.coe_le_coe.mpr ((add x y).trans (max_le (by simp) (by simp))) }
  let : SeminormedCommRing R := {
    __ : CommRing R := inferInstance
    __ := g.toSeminormedAddCommGroup
    norm_mul_le x y := NNReal.coe_le_coe.mpr (mul x y) }
  let := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_nnnorm (S' := R) add
  have one : ‖(1 : R)‖ ≤ 1 := NNReal.coe_le_coe.mpr (f_le (.term G.one le_rfl))
  have h : Tendsto (fun n : ℕ ↦ z ^ n) atTop (𝓝 0) :=
    tendsto_pow_of_eval_lt_one one fun v ↦ hz v.val fun x c hc ↦
      (v.apply_le_nnnorm x).trans (f_le (.term hc le_rfl))
  exact (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually
    (gt_mem_nhds zero_lt_one) |>.mono fun n hn ↦ lt (NNReal.coe_lt_coe.mp hn)

section
variable (G)
variable {S : Type u} [CommRing S] (φ : R →+* S) (z : S) (t : ℝ≥0)
variable (surj : ∀ b : S, ∃ (a : R) (n : ℕ), φ a * z ^ n = b)

/-- Impose a bound on one more generator, also allowing localization at that generator's
inverse. -/
def adjoining (surj : ∀ b : S, ∃ (a : R) (n : ℕ), φ a * z ^ n = b) : Bounds S where
  cost b d := ∃ a c, ∃ (n : ℕ), G.cost a c ∧ φ a * z ^ n = b ∧ c * t ^ n = d
  exists_cost b := by
    obtain ⟨a, n, ha⟩ := surj b
    obtain ⟨c, hc⟩ := G.exists_cost a
    exact ⟨_, a, c, n, hc, ha, rfl⟩
  one := ⟨1, 1, 0, G.one, by simp, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨a, c, n, h, rfl, rfl⟩ ⟨a', c', n', h', rfl, rfl⟩
    exact ⟨a * a', c * c', n + n', G.mul h h', by rw [map_mul, pow_add, mul_mul_mul_comm],
      by rw [pow_add, mul_mul_mul_comm]⟩

theorem adjoining_iff (w : Valuation S ℝ≥0) :
    (G.adjoining φ z t surj).Admits w ↔ G.Admits (w.comap φ) ∧ w z ≤ t := by
  constructor
  · intro h
    constructor
    · intro a c ha
      exact h (φ a) c ⟨a, c, 0, ha, by simp, by simp⟩
    · exact h z t ⟨1, 1, 1, G.one, by simp, by simp⟩
  · rintro ⟨h, hz⟩ _ _ ⟨a, c, n, ha, rfl, rfl⟩
    rw [map_mul, map_pow]
    exact mul_le_mul' (h a c ha) (pow_le_pow_left' hz n)

end

variable (G)
variable (z : R) (t : ℝ≥0)

def inner : Bounds R :=
  G.adjoining (RingHom.id R) z t (fun b ↦ ⟨b, 0, by simp⟩)

lemma inner_iff (w : Valuation R ℝ≥0) :
    (G.inner z t).Admits w ↔ G.Admits w ∧ w z ≤ t :=
  G.adjoining_iff _ _ _ _ _

section Localized
variable (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away z S]

open IsLocalization.Away (invSelf mul_invSelf)

def outer : Bounds S :=
  G.adjoining (algebraMap R S) (invSelf z) t⁻¹ (by
    intro b
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj z b
    exact ⟨a, n, by rw [←h, mul_assoc, ←mul_pow, mul_invSelf, one_pow, mul_one]⟩)

lemma outer_iff (w : Valuation S ℝ≥0) (ht : 0 < t) :
    (G.outer z t S).Admits w ↔
      G.Admits (w.comap (algebraMap R S)) ∧ t ≤ w (algebraMap R S z) := by
  rw [outer, adjoining_iff]
  have h : w (algebraMap R S z) * w (invSelf z) = 1 := by
    rw [← map_mul, mul_invSelf, map_one]
  rw [← inv_eq_of_mul_eq_one_right h,
    inv_le_inv₀ (pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp (h.symm ▸ one_ne_zero)).1) ht]

lemma lifts (ht : 0 < t) {v : Valuation R ℝ≥0} (hv : G.Admits v) (hz : t ≤ v z) :
    ∃ w, (G.outer z t S).Admits w ∧ w.comap (algebraMap R S) = v := by
  have h : Submonoid.powers z ≤ v.supp.primeCompl := by
    rintro _ ⟨n, rfl⟩
    change v (z ^ n) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ (ht.trans_le hz).ne'
  let w := v.extendToLocalization h S
  have e : w.comap (algebraMap R S) = v :=
    DFunLike.ext _ _ (Valuation.extendToLocalization_apply_map_apply v h S)
  refine ⟨w, (G.outer_iff z t S w ht).mpr ?_, e⟩
  change _ ∧ t ≤ w.comap (algebraMap R S) z
  rw [e]
  exact ⟨hv, hz⟩

lemma pow_prod {T : Type*} [CommMonoid T] (a b : T) (h : a * b = 1) {m n : ℕ} (e : m ≤ n) :
    a ^ n * b ^ m = a ^ (n - m) := by
  nth_rw 1 [← Nat.sub_add_cancel e]
  rw [pow_add, mul_assoc, ← mul_pow, h, one_pow, mul_one]

lemma laurent_split (ht : 0 < t) {g : S} {c : ℝ≥0}
    (hg : ((G.inner z t).outer z t S).Span c g) :
    ∃ a b, (G.inner z t).Span c a ∧ (G.outer z t S).Span c b ∧
      algebraMap R S a + b = g := by
  induction hg with
  | zero => exact ⟨0, 0, .zero, .zero, by simp⟩
  | sub _ _ hu hv =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hu
    obtain ⟨d, e, hd, he, rfl⟩ := hv
    exact ⟨_, _, .sub ha hd, .sub hb he, by rw [map_sub]; abel⟩
  | term hg hc =>
    obtain ⟨x, r, m, hx, rfl, rfl⟩ := hg
    obtain ⟨u, s, n, hu, rfl, rfl⟩ := hx
    rw [RingHom.id_apply, map_mul, map_pow, mul_assoc]
    rw [mul_assoc] at hc
    rcases le_total m n with h | h
    · rw [pow_prod _ _ (mul_inv_cancel₀ ht.ne') h] at hc
      rw [pow_prod _ _ (mul_invSelf z) h]
      exact ⟨u * z ^ (n - m), 0, .term ⟨u, s, n - m, hu, rfl, rfl⟩ hc,
        .zero, by simp⟩
    · rw [mul_comm (t ^ n), pow_prod _ _ (inv_mul_cancel₀ ht.ne') h] at hc
      have h' : invSelf z * (algebraMap R S) z = 1 := by rw [mul_comm, mul_invSelf]
      rw [mul_comm ((algebraMap R S z)^n), pow_prod _ _ h' h]
      exact ⟨0, _, .zero, .term ⟨u, s, m - n, hu, rfl, rfl⟩ hc, by simp⟩

lemma span_bound {v : Valuation R ℝ≥0} (hv : G.Admits v) {x : R} {c : ℝ≥0}
    (hx : G.Span c x) : v x ≤ c := by
  induction hx with
  | zero => rw [map_zero]; exact zero_le
  | sub _ _ ha hb => exact v.map_sub_le ha hb
  | term hx hc => exact (hv _ _ hx).trans hc

private theorem char {T : Type*} [CommRing T] {p : ℕ} [Fact p.Prime] (h : (p : T) = 0)
    (x y : T) (n : ℕ) : (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
  nontriviality T
  have := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
  exact sub_pow_char_pow _ _ _

private def label {T : Type*} [CommRing T] (b : Bool) : T := if b then 1 else 0

lemma map_label {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (b : Bool) :
    f (label b) = label b := by cases b <;> simp [label]

lemma pow_label {p : ℕ} [hp : Fact p.Prime] (h : (p : R) = 0) {x : R}
    {v : Valuation R ℝ≥0} {b : Bool} (h' : v (x - label b) < 1) (n : ℕ) :
    v (x ^ (p ^ n) - label b) < 1 := by
  have hn := pow_ne_zero n hp.out.ne_zero
  have hl : (label b : R) ^ (p ^ n) = label b := by cases b <;> simp [label, zero_pow hn]
  rw [← hl, ← char h x _ n, map_pow]
  exact pow_lt_one₀ zero_le h' hn

def Approximable (col : Valuation R ℝ≥0 → Bool) : Prop :=
  ∃ x : R, ∀ v, G.Admits v → v (x - label (col v)) < 1

lemma glue {p : ℕ} [hp : Fact p.Prime] (h : (p : R) = 0) (ht : 0 < t)
    {col : Valuation R ℝ≥0 → Bool}
    (ha : (G.inner z t).Approximable col)
    (hb : (G.outer z t S).Approximable (fun w ↦ col (w.comap (algebraMap R S)))) :
    G.Approximable col := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  let f := algebraMap R S
  have hsmall (w : Valuation S ℝ≥0)
      (hw : ((G.inner z t).outer z t S).Admits w) :
      w (f x - y) < 1 := by
    obtain ⟨hv, hz⟩ := ((G.inner z t).outer_iff z t S w ht).mp hw
    have hw' := (G.outer_iff z t S w ht).mpr ⟨((G.inner_iff z t _).mp hv).1, hz⟩
    have h1 : w (f x - label (col (w.comap f))) < 1 := by
      rw [← map_label f, ← map_sub]
      exact hx (w.comap f) hv
    simpa only [f, sub_sub_sub_cancel_right] using w.map_sub_lt h1 (hy w hw')
  obtain ⟨n, c, hc, hxyn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually
    (eventually_pow_mem_span hsmall)).exists
  have hS : (p : S) = 0 := by simpa using congrArg f h
  rw [char hS _ _ n, ← map_pow] at hxyn
  obtain ⟨a, b, ha, hb, e⟩ := G.laurent_split z t S ht hxyn
  refine ⟨x ^ (p ^ n) - a, ?_⟩
  intro v hv
  rcases le_total (v z) t with hz | hz
  · have hv' := (G.inner_iff z t v).mpr ⟨hv, hz⟩
    rw [sub_right_comm]
    exact v.map_sub_lt (pow_label h (hx v hv') n) (((G.inner z t).span_bound hv' ha).trans_lt hc)
  · obtain ⟨w, hw, rfl⟩ := G.lifts z t S ht hv hz
    change w (f (_ - label _)) < 1
    have e' : f (x ^ (p ^ n)) = f a + b + y ^ (p ^ n) :=
      (sub_eq_iff_eq_add).mp e.symm
    rw [map_sub f, map_sub f, map_label, e', add_assoc, add_sub_cancel_left, add_sub_assoc]
    exact w.map_add_lt (((G.outer z t S).span_bound hw hb).trans_lt hc)
      (pow_label hS (hy w hw) n)

end Localized

def separates (z : R × ℝ≥0) (v w : Valuation R ℝ≥0) : Prop :=
  (v z.1 < z.2 ∧ z.2 < w z.1) ∨ (w z.1 < z.2 ∧ z.2 < v z.1)

lemma split_induction {p : ℕ} [hp : Fact p.Prime] (h : (p : R) = 0)
    (L : List (R × ℝ≥0)) (hL : ∀ z ∈ L, 0 < z.2)
    (col : Valuation R ℝ≥0 → Bool)
    (hc : ∀ v w, G.Admits v → G.Admits w → col v ≠ col w → ∃ z ∈ L, separates z v w) :
    G.Approximable col := by
  induction n : L.length generalizing R with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp n
    subst L
    by_cases h' : ∃ v, G.Admits v
    · obtain ⟨v, hv⟩ := h'
      refine ⟨label (col v), fun w hw ↦ ?_⟩
      by_cases e : col v = col w
      · rw [e, sub_self, map_zero]; exact zero_lt_one
      simpa using hc v w hv hw e
    · exact ⟨0, fun v hv ↦ (h' ⟨_, hv⟩).elim⟩
  | succ k ih =>
    rcases L with _ | ⟨⟨z, t⟩, L⟩
    · simp at n
    let S := Localization.Away z
    let f := algebraMap R S
    have ht : 0 < t := hL (z, t) List.mem_cons_self
    apply G.glue z t S h ht
    · apply ih (G.inner z t) h L (fun a ha ↦ hL a (List.mem_cons_of_mem _ ha)) col _ (by simpa using n)
      intro v w hv hw hne
      rw [inner_iff] at hv hw
      obtain ⟨x, hx, hs⟩ := hc v w hv.1 hw.1 hne
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs.elim (fun h ↦ (hw.2.not_gt h.2).elim) (fun h ↦ (hv.2.not_gt h.2).elim)
      exact ⟨x, hx, hs⟩
    · have hS : (p : S) = 0 := by simpa using congrArg f h
      apply ih (G.outer z t S) hS (L.map fun x ↦ (f x.1, x.2)) _ _ _ (by simpa using n)
      · rintro _ hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hL a (List.mem_cons_of_mem _ ha)
      · intro v w hv hw hne
        rw [outer_iff _ _ _ _ _ ht] at hv hw
        obtain ⟨x, hx, hs⟩ := hc _ _ hv.1 hw.1 hne
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs.elim (fun h ↦ (hv.2.not_gt h.1).elim) (fun h ↦ (hw.2.not_gt h.1).elim)
        exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, hs⟩

end Bounds

end BerkovichSpectrum

namespace BerkovichSpectrum

open Bounds

variable {R : Type u} [SeminormedCommRing R] {p : ℕ} [Fact p.Prime]

lemma clopen_approx (hn : ‖(1 : R)‖ ≤ 1) (h : (p : R) = 0)
    {U : Set (BerkovichSpectrum R)} (hU : IsClopen U)
    [DecidablePred (· ∈ U)] :
    ∃ x : R, ∀ v : BerkovichSpectrum R, v.val (x - if v ∈ U then 1 else 0) < 1 := by
  classical
  let I := {z : R × ℝ≥0 // 0 < z.2}
  let O (z : I) : Set (BerkovichSpectrum R × BerkovichSpectrum R) :=
    {s | separates z s.1.val s.2.val}
  have hopen z : IsOpen (O z) := by
    have cf := (continuous_eval (R := R) z.val.1).comp (continuous_fst (Y := BerkovichSpectrum R))
    have cs := (continuous_eval (R := R) z.val.1).comp (continuous_snd (X := BerkovichSpectrum R))
    have cc : Continuous (fun _ : BerkovichSpectrum R × BerkovichSpectrum R ↦ z.val.2) := continuous_const
    have h := ((isOpen_lt cf cc).inter (isOpen_lt cc cs)).union
      ((isOpen_lt cs cc).inter (isOpen_lt cc cf))
    exact h
  have cover : U ×ˢ Uᶜ ⊆ ⋃ z, O z := by
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    have : ∃ x : R, v.val x ≠ w.val x := by
      by_contra! he
      have e := isEmbedding_eval.injective (funext he)
      subst w
      exact hw hv
    obtain ⟨x, hx⟩ := this
    rcases hx.lt_or_gt with hl|hl
    · obtain ⟨r, hr, hr'⟩ := exists_between hl
      exact Set.mem_iUnion.mpr ⟨⟨(x, r), lt_of_le_of_lt zero_le hr⟩, Or.inl ⟨hr, hr'⟩⟩
    · obtain ⟨r, hr, hr'⟩ := exists_between hl
      exact Set.mem_iUnion.mpr ⟨⟨(x, r), lt_of_le_of_lt zero_le hr⟩, Or.inr ⟨hr, hr'⟩⟩
  obtain ⟨s, hs⟩ := (hU.isClosed.isCompact.prod hU.compl.isClosed.isCompact).elim_finite_subcover
    O hopen cover
  let L := s.toList.map Subtype.val
  have find (v w : BerkovichSpectrum R) (hv : v ∈ U) (hw : w ∉ U) :
      ∃ z ∈ L, separates z v.val w.val := by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs (a := (v, w)) ⟨hv, hw⟩)
    obtain ⟨hz, hz'⟩ := Set.mem_iUnion.mp hz
    exact ⟨_, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩, hz'⟩
  have Lpos : ∀ z ∈ L, 0 < z.2 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact i.property

  let G : Bounds R := {
    cost x r := ‖x‖₊ ≤ r
    exists_cost _ := ⟨_, le_rfl⟩
    one := NNReal.coe_le_coe.mp hn
    mul hx hy := (nnnorm_mul_le _ _).trans (mul_le_mul' hx hy) }
  let pt (v : Valuation R ℝ≥0) (hv : G.Admits v) : BerkovichSpectrum R :=
    ⟨v, fun x ↦ hv _ _ le_rfl⟩
  let col (v : Valuation R ℝ≥0) :=
    if h : G.Admits v then decide (pt v h ∈ U) else false
  have approx : G.Approximable col := by
    apply G.split_induction h L Lpos
    intro v w hv hw hne
    simp only [col, dite_eq_left hv, dite_eq_left hw] at hne
    by_cases h1 : pt v hv ∈ U
    · exact find _ (pt w hw) h1 (fun h2 ↦ hne (by simp [h1, h2]))
    · have h2 : pt w hw ∈ U := by
        by_contra hz
        exact hne (by simp [h1, hz])
      obtain ⟨z, hz, he⟩ := find _ _ h2 h1
      exact ⟨z, hz, he.symm⟩
  obtain ⟨x, hx⟩ := approx
  refine ⟨x, fun v ↦ ?_⟩
  have hv : G.Admits v.val := fun x _ hx ↦ (v.apply_le_nnnorm x).trans hx
  simpa [col, label, hv, pt] using hx _ hv

/-- Every binary clopen partition is cut out modulo values `< 1` by an idempotent. -/
theorem exists_idempotent [IsUltrametricDist R] [CompleteSpace R] [T2Space R]
    (hn : ‖(1 : R)‖ ≤ 1) (h : (p : R) = 0)
    {U : Set (BerkovichSpectrum R)} (hU : IsClopen U) [DecidablePred (· ∈ U)] :
    ∃ e : R, e * e = e ∧ ∀ v : BerkovichSpectrum R,
      v.val (e - if v ∈ U then 1 else 0) < 1 := by
  obtain ⟨x, hx⟩ := clopen_approx hn h hU
  let b (v : BerkovichSpectrum R) := decide (v ∈ U)
  have hx' (v : BerkovichSpectrum R) : v.val (x - label (b v)) < 1 := by
    simpa [label, b] using hx v
  have hxq (v : BerkovichSpectrum R) (n : ℕ) :
      v.val (x ^ (p ^ n) - label (b v)) < 1 :=
    pow_label h (hx' v) n
  have hpx (v : BerkovichSpectrum R) : v.val (x ^ p - x) < 1 := by
    simpa using v.val.map_sub_lt (hxq v 1) (hx' v)
  have hxx (v : BerkovichSpectrum R) : v.val (x * x - x) < 1 := by
    have h0 := hx v
    rw [show x * x - x = x * (x - 1) by ring, map_mul]
    split at h0
    · have h1 : v.val x ≤ 1 := by
        simpa using v.val.map_add_le h0.le (map_one v.val).le
      exact (mul_le_mul_of_nonneg_right h1 zero_le).trans_lt (by simpa using h0)
    · rw [sub_zero] at h0
      have h1 := v.val.map_sub_le h0.le (map_one v.val).le
      exact (mul_le_mul_of_nonneg_left h1 zero_le).trans_lt (by simpa using h0)

  have ht : Tendsto (fun n : ℕ ↦ p ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Fact.out (p := p.Prime)).one_lt
  have hc : CauchySeq (fun n : ℕ ↦ x ^ (p ^ n)) := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    simpa only [Function.comp_def, char h, pow_succ', pow_mul] using
      (tendsto_pow_of_eval_lt_one hn hpx).comp ht
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e, sub_eq_zero.mp ?_, fun v ↦ ?_⟩
  · exact tendsto_nhds_unique ((he.mul he).sub he) (by
      simpa only [Function.comp_def, char h, mul_pow] using (tendsto_pow_of_eval_lt_one hn hxx).comp ht)
  · obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp he 1 zero_lt_one).exists
    rw [dist_comm, dist_eq_norm] at hn
    have hv : v.val (e - x ^ (p ^ n)) < 1 :=
      (v.apply_le_nnnorm _).trans_lt (NNReal.coe_lt_coe.mp hn)
    simpa [label, b] using v.val.map_add_lt hv (hxq v n)

/-- The spectrum is (pre)connected if there are no nontrivial idempotents. -/
theorem preconnected [IsUltrametricDist R] [CompleteSpace R] [T2Space R]
    (hn : ‖(1 : R)‖ ≤ 1) (h : (p : R) = 0)
    (he : ∀ e : R, e * e = e → e = 0 ∨ e = 1) :
    PreconnectedSpace (BerkovichSpectrum R) := by
  classical
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  obtain ⟨e, he', hv⟩ := exists_idempotent hn h hU
  rcases he e he' with rfl|rfl
  · left; ext v
    simp only [Set.notMem_empty, iff_false]
    intro hz
    simpa [hz, Valuation.map_neg] using hv v
  · right; ext v
    simp only [Set.mem_univ, iff_true]
    by_contra hz
    simpa [hz] using hv v

end BerkovichSpectrum

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.BerkovichSpectrum.Idempotents


-- >>> OAI.Analysis.Nonarchimedean.GaussCylinder.Basic
section
/-!
# A Gauss cylinder in a metric ultrapower

For a field with dense value group, adjoin a variable of norm one and scales of
every positive real norm. The resulting monomials are orthogonal. Construction
inside a metric ultrapower allows finite polynomial norm tests to specialize
back to the original field.

To realize the monomials, take powers with exponents obtained by rounding along
an ultrafilter on which all rotations of the circle recur. A small perturbation
of the base norm ensures that distinct monomials have eventually distinct norms
even after multiplication by fixed nonzero scalars. This implies orthogonality.
-/

namespace OAI.Analysis.Nonarchimedean

universe u

section

/-- Monomials of a dense Gauss extension with a single variable of norm one. -/
structure GaussCylinder (K : Type*) [NormedField K]
    {F : Type*} [NormedField F] [NormedAlgebra K F] (τ : ℝ × ℕ → F) : Prop where
  monomial_zero : τ 0 = 1
  monomial_add (r s) : τ (r + s) = τ r * τ s
  norm_monomial (r) : ‖τ r‖ = Real.exp r.1
  orthogonal {ι : Type} {d : ι → ℝ × ℕ} (hd : Function.Injective d)
      (S : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ S) :
    ‖algebraMap K F (a i) * τ (d i)‖ ≤ ‖∑ j ∈ S, algebraMap K F (a j) * τ (d j)‖
  dense_adjoin : Dense (IntermediateField.adjoin K (Set.range τ) : Set F)
  specializes : SpecializesPolynomialNorms K F

end

namespace GaussCylinder

section

/-! ## Elementary formulas -/

variable {K F : Type u} [NormedField K] [NormedField F] [NormedAlgebra K F]
  {τ : ℝ × ℕ → F} (h : GaussCylinder K τ)


include h

lemma monomial_ne_zero (d) : τ d ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm_monomial _).trans_ne (Real.exp_ne_zero _))

lemma norm_variable : ‖(τ (0, 1))‖ = 1 := (h.norm_monomial _).trans Real.exp_zero

lemma monomial_pow (d) (n : ℕ) : τ d ^ n = τ (n • d) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, h.monomial_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, h.monomial_add]

lemma monomial_eq_scale_mul_pow (d) : τ d = τ (d.1, 0) * (τ (0, 1)) ^ d.2 := by
  simp [h.monomial_pow, ← h.monomial_add, Prod.smul_mk]

lemma exists_scale {r : ℝ} (hr : 0 < r) : ∃ d, ‖τ (d, 0)‖ = r :=
  ⟨_, (h.norm_monomial _).trans (Real.exp_log hr)⟩

omit h in
/-- Express an element of the algebra generated by the monomials as a finite sum. -/
lemma exists_sum_monomials {t : ℝ × ℕ → F} (h₀ : t 0 = 1) (hadd : ∀ a b, t (a + b) = t a * t b)
    {x : F} (hx : x ∈ Algebra.adjoin K (Set.range t)) :
    ∃ (S : Finset (ℝ × ℕ)) (a : ℝ × ℕ → K), (∑ d ∈ S, (algebraMap K F) (a d) * t d) = x := by
  let M : Submonoid F := {
    carrier := Set.range t
    one_mem' := ⟨_, h₀⟩
    mul_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨_, hadd a b⟩ }
  change x ∈ (Algebra.adjoin K (M : Set F)).toSubmodule at hx
  rw [Algebra.adjoin_eq_span, M.closure_eq] at hx
  change x ∈ Submodule.span K (Set.range t) at hx
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine ⟨a.support, a, ?_⟩
  simp_rw [← Algebra.smul_def]
  exact ha

end

open Filter Topology

/-- Simultaneous returns of all rotations of the circle along one ultrafilter. -/
lemma exists_ultrafilter_round_tendsto :
    ∃ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop ∧
      ∀ r : ℝ, Tendsto (fun n : ℕ ↦ n * r - round (n * r)) l (𝓝 0) := by
  obtain ⟨l, hl, h⟩ := mapClusterPt_iff_ultrafilter.mp
    (mapClusterPt_zero_atTop_nsmul (fun r : ℝ ↦ (r : UnitAddCircle)))
  refine ⟨l, hl, fun r ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hr : Tendsto (fun n ↦ n • (r : UnitAddCircle)) (l : Filter ℕ) (𝓝 0) :=
    tendsto_pi_nhds.mp h r
  simpa only [← AddCircle.coe_nsmul, UnitAddCircle.norm_eq, nsmul_eq_mul, norm_zero,
    Real.norm_eq_abs] using hr.norm

lemma eventually_round_add {l : Filter ℕ}
    (hl : ∀ r : ℝ, Tendsto (fun n : ℕ ↦ n * r - round (n * r)) l (𝓝 0))
    (r s : ℝ) :
    ∀ᶠ n : ℕ in l, round (n * (r + s)) = round (n * r) + round (n * s) := by
  have h : Tendsto (fun n : ℕ ↦ round (n * (r + s)) - (round (n * r) + round (n * s)))
      l (𝓝 0) := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.tendsto_nhds_iff]
    rw [Int.cast_zero, show (0 : ℝ) = 0 + 0 - 0 by simp]
    refine (((hl r).add (hl s)).sub (hl (r + s))).congr fun n ↦ ?_
    simp only [Function.comp_apply, Int.cast_sub, Int.cast_add]
    ring
  exact (h.eventually (show ∀ᶠ z : ℤ in 𝓝 0, z = 0 by simp)).mono (fun _ hz ↦ sub_eq_zero.mp hz)

variable (K : Type u) [DenselyNormedField K]

lemma exists_perturbed_norm (m : ℝ) (hm : 0 < m) :
    ∃ (a : K) (d : ℝ), ‖a‖ = Real.exp ((m + d)⁻¹) ∧ 0 < d ∧ d < 1 / m := by
  have hmq : m < m + 1 / m := lt_add_of_pos_right _ (by positivity)
  obtain ⟨a, ha⟩ := DenselyNormedField.lt_norm_lt (α := K) _ _ (Real.exp_pos _).le
    (Real.exp_lt_exp.mpr ((inv_lt_inv₀ (hm.trans hmq) hm).mpr hmq))
  obtain ⟨x, ⟨hxl, hxr⟩, hx⟩ := intermediate_value_Ioo' hmq.le
    (f := fun x ↦ Real.exp x⁻¹)
    (ContinuousOn.rexp <| continuousOn_id.inv₀ fun _ hx ↦ (hm.trans_le hx.1).ne') ha
  exact ⟨a, x - m, by simpa using hx.symm, sub_pos.mpr hxl, sub_lt_iff_lt_add'.mpr hxr⟩

/-- Approximate Laurent monomials in the ground field. -/
structure ApproximateMonomials (l : Filter ℕ) (σ : ℝ × ℤ → ℕ → K) : Prop where
  monomial_zero (n) : σ 0 n = 1
  eventually_monomial_add (r s) : ∀ᶠ n in l, σ (r + s) n = σ r n * σ s n
  tendsto_norm (r) : Tendsto (fun n ↦ ‖σ r n‖) l (𝓝 (Real.exp r.1))
  eventually_norm_ne (r) (hr : r ≠ 0) (c : ℝ) : ∀ᶠ n in l, ‖σ r n‖ ≠ c

/-- Use powers with exponent `round (n*r) + m` for the monomial indexed by `(r,m)`,
using a base of log norm `1/(n+1+d)`, where `d > 0` tends to zero. Thus, writing
`y = n+1+d`, we get the desired log norm `r` up to error `err/y`, where `err → r-m`.
Thus if `r ≠ m`, this error will be nonzero eventually. When `r=m` is a nonzero integer,
the rounding is exact and the error still nonzero by choice of `d`. -/
lemma exists_approximateMonomials : ∃ (l : Ultrafilter ℕ) (σ : ℝ × ℤ → ℕ → K),
    (l : Filter ℕ) ≤ atTop ∧ ApproximateMonomials K l σ := by
  obtain ⟨l, hl, hround⟩ := exists_ultrafilter_round_tendsto
  choose a d ha hlo hhi using fun n : ℕ ↦ exists_perturbed_norm K (n + 1) (by positivity)
  have hd : Tendsto d l (𝓝 0) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ (hlo n).le) (fun n ↦ (hhi n).le)).mono_left hl
  let y (n : ℕ) : ℝ := n + 1 + d n
  have ypos (n) : y n ≠ 0 := (add_pos (by positivity) (hlo n)).ne'
  have hy : Tendsto y l atTop :=
    (tendsto_atTop_mono (fun n ↦ (lt_add_one _).le.trans (le_add_of_nonneg_right (hlo n).le))
      tendsto_natCast_atTop_atTop).mono_left hl
  let e (r : ℝ × ℤ) (n : ℕ) := round (n * r.1) + r.2
  let σ (r) (n) := a n ^ e r n
  let err (r : ℝ × ℤ) (n) := r.1 * y n - e r n
  have herr (r) : Tendsto (err r) l (𝓝 (r.1 - r.2)) := by
    nth_rw 1 [← show 0 + r.1 * (1 + 0) = r.1 by simp]
    refine (((hround r.1).add ((hd.const_add 1).const_mul r.1)).sub_const _).congr fun n ↦ ?_
    unfold err y e
    rw [Int.cast_add]
    ring
  have hne (r) (hr : r ≠ 0) : ∀ᶠ n in l, err r n ≠ 0 := by
    by_cases he : r.1 = r.2
    · have h₂ : (r.2 : ℝ) ≠ 0 :=
        fun h ↦ hr (Prod.ext (he.trans h) (Int.cast_eq_zero.mp h))
      refine Eventually.of_forall fun n ↦ ?_
      unfold err y e
      rw [he, show (n : ℝ) * ↑r.2 = ↑((n : ℤ) * r.2) by push_cast; rfl, round_intCast]
      push_cast
      convert mul_ne_zero h₂ (hlo n).ne' using 1
      ring
    exact (herr r).eventually_ne (sub_ne_zero.mpr he)
  have formula (r n) : ‖σ r n‖ = Real.exp (r.1 - err r n / y n) := by
    unfold σ err
    rw [norm_zpow, ha, sub_div, mul_div_cancel_right₀ _ (ypos n), sub_sub_cancel,
      div_eq_mul_inv]
    change Real.exp ((y n)⁻¹) ^ _ = _
    exact_mod_cast (Complex.exp_int_mul (↑((y n)⁻¹) : ℂ) (e r n)).symm
  have lim (r) : Tendsto (fun n ↦ ‖σ r n‖) l (𝓝 (Real.exp r.1)) := by
    simpa only [← formula, sub_zero] using (tendsto_const_nhds (x := r.1)).sub
      ((herr r).div_atTop hy) |>.rexp
  refine ⟨l, σ, hl, fun _ ↦ by simp [σ, e], fun r s ↦ ?_, lim, fun r hr c ↦ ?_⟩
  · filter_upwards [eventually_round_add hround r.1 s.1] with n hn
    have h : a n ≠ 0 := norm_ne_zero_iff.mp ((ha n).trans_ne (Real.exp_ne_zero _))
    simp only [σ, e, Prod.fst_add, Prod.snd_add, hn, ← zpow_add₀ h, add_add_add_comm _ _ r.2]
  · by_cases h : Real.exp r.1 = c
    · filter_upwards [hne r hr] with n hn
      rwa [formula, ← h, Ne, Real.exp_injective.eq_iff, sub_eq_self,
        div_eq_zero_iff, or_iff_left (ypos n)]
    exact (lim r).eventually_ne h

variable {K} {l : Filter ℕ} {σ : ℝ × ℤ → ℕ → K}

lemma ApproximateMonomials.distinct (h : ApproximateMonomials K l σ)
    (r s : ℝ × ℤ) (a b : K) (hrs : r ≠ s) :
    ∀ᶠ n in l, 0 < ‖b * σ s n‖ → ‖a * σ r n‖ ≠ ‖b * σ s n‖ := by
  filter_upwards [h.eventually_monomial_add (s - r) r,
    h.eventually_norm_ne (s - r) (sub_ne_zero.mpr hrs.symm) (‖a‖ / ‖b‖)]
    with n hadd hne
  intro hpos heq
  have hb : ‖b‖ ≠ 0 := left_ne_zero_of_mul (by rw [← norm_mul]; exact hpos.ne')
  have hx : ‖σ r n‖ ≠ 0 := right_ne_zero_of_mul (by rw [← norm_mul, heq]; exact hpos.ne')
  rw [sub_add_cancel] at hadd
  rw [hadd, norm_mul, norm_mul, norm_mul, ← mul_assoc] at heq
  exact hne ((eq_div_iff hb).mpr ((mul_comm ..).trans (mul_right_cancel₀ hx heq).symm))

variable [IsUltrametricDist K]

/-- Eventual orthogonality, by uniqueness of the strictly dominant term. -/
lemma ApproximateMonomials.orthogonal (h : ApproximateMonomials K l σ) {ι : Type} {d : ι → ℝ × ℤ}
    (hd : Function.Injective d) (S : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ S) :
    ∀ᶠ n in l, ‖a i * σ (d i) n‖ ≤ ‖∑ j ∈ S, a j * σ (d j) n‖ := by
  have hdist : ∀ᶠ n in l, ∀ s ∈ S, ∀ t ∈ S,
      s ≠ t → 0 < ‖a t * σ (d t) n‖ → ‖a s * σ (d s) n‖ ≠ ‖a t * σ (d t) n‖ := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    exact fun s _ t _ hst ↦ h.distinct _ _ _ _ (hd.ne hst)
  filter_upwards [hdist] with n hn
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image (fun s ↦ ‖a s * σ (d s) n‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  rcases le_or_gt ‖a t * σ (d t) n‖ 0 with h0 | h0
  · exact h0.trans (norm_nonneg _)
  refine (IsUltrametricDist.isNonarchimedean_norm.apply_sum_eq_of_lt
    (g := fun s ↦ a s * σ (d s) n) norm_neg ht ?_).ge
  exact fun s hs hst ↦ lt_of_le_of_ne (hmax s hs) (hn s hs t ht hst h0)

open Ultraproduct MvPolynomial IntermediateField

variable (K)

/-- Construct a complete cylinder as the closed field generated by the monomials
in a metric ultrapower. -/
theorem exists_of_denselyNormedField :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (_ : CompleteSpace F)
      (_ : NormedAlgebra K F) (τ : ℝ × ℕ → F), GaussCylinder K τ := by
  obtain ⟨l, σ, hl, h⟩ := exists_approximateMonomials K
  let U := Ultraproduct l (fun _ ↦ K)
  let : NormedAlgebra K U := (Ultraproduct.diagonal l K).toNormedAlgebra
  have : SphericallyComplete U :=
    Ultraproduct.sphericallyComplete_of_tendsto _ (tendsto_id.mono_left hl)
  let c (r : ℝ × ℕ) : ℝ × ℤ := (r.1, r.2)
  have ci : Function.Injective c := by
    rintro ⟨x, m⟩ ⟨y, n⟩
    simp [c]
  choose t ht using fun r ↦
    (EventuallyNormBounded.of_tendsto (h.tendsto_norm (c r))).exists_rep
  let T := adjoin K (Set.range t)
  let F : IntermediateField K U :=
    T.toSubfield.topologicalClosure.toIntermediateField fun x ↦
      T.toSubfield.le_topologicalClosure (T.algebraMap_mem x)
  have leT : T ≤ F := T.toSubfield.le_topologicalClosure
  have closed : IsClosed (F : Set U) := T.toSubfield.isClosed_topologicalClosure
  let τ (r) : F := ⟨t r, leT (subset_adjoin K _ (Set.mem_range_self r))⟩
  have ht' r : Represents (σ (c r)) (F.val (τ r)) := ht r
  have alg x : Represents (fun _ ↦ x) (F.val (algebraMap K F x)) :=
    Ultraproduct.diagonal_represents l x
  refine ⟨F, inferInstance, inferInstance, closed.isComplete.completeSpace_coe,
    inferInstance, τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext ((ht 0).eq .one (Eventually.of_forall h.monomial_zero))
  · intro r s
    have hc : c (r + s) = c r + c s := by simp [c]
    exact Subtype.ext ((ht _).eq ((ht r).mul (ht s))
      (by rw [hc]; exact h.eventually_monomial_add _ _))
  · intro r
    exact tendsto_nhds_unique (ht r).norm (h.tendsto_norm _)
  · intro ι d hd S a i hi
    have hm j : Represents (fun n ↦ a j * σ (c (d j)) n)
        (F.val (algebraMap K F (a j) * τ (d j))) :=
      (alg _).mul (ht' _)
    have hs : Represents (fun n ↦ ∑ j ∈ S, a j * σ (c (d j)) n)
        (F.val (∑ j ∈ S, algebraMap K F (a j) * τ (d j))) := by
      rw [map_sum]
      exact Represents.sum fun j _ ↦ hm j
    exact le_of_tendsto_of_tendsto (hm i).norm hs.norm (h.orthogonal (ci.comp hd) S a i hi)
  · have ind : IsInducing F.val := .subtypeVal
    intro x
    rw [ind.closure_eq_preimage_closure_image]
    change (x : U) ∈ closure ((adjoin K (Set.range τ)).map F.val : Set U)
    rw [adjoin_map, ← Set.range_comp]
    exact x.property
  · intro ι _ z
    choose x hx using fun i ↦ Ultraproduct.exists_rep (F.val (z i))
    refine mem_closure_of_tendsto (b := l)
      (f := fun n P ↦ ‖aeval (fun i ↦ x i n) P‖)
      (tendsto_pi_nhds.mpr fun P ↦ ?_) (Eventually.of_forall fun _ ↦ ⟨_, rfl⟩)
    suffices Represents (fun n ↦ aeval (fun i ↦ x i n) P) (F.val (aeval z P)) from this.norm
    induction P using MvPolynomial.induction_on with
    | C x =>
      simp only [aeval_C, Algebra.algebraMap_self_apply]
      exact alg _
    | add _ _ i j =>
      simp only [map_add]
      exact i.add j
    | mul_X _ j i =>
      simp only [map_mul, aeval_X]
      exact i.mul (hx j)

end GaussCylinder
end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.GaussCylinder.Basic


-- >>> OAI.Analysis.Nonarchimedean.Saturation.Ultrapower
section
/-!
# Embedding a metric ultrapower in an algebraically closed field

Take the metric ultrapower of an algebraic closure of the base field. This field is
algebraically closed, and its diagonal operation preserves the embedded metric
ultrapower of the base field.
-/

open OAI.Analysis.Nonarchimedean Ultraproduct

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean.Saturation

universe u


section AlgClosed

open Polynomial

variable {K : Type*} [NormedField K] [IsAlgClosed K]

private lemma root_exists [IsUltrametricDist K]
    (d : ℕ) (hd : 0 < d) (a : ℕ → K) :
    ∃ r, r ^ d + ∑ j ∈ Finset.range d, a j * r ^ j = 0 ∧
      ∀ c : ℝ, 1 ≤ c → (∀ j < d, ‖a j‖ ≤ c) → ‖r‖ ≤ c := by
  let P : K[X] := X ^ d + ∑ j ∈ Finset.range d, C (a j) * X ^ j
  have hp : P.coeff d = 1 := by
    simp [P, finsetSum_coeff]
  have hdeg := le_degree_of_ne_zero (show P.coeff d ≠ 0 by simp [hp])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
    (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hd) hdeg))
  simp only [P, IsRoot.def, eval_add, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C] at hr
  refine ⟨r, hr, fun c hc ha => le_of_not_gt fun h => ?_⟩
  have hle : ‖r‖ ^ d ≤ c * ‖r‖ ^ (d - 1) := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hr, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (ha j (Finset.mem_range.mp hj))
      (pow_le_pow_right₀ (hc.trans h.le) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
      (by positivity) (by positivity)
  have hpos : 0 < ‖r‖ := zero_lt_one.trans (lt_of_le_of_lt hc h)
  have hlt := hle.trans_lt (mul_lt_mul_of_pos_right h (pow_pos hpos _))
  rw [← pow_succ', Nat.sub_add_cancel hd] at hlt
  exact lt_irrefl _ hlt

private lemma ultrapower_isAlgClosed [IsUltrametricDist K] :
    IsAlgClosed (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  let a i j := (p.coeff j).rep i
  let d := p.natDegree
  choose r hr hc using fun i => root_exists d hi.natDegree_pos (a i)
  let c := 1 + ∑ j ∈ Finset.range d, ‖p.coeff j‖
  have h : ∀ᶠ i in (Filter.hyperfilter ℕ), ∀ j < d, ‖a i j‖ ≤ c := by
    refine (eventually_all_finite (Set.finite_Iio d)).mpr fun j hj =>
      ((p.coeff j).represents.eventually_norm_lt (r := c) ?_).mono fun _ => le_of_lt
    exact (Finset.single_le_sum (f := fun k => ‖p.coeff k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)).trans_lt
      (lt_add_of_pos_left _ zero_lt_one)
  obtain ⟨x, hx⟩ := EventuallyNormBounded.exists_rep (U := (Filter.hyperfilter ℕ)) (x := r)
    ⟨c, h.mono fun i => hc i c (le_add_of_nonneg_right (by positivity))⟩
  have hs : Represents (fun i => ∑ j ∈ Finset.range d, a i j * r i ^ j)
      (∑ j ∈ Finset.range d, p.coeff j * x ^ j) := Represents.sum fun j _ =>
    (p.coeff j).represents.mul (hx.pow j)
  refine ⟨x, ?_⟩
  rw [hp.as_sum]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  exact ((hx.pow d).add hs).eq Represents.zero (Eventually.of_forall hr)

end AlgClosed

section Setup

/-- This field extension is (a realization of) the ultrapower. -/
def IsMetricUltrapower {E Ω : Type*} [NormedField E] [NormedField Ω]
    (j : E →+* Ω) : Prop :=
  ∃ g :IsometricRingEquiv (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => E)) Ω, ∀ x, g (Ultraproduct.diagonal (Filter.hyperfilter ℕ) E x) = j x

private theorem diagonalStable_range {E K : Type*} [NormedField E] [NormedField K]
    (f :ContractiveHom E K) :
    ∃ s : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)),
      s.DiagonalStable (Ultraproduct.map (Filter.hyperfilter ℕ) (fun _ => f)).toRingHom.fieldRange := by
  apply Saturation.Ultrapower.exists_diagonalStable (· ∈ Set.range f)
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, x.represents.map (fun _ => f), Eventually.of_forall fun _ => ⟨_, rfl⟩⟩
  · rintro ⟨v, hv, hv'⟩
    obtain ⟨x, hx⟩ := Eventually.choice (r := fun n x => f x = v n) hv'
    have hb : EventuallyNormBounded (Filter.hyperfilter ℕ) x := by
      obtain ⟨c, hc⟩ := hv.bounded
      exact ⟨c, (hx.and hc).mono fun n h => by rw [← f.norm_map, h.1]; exact h.2⟩
    obtain ⟨y, hy⟩ := hb.exists_rep
    exact ⟨y, (hy.map (fun _ => f)).eq hv hx⟩

private theorem exists_algClosed_extension (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] :
    ∃ (K : Type u) (_ : NormedField K), IsUltrametricDist K ∧ IsAlgClosed K ∧
      Nonempty (ContractiveHom F K) := by
  let := spectralNorm.normedField F (AlgebraicClosure F)
  refine ⟨AlgebraicClosure F, inferInstance, ⟨fun x y z => ?_⟩, inferInstance,
    ⟨algebraMap F _, fun x => (spectralNorm_extends (L := AlgebraicClosure F) x).le⟩⟩
  simp only [dist_eq_norm]
  simpa only [sub_add_sub_cancel] using!
    (isNonarchimedean_spectralNorm (K := F) (x-y) (y-z))

private noncomputable def isoRange {K L : Type*} [NormedField K] [NormedField L]
    (f :ContractiveHom K L) :IsometricRingEquiv K f.toRingHom.fieldRange :=
  ⟨f.toRingHom.rangeRestrictFieldEquiv, f.norm_map⟩

/-- We can embed isometrically into an algebraically closed field with the ultrapower
and saturation setup above it. -/
theorem exists_metricUltrapower (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] :
    ∃ (Z : Type u) (_ : NormedField Z), IsUltrametricDist Z ∧ IsAlgClosed Z ∧
      CompleteSpace Z ∧
      ∃ (E Ω : Subfield Z) (h : E ≤ Ω) (s : Saturation Z), Nonempty (IsometricRingEquiv F E) ∧
        IsMetricUltrapower (Subfield.inclusion h) ∧ s.DiagonalStable Ω := by
  obtain ⟨K, _, hK, hK', f⟩ := exists_algClosed_extension F
  obtain ⟨f⟩ := f
  let Z := Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)
  let j := (Ultraproduct.diagonal (Filter.hyperfilter ℕ) K).comp f
  let E := j.toRingHom.fieldRange
  let e :IsometricRingEquiv F E := isoRange j
  let g :ContractiveHom E K := f.comp e.symm.hom
  let G := Ultraproduct.map (Filter.hyperfilter ℕ) (fun _ => g)
  let Ω := G.toRingHom.fieldRange
  obtain ⟨s, hs⟩ := diagonalStable_range g
  have hG (x : E) : G (Ultraproduct.diagonal (Filter.hyperfilter ℕ) E x) = x := by
    have he : Ultraproduct.diagonal (Filter.hyperfilter ℕ) K (g x) = x :=
      congrArg Subtype.val (e.apply_symm_apply x)
    exact (((Ultraproduct.diagonal_represents (Filter.hyperfilter ℕ) x).map fun _ => g).unique
      (Ultraproduct.diagonal_represents (Filter.hyperfilter ℕ) (g x))).trans he
  have hle : E ≤ Ω := fun x hx => ⟨_, hG ⟨x, hx⟩⟩
  have : SphericallyComplete Z := Ultraproduct.sphericallyComplete_of_tendsto _
    (tendsto_id'.mpr Nat.hyperfilter_le_atTop)
  exact ⟨Z, inferInstance, inferInstance, ultrapower_isAlgClosed, inferInstance,
    E, Ω, hle, s, ⟨e⟩, ⟨isoRange G, fun x => Subtype.ext (hG x)⟩, hs⟩

end Setup

/-- Specialization criterion for transferring inequalities on norms. -/
def HasNormApproximation {E : Type u} {Ω : Type*} [NormedField E] [NormedField Ω]
    (j : E →+* Ω) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (i : E →+* A) (f : ℕ → (A →+* E)) (g : A →+* Ω)
    (F : Filter ℕ),
    (∀ x, g (i x) = j x) ∧ (∀ n x, f n (i x) = x) ∧
      Function.Surjective g ∧ F.NeBot ∧
      ∀ a, Tendsto (fun n => ‖f n a‖) F (𝓝 ‖g a‖)

theorem IsMetricUltrapower.hasNormApproximation {E Ω : Type*} [NormedField E] [NormedField Ω]
    {j : E →+* Ω} (h : IsMetricUltrapower j) : HasNormApproximation j := by
  obtain ⟨e, he⟩ := h
  let A := Ultraproduct.boundedSubring (Filter.hyperfilter ℕ) (fun _ => E)
  let i : E →+* A := (RingHom.pi fun _ => RingHom.id E).codRestrict _ fun x =>
    (Ultraproduct.diagonal_represents (Filter.hyperfilter ℕ) x).bounded
  refine ⟨A, inferInstance, i, fun n => (Pi.evalRingHom _ n).comp A.subtype,
    e.hom.toRingHom.comp Ultraproduct.mk, (Filter.hyperfilter ℕ), fun x => ?_, fun _ _ => rfl,
    e.surjective.comp Ultraproduct.mk_surjective, inferInstance, fun a => ?_⟩
  · exact he x
  · change Tendsto _ _ (𝓝 ‖e (Ultraproduct.mk a)‖)
    rw [e.norm_map]
    exact (Represents.mk a).norm

end OAI.Analysis.Nonarchimedean.Saturation
end
-- <<< OAI.Analysis.Nonarchimedean.Saturation.Ultrapower


-- >>> OAI.Analysis.Nonarchimedean.UnitBall
section
/-!
# The closed unit ball as a normed subring

For an ultrametric seminormed commutative ring `A` with `‖1‖ ≤ 1`,
`UnitBall A` consists of the elements of norm at most one.
Contractive homomorphisms preserve the unit ball. Over a normed field,
its units are precisely the elements of norm one.
-/

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

variable (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A]

/-- Closed unit ball. -/
structure UnitBall (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A] where
  /-- Underlying element. -/
  val : A
  norm_le : ‖val‖ ≤ 1

variable {A}
variable {B C : Type*}
  [SeminormedCommRing B] [IsUltrametricDist B] [NormOneLeOne B]
  [SeminormedCommRing C] [IsUltrametricDist C] [NormOneLeOne C]
variable {S : Type*} [Semiring S]

namespace UnitBall

open IsUltrametricDist


instance : CoeOut (UnitBall A) A := ⟨val⟩

theorem ext {x y : UnitBall A} (h : (x : A) = (y : A)) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem coe_injective : Function.Injective ((↑) : UnitBall A → A) := fun _ _ => ext

@[simp] theorem coe_inj {x y : UnitBall A} : (x : A) = (y : A) ↔ x = y :=
  coe_injective.eq_iff

@[simp] theorem coe_mk (x : A) (h) : (UnitBall.mk x h : A) = x := rfl

@[simp] theorem mk_coe (x : UnitBall A) : UnitBall.mk (x : A) x.norm_le = x := rfl

instance : CanLift A (UnitBall A) (↑) (‖·‖ ≤ 1) where
  prf x h := ⟨⟨x, h⟩, rfl⟩

variable (A)

/-- Closed unit ball as a subring. -/
def subring : Subring A := {
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by change ‖(0 : A)‖ ≤ 1; simp
  one_mem' := norm_one_le
, add_mem' hx hy := (norm_add_le_max _ _).trans <| max_le hx hy
  neg_mem' {x} hx := (norm_neg x).le.trans hx
  mul_mem' hx hy := (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
}

variable {A}

theorem mem_subring {x : A} : x ∈ subring A ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem mem (x : UnitBall A) : (x : A) ∈ subring A := x.norm_le

instance : CommRing (UnitBall A) := by
  letI : Zero (UnitBall A) := ⟨⟨_, mem_subring.mp ((subring A).zero_mem)⟩⟩
  letI : One (UnitBall A) := ⟨⟨_, mem_subring.mp ((subring A).one_mem)⟩⟩
  letI : Neg (UnitBall A) := ⟨fun x => ⟨_, mem_subring.mp ((subring A).neg_mem x.mem)⟩⟩
  letI : Add (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).add_mem x.mem y.mem)⟩⟩
  letI : Sub (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).sub_mem x.mem y.mem)⟩⟩
  letI : Mul (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).mul_mem x.mem y.mem)⟩⟩
  letI : Pow (UnitBall A) ℕ := ⟨fun x n => ⟨_, mem_subring.mp ((subring A).pow_mem x.mem n)⟩⟩
  letI : SMul ℕ (UnitBall A) := ⟨fun n x => ⟨_, mem_subring.mp (nsmul_mem x.mem n)⟩⟩
  letI : SMul ℤ (UnitBall A) := ⟨fun n x => ⟨_, mem_subring.mp (zsmul_mem x.mem n)⟩⟩
  letI : NatCast (UnitBall A) := ⟨fun n => ⟨_, mem_subring.mp (natCast_mem (subring A) n)⟩⟩
  letI : IntCast (UnitBall A) := ⟨fun n => ⟨_, mem_subring.mp (intCast_mem (subring A) n)⟩⟩
  apply coe_injective.commRing val <;> intros <;> rfl

/-- Inclusion of the ball. -/
def coe : UnitBall A →+* A where
  toFun := val
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_apply (x : UnitBall A) : coe x = (x : A) := rfl

@[simp] theorem coe_zero :
    ((0 : UnitBall A) : A) = 0 := rfl

@[simp] theorem coe_one :
    ((1 : UnitBall A) : A) = 1 := rfl

@[simp] theorem coe_natCast (n : ℕ) :
    ((n : UnitBall A) : A) = n := rfl

@[simp] theorem coe_intCast (n : ℤ) :
    ((n : UnitBall A) : A) = n := rfl

@[simp] theorem coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : UnitBall A) : A) = ofNat(n) := rfl

@[simp] theorem coe_neg (x : UnitBall A) :
    ↑(-x) = -(x : A) := rfl

@[simp] theorem coe_add (x y : UnitBall A) :
    ↑(x + y) = (x : A) + (y : A) := rfl

@[simp] theorem coe_sub (x y : UnitBall A) :
    ↑(x - y) = (x : A) - (y : A) := rfl

@[simp] theorem coe_mul (x y : UnitBall A) :
    ↑(x * y) = (x : A) * (y : A) := rfl

@[simp] theorem coe_pow (x : UnitBall A) (n : ℕ) :
    ↑(x ^ n) = (x : A) ^ n := rfl

@[simp] theorem coe_nsmul (n : ℕ) (x : UnitBall A) :
    ↑(n • x) = n • (x : A) := rfl

@[simp] theorem coe_zsmul (n : ℤ) (x : UnitBall A) :
    ↑(n • x) = n • (x : A) := rfl

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → UnitBall A) :
    ((∑ i ∈ s, f i) : UnitBall A).val = ∑ i ∈ s, (f i : A) := map_sum coe _ _

@[simp] theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → UnitBall A) :
    ((∏ i ∈ s, f i) : UnitBall A).val = ∏ i ∈ s, (f i : A) := map_prod coe _ _

/-- Lift through the inclusion. -/
def lift (f : S →+* A) (h : ∀ x, ‖f x‖ ≤ 1) : S →+* UnitBall A where
  toFun x := ⟨f x, h x⟩
  map_one' := ext (map_one f)
  map_zero' := ext (map_zero f)
  map_mul' x y := ext (map_mul f x y)
  map_add' x y := ext (map_add f x y)

@[simp] theorem coe_lift (f : S →+* A) (h) (x) : (lift f h x : A) = f x := rfl

@[simp] theorem coe_comp_lift (f : S →+* A) (h) : coe.comp (lift f h) = f := rfl

theorem hom_ext {f g : S →+* UnitBall A} (h : coe.comp f = coe.comp g) : f = g :=
  RingHom.ext fun x => ext (DFunLike.congr_fun h x)

/-- Functoriality of closed balls. -/
def map (f :ContractiveHom A B) : UnitBall A →+* UnitBall B :=
  lift (f.toRingHom.comp coe) fun x => (f.norm_le _).trans x.norm_le

@[simp] theorem coe_map (f :ContractiveHom A B) (x : UnitBall A) :
    (map f x : B) = f x := rfl

theorem map_mk (f :ContractiveHom A B) (x : A) (hx) :
    map f ⟨x, hx⟩ = ⟨f x, (f.norm_le _).trans hx⟩ := rfl

theorem coe_comp_map (f :ContractiveHom A B) :
    coe.comp (map f) = f.toRingHom.comp coe := rfl

@[simp] theorem map_id :
    map (ContractiveHom.id A) = RingHom.id _ := rfl

theorem map_comp (f :ContractiveHom B C) (g :ContractiveHom A B) :
    map (f.comp g) = (map f).comp (map g) := rfl

theorem map_injective {f :ContractiveHom A B} (hf : Function.Injective f) :
    Function.Injective (map f) := fun _ _ h => ext <| hf <| congrArg val h

/-- Functoriality of closed balls for equivalences. -/
def mapEquiv (e :IsometricRingEquiv A B) : UnitBall A ≃+* UnitBall B where
  __ := map e.hom
  invFun := map e.symm.hom
  left_inv x := ext (e.symm_apply_apply x)
  right_inv x := ext (e.apply_symm_apply x)

@[simp] theorem mapEquiv_apply (e :IsometricRingEquiv A B) (x : UnitBall A) :
    mapEquiv e x = map e.hom x := rfl

@[simp] theorem mapEquiv_symm (e :IsometricRingEquiv A B) :
    (mapEquiv e).symm = mapEquiv e.symm := rfl

theorem range_coe : Set.range ((↑) : UnitBall A → A) = {x | ‖x‖ ≤ 1} :=
  Set.ext fun x => ⟨by rintro ⟨x, rfl⟩; exact x.norm_le, fun h => ⟨⟨x, h⟩, rfl⟩⟩

instance : SeminormedCommRing (UnitBall A) :=
  SeminormedCommRing.induced (UnitBall A) A coe

instance {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R] :
    NormedCommRing (UnitBall R) :=
  NormedCommRing.induced (UnitBall R) R coe coe_injective

@[simp] theorem norm_eq (x : UnitBall A) : ‖x‖ = ‖(x : A)‖ := rfl

theorem norm_le_one (x : UnitBall A) : ‖x‖ ≤ 1 := x.norm_le

theorem isometry_coe : Isometry ((↑) : UnitBall A → A) := fun _ _ => rfl

theorem dist_eq (x y : UnitBall A) : dist x y = dist (x : A) (y : A) := rfl

theorem continuous_coe : Continuous ((↑) : UnitBall A → A) :=
  isometry_coe.continuous

theorem norm_map_le (f :ContractiveHom A B) (x : UnitBall A) : ‖map f x‖ ≤ ‖x‖ :=
  f.norm_le x

instance : NormOneLeOne (UnitBall A) := ⟨norm_le_one _⟩

instance [NormOneClass A] : NormOneClass (UnitBall A) := ⟨norm_one (α := A)⟩

instance [Nontrivial A] : Nontrivial (UnitBall A) :=
  ⟨0, 1, fun h => zero_ne_one' A (congrArg val h)⟩

instance : IsUltrametricDist (UnitBall A) where
  dist_triangle_max x y z := IsUltrametricDist.dist_triangle_max (x : A) y z

instance [CompleteSpace A] : CompleteSpace (UnitBall A) :=
  isometry_coe.isUniformInducing.completeSpace <| by
    rw [range_coe]
    exact (isClosed_le continuous_norm continuous_const).isComplete

end UnitBall

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem UnitBall.isUnit_iff {x : UnitBall K} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, h⟩
    apply x.norm_le_one.antisymm
    calc
      1 = ‖x * y‖ := by rw [h, norm_one]
      _ ≤ ‖x‖ * ‖y‖ := norm_mul_le x y
      _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) y.norm_le_one
  · intro h
    have hx : ‖(x : K)‖ = 1 := h
    exact ⟨⟨(x : K)⁻¹, by simp [hx]⟩,
      UnitBall.ext (mul_inv_cancel₀ (norm_ne_zero_iff.mp (hx ▸ one_ne_zero)))⟩

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  {p : ℕ} [CharP R p]

scoped instance (priority := 500) unitBallCharP : CharP (UnitBall R) p :=
  UnitBall.coe.charP UnitBall.coe_injective p

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.UnitBall


-- >>> OAI.Analysis.Nonarchimedean.Reduction
section
/-!
# Reduction modulo a radius

For `r > 0`, `Reduction r A` is the quotient of the closed unit ball of
an ultrametric ring by the ideal of elements of norm less than `r`.
Contractions induce homomorphisms of reductions. Increasing the radius
gives a natural surjection `Reduction.weaken`.

At radius one this construction gives `ResidueRing A`. If `A` is a normed
field, every element of the unit ball with nonzero residue is a unit.
Consequently the residue ring is itself a field.
-/

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

variable {A : Type*} [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A]
variable {B C : Type*}
  [SeminormedCommRing B] [IsUltrametricDist B] [NormOneLeOne B]
  [SeminormedCommRing C] [IsUltrametricDist C] [NormOneLeOne C]
variable {S : Type*} [Semiring S]

variable {r s t : ℝ}

/-- Ideal defining the `r`-reduction. For nonpositive `r`, we take the zero ideal. -/
def Reduction.ideal (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] : Ideal (UnitBall A) := {
  carrier := {x | ‖x‖ < r ∨ x = 0}
  zero_mem' := Or.inr rfl
, add_mem' {x y} hx hy := by
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · exact Or.inl ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy))
      · rw [add_zero]
        exact Or.inl hx
    · simpa only [zero_add] using hy
  smul_mem' x y hy := by
    rcases hy with hy | rfl
    · exact Or.inl (((norm_mul_le x y).trans
        (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one)).trans_lt hy)
    · exact Or.inr (smul_zero _)
}

/--
The `r`-reduction, quotient of `UnitBall A` by `Reduction.ideal r A`. Used for `0 < r`.
See `Reduction.mk`, `Reduction.lift`, `Reduction.mk_eq_mk`, `Reduction.induction_on`.
The implementation is not exposed, to avoid expensive unfolding in downstream code.
-/
def Reduction (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] := UnitBall A ⧸ Reduction.ideal r A

variable (A) in
/-- Ordinary reduction. -/
abbrev ResidueRing := Reduction 1 A

namespace Reduction

instance : CommRing (Reduction r A) :=
  inferInstanceAs (CommRing (UnitBall A ⧸ ideal r A))

theorem mem_ideal' {x : UnitBall A} :
    x ∈ ideal r A ↔ ‖x‖ < r ∨ x = 0 := Iff.rfl

theorem mem_ideal (hr : 0 < r) {x : UnitBall A} : x ∈ ideal r A ↔ ‖x‖ < r :=
  mem_ideal'.trans <| or_iff_left_of_imp (by rintro rfl; simpa using hr)

/-- Quotient map. -/
def mk (r : ℝ) : UnitBall A →+* Reduction r A :=
  Ideal.Quotient.mk (ideal r A)

theorem mk_surjective : Function.Surjective (mk (A := A) r) :=
  Ideal.Quotient.mk_surjective

theorem mk_eq_zero_iff_mem {x : UnitBall A} : mk r x = 0 ↔ x ∈ ideal r A :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq_zero' {x : UnitBall A} :
    mk r x = 0 ↔ ‖x‖ < r ∨ x = 0 := mk_eq_zero_iff_mem.trans mem_ideal'

theorem mk_eq_zero (hr : 0 < r) {x : UnitBall A} :
    mk r x = 0 ↔ ‖x‖ < r := mk_eq_zero_iff_mem.trans (mem_ideal hr)

theorem mk_eq_mk' {x y : UnitBall A} :
    mk r x = mk r y ↔ ‖x - y‖ < r ∨ x = y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero', sub_eq_zero]

theorem mk_eq_mk (hr : 0 < r) {x y : UnitBall A} :
    mk r x = mk r y ↔ ‖x - y‖ < r := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero hr]

theorem mk_eq_zero_of_lt {x : UnitBall A} (h : ‖x‖ < r) :
    mk r x = 0 := mk_eq_zero'.mpr (Or.inl h)

theorem mk_eq_mk_of_lt {x y : UnitBall A} (h : ‖x - y‖ < r) :
    mk r x = mk r y := mk_eq_mk'.mpr (Or.inl h)


theorem induction_on {P : Reduction r A → Prop} (x : Reduction r A)
    (mk : ∀ a, P (mk r a)) : P x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact mk a

theorem forall_mk {P : Reduction r A → Prop} : (∀ x, P x) ↔ ∀ a, P (mk r a) :=
  mk_surjective.forall

/-- Lift a ring homomorphism to the quotient. -/
def lift (r : ℝ) (f : UnitBall A →+* S) (h : ∀ x, ‖x‖ < r → f x = 0) :
    Reduction r A →+* S :=
  Ideal.Quotient.lift (ideal r A) f fun x hx =>
    (mem_ideal'.mp hx).elim (h x) (by rintro rfl; exact map_zero _)

@[simp] theorem lift_mk (f : UnitBall A →+* S) (h) (x) :
    lift r f h (mk r x) = f x :=
  Ideal.Quotient.lift_mk _ _ _

@[simp] theorem lift_comp_mk (f : UnitBall A →+* S) (h) :
    (lift r f h).comp (mk r) = f :=
  RingHom.ext (lift_mk f h)

/-- Extensionality by precomposition with `mk`. -/
theorem hom_ext {f g : Reduction r A →+* S} (h : f.comp (mk r) = g.comp (mk r)) : f = g :=
  RingHom.ext <| forall_mk.mpr (DFunLike.congr_fun h)

theorem ext {f g : Reduction r A →+* S} (h : ∀ x, f (mk r x) = g (mk r x)) : f = g :=
  RingHom.ext <| forall_mk.mpr h

/-- Functoriality of reduction. -/
def map (r : ℝ) (f :ContractiveHom A B) : Reduction r A →+* Reduction r B :=
  lift r ((mk r).comp (UnitBall.map f)) fun x hx =>
    mk_eq_zero_of_lt ((UnitBall.norm_map_le f x).trans_lt hx)

@[simp] theorem map_mk (f :ContractiveHom A B) (x) :
    map r f (mk r x) = mk r (UnitBall.map f x) :=
  lift_mk _ _ _

theorem map_comp_mk (f :ContractiveHom A B) :
    (map r f).comp (mk r) = (mk r).comp (UnitBall.map f) :=
  RingHom.ext (map_mk f)

@[simp] theorem map_id : map r (ContractiveHom.id A) = RingHom.id _ :=
  ext fun _ => by rw [map_mk, UnitBall.map_id]; rfl

theorem map_comp (r : ℝ) (f :ContractiveHom B C) (g :ContractiveHom A B) :
    map r (f.comp g) = (map r f).comp (map r g) :=
  ext fun _ => by rw [RingHom.comp_apply, map_mk, map_mk, map_mk, UnitBall.map_comp]; rfl

theorem map_eq_iff (hr : 0 < r) {f g :ContractiveHom A B} :
    map r f = map r g ↔ ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ < r := by
  have iff (x : UnitBall A) :
      map r f (mk r x) = map r g (mk r x) ↔ ‖f x - g x‖ < r := by
    rw [map_mk, map_mk]
    exact mk_eq_mk hr
  exact ⟨fun h x hx => (iff ⟨x, hx⟩).mp (by rw [h]),
    fun h => ext fun x => (iff x).mpr (h _ x.norm_le)⟩

/-- Transition map between reductions. -/
def weaken (h : r ≤ s) : Reduction r A →+* Reduction s A :=
  lift r (mk s) fun _ hx => mk_eq_zero_of_lt (hx.trans_le h)

@[simp] theorem weaken_mk (h : r ≤ s) (x : UnitBall A) :
    weaken h (mk r x) = mk s x :=
  lift_mk _ _ _

@[simp] theorem weaken_comp_mk (h : r ≤ s) :
    (weaken h).comp (mk r) = mk (A := A) s :=
  RingHom.ext (weaken_mk h)

@[simp] theorem weaken_refl : weaken (A := A) (le_refl r) = RingHom.id _ :=
  ext (weaken_mk _)

@[simp] theorem weaken_comp_weaken (h : s ≤ t) (h' : r ≤ s) :
    (weaken h).comp (weaken h') = weaken (A := A) (h'.trans h) := by
  apply ext
  simp

@[simp] theorem weaken_weaken (h : s ≤ t) (h' : r ≤ s) (x : Reduction r A) :
    weaken h (weaken h' x) = weaken (h'.trans h) x :=
  DFunLike.congr_fun (weaken_comp_weaken h h') x

theorem weaken_surjective (h : r ≤ s) : Function.Surjective (weaken (A := A) h) := by
  rintro x
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact ⟨_, weaken_mk h x⟩

theorem weaken_comp_map (h : r ≤ s) (f :ContractiveHom A B) :
    (weaken h).comp (map r f) = (map s f).comp (weaken h) := by
  apply ext
  simp

theorem weaken_map (h : r ≤ s) (f :ContractiveHom A B) (x : Reduction r A) :
    weaken h (map r f x) = map s f (weaken h x) :=
  DFunLike.congr_fun (weaken_comp_map h f) x

theorem map_eq_mono (h : r ≤ s) {f g :ContractiveHom A B} (hfg : map r f = map r g) :
    map s f = map s g := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := weaken_surjective h x
  rw [← weaken_map, ← weaken_map, hfg]

theorem map_injective (hr : 0 < r) {f :ContractiveHom A B} (hf : Isometry f) :
    Function.Injective (map r f) := by
  intro x y
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  rw [map_mk, map_mk, mk_eq_mk hr, mk_eq_mk hr,
    UnitBall.norm_eq, UnitBall.coe_sub, UnitBall.coe_map, UnitBall.coe_map, ← dist_eq_norm_sub, hf.dist_eq]
  rw [dist_eq_norm_sub]
  exact id

theorem map_surjective {f :ContractiveHom A B} (hf : Function.Surjective (UnitBall.map f)) :
    Function.Surjective (map r f) := by
  intro y
  obtain ⟨y, rfl⟩ := mk_surjective y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨_, map_mk f x⟩

theorem map_bijective (hr : 0 < r) {f :ContractiveHom A B} (hf : Isometry f)
    (hd : DenseRange f) : Function.Bijective (map r f) := by
  refine ⟨map_injective hr hf, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := mk_surjective y
  obtain ⟨x, hx⟩ := hd.exists_dist_lt (y : B) (lt_min hr one_pos)
  rw [dist_comm, dist_eq_norm_sub, lt_min_iff] at hx
  have hx' : ‖x‖ ≤ 1 := by
    rw [← (AddMonoidHomClass.isometry_iff_norm f).mp hf]
    exact le_trans (by rw [sub_add_cancel]) <|
      (IsUltrametricDist.norm_add_le_max (f x - y) (y : B)).trans (max_le hx.2.le y.norm_le)
  exact ⟨mk r ⟨x, hx'⟩, (map_mk _ _).trans (mk_eq_mk_of_lt hx.1)⟩

/-- Functoriality of reduction for equivalences. -/
def mapEquiv (r : ℝ) (e :IsometricRingEquiv A B) : Reduction r A ≃+* Reduction r B where
  __ := map r e.hom
  invFun := map r e.symm.hom
  left_inv := by
    change ∀ x, ((map r e.symm.hom).comp (map r e.hom)) x = x
    rw [← map_comp, e.symm_comp_self, map_id]
    intro; rfl
  right_inv := by
    change ∀ x, ((map r e.hom).comp (map r e.symm.hom)) x = x
    rw [← map_comp, e.self_comp_symm, map_id]
    intro; rfl

@[simp] theorem mapEquiv_apply (e :IsometricRingEquiv A B) (x) :
    mapEquiv r e x = map r e.hom x := rfl

@[simp] theorem mapEquiv_symm (e :IsometricRingEquiv A B) :
    (mapEquiv r e).symm = mapEquiv r e.symm := rfl

theorem subsingleton (h : 1 < r) : Subsingleton (Reduction r A) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  exact mk_eq_mk_of_lt ((x - y).norm_le_one.trans_lt h)

theorem nontrivial [NormOneClass A] (h : r ≤ 1) : Nontrivial (Reduction r A) := by
  refine ⟨mk r 1, 0, fun e => ?_⟩
  rcases mk_eq_zero'.mp e with h' | h'
  · exact h.not_gt (by rwa [norm_one] at h')
  · have : (1 : ℝ) = 0 := by simpa using congrArg norm h'
    exact one_ne_zero this

end Reduction

namespace ResidueRing

/-- Quotient map for the ordinary reduction. Abbreviation for `Reduction.mk 1`. -/
abbrev mk : UnitBall A →+* ResidueRing A := Reduction.mk 1

/-- Functoriality of ordinary reduction. -/
abbrev map (f :ContractiveHom A B) : ResidueRing A →+* ResidueRing B := Reduction.map 1 f

theorem mk_surjective : Function.Surjective (mk (A := A)) :=
  Reduction.mk_surjective

theorem mk_eq_zero {x : UnitBall A} : mk x = 0 ↔ ‖x‖ < 1 :=
  Reduction.mk_eq_zero one_pos

theorem mk_ne_zero {x : UnitBall A} : mk x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, mk_eq_zero, not_lt]
  exact ⟨fun h => x.norm_le_one.antisymm h, Eq.ge⟩

theorem mk_eq_mk {x y : UnitBall A} : mk x = mk y ↔ ‖x - y‖ < 1 :=
  Reduction.mk_eq_mk one_pos

theorem map_eq_iff {f g :ContractiveHom A B} :
    map f = map g ↔ ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ < 1 :=
  Reduction.map_eq_iff one_pos

instance [NormOneClass A] : Nontrivial (ResidueRing A) :=
  Reduction.nontrivial le_rfl

end ResidueRing

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem ResidueRing.isField : IsField (ResidueRing K) where
  exists_pair_ne := exists_pair_ne _
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
    exact isUnit_iff_exists_inv.mp ((UnitBall.isUnit_iff.mpr (ResidueRing.mk_ne_zero.mp ha)).map ResidueRing.mk)

instance : Field (ResidueRing K) := ResidueRing.isField.toField

end Field

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  {p : ℕ} [CharP R p]

scoped instance (priority := 500) residueRingCharP [Nontrivial (ResidueRing R)] [Fact p.Prime] :
    CharP (ResidueRing R) p := by
  apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
  rw [← map_natCast ResidueRing.mk, CharP.cast_eq_zero, map_zero]

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.Reduction


-- >>> OAI.Analysis.Nonarchimedean.MvTate.Reduction
section
/-!
# Reduction of the closed unit polydisc

Reduction of the unit Tate algebra at any positive threshold is the polynomial
ring over the corresponding reduction of the coefficient ring. The equivalence
commutes with coefficient maps and evaluation.
-/

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.MvTate

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

variable {r : ℝ}

/-- The coordinate variable in the closed unit ball. -/
def XBall (i : σ) : UnitBall (MvTate R (1 : σ → Radius)) := ⟨X i, norm_X_le i⟩

@[simp] theorem coe_XBall (i : σ) : (XBall (R := R) i).val = X i := rfl

omit [NormOneLeOne R] in
theorem norm_coeff_le_one_disc (d : σ →₀ ℕ) (f : MvTate R 1) :
    ‖coeff d f‖ ≤ ‖f‖ := by
  simpa using f.norm_coeff_le d

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (d : σ →₀ ℕ) : UnitBall (MvTate R (1 : σ → Radius)) →+ UnitBall R where
  toFun f := ⟨coeff d f.val, (norm_coeff_le_one_disc _ _).trans f.norm_le⟩
  map_zero' := UnitBall.ext (map_zero (coeff d))
  map_add' _ _ := UnitBall.ext (map_add (coeff d) _ _)

def ofMvPolynomialBall :
    MvPolynomial σ (UnitBall R) →+* UnitBall (MvTate R (1 : σ → Radius)) :=
  UnitBall.lift ((ofMvPolynomial _).toRingHom.comp (MvPolynomial.map UnitBall.coe))
    fun p => norm_le_iff.mpr fun d => by
      simpa [MvPolynomial.coeff_map] using (p.coeff d).norm_le

@[simp] theorem coe_coeffBall (d : σ →₀ ℕ) (f : UnitBall (MvTate R 1)) :
    (coeffBall d f : R) = coeff d f.val := rfl

theorem coe_ofMvPolynomialBall (p : MvPolynomial σ (UnitBall R)) :
    (ofMvPolynomialBall p).val = ofMvPolynomial 1 (MvPolynomial.map UnitBall.coe p) := rfl

@[simp] theorem ofMvPolynomialBall_C (a : UnitBall R) :
    ofMvPolynomialBall (σ := σ) (MvPolynomial.C a) = UnitBall.map C a := by
  apply UnitBall.ext
  rw [coe_ofMvPolynomialBall, MvPolynomial.map_C, ofMvPolynomial_C]
  rfl

@[simp] theorem ofMvPolynomialBall_X (i : σ) :
    ofMvPolynomialBall (R := R) (MvPolynomial.X i) = XBall i := by
  apply UnitBall.ext
  simp [coe_ofMvPolynomialBall]

@[simp] theorem coeffBall_ofMvPolynomialBall (d) (p : MvPolynomial σ (UnitBall R)) :
    coeffBall d (ofMvPolynomialBall p) = p.coeff d :=
  UnitBall.ext (MvPolynomial.coeff_map UnitBall.coe p d)

theorem denseRange_ofMvPolynomialBall :
    DenseRange (ofMvPolynomialBall (σ := σ) (R := R)) := by
  intro f
  let p d := MvPolynomial.monomial d (coeffBall d f)
  have h : HasSum (fun d => ofMvPolynomialBall (p d)) f := by
    rw [HasSum, UnitBall.isometry_coe.isUniformInducing.isInducing.tendsto_nhds_iff]
    simpa [HasSum, Function.comp_def, p, coe_ofMvPolynomialBall] using f.val.hasSum
  exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun s =>
    ⟨_, map_sum ofMvPolynomialBall p s⟩)

/-- Constants and coordinates induce the polynomial map on reductions. -/
def reductionPolynomial (r : ℝ) :
    MvPolynomial σ (Reduction r R) →+* Reduction r (MvTate R (1 : σ → Radius)) :=
  MvPolynomial.eval₂Hom (Reduction.map r C) fun i => Reduction.mk r (XBall i)

@[simp] theorem reductionPolynomial_C (a : Reduction r R) :
    reductionPolynomial (σ := σ) r (MvPolynomial.C a) = Reduction.map r C a :=
  MvPolynomial.eval₂Hom_C ..

@[simp] theorem reductionPolynomial_X (i : σ) :
    reductionPolynomial (R := R) r (MvPolynomial.X i) = Reduction.mk r (XBall i) :=
  MvPolynomial.eval₂Hom_X' ..

@[simp] theorem reductionPolynomial_map_mk (p : MvPolynomial σ (UnitBall R)) :
    reductionPolynomial r (MvPolynomial.map (Reduction.mk r) p) =
      Reduction.mk r (ofMvPolynomialBall p) := by
  have h : (reductionPolynomial (σ := σ) (R := R) r).comp (MvPolynomial.map (Reduction.mk r)) =
      (Reduction.mk r).comp ofMvPolynomialBall := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun h p

theorem reductionPolynomial_surjective (hr : 0 < r) :
    Function.Surjective (reductionPolynomial (σ := σ) (R := R) r) := by
  intro f
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  obtain ⟨p, hp⟩ := denseRange_ofMvPolynomialBall.exists_dist_lt f hr
  exact ⟨_, (reductionPolynomial_map_mk p).trans
    (Reduction.mk_eq_mk_of_lt (by rwa [← dist_eq_norm_sub, dist_comm]))⟩

theorem coeff_of_reductionPolynomial_eq {p : MvPolynomial σ (Reduction r R)}
    {f : UnitBall (MvTate R (1 : σ → Radius))}
    (h : reductionPolynomial r p = Reduction.mk r f) (d) :
    p.coeff d = Reduction.mk r (coeffBall d f) := by
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ Reduction.mk_surjective p
  rw [reductionPolynomial_map_mk, Reduction.mk_eq_mk'] at h
  rw [MvPolynomial.coeff_map, ← coeffBall_ofMvPolynomialBall]
  rcases h with h|rfl
  · apply Reduction.mk_eq_mk_of_lt
    rw [← map_sub]
    exact lt_of_le_of_lt (norm_coeff_le_one_disc ..) h
  · rfl

theorem reductionPolynomial_injective :
    Function.Injective (reductionPolynomial (σ := σ) (R := R) r) := by
  intro p q h
  obtain ⟨f, hf⟩ := Reduction.mk_surjective (reductionPolynomial r q)
  apply MvPolynomial.ext
  intro d
  rw [coeff_of_reductionPolynomial_eq (h.trans hf.symm), coeff_of_reductionPolynomial_eq hf.symm]

/-- Polynomial description of reduction of unit Tate algebra. -/
def reductionEquiv (hr : 0 < r) :
    Reduction r (MvTate R (1 : σ → Radius)) ≃+* MvPolynomial σ (Reduction r R) :=
  (RingEquiv.ofBijective (reductionPolynomial r)
    ⟨reductionPolynomial_injective, reductionPolynomial_surjective hr⟩).symm

abbrev residueEquiv :
    ResidueRing (MvTate R (1 : σ → Radius)) ≃+* MvPolynomial σ (ResidueRing R) := reductionEquiv one_pos

variable (hr : 0 < r)

@[simp] theorem coe_reductionEquiv_symm :
    ⇑(reductionEquiv (σ := σ) (R := R) hr).symm = reductionPolynomial r := rfl

@[simp] theorem reductionEquiv_reductionPolynomial (p : MvPolynomial σ (Reduction r R)) :
    reductionEquiv hr (reductionPolynomial r p) = p := (reductionEquiv hr).apply_symm_apply p

@[simp] theorem reductionPolynomial_reductionEquiv (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionPolynomial r (reductionEquiv hr f) = f := (reductionEquiv hr).symm_apply_apply f

@[simp] theorem coeff_reductionEquiv_mk (f : UnitBall (MvTate R (1 : σ → Radius))) (d) :
    (reductionEquiv hr (Reduction.mk r f)).coeff d = Reduction.mk r (coeffBall d f) :=
  coeff_of_reductionPolynomial_eq (reductionPolynomial_reductionEquiv ..) _

@[simp] theorem reductionEquiv_map_C (a : Reduction r R) :
    reductionEquiv (σ := σ) hr (Reduction.map r C a) = MvPolynomial.C a := by
  rw [← reductionPolynomial_C, reductionEquiv_reductionPolynomial]

@[simp] theorem reductionEquiv_mk_map_C (a : UnitBall R) :
    reductionEquiv (σ := σ) hr (Reduction.mk r (UnitBall.map C a)) =
      MvPolynomial.C (Reduction.mk r a) := by
  rw [← Reduction.map_mk, reductionEquiv_map_C]

@[simp] theorem reductionEquiv_mk_XBall (i : σ) :
    reductionEquiv (R := R) hr (Reduction.mk r (XBall i)) = MvPolynomial.X i := by
  rw [← reductionPolynomial_X, reductionEquiv_reductionPolynomial]

@[simp] theorem reductionEquiv_mk_ofMvPolynomialBall (p : MvPolynomial σ (UnitBall R)) :
    reductionEquiv hr (Reduction.mk r (ofMvPolynomialBall p)) =
      MvPolynomial.map (Reduction.mk r) p := by
  rw [← reductionPolynomial_map_mk, reductionEquiv_reductionPolynomial]

include hr in
theorem reduction_hom_ext {D : Type*} [Semiring D]
    {f g : Reduction r (MvTate R (1 : σ → Radius)) →+* D}
    (hC : ∀ a, f (Reduction.map r C a) = g (Reduction.map r C a))
    (hX : ∀ i, f (Reduction.mk r (XBall i)) = g (Reduction.mk r (XBall i))) :
    f = g := by
  have h : f.comp (reductionPolynomial r) = g.comp (reductionPolynomial r) := by
    apply MvPolynomial.ringHom_ext <;> simp [hC, hX]
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := reductionPolynomial_surjective hr x
  exact DFunLike.congr_fun h p

theorem reductionEquiv_weaken {s : ℝ} (h : r ≤ s)
    (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionEquiv (hr.trans_le h) (Reduction.weaken h f) =
      MvPolynomial.map (Reduction.weaken h) (reductionEquiv hr f) := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  ext; simp [MvPolynomial.coeff_map]

variable (φ :ContractiveHom R S)

@[simp] theorem coeffBall_map (d) (f : UnitBall (MvTate R (1 : σ → Radius))) :
    coeffBall d (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall d f) := rfl

theorem reductionEquiv_map (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionEquiv hr (Reduction.map r (map φ) f) =
      MvPolynomial.map (Reduction.map r φ) (reductionEquiv hr f) := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  ext; simp [MvPolynomial.coeff_map]

@[simp] theorem constantCoeff_reductionEquiv (f : Reduction r (MvTate R (1 : σ → Radius))) :
    MvPolynomial.constantCoeff (reductionEquiv hr f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk]
  exact coeff_reductionEquiv_mk hr f 0

variable [CompleteSpace S] (x : σ → UnitBall S)

@[simp] theorem Ball_map_eval₂_XBall (i : σ) :
    UnitBall.map (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) (XBall i) = x i :=
  UnitBall.ext (eval₂_X ..)

theorem map_eval₂_reductionPolynomial (p : MvPolynomial σ (Reduction r R)) :
    Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) (reductionPolynomial r p) =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) p := by
  have h : (Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le))).comp
      (reductionPolynomial r) =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, reductionPolynomial_C,
        ← RingHom.comp_apply, ← Reduction.map_comp, eval₂_comp_C]
    · simp
  exact DFunLike.congr_fun h p

theorem map_eval₂ (f : Reduction r (MvTate R (1 : σ → Radius))) :
    Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) f =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) (reductionEquiv hr f) := by
  rw [← map_eval₂_reductionPolynomial, reductionPolynomial_reductionEquiv]

end OAI.Analysis.Nonarchimedean.MvTate
end
-- <<< OAI.Analysis.Nonarchimedean.MvTate.Reduction


-- >>> OAI.Analysis.Nonarchimedean.MvBoundedSeries.Reduction
section
/-!
# Reduction of bounded multivariate series

The unit ball consists of series over the unit ball of the coefficient ring.
Reduction maps onto formal series over the reduced ring. Its kernel can be
nonzero if infinitely many coefficient norms approach the threshold from below,
but it maps to zero upon increasing the threshold.
-/

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- The coordinate variable in the closed unit ball. -/
def XBall (i : σ) : UnitBall (MvBoundedSeries σ R) := ⟨X i, norm_X_le i⟩

@[simp] theorem coe_XBall (i : σ) : (XBall (R := R) i).val = X i := rfl

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (d : σ →₀ ℕ) : UnitBall (MvBoundedSeries σ R) →+ UnitBall R where
  toFun f := ⟨coeff d f.val, (norm_coeff_le _ _).trans f.norm_le⟩
  map_zero' := UnitBall.ext (map_zero (coeff d))
  map_add' _ _ := UnitBall.ext (map_add (coeff d) _ _)

@[simp] theorem coe_coeffBall (d) (f : UnitBall (MvBoundedSeries σ R)) :
    (coeffBall d f : R) = coeff d f.val := rfl

/-- Regard a series over the unit ball as an integral bounded series. -/
def ofSeriesBall (p : MvPowerSeries σ (UnitBall R)) : UnitBall (MvBoundedSeries σ R) :=
  ⟨⟨MvPowerSeries.map UnitBall.coe p,
      1, fun d => (MvPowerSeries.coeff d p).norm_le⟩,
    norm_le_iff.mpr fun d => (MvPowerSeries.coeff d p).norm_le⟩

/-- The ring equivalence obtained by including each coefficient from the unit ball. -/
def ofSeriesEquiv : MvPowerSeries σ (UnitBall R) ≃+* UnitBall (MvBoundedSeries σ R) where
  toFun := ofSeriesBall
  invFun f := fun d => coeffBall d f
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := UnitBall.ext (toSeries_injective (map_mul (MvPowerSeries.map UnitBall.coe) p q))
  map_add' _ _ := rfl

/-- Identify integral bounded series with arbitrary series of integral coefficients. -/
def ballEquiv : UnitBall (MvBoundedSeries σ R) ≃+* MvPowerSeries σ (UnitBall R) :=
  ofSeriesEquiv.symm

@[simp] theorem coeff_ballEquiv (f : UnitBall (MvBoundedSeries σ R)) (d) :
    MvPowerSeries.coeff d (ballEquiv f) = coeffBall d f := rfl

@[simp] theorem toSeries_ballEquiv_symm (p : MvPowerSeries σ (UnitBall R)) :
    (ballEquiv.symm p).val.toSeries = MvPowerSeries.map UnitBall.coe p := rfl

@[simp] theorem coeffBall_ballEquiv_symm (p : MvPowerSeries σ (UnitBall R)) (d) :
    coeffBall d (ballEquiv.symm p) = MvPowerSeries.coeff d p := rfl

@[simp] theorem ballEquiv_map_C (a : UnitBall R) :
    ballEquiv (σ := σ) (UnitBall.map C a) = MvPowerSeries.C a := by
  apply ballEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply UnitBall.ext; apply toSeries_injective; simp

@[simp] theorem ballEquiv_XBall (i : σ) :
    ballEquiv (R := R) (XBall i) = MvPowerSeries.X i := by
  apply ballEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply UnitBall.ext; apply toSeries_injective; simp

/-- Map to series over the reduction, by reducing each coefficient. -/
def reductionSeries (r : ℝ) :
    Reduction r (MvBoundedSeries σ R) →+* MvPowerSeries σ (Reduction r R) :=
  Reduction.lift r ((MvPowerSeries.map (Reduction.mk r)).comp ballEquiv.toRingHom)
    fun f hf => MvPowerSeries.ext fun d =>
      Reduction.mk_eq_zero_of_lt ((norm_coeff_le f.val d).trans_lt hf)

/-- The coefficientwise reduction map at threshold one. -/
abbrev residueSeries :
    ResidueRing (MvBoundedSeries σ R) →+* MvPowerSeries σ (ResidueRing R) := reductionSeries 1

variable {r s : ℝ}

theorem reductionSeries_mk (f : UnitBall (MvBoundedSeries σ R)) :
    reductionSeries r (Reduction.mk r f) = MvPowerSeries.map (Reduction.mk r) (ballEquiv f) :=
  Reduction.lift_mk ..

@[simp] theorem coeff_reductionSeries_mk (f : UnitBall (MvBoundedSeries σ R)) (d) :
    MvPowerSeries.coeff d (reductionSeries r (Reduction.mk r f)) =
      Reduction.mk r (coeffBall d f) := by
  simp [reductionSeries_mk]

theorem reductionSeries_surjective :
    Function.Surjective (reductionSeries (R := R) (σ := σ) r) := by
  intro p
  choose a ha using fun d => Reduction.mk_surjective (MvPowerSeries.coeff d p)
  let q : MvPowerSeries σ (UnitBall R) := a
  refine ⟨Reduction.mk r (ballEquiv.symm q), MvPowerSeries.ext fun d => ?_⟩
  rw [coeff_reductionSeries_mk, coeffBall_ballEquiv_symm]
  exact ha d

@[simp] theorem constantCoeff_reductionSeries (f : Reduction r (MvBoundedSeries σ R)) :
    MvPowerSeries.constantCoeff (reductionSeries r f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk]
  exact coeff_reductionSeries_mk f 0

@[simp] theorem reductionSeries_mk_map_C (a : UnitBall R) :
    reductionSeries (σ := σ) r (Reduction.mk r (UnitBall.map C a)) =
      MvPowerSeries.C (Reduction.mk r a) := by
  simp [reductionSeries_mk]

@[simp] theorem reductionSeries_map_C (a : Reduction r R) :
    reductionSeries (σ := σ) r (Reduction.map r C a) = MvPowerSeries.C a := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective a; simp

@[simp] theorem reductionSeries_mk_XBall (i : σ) :
    reductionSeries (R := R) r (Reduction.mk r (XBall i)) = MvPowerSeries.X i := by
  simp [reductionSeries_mk]

@[simp] theorem coeffBall_map (φ :ContractiveHom R S) (f : UnitBall (MvBoundedSeries σ R)) (d) :
    coeffBall d (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall d f) := rfl

theorem reductionSeries_map (φ :ContractiveHom R S) (f : Reduction r (MvBoundedSeries σ R)) :
    reductionSeries r (Reduction.map r (map φ) f) =
      MvPowerSeries.map (Reduction.map r φ) (reductionSeries r f) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

theorem reductionSeries_ofTate (hr : 0 < r) (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionSeries r (Reduction.map r ofTate f) = MvTate.reductionEquiv hr f := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f
  ext
  rw [Reduction.map_mk, coeff_reductionSeries_mk, MvPolynomial.coeff_coe,
    MvTate.coeff_reductionEquiv_mk]
  rfl

theorem reductionSeries_weaken (h : r ≤ s) (f : Reduction r (MvBoundedSeries σ R)) :
    reductionSeries s (Reduction.weaken h f) =
      MvPowerSeries.map (Reduction.weaken h) (reductionSeries r f) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

theorem ker_reductionSeries_le_ker_weaken (h : r < s) :
    RingHom.ker (reductionSeries (σ := σ) (R := R) r) ≤ RingHom.ker (Reduction.weaken h.le) := by
  intro f hf
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [RingHom.mem_ker] at hf ⊢
  rw [Reduction.weaken_mk]
  have hc d : ‖coeffBall d f‖ < r ∨ coeffBall d f = 0 := by
    rw [← Reduction.mk_eq_zero', ← coeff_reductionSeries_mk, hf, map_zero]
  by_cases hr : 0 ≤ r
  · exact Reduction.mk_eq_zero_of_lt (lt_of_le_of_lt (norm_le_iff.mpr fun d =>
      (hc d).elim le_of_lt fun hd => by change ‖coeffBall d f‖ ≤ r; simpa [hd]) h)
  have : f = 0 := UnitBall.ext (ext fun d => congrArg UnitBall.val
    ((hc d).resolve_left (fun hd => hr ((norm_nonneg _).trans hd.le))))
  simp [this]

/-- Lift series over the reduction, well-defined after weakening. -/
def ofReductionSeries (h : r < s) :
    MvPowerSeries σ (Reduction r R) →+* Reduction s (MvBoundedSeries σ R) :=
  (reductionSeries r).liftOfSurjective reductionSeries_surjective
    ⟨Reduction.weaken h.le, ker_reductionSeries_le_ker_weaken h⟩

@[simp] theorem ofReductionSeries_comp_reductionSeries (h : r < s) :
    (ofReductionSeries (σ := σ) (R := R) h).comp (reductionSeries r) = Reduction.weaken h.le :=
  RingHom.liftOfSurjective_comp ..

@[simp] theorem ofReductionSeries_reductionSeries (h : r < s) (f : Reduction r (MvBoundedSeries σ R)) :
    ofReductionSeries h (reductionSeries r f) = Reduction.weaken h.le f :=
  DFunLike.congr_fun (ofReductionSeries_comp_reductionSeries h) f

@[simp] theorem reductionSeries_ofReductionSeries (h : r < s) (p : MvPowerSeries σ (Reduction r R)) :
    reductionSeries s (ofReductionSeries h p) = MvPowerSeries.map (Reduction.weaken h.le) p := by
  obtain ⟨_, rfl⟩ := reductionSeries_surjective p
  rw [ofReductionSeries_reductionSeries, reductionSeries_weaken]

theorem ofReductionSeries_surjective (h : r < s) :
    Function.Surjective (ofReductionSeries (σ := σ) (R := R) h) := by
  intro f
  obtain ⟨g, rfl⟩ := Reduction.weaken_surjective h.le f
  exact ⟨_, ofReductionSeries_reductionSeries h g⟩

theorem ker_reductionSeries_le_ker_restrict [Finite σ] {t : σ → Radius} (ht : ∀ i, t i < 1)
    (hr : 0 < r) :
    RingHom.ker (reductionSeries (R := R) r) ≤ RingHom.ker (Reduction.map r (restrict ht)) := by
  intro f hf
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [RingHom.mem_ker] at hf ⊢
  rw [Reduction.map_mk, Reduction.mk_eq_zero hr, UnitBall.norm_eq, UnitBall.coe_map,
    MvTate.norm_lt_iff]
  intro d
  rw [coeff_restrict]
  have hw : MvTate.weight t d ≤ 1 :=
    (MvTate.weight_mono d (show t ≤ 1 from fun i => (ht i).le)).trans_eq (MvTate.weight_one _)
  apply (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt
  change ‖coeffBall d f‖ < r
  rw [← Reduction.mk_eq_zero hr, ← coeff_reductionSeries_mk, hf, map_zero]

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.MvBoundedSeries.Reduction


-- >>> OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension
section
/-!
# Reduction extended by zero

This file collects elementary lemmas to streamline coordinatewise reduction
calculations when the inputs are supplied as elements of a ring `R` rather
than of its unit ball `UnitBall R`. The map `residue : R → ResidueRing R` is extended by zero
outside the unit ball. For calculations in `UnitBall R` directly, use `ResidueRing.mk`.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.Reduction

section Ring

variable {R S : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [SeminormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {x y : R}

/-- Reduction on the unit ball; zero elsewhere. -/

def residue (x : R) : ResidueRing R :=
  if h : ‖x‖ ≤ 1 then ResidueRing.mk ⟨x, h⟩ else 0

@[simp]
theorem residue_coe (x : UnitBall R) : residue (x : R) = ResidueRing.mk x :=
  dite_eq_left x.norm_le

theorem residue_of_le (hx : ‖x‖ ≤ 1) : residue x = ResidueRing.mk ⟨x, hx⟩ :=
  dite_eq_left hx

theorem residue_of_gt (hx : 1 < ‖x‖) : residue x = 0 :=
  dite_eq_right hx.not_ge

theorem exists_residue (a : ResidueRing R) : ∃ x, ‖x‖ ≤ 1 ∧ residue x = a := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
  exact ⟨_, x.norm_le, residue_coe _⟩

theorem residue_eq_residue (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residue x = residue y ↔ ‖x - y‖ < 1 := by
  rw [residue_of_le hx, residue_of_le hy]
  exact ResidueRing.mk_eq_mk

theorem residue_eq_zero (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_of_le hx]
  exact ResidueRing.mk_eq_zero

theorem residue_ne_zero : residue x ≠ 0 ↔ ‖x‖ = 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [residue_of_le hx]
    exact ResidueRing.mk_ne_zero
  · simp only [residue_of_gt hx, ne_eq, not_true_eq_false, false_iff]
    exact hx.ne'

@[simp]
theorem residue_zero : residue (0 : R) = 0 :=
  (residue_coe 0).trans (map_zero _)

@[simp]
theorem residue_one : residue (1 : R) = 1 :=
  (residue_coe 1).trans (map_one _)

@[simp]
theorem residue_neg (x : R) : residue (-x) = -residue x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [residue_of_le hx, ← map_neg]
    rw [← residue_coe]
    rfl
  · rw [residue_of_gt hx, residue_of_gt (by rwa [norm_neg]), neg_zero]

theorem residue_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_add]
  rw [← residue_coe]
  rfl

theorem residue_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_sub]
  rw [← residue_coe]
  rfl

theorem residue_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_mul]
  rw [← residue_coe]
  rfl

theorem residue_pow (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  rw [residue_of_le hx, ← map_pow]
  rw [← residue_coe]
  rfl

theorem residue_map (f :ContractiveHom R S) (hx : ‖x‖ ≤ 1) :
    residue (f x) = ResidueRing.map f (residue x) := by
  rw [residue_of_le hx, Reduction.map_mk]
  rw [← residue_coe]
  rfl

theorem residue_map_of_isometry (f :ContractiveHom R S) (hf : Isometry f) (x : R) :
    residue (f x) = ResidueRing.map f (residue x) := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact residue_map f hx
  · rw [residue_of_gt hx, map_zero]
    exact residue_of_gt (by rwa [hf.norm_map_of_map_zero (map_zero _)])

theorem residue_sum {ι : Type*} {s : Finset ι} {x : ι → R} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    residue (∑ i ∈ s, x i) = ∑ i ∈ s, residue (x i) := by
  let y (i : s) : UnitBall R := ⟨_, hx i i.2⟩
  rw [← Finset.sum_attach, ← Finset.sum_attach s (fun i => residue (x i))]
  change residue (∑ i ∈ _, UnitBall.coe (y i)) = ∑ i ∈ _, residue ((y i : UnitBall R) : R)
  rw [← map_sum, UnitBall.coe_apply, residue_coe, map_sum]
  simp only [residue_coe]

theorem residue_prod {ι : Type*} {s : Finset ι} {x : ι → R} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    residue (∏ i ∈ s, x i) = ∏ i ∈ s, residue (x i) := by
  let y (i : s) : UnitBall R := ⟨_, hx i i.2⟩
  rw [← Finset.prod_attach, ← Finset.prod_attach s (fun i => residue (x i))]
  change residue (∏ i ∈ _, UnitBall.coe (y i)) = ∏ i ∈ _, residue ((y i : UnitBall R) : R)
  rw [← map_prod, UnitBall.coe_apply, residue_coe, map_prod]
  simp only [residue_coe]

end Ring

section Field

variable {R : Type*} [NormedField R] [IsUltrametricDist R]

theorem residue_pow' (x : R) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact residue_pow h n
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [residue_of_gt h, zero_pow hn,
        residue_of_gt (by simpa only [norm_pow] using one_lt_pow₀ h hn)]

@[simp]
theorem residue_inv (x : R) : residue (x⁻¹) = (residue x)⁻¹ := by
  by_cases hx : residue x = 0
  · rw [hx, inv_zero]
    by_contra h
    apply (residue_ne_zero.mpr _ : residue x ≠ 0) hx
    simpa [norm_inv] using residue_ne_zero.mp h
  · have h := residue_ne_zero.mp hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [h])
    apply eq_inv_of_mul_eq_one_left
    rw [← residue_mul (by simp [h]) h.le, inv_mul_cancel₀ hx0, residue_one]

theorem residue_div {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    residue (x / y) = residue x / residue y := by
  rw [div_eq_mul_inv, residue_mul hx (by simp [hy]), residue_inv, div_eq_mul_inv]

end Field

section Pi

variable {R S ι : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [SeminormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

theorem residue_comp_ball (x : ι → UnitBall R) : residue ∘ UnitBall.coe ∘ x = ResidueRing.mk ∘ x :=
  funext fun i => residue_coe (x i)

variable [Fintype ι] {x y : ι → R}

theorem norm_ball_comp (x : ι → UnitBall R) : ‖UnitBall.coe ∘ x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (x i).norm_le

theorem exists_ball_comp (hx : ‖x‖ ≤ 1) :
    ∃ y : ι → UnitBall R, UnitBall.coe ∘ y = x :=
  ⟨fun i => ⟨_, (norm_le_pi_norm x i).trans hx⟩, rfl⟩

theorem residue_comp_map (f :ContractiveHom R S) (hx : ‖x‖ ≤ 1) :
    residue ∘ f ∘ x = ResidueRing.map f ∘ residue ∘ x :=
  funext fun i => residue_map f ((norm_le_pi_norm x i).trans hx)

theorem residue_comp_eq_residue_comp (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residue ∘ x = residue ∘ y ↔ ‖x - y‖ < 1 := by
  rw [funext_iff, pi_norm_lt_iff zero_lt_one]
  exact forall_congr' fun i =>
    residue_eq_residue ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm y i).trans hy)

end Pi

end OAI.Analysis.Nonarchimedean.Reduction
end
-- <<< OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension


-- >>> OAI.Analysis.Nonarchimedean.Tate.Reduction
section
/-!
# Reduction of the closed unit disc

The reduction of an integral restricted series is a polynomial in one variable.
The resulting ring equivalence is compatible with evaluation at integral points.
-/

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.Tate

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- The coordinate variable in the closed unit ball. -/
def XBall : UnitBall (Tate R 1) := MvTate.XBall ()

@[simp] theorem coe_XBall : (XBall : UnitBall (Tate R 1)).val = X := rfl

omit [NormOneLeOne R] in
theorem norm_coeff_le_one_disc (n : ℕ) (f : Tate R 1) :
    ‖coeff n f‖ ≤ ‖f‖ := MvTate.norm_coeff_le_one_disc _ f

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (n : ℕ) : UnitBall (Tate R 1) →+ UnitBall R :=
  MvTate.coeffBall (Finsupp.single () n)

@[simp] theorem coe_coeffBall (n : ℕ) (f : UnitBall (Tate R 1)) :
    (coeffBall n f : R) = coeff n f.val := rfl

variable {r : ℝ}

/-- Polynomial description in one variable. -/
def reductionEquiv (hr : 0 < r) :
    Reduction r (Tate R 1) ≃+* Polynomial (Reduction r R) :=
  (MvTate.reductionEquiv hr).trans (MvPolynomial.uniqueAlgEquiv _ Unit).toRingEquiv

abbrev residueEquiv :
    ResidueRing (Tate R 1) ≃+* Polynomial (ResidueRing R) := reductionEquiv one_pos

variable (hr : 0 < r)

@[simp] theorem coeff_reductionEquiv_mk (f : UnitBall (Tate R 1)) (n) :
    (reductionEquiv hr (Reduction.mk r f)).coeff n = Reduction.mk r (coeffBall n f) := by
  unfold reductionEquiv
  rw [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
    MvPolynomial.coeff_uniqueAlgEquiv, MvTate.coeff_reductionEquiv_mk]
  rfl

@[simp] theorem reductionEquiv_map_C (a : Reduction r R) :
    reductionEquiv hr (Reduction.map r C a) = Polynomial.C a := by
  unfold reductionEquiv
  rw [RingEquiv.trans_apply, MvTate.reductionEquiv_map_C]
  simp

@[simp] theorem reductionEquiv_mk_map_C (a : UnitBall R) :
    reductionEquiv hr (Reduction.mk r (UnitBall.map C a)) = Polynomial.C (Reduction.mk r a) := by
  rw [← Reduction.map_mk, reductionEquiv_map_C]

@[simp] theorem reductionEquiv_mk_XBall :
    reductionEquiv (R := R) hr (Reduction.mk r XBall) = Polynomial.X := by
  unfold reductionEquiv XBall
  rw [RingEquiv.trans_apply, MvTate.reductionEquiv_mk_XBall]
  simp

@[simp] theorem reductionEquiv_symm_C (a : Reduction r R) :
    (reductionEquiv hr).symm (Polynomial.C a) = Reduction.map r C a := by
  apply (reductionEquiv hr).injective; simp

@[simp] theorem reductionEquiv_symm_X :
    (reductionEquiv (R := R) hr).symm Polynomial.X = Reduction.mk r XBall := by
  apply (reductionEquiv hr).injective; simp

include hr in
theorem reduction_hom_ext {D : Type*} [Semiring D]
    {f g : Reduction r (Tate R 1) →+* D}
    (hC : ∀ a, f (Reduction.map r C a) = g (Reduction.map r C a))
    (hX : f (Reduction.mk r XBall) = g (Reduction.mk r XBall)) :
    f = g := MvTate.reduction_hom_ext hr hC fun _ => hX

theorem reductionEquiv_weaken {s : ℝ} (h : r ≤ s) (f : Reduction r (Tate R 1)) :
    reductionEquiv (hr.trans_le h) (Reduction.weaken h f) =
      (reductionEquiv hr f).map (Reduction.weaken h) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

variable (φ :ContractiveHom R S)

@[simp] theorem coeffBall_map (n) (f : UnitBall (Tate R 1)) :
    coeffBall n (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall n f) := rfl

theorem reductionEquiv_map (f : Reduction r (Tate R 1)) :
    reductionEquiv hr (Reduction.map r (map φ) f) =
      (reductionEquiv hr f).map (Reduction.map r φ) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

@[simp] theorem constantCoeff_reductionEquiv (f : Reduction r (Tate R 1)) :
    Polynomial.constantCoeff (reductionEquiv hr f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk, Polynomial.constantCoeff_apply, coeff_reductionEquiv_mk]
  congr 1
  apply UnitBall.ext
  rw [coe_coeffBall, UnitBall.coe_map, coeff_zero_eq]

variable [CompleteSpace S] (x : UnitBall S)

@[simp] theorem Ball_map_eval₂_XBall :
    UnitBall.map (eval₂ φ x x.norm_le) XBall = x := UnitBall.ext (eval₂_X ..)

theorem map_eval₂ (f : Reduction r (Tate R 1)) :
    Reduction.map r (eval₂ φ x x.norm_le) f =
      Polynomial.eval₂ (Reduction.map r φ) (Reduction.mk r x) (reductionEquiv hr f) := by
  have h : Reduction.map r (eval₂ φ x x.norm_le) =
      (Polynomial.eval₂RingHom (Reduction.map r φ) (Reduction.mk r x)).comp
        (reductionEquiv hr).toRingHom := by
    apply reduction_hom_ext hr
    · intro a
      rw [← RingHom.comp_apply, ← Reduction.map_comp, eval₂_comp_C]; simp
    · simp
  exact DFunLike.congr_fun h f

end OAI.Analysis.Nonarchimedean.Tate
end
-- <<< OAI.Analysis.Nonarchimedean.Tate.Reduction


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.Reduction
section
/-!
# Reduction of bounded series in one variable

The unit ball of the bounded series is the formal power series ring of the
unit ball. Reducing coefficients gives a surjection onto the series over the
reduced ring, compatible with polynomial reduction of Tate series.
-/

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- The coordinate variable in the closed unit ball. -/
def XBall : UnitBall (BoundedSeries R) := MvBoundedSeries.XBall ()

@[simp] theorem coe_XBall : (XBall : UnitBall (BoundedSeries R)).val = X := rfl

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (n : ℕ) : UnitBall (BoundedSeries R) →+ UnitBall R :=
  MvBoundedSeries.coeffBall (Finsupp.single () n)

@[simp] theorem coe_coeffBall (n) (f : UnitBall (BoundedSeries R)) :
    (coeffBall n f : R) = coeff n f.val := rfl

/-- Identify integral bounded series with arbitrary series of integral coefficients. -/
def ballEquiv : UnitBall (BoundedSeries R) ≃+* PowerSeries (UnitBall R) := MvBoundedSeries.ballEquiv

@[simp] theorem coeff_ballEquiv (f : UnitBall (BoundedSeries R)) (n) :
    PowerSeries.coeff n (ballEquiv f) = coeffBall n f := rfl

@[simp] theorem toPowerSeries_ballEquiv_symm (p : PowerSeries (UnitBall R)) :
    toPowerSeries (ballEquiv.symm p).val = PowerSeries.map UnitBall.coe p := rfl

@[simp] theorem coeffBall_ballEquiv_symm (p : PowerSeries (UnitBall R)) (n) :
    coeffBall n (ballEquiv.symm p) = PowerSeries.coeff n p := rfl

@[simp] theorem ballEquiv_map_C (a : UnitBall R) :
    ballEquiv (UnitBall.map C a) = PowerSeries.C a :=
  MvBoundedSeries.ballEquiv_map_C ..

@[simp] theorem ballEquiv_XBall :
    ballEquiv (R := R) XBall = PowerSeries.X :=
  MvBoundedSeries.ballEquiv_XBall ..

/-- Send the reduction class of an integral series to its series of reduced coefficients. -/
def reductionSeries (r : ℝ) :
    Reduction r (BoundedSeries R) →+* PowerSeries (Reduction r R) := MvBoundedSeries.reductionSeries r

/-- The coefficientwise reduction map at threshold one. -/
abbrev residueSeries :
    ResidueRing (BoundedSeries R) →+* PowerSeries (ResidueRing R) := reductionSeries 1

variable {r s : ℝ}

theorem reductionSeries_mk (f : UnitBall (BoundedSeries R)) :
    reductionSeries r (Reduction.mk r f) = PowerSeries.map (Reduction.mk r) (ballEquiv f) :=
  MvBoundedSeries.reductionSeries_mk ..

@[simp] theorem coeff_reductionSeries_mk (f : UnitBall (BoundedSeries R)) (n) :
    PowerSeries.coeff n (reductionSeries r (Reduction.mk r f)) = Reduction.mk r (coeffBall n f) :=
  MvBoundedSeries.coeff_reductionSeries_mk ..

theorem reductionSeries_surjective :
    Function.Surjective (reductionSeries (R := R) r) := MvBoundedSeries.reductionSeries_surjective

@[simp] theorem constantCoeff_reductionSeries (f : Reduction r (BoundedSeries R)) :
    PowerSeries.constantCoeff (reductionSeries r f) = Reduction.map r constantCoeff f :=
  MvBoundedSeries.constantCoeff_reductionSeries ..

@[simp] theorem reductionSeries_mk_map_C (a : UnitBall R) :
    reductionSeries r (Reduction.mk r (UnitBall.map C a)) = PowerSeries.C (Reduction.mk r a) :=
  MvBoundedSeries.reductionSeries_mk_map_C ..

@[simp] theorem reductionSeries_map_C (a : Reduction r R) :
    reductionSeries r (Reduction.map r C a) = PowerSeries.C a :=
  MvBoundedSeries.reductionSeries_map_C ..

@[simp] theorem reductionSeries_mk_XBall :
    reductionSeries (R := R) r (Reduction.mk r XBall) = PowerSeries.X :=
  MvBoundedSeries.reductionSeries_mk_XBall ..

@[simp] theorem coeffBall_map (φ :ContractiveHom R S) (f : UnitBall (BoundedSeries R)) (n) :
    coeffBall n (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall n f) := rfl

theorem reductionSeries_map (φ :ContractiveHom R S) (f : Reduction r (BoundedSeries R)) :
    reductionSeries r (Reduction.map r (map φ) f) =
      PowerSeries.map (Reduction.map r φ) (reductionSeries r f) :=
  MvBoundedSeries.reductionSeries_map ..

theorem reductionSeries_weaken (h : r ≤ s) (f : Reduction r (BoundedSeries R)) :
    reductionSeries s (Reduction.weaken h f) =
      PowerSeries.map (Reduction.weaken h) (reductionSeries r f) :=
  MvBoundedSeries.reductionSeries_weaken ..

theorem reductionSeries_ofTate (hr : 0 < r) (f : Reduction r (Tate R 1)) :
    reductionSeries r (Reduction.map r ofTate f) = Tate.reductionEquiv hr f := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f
  ext
  rw [Reduction.map_mk, coeff_reductionSeries_mk, Polynomial.coeff_coe,
    Tate.coeff_reductionEquiv_mk]
  rfl

/-- Lift a series of reduced coefficients after increasing the threshold. -/
def ofReductionSeries (h : r < s) :
    PowerSeries (Reduction r R) →+* Reduction s (BoundedSeries R) :=
  MvBoundedSeries.ofReductionSeries h

@[simp] theorem ofReductionSeries_reductionSeries (h : r < s) (f : Reduction r (BoundedSeries R)) :
    ofReductionSeries h (reductionSeries r f) = Reduction.weaken h.le f :=
  MvBoundedSeries.ofReductionSeries_reductionSeries ..

@[simp] theorem reductionSeries_ofReductionSeries (h : r < s) (p : PowerSeries (Reduction r R)) :
    reductionSeries s (ofReductionSeries h p) = PowerSeries.map (Reduction.weaken h.le) p :=
  MvBoundedSeries.reductionSeries_ofReductionSeries ..

theorem ofReductionSeries_surjective (h : r < s) :
    Function.Surjective (ofReductionSeries (R := R) h) :=
  MvBoundedSeries.ofReductionSeries_surjective h

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.Reduction


-- >>> OAI.Analysis.Nonarchimedean.Unramified.Basic
section
/-!
# Unramified extensions inside a common normed field

The scoped algebra and tower instances use inclusions supplied by `Fact (D ≤ M)`.
A finite Galois extension is an unramified level here when each nonidentity
automorphism moves some integral element by distance one.
-/

section

namespace OAI.Analysis.Nonarchimedean.Unramified

section
variable {Z : Type*} [Field Z]
variable (D M N : Subfield Z) [Fact (D ≤ M)]

scoped instance (priority := low) subfieldAlgebra : Algebra D M :=
  (Subfield.inclusion Fact.out).toAlgebra

theorem algebraMap_subfield_eq_inclusion :
    algebraMap D M = Subfield.inclusion Fact.out := rfl

theorem coe_algebraMap_subfield (x : D) : (algebraMap D M x : Z) = x := rfl

scoped instance (priority := low) subfieldTower : IsScalarTower D M Z :=
  .of_algebraMap_eq fun _ => rfl

scoped instance (priority := low) subfieldTower_of_le [Fact (M ≤ N)] [Fact (D ≤ N)] :
    IsScalarTower D M N :=
  .of_algebraMap_eq fun _ => rfl

end

section
variable {Z : Type*} [NormedField Z]
variable (D M : Subfield Z)

scoped instance (priority := low) : NormedAlgebra D Z where
  toAlgebra := inferInstance
  norm_smul_le x y := norm_mul_le (x : Z) y

scoped instance (priority := low) [Fact (D ≤ M)] : NormedAlgebra D M where
  toAlgebra := subfieldAlgebra D M
  norm_smul_le x y := norm_mul_le (x : Z) y

end

variable {Z : Type*} [NormedField Z]

/-- A finite Galois extension inside `Z` whose automorphisms are distinguished
on the residue field. For a complete ultrametric base they act isometrically. -/
structure IsLevel (D M : Subfield Z) [Fact (D ≤ M)] : Prop where
  finite : FiniteDimensional D M
  galois : IsGalois D M
  faithful_on_residue (σ : Gal(M/D)) (hne : σ ≠ 1) : ∃ x : M, ‖x‖ ≤ 1 ∧ ‖σ x - x‖ = 1

/-- Lands in a finite unramified level (see `IsLevel`). -/
def InLevel {C : Type*} [Field C] (D : Subfield Z) (σ : C →+* Z) : Prop :=
  ∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), IsLevel D M ∧ ∀ x, σ x ∈ M

end OAI.Analysis.Nonarchimedean.Unramified
end
-- <<< OAI.Analysis.Nonarchimedean.Unramified.Basic


-- >>> OAI.Analysis.Nonarchimedean.Saturation.Subfield
section
/-!
# Operations preserving saturation

* finite extension (use orthogonal coordinates)
* passage to a power subfield

In addition, a descending countable intersection preserves residue infinitude.
-/

section

namespace OAI.Analysis.Nonarchimedean.Saturation.DiagonalStable

open OAI.Analysis.Nonarchimedean Reduction Ultraproduct Filter
open OAI.Analysis.Nonarchimedean.NormedSpace
open scoped OAI.Analysis.Nonarchimedean.Unramified


variable {Z : Type*} [NormedField Z] {s : Saturation Z} {D : Subfield Z}

theorem mk
    (h : ∀ (x : ℕ → D) (y : (ℕ → ℕ) → Z), s.IsDiagonal (fun n => x n) y →
      ∀ᶠ i in s.filter, y i ∈ D) :
    s.DiagonalStable D := by
  intro x y hr hx
  obtain ⟨x', hx'⟩ := (hx.mono (q := fun n => ∃ z : D, x n = z)
    fun n hn => ⟨⟨_, hn⟩, rfl⟩).choice
  obtain ⟨c, hc⟩ := hr.bounded
  obtain ⟨y', hr'⟩ := s.exists_diagonal (x := fun n => x' n) ⟨c, by
    filter_upwards [hc, hx'] with n hn hn' using hn' ▸ hn⟩
  filter_upwards [hr.eq hr' hx', h x' y' hr'] with i hi hi' using hi.symm ▸ hi'

theorem mem_iInf {D : ℕ → Subfield Z} (h : ∀ n, s.DiagonalStable (D n))
    (hD : Antitone D) {x : ℕ → Z} {y : (ℕ → ℕ) → Z}
    (hy : s.IsDiagonal x y) (hx : ∀ n, x n ∈ D n) :
    ∀ᶠ i in s.filter, y i ∈ (⨅ n, D n) := by
  simp only [Subfield.mem_iInf]
  exact eventually_countable_forall.mpr fun n => h n hy
    (Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk => hD hk (hx k)))

theorem bounded_of_pow {x : ℕ → Z} {q : ℕ} [NeZero q] {c : ℝ}
    (h : ∀ᶠ n in (Filter.hyperfilter ℕ), ‖x n‖ ^ q ≤ c) :
    EventuallyNormBounded (Filter.hyperfilter ℕ) x :=
  ⟨max 1 c, h.mono fun n hn => (le_total ‖x n‖ 1).elim (le_max_of_le_left ·)
    fun h' => le_max_of_le_right ((le_self_pow₀ h' (NeZero.ne q)).trans hn)⟩

theorem pow_image (h : s.DiagonalStable D) (C : Subfield Z) (q : ℕ) [NeZero q]
    (hC : ∀ x, x ∈ C ↔ ∃ y ∈ D, y ^ q = x) :
    s.DiagonalStable C := by
  refine mk fun x y hr => ?_
  choose z hz he using fun n => (hC _).mp (x n).property
  obtain ⟨c, hc⟩ := hr.bounded
  obtain ⟨w, hw⟩ := s.exists_diagonal (bounded_of_pow (x := z) (q := q)
    (c := c) (hc.mono fun n hn => by rw [← norm_pow, he]; exact hn))
  filter_upwards [(hw.pow q).eq hr (Eventually.of_forall he), h hw (Eventually.of_forall hz)]
    with i hi hi' using (hC _).mpr ⟨_, hi', hi⟩

variable [IsUltrametricDist Z]

theorem of_finite_extension (h : s.DiagonalStable D) (C : Subfield Z)
    [Fact (D ≤ C)] [FiniteDimensional D C] :
    s.DiagonalStable C := by
  refine mk fun x y hr => ?_
  have := h.sphericallyComplete
  obtain ⟨b, hb⟩ := exists_orthogonal_basis D C
  obtain ⟨c, hc⟩ := hr.bounded
  let v n j := (b.repr (x n) j : Z)
  have hv (j) : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => v n j) := by
    refine ⟨c / ‖b j‖, hc.mono fun n hn => (le_div_iff₀ (norm_pos_iff.mpr (b.ne_zero j))).mpr ?_⟩
    exact (hb.bound_repr _ _).trans ((one_mul _).trans_le hn)
  choose w hw using fun j => s.exists_diagonal (hv j)
  have hw' : ∀ᶠ i in s.filter, ∀ j, w j i ∈ D :=
    eventually_all.mpr fun j => h (hw j) (Eventually.of_forall fun n => (b.repr (x n) j).property)
  have hw'' : s.IsDiagonal (fun n => ∑ j, v n j * (b j : Z)) (fun i => ∑ j, w j i * (b j : Z)) :=
    IsDiagonal.sum fun j => (hw j).mul (IsDiagonal.const _)
  have he (n) : (x n : Z) = ∑ j, v n j * (b j : Z) := by
    exact (congrArg C.subtype (b.sum_repr (x n))).symm.trans (map_sum ..)
  filter_upwards [hr.eq hw'' (Eventually.of_forall he), hw'] with i hi hi'
  rw [hi]
  exact C.sum_mem fun j _ => C.mul_mem ((Fact.out : D ≤ C) (hi' j)) (b j).property

theorem infinite_residue_iInf {D : ℕ → Subfield Z} (h : ∀ n, s.DiagonalStable (D n))
    (hD : Antitone D) (hi : ∀ n, Infinite (ResidueRing (D n))) :
    Infinite (ResidueRing ↑(⨅ n, D n)) := by
  let f n := Infinite.natEmbedding (ResidueRing (D n))
  choose a ha using fun n j => ResidueRing.mk_surjective (f n j)
  let x j n := ((a n j : D n) : Z)
  have hx (j) : ∀ᶠ n in (Filter.hyperfilter ℕ), ‖x j n‖ ≤ 1 := Eventually.of_forall fun n => (a n j).norm_le
  choose y hy using fun j => s.exists_diagonal ⟨_, hx j⟩
  have h' : ∀ᶠ i in s.filter, ∀ j,
      y j i ∈ (⨅ n, D n) ∧ ‖y j i‖ ≤ 1 ∧ ∀ k, j ≠ k → 1 ≤ ‖y j i - y k i‖ := by
    refine eventually_countable_forall.mpr fun j =>
      (mem_iInf h hD (hy j) (fun n => (a n j : D n).property)).and
        (((hy j).norm_le (hx j)).and (eventually_countable_forall.mpr fun k => ?_))
    refine ((hy j).sub (hy k)).norm.mono fun _ hn hjk =>
      ge_of_tendsto hn (Eventually.of_forall fun n =>
        le_of_not_gt fun hn' => hjk ((f n).injective ?_))
    rw [← ha, ← ha n k, ResidueRing.mk_eq_mk]
    exact hn'
  obtain ⟨i, hi'⟩ := h'.exists
  let b j : UnitBall ↑(⨅ n, D n) := ⟨⟨_, (hi' j).1⟩, (hi' j).2.1⟩
  exact Infinite.of_injective (fun j => ResidueRing.mk (b j)) fun j k he =>
    by_contra fun hjk => ((hi' j).2.2 k hjk).not_gt (ResidueRing.mk_eq_mk.mp he)

end OAI.Analysis.Nonarchimedean.Saturation.DiagonalStable
end
-- <<< OAI.Analysis.Nonarchimedean.Saturation.Subfield


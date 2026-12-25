import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV2
import Conjectures.Bsd.ShaAvImpossibleV2Tensorization.Geometry

universe zx


/-!
Tensorization for the BSD desk.
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources under lean/OAI/NumberTheory/ShaFiniteness include Flags, Ops/Term
and Tensor. SPDX-License-Identifier: Apache-2.0. See repository LICENSE.
Changes include the finite gate argument, the split namespace interfaces for
the approved site, transfer and comparison data, and assembly over Pack B.
-/
-- Ported to ShaAvImpossibleV1, with Arena gates and tensorization in universe 3.
noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1

/- SPDX-License-Identifier: Apache-2.0.
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaFiniteness/{Flags,Ops/Term,Tensor}, via
Conjectures.Bsd.ClosureShaTensorization and
Conjectures.Bsd.ClosureShaAvImpossibleV1.I05TapeAndOps.
The Arena gate and the Impossible ops are used directly.  The coordinate
formulas below expose their definitions and relate mapDomain to embDomain. -/
namespace Conjectures.Bsd.ShaAvArenaV2.Gate
open Conjectures.Bsd.ShaAvImpossibleV1 Set
variable {I : Set ℕ} {g h : Gate}

abbrev On (g : Gate) (A : Set ℕ) := GateOn g A


@[simp] theorem one_apply (w : TapeBits) : (1 : Gate) w = w := rfl

@[simp] theorem inv_apply_apply (g : Gate) (w : TapeBits) : g⁻¹ (g w) = w :=
  g.perm.symm_apply_apply w

@[simp] theorem apply_inv_apply (g : Gate) (w : TapeBits) : g (g⁻¹ w) = w :=
  g.perm.apply_symm_apply w

@[simp] lemma on_one (I : Set ℕ) : (1 : Gate).On I := Based.id I

lemma On.mul (hg : g.On I) (hh : h.On I) : (g * h).On I := hg.comp hh

lemma On.inv (hg : g.On I) : g⁻¹.On I := hg.symm

abbrev rename := Ops.gateRename
variable (e : ℕ ↪ ℕ)

@[simp] lemma rename_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    rename e g w (e i) = g (w ∘ e) i := by
  change Function.extend e (g (w ∘ e)) w (e i) = _
  exact e.injective.extend_apply ..

lemma rename_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    rename e g w i = w i := by
  change Function.extend e (g (w ∘ e)) w i = _
  exact Function.extend_apply' _ _ _ h

lemma On.rename {g : Gate} {I} (h : g.On I) :
    (rename e g).On (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j, rfl⟩ := him
      rw [rename_eval]
      exact h.out _ fun hj => hi ⟨j, hj, rfl⟩
    · exact rename_out _ _ _ him
  agree x y a := by
    rintro _ ⟨i, hi, rfl⟩
    rw [rename_eval, rename_eval]
    exact h.agree (fun j hj => a _ ⟨j, hj, rfl⟩) _ hi

end Conjectures.Bsd.ShaAvArenaV2.Gate

@[simp] private lemma gateProductApply (g h : Gate) (w : TapeBits) : (g * h) w = g (h w) := Gate.mul_apply g h w

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvArenaV2 Set

lemma GateOn.mono {g : Gate} {I J : Set ℕ} (h : GateOn g I) (k : I ⊆ J) :
    g.On J := Based.mono h k

namespace Chamber
variable (e : ℕ ↪ ℕ)
abbrev rename := Ops.Chamber.rename

lemma ext {x y : Chamber} (hg : x.gate = y.gate) (hv : x.vec = y.vec) : x = y := by
  cases x; cases y; congr

@[simp] lemma gate_rename (z : Chamber) : (z.rename e).gate = Gate.rename e z.gate := rfl
@[simp] lemma vec_rename (z : Chamber) : (z.rename e).vec = z.vec.embDomain e :=
  (Finsupp.embDomain_eq_mapDomain e z.vec).symm

lemma On.mono {z : Chamber} {I J} (h : z.On I) (le : I ⊆ J) : z.On J :=
  ⟨h.gate.mono le, h.support.trans le⟩

lemma On.rename {z : Chamber} {I} (h : z.On I) :
    (z.rename e).On (e '' I) where
  gate := Gate.On.rename e h.gate
  support := by simpa using image_mono (f := e) h.support

lemma on_univ (z : Chamber) : z.On univ := by
  obtain ⟨I,h⟩ := z.gate.finite
  exact ⟨h.mono (subset_univ _), subset_univ _⟩

lemma rename_range (z : Chamber) : (z.rename e).On (range e) := by
  simpa using z.on_univ.rename e

end Chamber
end Conjectures.Bsd.ShaAvImpossibleV1


























































/- GateTools -/
namespace Conjectures.Bsd.ShaAvArenaV2

open Set

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {I J : Set ℕ}
theorem inter_support (h : DependsOn r I) (k : DependsOn r J) :
    DependsOn r (I ∩ J) := by
  classical
  intro x y e
  let z : TapeBits := fun i => if i ∈ I then x i else y i
  have zx : r z = r x := h fun _ hi => ite_eq_left hi
  refine zx.symm.trans (k fun i hi => ?_)
  by_cases hi' : i ∈ I
  · exact (ite_eq_left hi').trans (e i ⟨hi',hi⟩)
  · exact ite_eq_right hi'

lemma Based.inter {f : TapeBits → TapeBits} (h : Based f I) (k : Based f J) :
    Based f (I ∩ J) where
  out w i hi := by
    by_cases hi' : i ∈ I
    · exact k.out w (fun hj => hi ⟨hi',hj⟩)
    · exact h.out w hi'
  agree _ _ e i hi := inter_support (r := fun x => f x i)
    (fun _ _ e' => h.agree e' i hi.1) (fun _ _ e' => k.agree e' i hi.2) e

theorem exists_min_bits {P : Set ℕ → Prop} (h : ∃ B : Finset ℕ, P B)
    (inter : ∀ ⦃I J⦄, P I → P J → P (I ∩ J)) :
    ∃ B : Finset ℕ, P B ∧ ∀ I, P I → ↑B ⊆ I := by
  classical
  obtain ⟨B, hB, hmin⟩ := WellFounded.has_min wellFounded_lt
    {B : Finset ℕ | P B} h
  refine ⟨B, hB, fun I hI => ?_⟩
  let J := ((B : Set ℕ) ∩ I)
  have fin : J.Finite := B.finite_toSet.inter_of_left I
  have hj : P fin.toFinset := by rw [fin.coe_toFinset]; exact inter hB hI
  have eq : fin.toFinset = B := by
    have sub : fin.toFinset ≤ B := fun _ hi => (fin.mem_toFinset.mp hi).1
    exact sub.eq_or_lt.resolve_right (hmin _ hj)
  exact fun i hi => (fin.mem_toFinset.mp (by rwa [eq])).2

lemma Based.disjoint {f : TapeBits → TapeBits} (h : Based f I) (k : Disjoint I J)
    (x : TapeBits) : Agree J (f x) x :=
  fun _ hi => h.out x (fun e => disjoint_left.mp k e hi)

namespace Gate

theorem minimal (g : Gate) :
    ∃ B : Finset ℕ, g.On B ∧ ∀ I, g.On I → ↑B ⊆ I :=
  exists_min_bits g.finite fun _ _ => Based.inter

def bits (g : Gate) := g.minimal.choose

lemma on_bits (g : Gate) : g.On g.bits := g.minimal.choose_spec.1

lemma on_iff (g : Gate) : g.On I ↔ (g.bits : Set ℕ) ⊆ I :=
  ⟨g.minimal.choose_spec.2 I, g.on_bits.mono⟩

lemma On.mono {g : Gate} (h : g.On I) (k : I ⊆ J) : g.On J := Based.mono h k

lemma On.commute {g h : Gate} (a : g.On I) (b : h.On J) (d : Disjoint I J) :
    Commute g h := by
  refine ext fun x => ?_
  funext i
  rw [mul_apply, mul_apply]
  by_cases hi : i ∈ I
  · exact (a.agree (b.disjoint d.symm x) i hi).trans (b.disjoint d.symm _ i hi).symm
  · rw [a.out _ hi]
    by_cases hj : i ∈ J
    · exact (b.agree (a.disjoint d x) i hj).symm
    · rw [b.out _ hj, b.out _ hj, a.out _ hi]

end Gate
instance gate_finite (B : Finset ℕ) : Finite {g : Gate // g.On B} := by
  classical
  let truncate := fun (x : B → Bool) (i : ℕ) => if h : i ∈ B then x ⟨i,h⟩ else false
  let test := fun (g : {g : Gate // g.On B}) (x : B → Bool) (i : B) => g.val (truncate x) i
  apply Finite.of_injective test
  intro g h e
  apply Subtype.ext
  refine Gate.ext fun x => funext fun i => ?_
  by_cases hi : i ∈ B
  · let y := fun i : B => x i
    have a : Agree B x (truncate y) := by intro i hi; simp [truncate,y,show i ∈ B from hi]
    exact (g.property.agree a i hi).trans ((congrFun (congrFun e y) ⟨i,hi⟩).trans
      (h.property.agree a i hi).symm)
  · exact (g.property.out x hi).trans (h.property.out x hi).symm

instance : Countable Gate := by
  refine Function.Surjective.countable (f := fun p : (B : Finset ℕ) × {g : Gate // g.On B} =>
    (p.2 : Gate)) ?_
  intro g
  obtain ⟨B,h⟩ := g.finite
  exact ⟨⟨B, g, h⟩, rfl⟩
end Conjectures.Bsd.ShaAvArenaV2

/- Action -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open scoped unitInterval

variable [FlagTheory.{zx}] {X : Type zx} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)

lemma cut_gateAct (x : X) (t : ℝ) : cut (gateAct ρ g x) t = ρ g (cut x t) :=
  (ρ g).toPush.cut_push x t

@[simp] lemma gateAct_one (x : X) : gateAct ρ 1 x = x := by
  apply cut_ext; intro t
  rw [cut_gateAct, map_one]; rfl

lemma gateAct_mul (h : Gate) (x : X) :
    gateAct ρ (g * h) x = gateAct ρ g (gateAct ρ h x) := by
  apply cut_ext; intro t
  simp only [cut_gateAct, map_mul, RIso.mul_apply]

@[simp] lemma gateAct_inv_cancel (x : X) :
    gateAct ρ g (gateAct ρ g⁻¹ x) = x := by
  rw [← gateAct_mul, mul_inv_cancel, gateAct_one]

@[simp] lemma inv_gateAct_cancel (x : X) :
    gateAct ρ g⁻¹ (gateAct ρ g x) = x := by
  rw [← gateAct_mul, inv_mul_cancel, gateAct_one]

lemma isometry_gateAct : Isometry (gateAct ρ g) :=
  (ρ g).isometry_push

@[simp] lemma dist_gateAct (x y : X) : dist (gateAct ρ g x) (gateAct ρ g y) = dist x y :=
  (isometry_gateAct ρ g).dist_eq ..

@[simp] lemma gateAct_zero : gateAct ρ g 0 = 0 := (ρ g).toPush.push_zero

@[simp] lemma size_gateAct (x : X) : size (gateAct ρ g x) = size x := by
  rw [size, ← gateAct_zero ρ g, dist_gateAct, size]

@[simp] lemma pair_gateAct (x y : X) : pair (gateAct ρ g x) (gateAct ρ g y) = pair x y := by
  simp [pair]

@[simp] lemma len_gateAct (x : X) : len (gateAct ρ g x) = len x :=
  ((ρ g).embed.toGrade.len_push x).trans (one_mul _)

@[simp] lemma gap_gateAct (x y : X) : gap (gateAct ρ g x) (gateAct ρ g y) = gap x y :=
  ((ρ g).embed.gap_push x y).trans (one_mul _)

lemma gateAct_dil (s : ℝ) (x : X) :
    gateAct ρ g (dil s x) = dil s (gateAct ρ g x) :=
  (ρ g).toPush.push_dil ..

lemma gateAct_cadd (x y : X) :
    gateAct ρ g (cadd x y) = cadd (gateAct ρ g x) (gateAct ρ g y) :=
  (ρ g).embed.push_cadd ..

lemma gateAct_chord (x y : X) (t : I) :
    gateAct ρ g (chord x y t) = chord (gateAct ρ g x) (gateAct ρ g y) t :=
  (ρ g).embed.push_chord ..

lemma gateAct_shift (x : X) (s : ℝ) :
    gateAct ρ g (shift x s) = shift (gateAct ρ g x) s :=
  (ρ g).toPush.push_shift ..

lemma gateAct_clip (x : X) (a b : ℝ) :
    gateAct ρ g (clip x a b) = clip (gateAct ρ g x) a b :=
  (ρ g).toPush.push_clip ..

lemma gateAct_inf (x y : X) :
    gateAct ρ g (x ⊓ y) = gateAct ρ g x ⊓ gateAct ρ g y :=
  (ρ g).embed.push_inf ..

lemma gateAct_sup (x y : X) :
    gateAct ρ g (x ⊔ y) = gateAct ρ g x ⊔ gateAct ρ g y :=
  (ρ g).embed.push_sup ..

end Conjectures.Bsd.ShaAvImpossibleV1

/- Dial -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S T : Finset ℕ}

lemma varianceBits_nonneg (a : Vec) : 0 ≤ varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] lemma varianceBits_zero : varianceBits 0 = 0 := by simp [varianceBits]

lemma varianceBits_eq {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

lemma varianceBits_smul (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

lemma varianceBits_rename (a : Vec) (e : ℕ ↪ ℕ) :
    varianceBits (a.embDomain e) = varianceBits a := by
  simp [varianceBits]

lemma ones_apply (S : Finset ℕ) (i : ℕ) :
    ones S i = if i ∈ S then 1 else 0 := by
  simp [ones, Finsupp.single_apply]

@[simp] lemma support_ones (S : Finset ℕ) : (ones S).support = S := by
  ext; simp [ones_apply]

@[simp] lemma ones_empty : ones ∅ = 0 := by simp [ones]

@[simp] lemma ones_singleton (i : ℕ) : ones {i} = Finsupp.single i 1 := by simp [ones]

lemma ones_union (h : Disjoint S T) : ones (S ∪ T) = ones S + ones T :=
  Finset.sum_union h

lemma embDomain_ones (S : Finset ℕ) (e : ℕ ↪ ℕ) :
    (ones S).embDomain e = ones (S.map e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    unfold ones at ih ⊢
    rw [Finset.map_insert, Finset.sum_insert hi, Finsupp.embDomain_add, ih,
      Finsupp.embDomain_single, Finset.sum_insert (by simpa)]

lemma varianceBits_ones (S : Finset ℕ) :
    varianceBits (ones S) = S.card * Real.log 2 := by
  simp [varianceBits, ones_apply, mul_comm]

namespace Meter

variable [FlagTheory.{zx}] {X : Type zx} [Flags X] (m : Meter X)
variable {a b : Vec}

@[simp] lemma len_dial (a : Vec) : len (m.dial a) = 0 := by
  rw [← sub_zero (len _), ← len_zero (X := X), ← displ_mean, m.dial_law,
    integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero]

lemma size_dial_sq (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

lemma pair_dial (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, m.size_dial_sq, m.size_dial_sq, m.dial_dist_sq,
    varianceBits_eq ha, varianceBits_eq hb,
    varianceBits_eq (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma pair_dial_add (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [m.pair_dial (Finsupp.support_add.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

lemma pair_dial_smul (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [m.pair_dial (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

lemma dial_add (a b : Vec) : m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [pair_comm, m.pair_dial_add, pair_self, pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [pair_comm, m.pair_dial_add, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a+b)), m.pair_dial_add, left, right]
  exact le_of_eq (by ring)

lemma dial_smul {s : ℝ} (hs : 0 ≤ s) (a : Vec) : m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, m.pair_dial_smul, pair_self, size_dil hs,
    mul_pow, m.size_dial_sq, m.size_dial_sq, varianceBits_smul]
  ring

lemma pair_dial_of_disjoint (h : Disjoint a.support b.support) :
    pair (m.dial a) (m.dial b) = 0 := by
  rw [m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases hi : i ∈ a.support
  · exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi))
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hi) _

lemma flat_dial : ConeFlat (Set.range m.dial) where
  zero_mem := ⟨0, m.dial_zero⟩
  dil_mem := by
    rintro _ ⟨a,rfl⟩ t
    rcases le_total t 0 with h | h
    · rw [dil_nonpos h]; exact ⟨0, m.dial_zero⟩
    · exact ⟨_, m.dial_smul h a⟩
  cadd_mem := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, m.dial_add a b⟩
  linear := by
    rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩; rw [← m.dial_add, m.pair_dial_add]

@[simp] lemma len_eval (z : Chamber) : len (m.eval z) = 0 := by simp [eval]

lemma size_eval_sq (z : Chamber) : size (m.eval z) ^ 2 = rate X * varianceBits z.vec := by
  rw [eval, size_gateAct, m.size_dial_sq]


@[simp] lemma eval_one (a : Vec) : m.eval ⟨1,a⟩ = m.dial a :=
  gateAct_one ..

@[simp] lemma eval_zero (g : Gate) : m.eval ⟨g,0⟩ = 0 := by
  change m.act g (m.dial 0) = _
  rw [m.dial_zero, act, gateAct_zero]

lemma act_eval (g : Gate) (z : Chamber) :
    m.act g (m.eval z) = m.eval ⟨g * z.gate, z.vec⟩ :=
  (gateAct_mul ..).symm

lemma dil_eval {s : ℝ} (hs : 0 ≤ s) (z : Chamber) :
    dil s (m.eval z) = m.eval ⟨z.gate, s • z.vec⟩ := by
  simp only [eval, m.dial_smul hs, act, gateAct_dil]

end Meter
end Conjectures.Bsd.ShaAvImpossibleV1















































/- Address -/
namespace Conjectures.Bsd.ShaAvArenaV2

open Set

variable {I J : Set ℕ} {e f : ℕ ↪ ℕ}

namespace Based

lemma agree_iff {g : Equiv.Perm TapeBits} (h : Based g I) (x y : TapeBits) :
    Agree I x y ↔ Agree I (g x) (g y) :=
  ⟨fun e => h.agree e, fun k => by simpa using h.symm.agree k⟩

end Based

namespace Gate

lemma rename_trans (e f : ℕ ↪ ℕ) (g : Gate) :
    rename (e.trans f) g = rename f (rename e g) := by
  refine ext fun x => funext fun k => ?_
  by_cases hf : k ∈ range f
  · obtain ⟨j,rfl⟩ := hf
    rw [rename_eval]
    by_cases he : j ∈ range e
    · obtain ⟨i,rfl⟩ := he
      rw [rename_eval e]
      exact rename_eval (e.trans f) _ _ _
    · rw [rename_out e _ _ he]
      exact rename_out _ _ _ fun ⟨i,hi⟩ => he ⟨i,f.injective hi⟩
  · rw [rename_out f _ _ hf]
    exact rename_out _ _ _ fun ⟨i,hi⟩ => hf ⟨_,hi⟩

@[simp] lemma rename_refl (g : Gate) : rename (.refl ℕ) g = g :=
  ext fun x => funext fun i => rename_eval (.refl ℕ) g x i

lemma On.rename_congr {g : Gate} (h : g.On I) (ef : EqOn e f I) :
    Gate.rename e g = Gate.rename f g := by
  refine ext fun x => funext fun j => ?_
  by_cases hj : j ∈ e '' I
  · obtain ⟨i,hi,rfl⟩ := hj
    rw [rename_eval, ef hi, rename_eval]
    exact h.agree (fun _ hk => congrArg x (ef hk)) _ hi
  · rw [(h.rename e).out _ hj, (h.rename f).out]
    rwa [← ef.image_eq]

def Addr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

lemma Addr.mul_eq {g : Gate} {p : Equiv.Perm ℕ} (a : g.Addr p) (h : Gate) :
    g * h = rename p.toEmbedding h * g := by
  refine ext fun x => funext fun j => ?_
  obtain ⟨i,rfl⟩ := (show Function.Surjective p.toEmbedding from p.surjective) j
  rw [mul_apply, mul_apply, rename_eval,
    show g x ∘ p.toEmbedding = x from funext (a x)]
  exact a _ _

lemma exists_addr (p : Equiv.Perm ℕ) (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, g.On I ∧ g.Addr p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} e i hi => e (p.symm i) (by
      by_contra hn
      have eq := h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi))
  }

  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

lemma exists_addr_between (e f : ℕ ↪ ℕ) (fin : I.Finite) :
    ∃ g : Gate, g.On (e '' I ∪ f '' I) ∧
      ∃ p : Equiv.Perm ℕ, g.Addr p ∧ ∀ i ∈ I, p (e i) = f i := by
  classical
  let S := e '' I ∪ f '' I
  let E : I → S := fun i => ⟨e i,.inl ⟨i,i.property,rfl⟩⟩
  let F : I → S := fun i => ⟨f i,.inr ⟨i,i.property,rfl⟩⟩
  have := fin.fintype
  obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair E F
    (fun _ _ k => Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k => Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g,on,addr⟩ := exists_addr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g,on,_,addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i,hi⟩) = _
  simp [h,F]

end Gate

end Conjectures.Bsd.ShaAvArenaV2
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Set
variable {I J : Set ℕ} {e f : ℕ ↪ ℕ}
namespace Chamber

lemma rename_trans (z : Chamber) (e f : ℕ ↪ ℕ) :
    z.rename (e.trans f) = (z.rename e).rename f :=
  Chamber.ext (Gate.rename_trans ..) (by simp only [vec_rename, Finsupp.embDomain_trans_apply])

@[simp] lemma rename_refl (z : Chamber) : z.rename (.refl ℕ) = z :=
  Chamber.ext (Gate.rename_refl _) (by simp [Finsupp.embDomain_refl])

lemma On.rename_congr {z : Chamber} (h : z.On I) (ef : EqOn e f I) :
    z.rename e = z.rename f := by
  refine Chamber.ext (Gate.On.rename_congr h.gate ef) ?_
  simp only [vec_rename, Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr (fun _ hi => ef (h.support hi))

lemma On.rename_eq {z : Chamber} (h : z.On I) (he : EqOn e id I) :
    z.rename e = z :=
  (h.rename_congr (f := .refl _) he).trans (rename_refl _)

def bits (z : Chamber) : Finset ℕ := z.gate.bits ∪ z.vec.support

lemma on_iff (z : Chamber) : z.On I ↔ ↑z.bits ⊆ I := by
  rw [bits, Finset.coe_union, union_subset_iff, ← Gate.on_iff]
  exact ⟨fun h => ⟨h.gate,h.support⟩, fun h => ⟨h.1,h.2⟩⟩

lemma on_bits (z : Chamber) : z.On z.bits :=
  z.on_iff.mpr (Subset.refl _)

end Chamber
end Conjectures.Bsd.ShaAvImpossibleV1

/- Chamber -/
lemma Conjectures.Bsd.ShaAvArenaV2.Gate.Addr.agree {g : Gate} {p : Equiv.Perm ℕ} (h : g.Addr p)
    {I J : Set ℕ} (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro e j hj
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [h, h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR Set

variable {I J : Set ℕ}

namespace Meter

variable [FlagTheory.{zx}] {X : Type zx} [Flags X] (m : Meter X)

lemma act_dial_single {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht|ht
  · have e (k) : Finsupp.single k t = t • ones {k} := by simp [Finsupp.smul_single]

    rw [e, e, m.dial_smul ht, m.dial_smul ht, act, gateAct_dil,
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k) : Finsupp.single k t = (-t) • -ones {k} := by
      simp [Finsupp.smul_single]
    rw [e, e, m.dial_smul (neg_nonneg.mpr ht), m.dial_smul (neg_nonneg.mpr ht),
      act, gateAct_dil, m.neg {i} {j} g (by simpa using neg)]

lemma act_dial_emb {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      let b := ∑ i ∈ S, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction S using Finset.induction_on with
    | empty => simp [m.dial_zero]
    | @insert i S hi ih =>
      obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        m.dial_add, m.dial_add]
      rw [← h i hi', ← ih hs]
      exact gateAct_cadd ..
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

lemma act_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply m.act_dial_emb
  intro i _ t
  apply m.act_dial_single <;> exact hg.agree (fun _ => by simp)

lemma act_eval_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (z.rename p.toEmbedding) := by
  simp only [eval, Chamber.gate_rename, Chamber.vec_rename, ← m.act_addr hg]
  rw [act, ← gateAct_mul, hg.mul_eq, gateAct_mul]

lemma realize_rename (e f : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On (e '' (S : Set ℕ) ∪ f '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval (z.rename e)) = m.eval (z.rename f) := by
  obtain ⟨g,o,p,a,h⟩ := Gate.exists_addr_between e f S.finite_toSet
  exact ⟨g,o,fun z hz => by
    rw [m.act_eval_addr a, ← Chamber.rename_trans, hz.rename_congr
      (show EqOn (e.trans p.toEmbedding) f S from fun _ hi => h _ hi)]⟩

lemma realize_rename_id (e : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On ((S : Set ℕ) ∪ e '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval z) = m.eval (z.rename e) := by
  simpa using m.realize_rename (.refl ℕ) e S

lemma act_dial_disjoint {g : Gate} (hg : g.On I) (a : Vec)
    (d : Disjoint I (a.support : Set ℕ)) : m.act g (m.dial a) = m.dial a := by
  have emb := m.act_dial_emb (g := g) a (.refl ℕ)
  rw [Finsupp.embDomain_refl] at emb
  apply emb
  intro i hi t
  change _ = m.dial (Finsupp.single i t)
  have sub : I ⊆ {i}ᶜ := fun j hj h => disjoint_left.mp d hj (mem_singleton_iff.mp h ▸ hi)
  have out := hg.mono sub
  apply m.act_dial_single
  · intro x y
    exact forall₂_congr fun k hk => by
      rw [out.out _ (not_not.mpr hk), out.out _ (not_not.mpr hk)]
  · exact out.agree_iff

lemma act_eval_disjoint {g : Gate} {z : Chamber} (hg : g.On I) (hz : z.On J)
    (d : Disjoint I J) : m.act g (m.eval z) = m.eval z := by
  have h := m.act_dial_disjoint hg z.vec (d.mono_right hz.support)
  rw [eval, act, ← gateAct_mul, (hg.commute hz.gate d).eq, gateAct_mul]
  exact congrArg _ h

variable {m} {x y : X}

lemma Ch.fixed {g : Gate} (h : m.Ch J x) (hg : g.On I) (d : Disjoint I J) :
    m.act g x = x := by
  obtain ⟨_,hz,rfl⟩ := h
  exact m.act_eval_disjoint hg hz d

end Meter

namespace Chamber

def combine (x y : Chamber) : Chamber := ⟨x.gate * y.gate, x.vec + y.vec⟩

lemma On.combine {x y : Chamber} (hx : x.On I) (hy : y.On J) :
    (x.combine y).On (I ∪ J) where
  gate := (hx.gate.mono subset_union_left).mul (hy.gate.mono subset_union_right)
  support := (Finset.coe_subset.mpr Finsupp.support_add).trans
    (by rw [Finset.coe_union]; exact union_subset_union hx.support hy.support)

end Chamber

namespace Meter

variable [FlagTheory.{zx}] {X : Type zx} [Flags X] (m : Meter X)
variable {x y : Chamber}

lemma eval_combine_left (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial x.vec) = m.eval x := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul, eval]
  exact congrArg _ (m.act_dial_disjoint hy.gate x.vec (d.symm.mono_right hx.support))

lemma eval_combine_right (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial y.vec) = m.eval y := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul]
  exact m.act_eval_disjoint hx.gate hy d

lemma eval_combine (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.eval (x.combine y) = cadd (m.eval x) (m.eval y) := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d,
    act, ← gateAct_cadd, ← m.dial_add]
  rfl

lemma pair_eval_disjoint (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    pair (m.eval x) (m.eval y) = 0 := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d, pair_gateAct]
  exact m.pair_dial_of_disjoint (Finset.disjoint_coe.mp (d.mono hx.support hy.support))

lemma dist_eval_rename (x y : Chamber) (e : ℕ ↪ ℕ) :
    dist (m.eval (x.rename e)) (m.eval (y.rename e)) = dist (m.eval x) (m.eval y) := by
  obtain ⟨g, -, h⟩ := m.realize_rename_id e (x.bits ∪ y.bits)
  rw [← h x (x.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_left)),
    ← h y (y.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_right)), dist_gateAct]

lemma ch_eval (hx : x.On I) : m.Ch I (m.eval x) := ⟨_,hx,rfl⟩

lemma ch_dial (a : Vec) (h : ↑a.support ⊆ I) : m.Ch I (m.dial a) :=
  ⟨⟨1,a⟩, ⟨Gate.on_one _, h⟩, m.eval_one a⟩

lemma ch_zero (I : Set ℕ) : m.Ch I 0 :=
  m.dial_zero ▸ m.ch_dial 0 (by simp)

variable {m} {x y : X}

lemma Ch.mono (hx : m.Ch I x) (le : I ⊆ J) : m.Ch J x := by
  obtain ⟨_,h,rfl⟩ := hx
  exact m.ch_eval (h.mono le)

lemma Ch.dil (hx : m.Ch I x) (s : ℝ) : m.Ch I (dil s x) := by
  rcases le_total s 0 with h|h
  · rw [dil_nonpos h]; exact m.ch_zero I
  obtain ⟨z,hz,rfl⟩ := hx
  rw [m.dil_eval h]
  exact m.ch_eval ⟨hz.gate, (Finset.coe_subset.mpr Finsupp.support_smul).trans hz.support⟩

lemma Ch.act (hx : m.Ch I x) {g : Gate} (hg : g.On I) : m.Ch I (m.act g x) := by
  obtain ⟨_,h,rfl⟩ := hx
  rw [m.act_eval]
  exact m.ch_eval ⟨hg.mul h.gate,h.support⟩

lemma Ch.cadd (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    m.Ch (I ∪ J) (cadd x y) := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  rw [← m.eval_combine h k d]
  exact m.ch_eval (h.combine k)

lemma Ch.pair_eq_zero (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    pair x y = 0 := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  exact m.pair_eval_disjoint h k d

lemma Tensor.dist_sq {x' y' : X} (t : m.Tensor) (d : Disjoint I J)
    (hx : m.Ch I x) (hx' : m.Ch I x') (hy : m.Ch J y) (hy' : m.Ch J y') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  obtain ⟨_,h₁,rfl⟩ := hx
  obtain ⟨_,h₂,rfl⟩ := hx'
  obtain ⟨_,h₃,rfl⟩ := hy
  obtain ⟨_,h₄,rfl⟩ := hy'
  exact t d h₁ h₂ h₃ h₄

end Meter
end Conjectures.Bsd.ShaAvImpossibleV1

/- Sample -/
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR Filter Topology

namespace Chamber

abbrev Sample := Gate × (ℕ →₀ ℚ)

def ofSample (x : Sample) : Chamber := ⟨x.1, x.2.mapRange (↑) Rat.cast_zero⟩

lemma sample_approx [FlagTheory.{zx}] {X : Type zx} [Flags X] (m : Meter X) (e : ℕ ↪ ℕ) (z : Chamber) :
    ∃ q : ℕ → Sample, Tendsto (fun n => m.eval ((ofSample (q n)).rename e)) atTop
      (𝓝 (m.eval (z.rename e))) := by
  have ex (x : ℝ) : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) ∧
      (x = 0 → ∀ n, u n = 0) := by
    by_cases h : x = 0
    · exact ⟨0, by simp [h], fun _ _ => rfl⟩
    obtain ⟨u, _, _, hu⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
      (fun _ _ => Rat.cast_le.mpr) x
    exact ⟨u, hu, fun hx => (h hx).elim⟩
  choose u lim zero using ex
  let q : ℕ → Sample := fun n => ⟨z.gate, z.vec.mapRange (u · n) (zero _ rfl n)⟩
  let a (n) := (ofSample (q n)).vec
  have sub (n) : (a n - z.vec).support ⊆ z.vec.support := by
    dsimp only [a, q, ofSample]
    exact Finsupp.support_sub.trans (Finset.union_subset
      (Finsupp.support_mapRange.trans Finsupp.support_mapRange) Finset.Subset.rfl)
  have vlim : Tendsto (fun n => varianceBits (a n - z.vec)) atTop (𝓝 0) := by
    have bit (i) : Tendsto (fun n => ((a n - z.vec) i)^2) atTop (𝓝 0) := by
      simpa [a, q, ofSample] using ((lim (z.vec i)).sub_const (z.vec i)).pow 2
    simpa [varianceBits_eq (sub _)] using (tendsto_finsetSum z.vec.support
      (fun i _ => bit i)).const_mul (Real.log 2)
  refine ⟨q, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simp only [m.dist_eval_rename]
  change Tendsto (fun n => dist (gateAct m.action z.gate (m.dial (a n)))
      (gateAct m.action z.gate (m.dial z.vec))) _ _
  simpa [← m.dial_dist_sq, Real.sqrt_sq dist_nonneg] using (vlim.const_mul (rate X)).sqrt

end Chamber
end Conjectures.Bsd.ShaAvImpossibleV1

/- Layered -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR MeasureTheory

variable [FlagTheory.{zx}] {X Y : Type zx} [Flags X] [Flags Y]

def Layered (f : X → ℝ) : Prop :=
  ∀ x, Integrable (layer (fun U => f (ind U)) x) ∧
    (∫ t, layer (fun U => f (ind U)) x t) = f x

namespace Layered

variable {f g : X → ℝ}

theorem le (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t))) :
    f x ≤ g x := by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1
  intro t
  rw [layer, layer, ht]
  exact sub_le_sub (h t) le_rfl

theorem zero : Layered (fun _ : X => 0) := by
  intro x
  rw [show layer (fun _ => 0) x = 0 from funext fun _ => by simp [layer]]
  simp

theorem add (hf : Layered f) (hg : Layered g) : Layered (fun x => f x + g x) := by
  intro x
  have e : layer (fun U => f (ind U) + g (ind U)) x =
      (fun t => layer (fun U => f (ind U)) x t + layer (fun U => g (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.add (hg x).1, by rw [integral_add (hf x).1 (hg x).1, (hf x).2, (hg x).2]⟩

theorem const_mul (hf : Layered f) (c : ℝ) : Layered (fun x => c * f x) := by
  intro x
  have e : layer (fun U => c * f (ind U)) x =
      (fun t => c * layer (fun U => f (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.const_mul _, by rw [integral_const_mul, (hf x).2]⟩

theorem sub (hf : Layered f) (hg : Layered g) : Layered (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} {s : Finset ι} {g : ι → X → ℝ}
    (h : ∀ i ∈ s, Layered (g i)) : Layered (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pair_left (y : X) : Layered (fun x => pair x y) :=
  fun x => ⟨integrable_layer_pair x y, integral_layer_pair x y⟩

theorem pair_right (y : X) : Layered (fun x => pair y x) := by
  simpa only [pair_comm _ y] using (pair_left y)

theorem len : Layered (fun x : X => len x) := by
  simpa only [pair_anchor, one_mul] using (pair_left (anchor 1 : X))

theorem comp_push {c : ℝ} {p : Obj Y → Obj X} (hf : Layered f) (hp : Push c p) :
    Layered (fun y => f (push p y)) := by
  intro y
  have e : layer (fun U => f (push p (ind U))) y =
      layer (fun U => f (ind U)) (push p y) := by
    funext t
    rw [layer, layer, hp.cut_push, hp.push_ind, hp.push_ind, hp.top]
  rw [e]
  exact hf _

end Layered
end Conjectures.Bsd.ShaAvImpossibleV1

/- LayeredEq -/
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR Filter Topology MeasureTheory

lemma frequently_nhdsLE_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) (a) :
    ∃ᶠ t in 𝓝[≤] a, P t := by
  intro hn
  obtain ⟨l,hl,hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hn
  simpa only [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos,
    not_le.mpr hl] using measure_mono_null hs h

variable [FlagTheory.{zx}] {X : Type zx} [Flags X]

namespace Layered
variable {f g : X → ℝ}

lemma eq (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (hf.le hg ht x (fun t => (h t).le)) (hg.le hf ht.symm x (fun t => (h t).ge))

lemma tight (hf : Layered f) (hg : Layered g) (cf : Continuous f) (cg : Continuous g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t)))
    (k : g x ≤ f x) (a) :
    f (ind (cut x a)) = g (ind (cut x a)) := by
  let u (t : ℝ) := ind (cut x t)
  have e : (fun t => g (u t) - f (u t)) =
      layer (fun U => g (ind U) - f (ind U)) x := by
    ext t; simp only [u, layer, ht, sub_self, ite_self, sub_zero]
  have p := hg.sub hf x
  simp only [← e, le_antisymm (hf.le hg ht x h) k, sub_self] at p
  have q := (integral_eq_zero_iff_of_nonneg (fun t => sub_nonneg.mpr (h t)) p.1).mp p.2
  have c : Tendsto u (𝓝[≤] a) (𝓝 (u a)) := continuous_ind.tendsto' _ _ rfl |>.comp (cut_left x a)
  exact tendsto_nhds_unique_of_frequently_eq ((cf.tendsto _).comp c) ((cg.tendsto _).comp c)
    (frequently_nhdsLE_of_ae (q.mono fun _ eq => (sub_eq_zero.mp eq).symm) a)

lemma mul_const (hf : Layered f) (c : ℝ) : Layered (fun x => f x * c) := by
  simpa only [mul_comm _ c] using hf.const_mul c

end Layered

lemma pair_eq_prod (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y :=
  (Layered.pair_left y).eq (Layered.len.mul_const (len y))
    (by simp [ind_top, pair_comm _ y, pair_anchor, len_anchor, hr]) x (by simpa only [len_ind])

lemma pair_eq_prod₂ (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod hr x y (fun s => ?_)
  rw [pair_comm, mul_comm, ← len_ind]
  exact pair_eq_prod hr _ _ fun t => by rw [pair_ind, len_ind, inf_comm, h, mul_comm]

end Conjectures.Bsd.ShaAvImpossibleV1

/- BlockAlgebra -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR MeasureTheory

namespace BlockSystem

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

lemma on_zero (A : Set ℕ) : S.On A 0 := lives_zero _
lemma on_closed (A : Set ℕ) : IsClosed {x | S.On A x} := lives_closed_F _

include S in
lemma normalized : rate (F L) = 1 := (rate_F L).trans S.total_eq

variable {A B : Set ℕ} {x x' y y' : F L}

lemma pair_eq (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y :=
  pair_eq_prod₂ S.normalized x y fun _ _ => S.indep h (hx _) (hy _)

lemma rotates (h : Disjoint A B) (hx : S.On A x) (hx' : S.On A x') (hy : S.On B y) :
    Rotates x x' y := by
  rw [Rotates, S.pair_eq h (hx.cadd hx') hy, S.pair_eq h hx hy, S.pair_eq h hx' hy, len_cadd]
  ring

lemma rotates_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    Rotates (cadd x y) x' y' := by
  rw [Rotates, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle, S.rotates h hx hx' hy',
    (S.rotates h.symm hy hy' hx).cycle.cycle]
  ring

lemma interchange (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  rw [← (S.rotates_rect h hx hy hx' hy').assoc, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle.assoc]

lemma pair_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair_comm, (S.rotates_rect h hx hy hx' hy').cycle,
    pair_comm x', pair_comm y', (S.rotates h hx' hx hy).cycle,
    (S.rotates h.symm hy hy' hx).cycle.cycle, S.pair_eq h hx hy', S.pair_eq h.symm hy hx']
  ring

lemma pair_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hx0 : len x = 0) (hy0 : len y = 0) :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' := by
  rw [S.pair_rect h hx hy hx' hy', hx0, hy0]
  ring

lemma dist_sq_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hxx' : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq,
    S.pair_rect h hx hy hx' hy', size_sq_cadd, size_sq_cadd,
    S.pair_eq h hx hy, S.pair_eq h hx' hy', hxx']
  ring

lemma chord_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, dil_cadd, dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)

lemma flat (h : Disjoint A B) {X Y : Set (F L)} (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F L), MaxFlat Z ∧
      (∀ x ∈ X, S.On A x → x ∈ Z) ∧
      (∀ y ∈ Y, S.On B y → y ∈ Z) := by
  let Z := {z | ∃ x ∈ X, S.On A x ∧ ∃ y ∈ Y, S.On B y ∧ cadd x y = z}
  suffices ConeFlat Z by
    obtain ⟨T, incl, hT⟩ := this.exists_max
    exact ⟨T, hT,
      fun x fx hx => incl ⟨x, fx, hx, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩,
      fun y fy hy => incl ⟨0, hX.zero_mem, S.on_zero A, y, fy, hy, zero_cadd _⟩⟩
  constructor
  · exact ⟨0, hX.zero_mem, S.on_zero A, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩
  · rintro _ ⟨x, fx, hx, y, fy, hy, rfl⟩ t
    rw [dil_cadd]
    exact ⟨_, hX.dil_mem fx t, hx.dil _, _, hY.dil_mem fy t, hy.dil _, rfl⟩
  · rintro _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
    rw [S.interchange h hx hy hx' hy']
    exact ⟨_, hX.cadd_mem fx fx', hx.cadd hx', _, hY.cadd_mem fy fy', hy.cadd hy', rfl⟩
  · rintro _ _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
      ⟨u, fu, hu, v, fv, hv, rfl⟩
    rw [S.interchange h hx hy hx' hy', S.pair_rect h (hx.cadd hx') (hy.cadd hy') hu hv,
      S.pair_rect h hx hy hu hv, S.pair_rect h hx' hy' hu hv,
      hX.linear fx fx' fu, hY.linear fy fy' fv, len_cadd, len_cadd]
    ring

lemma flat_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    ∃ Z : Set (F L), MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨_, hX, fx, fx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨_, hY, fy, fy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, xz, yz⟩ := S.flat h hX.flat hY.flat
  exact ⟨Z, hZ, xz _ fx hx, yz _ fy hy, xz _ fx' hx', yz _ fy' hy'⟩

end BlockSystem
end Conjectures.Bsd.ShaAvImpossibleV1

/- Term -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaAvImpossibleV1.AR Filter Topology Set

lemma PriceLaw.cont {V X : Type*} [Fintype V] [Flags X] {w : V → ℝ} {meter : Meter X}
    {p : (V → X) → X} (hp : PriceLaw w meter p) : Continuous p := by
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun y => dist_nonneg) (fun y => hp.lip y x) ?_
  have hc : Continuous (fun y : V → X => ∑ v, w v * dist (y v) (x v)) := by fun_prop
  simpa using hc.tendsto x

variable {A D : Set ℕ}

def addresses {V : Type*} [Fintype V] (c : V → Chamber) : Finset ℕ :=
  Finset.univ.biUnion fun v => (c v).bits

lemma addresses_subset {V : Type*} [Fintype V] (c : V → Chamber) :
    ↑(addresses c) ⊆ A ↔ ∀ v, (c v).On A := by
  simp [addresses, Chamber.on_iff]

lemma on_addresses {V : Type*} [Fintype V] (c : V → Chamber) :
    ∀ v, (c v).On (addresses c) :=
  (addresses_subset c).mp (Subset.refl _)

lemma chamber_finite {V : Type*} [Fintype V] {c : V → Chamber} (hc : ∀ v, (c v).On A) :
    ∃ A' : Set ℕ, A'.Finite ∧ A' ⊆ A ∧ ∀ v, (c v).On A' :=
  ⟨_, Finset.finite_toSet _, (addresses_subset c).mpr hc, on_addresses c⟩

namespace Site

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
variable (s : Site w B)

lemma price_continuous : Continuous s.price := s.law.cont

lemma len_atom (c : V → Chamber) : len (s.atom c) = 0 := by
  simp [atom, s.law.trace]

lemma act_atom {c d : V → Chamber} {g : Gate}
    (h : ∀ v, s.meter.act g (s.meter.eval (c v)) = s.meter.eval (d v)) :
    s.meter.act g (s.atom c) = s.atom d := by
  rw [atom, ← s.law.act]
  exact congrArg s.price (funext h)

namespace Term
variable {s} {x : s.X}

lemma fixed (hx : s.Term A x) {g : Gate} (hg : g.On D) (h : Disjoint D A) :
    s.meter.act g x = x := by
  unfold Meter.act
  induction hx with
  | zero => exact gateAct_zero _ _
  | atom _ hc => exact s.act_atom (fun v => s.meter.act_eval_disjoint hg (hc v) h)
  | shift _ _ ih => rw [gateAct_shift, ih]
  | dil _ _ ih => rw [gateAct_dil, ih]
  | sup _ _ ih ik => rw [gateAct_sup, ih, ik]
  | inf _ _ ih ik => rw [gateAct_inf, ih, ik]

lemma mono (hx : s.Term A x) (h : A ⊆ D) : s.Term D x := by
  induction hx with
  | zero => exact zero
  | atom c hc => exact atom c (fun v => (hc v).mono h)
  | shift _ _ ih => exact ih.shift _
  | dil _ _ ih => exact ih.dil _
  | sup _ _ ih ik => exact ih.sup ik
  | inf _ _ ih ik => exact ih.inf ik

lemma finite (hx : s.Term A x) : ∃ C : Set ℕ, C.Finite ∧ C ⊆ A ∧ s.Term C x := by
  induction hx with
  | zero => exact ⟨_, finite_empty, empty_subset _, zero⟩
  | atom c hc =>
    obtain ⟨C, cf, ca, on⟩ := chamber_finite hc
    exact ⟨C, cf, ca, atom c on⟩
  | shift _ _ ih =>
    obtain ⟨C, cf, ca, h⟩ := ih
    exact ⟨C, cf, ca, h.shift _⟩
  | dil _ _ ih =>
    obtain ⟨C, cf, ca, h⟩ := ih
    exact ⟨C, cf, ca, h.dil _⟩
  | sup _ _ ih ik =>
    obtain ⟨C, cf, ca, h⟩ := ih
    obtain ⟨D, df, da, k⟩ := ik
    exact ⟨_, cf.union df, union_subset ca da,
      (h.mono subset_union_left).sup (k.mono subset_union_right)⟩
  | inf _ _ ih ik =>
    obtain ⟨C, cf, ca, h⟩ := ih
    obtain ⟨D, df, da, k⟩ := ik
    exact ⟨_, cf.union df, union_subset ca da,
      (h.mono subset_union_left).inf (k.mono subset_union_right)⟩

end Term
end Site
end Conjectures.Bsd.ShaAvImpossibleV1.Ops

open Conjectures.Bsd.ShaAvImpossibleV1.Ops

/- Compare -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Ops.Comparison
open Conjectures.Bsd.ShaAvImpossibleV1.AR

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}
variable (f : Comparison s t l H)

lemma avg_const (c : ℝ) : ∑ i, f.wt i * c = c := by
  rw [← Finset.sum_mul, f.sum_one, one_mul]

lemma avg_mono {a b : Bool → ℝ} (h : ∀ i, a i ≤ b i) :
    ∑ i, f.wt i * a i ≤ ∑ i, f.wt i * b i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (f.pos i).le

lemma eq_of_avg {a b : Bool → ℝ} (h : ∀ i, a i ≤ b i)
    (he : ∑ i, f.wt i * a i = ∑ i, f.wt i * b i) (i) : a i = b i :=
  mul_left_cancel₀ (f.pos i).ne' ((Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (f.pos i).le)).mp he i (Finset.mem_univ _))

lemma match_len {x : s.X} {y : ∀ i, (t i).X}
    (le : ∀ i, f.g i x ≤ y i) (max : ∀ i, len (y i) ≤ len x) (i) :
    len (y i) = len x ∧ f.g i x = y i := by
  have eq := f.eq_of_avg (fun j => (len_mono (le j)).trans (max j))
    ((f.g_len x).trans (f.avg_const _).symm) i
  exact ⟨(max i).antisymm (eq.ge.trans (len_mono (le i))),
    eq_of_len_eq (le i) ((len_mono (le i)).antisymm ((max i).trans eq.ge))⟩

lemma match_neg {x : s.X} {y : ∀ i, (t i).X}
    (le : ∀ i, y i ≤ f.g i x) (max : ∀ i, len x ≤ len (y i)) (i) :
    len (y i) = len x ∧ f.g i x = y i := by
  have eq := f.eq_of_avg (fun j => (max j).trans (len_mono (le j)))
    ((f.avg_const _).trans (f.g_len x).symm) i
  exact ⟨((len_mono (le i)).trans eq.ge).antisymm (max i),
    (eq_of_len_eq (le i) ((len_mono (le i)).antisymm (eq.ge.trans (max i)))).symm⟩

variable (e : ℕ ↪ ℕ) (c : V → Chamber)

def avgEnergy (c : V → Chamber) : ℝ :=
  ∑ i, f.wt i * size ((t i).atom c) ^ 2

def rms : ℝ :=
  √(∑ i, f.wt i * dist (f.g i (s.atom (readdr e c))) ((t i).atom c) ^ 2)

lemma rms_sq : f.rms e c ^ 2 =
    ∑ i, f.wt i * dist (f.g i (s.atom (readdr e c))) ((t i).atom c) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (f.pos i).le (sq_nonneg _))

lemma polarization :
    f.rms e c ^ 2 + 2 * f.surplus e c =
      f.avgEnergy c - size (s.atom (readdr e c)) ^ 2 := by
  let x := s.atom (readdr e c)
  have pol (i) :
      f.wt i * dist (f.g i x) ((t i).atom c) ^ 2 =
        f.wt i * size (f.g i x) ^ 2 + f.wt i * size ((t i).atom c) ^ 2 -
          2 * (f.wt i * pair ((t i).atom c) (f.g i x)) := by
    rw [dist_comm, dist_sq_eq]; ring
  simp only [rms_sq, surplus, avgEnergy, ← show x = s.atom (readdr e c) from rfl, pol,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, f.g_size, ← Finset.mul_sum]
  ring

variable {e c}

lemma avgEnergy_le
    (max : ∀ i, size ((t i).atom c) ^ 2 ≤ size (s.atom (readdr e c)) ^ 2) :
    f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2 :=
  (f.avg_mono max).trans (f.avg_const _).le

lemma match_atom
    (max : ∀ i, size ((t i).atom c) ^ 2 ≤ size (s.atom (readdr e c)) ^ 2)
    (nn : 0 ≤ f.surplus e c) (i) :
    size ((t i).atom c) ^ 2 = size (s.atom (readdr e c)) ^ 2 ∧
      f.g i (s.atom (readdr e c)) = (t i).atom c := by
  have p := f.polarization e c
  have b := f.avgEnergy_le max
  have n := sq_nonneg (f.rms e c)
  constructor
  · refine f.eq_of_avg max ?_ i
    rw [f.avg_const, ← avgEnergy]
    linarith
  · apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine (f.eq_of_avg (fun j => sq_nonneg (dist (f.g j (s.atom (readdr e c))) ((t j).atom c))) ?_ i).symm
    rw [f.avg_const, ← f.rms_sq]
    linarith

lemma surplus_nonpos (h : f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2) :
    f.surplus e c ≤ 0 := by linarith [f.polarization e c, sq_nonneg (f.rms e c)]

lemma auxiliary_estimate {x : s.X} (ha : f.Auxiliary e x)
    (h : f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2) :
    pair x (s.atom (readdr e c)) ≤ size l ^ 2 / 2 := by
  have up : pair l (s.atom (readdr e c)) ≤ size l * f.rms e c := f.upper _ c
  linarith [ha.lower c, f.polarization e c, sq_nonneg (size l - f.rms e c)]

end Conjectures.Bsd.ShaAvImpossibleV1.Ops.Comparison

/- Lex -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor

open Filter Topology

lemma exists_lex_max {A : Set (ℕ → ℝ)} (c : IsCompact A) (ne : A.Nonempty) :
    ∃ x ∈ A, ∀ n, ∀ y ∈ A, (∀ k < n, y k = x k) → y n ≤ x n := by
  let K : ℕ → Set (ℕ → ℝ) :=
    Nat.rec A (fun n S => S ∩ ⋂ y ∈ S, {x | y n ≤ x n})
  have step (n x) : x ∈ K (n+1) ↔ x ∈ K n ∧ ∀ y ∈ K n, y n ≤ x n := by
    rw [show K (n+1) = K n ∩ ⋂ y ∈ K n, {z | y n ≤ z n} from rfl]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have kc (n) : IsCompact (K n) := by
    induction n with
    | zero => exact c
    | succ n ih =>
      apply ih.inter_right
      exact isClosed_iInter (fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply n))
  have kne (n) : (K n).Nonempty := by
    induction n with
    | zero => exact ne
    | succ n ih =>
      obtain ⟨x, hx, max⟩ := (kc n).exists_isMaxOn ih (continuous_apply n).continuousOn
      exact ⟨x, (step n x).mpr ⟨hx, fun _ hy => max hy⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun _ _ h => h.1) kne c (fun n => (kc n).isClosed)
  rw [Set.mem_iInter] at hx
  have mx (n) := ((step n x).mp (hx (n+1))).2
  refine ⟨x, hx 0, fun n y hy e => mx n y ?_⟩
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [step]
    exact ⟨ih (fun k hk => e k (by omega)), fun z hz => (mx _ z hz).trans_eq (e n (by omega)).symm⟩

noncomputable abbrev ultra : Filter ℕ := hyperfilter ℕ

lemma ultra_le : ultra ≤ atTop := Nat.hyperfilter_le_atTop

lemma optimize {M : Type*} {A : Set M} (ne : A.Nonempty) (score : M → ℕ → ℝ)
    (c : ∀ u : ℕ → M, (∀ k, u k ∈ A) → ∃ x ∈ A, ∀ n,
      Tendsto (fun k => score (u k) n) ultra (𝓝 (score x n))) :
    ∃ x ∈ A, ∀ n, ∀ y ∈ A, (∀ k < n, score y k = score x k) → score y n ≤ score x n := by
  have hc : IsCompact (score '' A) := by
    apply IsSeqCompact.isCompact
    intro v hv
    choose u hu eq using hv
    have : score ∘ u = v := funext eq
    subst v
    obtain ⟨x, hx, h⟩ := c u hu
    have lim : Tendsto (score ∘ u) ultra (𝓝 (score x)) := tendsto_pi_nhds.mpr h
    exact ⟨_, ⟨_, hx, rfl⟩, (lim.mapClusterPt.mono ultra_le).tendsto_subseq⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, max⟩ := exists_lex_max hc (ne.image _)
  exact ⟨x, hx, fun n y hy => max n _ ⟨y, hy, rfl⟩⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Exposure -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor

open Filter Topology
variable {B M : Type*}

structure Exposure (b : M → B → ℝ) (g : ℕ → (B → ℝ) → ℝ) (need : Set B) where
  K : ℕ → (B → ℝ) → ℝ
  fee : ∀ n, IsFee (K n)
  mono (m) : Monotone (fun n => K n (b m))
  lower : ℕ → ℝ
  goal : ℝ
  bound (n m) : lower n ≤ K n (b m)
  limit : Tendsto lower atTop (𝓝 goal)
  approx (n) {c} : goal < c → ∃ m, K n (b m) < c
  control : ∀ i ∈ need, ∃ n, ∃ C : ℝ, ∀ m, K n (b m) ≤ goal + 1 → b m i ≤ C
  often (m) : (∀ n, K n (b m) ≤ goal) → ∃ᶠ n in atTop, g n (b m) ≤ 2

namespace Simons

structure Problem (M B : Type*) where
  b : M → B → ℝ
  nn : ∀ m, 0 ≤ b m
  cheap : M
  g : ℕ → (B → ℝ) → ℝ
  fee : ∀ n, IsFee (g n)
  bound : ∀ n, g n (b cheap) ≤ 1
  p : ℕ → (B → ℝ) → ℝ
  test : ∀ n, IsFee (p n)

namespace Problem
variable (P : Problem M B)

structure Cand (n : ℕ) (f : (B → ℝ) → ℝ) : Prop where
  fee : IsFee f
  bound : f (P.b P.cheap) ≤ 5/4
  control : ∃ c : ℝ, 0 < c ∧ ∀ m, c * P.p n (P.b m) ≤ f (P.b m)
  catch_all : ∀ m, (∀ k ≥ n, 2 ≤ P.g k (P.b m)) → 2 ≤ f (P.b m)

lemma candidate (n) : Nonempty {f | P.Cand n f} := by
  let x := P.p n (P.b P.cheap)
  have hx : 0 ≤ x := (P.test n).nonneg (P.nn _)
  let c := 1 / (4 * (x + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(⟨fun y => P.g n y + c * P.p n y, ?_⟩)⟩
  constructor
  · exact (P.fee n).add ((P.test n).const_mul hc.le)
  · have : c * x ≤ 1/4 := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    dsimp [x] at this ⊢
    linarith [P.bound n]
  · exact ⟨c, hc, fun m => le_add_of_nonneg_left ((P.fee n).nonneg (P.nn m))⟩
  · intro m hm
    exact (hm n le_rfl).trans (le_add_of_nonneg_right
      (mul_nonneg hc.le ((P.test n).nonneg (P.nn m))))

lemma Cand.mix {P : Problem M B} {n f f'} (h : P.Cand n f) (h' : P.Cand (n+1) f') :
    P.Cand n (fun x => 8/9 * f x + 1/9 * f' x) where
  fee := (h.fee.const_mul (by norm_num)).add (h'.fee.const_mul (by norm_num))
  bound := by linarith [h.bound, h'.bound]
  control := by
    obtain ⟨c, hc, hcn⟩ := h.control
    refine ⟨8/9 * c, by positivity, fun m => ?_⟩
    linarith [hcn m, h'.fee.nonneg (P.nn m)]
  catch_all m hm := by
    linarith [h.catch_all m hm, h'.catch_all m (fun k hk => hm k (by omega))]

def low (k : (B → ℝ) → ℝ) := ⨅ m, k (P.b m)

lemma low_le {k} (hk : IsFee k) (m) : P.low k ≤ k (P.b m) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (fun i => hk.nonneg (P.nn i))⟩ m

lemma le_low {k r} (h : ∀ m, r ≤ k (P.b m)) : r ≤ P.low k :=
  have := Nonempty.intro P.cheap
  le_ciInf h

def weight (n : ℕ) : ℝ := (1/8)^n
lemma weight_pos (n) : 0 < weight n := by unfold weight; positivity
lemma weight_succ (n) : weight (n+1) = weight n * (1/8) := pow_succ _ _

def err (n : ℕ) : ℝ := weight n * (1/2)^n / 72

def step (n : ℕ) (k f : (B → ℝ) → ℝ) (x : B → ℝ) : ℝ := k x + weight n * f x

lemma step_fee {n} {k f : (B → ℝ) → ℝ} (hk : IsFee k) (hf : IsFee f) :
    IsFee (step n k f) :=
  hk.add (hf.const_mul (weight_pos n).le)

lemma exists_opt (n) (k : (B → ℝ) → ℝ) :
    ∃ f, P.Cand n f ∧ (IsFee k → ∀ f', P.Cand n f' →
      P.low (step n k f') ≤ P.low (step n k f) + err n) := by
  let v (f : {f | P.Cand n f}) := P.low (step n k f)
  have := P.candidate n
  have : 0 < err n := by have := weight_pos n; unfold err; positivity
  obtain ⟨f, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup v) this)
  refine ⟨f, f.2, fun hk f' hf' => le_trans (le_ciSup (f := v) ?_ ⟨_, hf'⟩) (by
    exact (sub_lt_iff_lt_add.mp h).le)⟩
  use k (P.b P.cheap) + weight n * (5/4)
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  apply (P.low_le (step_fee hk hj.fee) P.cheap).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hj.bound (weight_pos n).le)

def K : ℕ → (B → ℝ) → ℝ
  | 0 => fun _ => 0
  | n+1 => step n (K n) (P.exists_opt n (K n)).choose

def pick (n) := (P.exists_opt n (P.K n)).choose

lemma recK (n x) : P.K (n+1) x = P.K n x + weight n * P.pick n x := rfl

lemma cand (n) : P.Cand n (P.pick n) := (P.exists_opt n _).choose_spec.1

lemma K_fee (n) : IsFee (P.K n) := by
  induction n with
  | zero => exact IsFee.const le_rfl
  | succ n ih => exact step_fee ih (P.cand n).fee

lemma mono (m) : Monotone (fun n => P.K n (P.b m)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [P.recK]
  exact le_add_of_nonneg_right (mul_nonneg (weight_pos _).le ((P.cand n).fee.nonneg (P.nn m)))

def F (n) := P.low (P.K n)

lemma floor (n m) : P.F n ≤ P.K n (P.b m) := P.low_le (P.K_fee n) _

lemma monoF : Monotone P.F := fun i _ h =>
  P.le_low (fun m => (P.floor i m).trans (P.mono m h))

lemma opt {n f} (h : P.Cand n f) :
    P.low (step n (P.K n) f) ≤ P.F (n+1) + err n :=
  (P.exists_opt n _).choose_spec.2 (P.K_fee n) _ h

lemma increment (n) :
    P.F (n+1) - P.F n ≤ weight n * (3/2 - (1/2)^n / 4) := by
  induction n with
  | zero =>
    have a : 0 ≤ P.F 0 := P.le_low (fun _ => le_refl (0 : ℝ))
    have b := P.floor (0+1) P.cheap
    rw [P.recK] at b
    norm_num [K, weight] at b ⊢
    linarith [(P.cand 0).bound]
  | succ n ih =>
    have comparison :
        8/9 * P.F (n+1+1) + 1/9 * P.F n ≤ P.F (n+1) + err n := by
      apply le_trans _ (P.opt ((P.cand n).mix (P.cand (n+1))))
      refine P.le_low fun m => ?_
      have e := P.floor (n+1+1) m
      rw [P.recK, P.recK, weight_succ] at e
      unfold step
      linarith only [e, P.floor n m]
    rw [weight_succ, pow_succ]
    unfold err at comparison
    linarith only [ih, comparison]

lemma tail (n k) : P.F k ≤ P.F n + weight n * (7/4) := by
  have h : Antitone (fun n => P.F n + weight n * (7/4)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [weight_succ]
    linarith [P.increment n, weight_pos n,
      mul_pos (weight_pos n) (show 0 < (1/2 : ℝ)^n by positivity)]
  apply le_trans (P.monoF (le_max_right n k))
  apply le_trans _ (h (le_max_left n k))
  exact le_add_of_nonneg_right (mul_nonneg (weight_pos _).le (by norm_num))

lemma bdd : BddAbove (Set.range P.F) := ⟨_, Set.forall_mem_range.mpr (P.tail 0)⟩

def exposure (need : Set B) (hp : ∀ i ∈ need, ∃ n, P.p n = (fun x => x i)) :
    Exposure P.b P.g need where
  K := P.K
  fee := P.K_fee
  mono := P.mono
  lower := P.F
  goal := iSup P.F
  bound := P.floor
  limit := tendsto_atTop_ciSup P.monoF P.bdd
  approx n _ hc :=
    have := Nonempty.intro P.cheap
    exists_lt_of_ciInf_lt ((le_ciSup P.bdd n).trans_lt hc)
  control i hi := by
    obtain ⟨n, hn⟩ := hp i hi
    obtain ⟨c, hc, hc'⟩ := (P.cand n).control
    rw [hn] at hc'
    refine ⟨n+1, (iSup P.F + 1 - P.F n) / (weight n * c), fun m hm => ?_⟩
    rw [P.recK] at hm
    rw [le_div_iff₀ (mul_pos (weight_pos n) hc)]
    linarith only [hm, P.floor n m, mul_le_mul_of_nonneg_left (hc' m) (weight_pos n).le]
  often m hm := by
    refine frequently_atTop.2 fun n => ?_
    by_contra! h
    have high := (P.cand n).catch_all m (fun k hk => (h k hk).le)
    have low := (hm (n+1)).trans (ciSup_le (P.tail n))
    rw [P.recK] at low
    nlinarith [P.floor n m, weight_pos n]

end Problem
end Simons

lemma exists_exposure {b : M → B → ℝ} (nn : ∀ m, 0 ≤ b m) {g} (fee : ∀ n, IsFee (g n))
    (init : ∃ m, ∀ n, g n (b m) ≤ 1) {need : Set B} (count : need.Countable) :
    Nonempty (Exposure b g need) := by
  obtain ⟨o, ho⟩ := init
  rcases need.eq_empty_or_nonempty with e|ne
  · let P : Simons.Problem M B := ⟨b, nn, o, g, fee, ho, _, fun _ => IsFee.const le_rfl⟩
    subst need
    exact ⟨P.exposure _ (fun _ h => h.elim)⟩
  · obtain ⟨a, rfl⟩ := count.exists_eq_range ne
    let P : Simons.Problem M B := ⟨b, nn, o, g, fee, ho, _, fun n => IsFee.proj (a n)⟩
    refine ⟨P.exposure _ ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Optimal -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

def Before (x y : ℕ → ℝ) : Prop :=
  ∀ n, (∀ k < n, x k = y k) → x n ≤ y n

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure Optimal (score : Site w B → ℕ → ℝ) (s : Site w B) : Prop where
  main (e : ℕ ↪ ℕ) (d : V → Chamber) (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := s.atom d
    ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), f.Main e d
  auxiliary (e : ℕ ↪ ℕ) (x : s.X) (hx : s.Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := s.aux x
    ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), f.Auxiliary e x

private lemma comparison_fee {s : Site w B} {t l H}
    (f : Comparison s t l H) {k} (hk : IsFee k) :
    ∑ i, f.wt i * k (t i).budget ≤ k s.budget := by
  apply le_trans (hk.concave.le_map_sum (p := fun i => (t i).budget)
      (fun i _ => (f.pos i).le) f.sum_one (by simp))
  refine hk.mono fun b => ?_
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using f.budget b

private lemma transfer_fee {s} {t : Site w B} (f : Transfer ultra s t) {k} (hk : IsFee k)
    {a : ℕ → ℝ} {c} (lim : Tendsto a ultra (𝓝 c)) (h : ∀ᶠ i in ultra, k (s i).budget ≤ a i) :
    k t.budget ≤ c := by
  have e : Tendsto (fun i => (s i).budget ⊓ t.budget) ultra (𝓝 t.budget) := by
    refine tendsto_pi_nhds.mpr fun b => tendsto_order.mpr ⟨?_, ?_⟩
    · intro x hx
      filter_upwards [f.budget b ((t.budget b - x) / 2) (by linarith)] with i hi
      exact lt_min (show x < (s i).budget b from by linarith) hx
    · exact fun x hx => Eventually.of_forall fun i => inf_lt_of_right_lt hx
  apply le_of_tendsto_of_tendsto ((hk.cont.tendsto _).comp e) lim
  exact h.mono (fun _ hi => (hk.mono inf_le_left).trans hi)

variable {M : Type*} {s : M → Site w B} {g : ℕ → (B → ℝ) → ℝ}

namespace Exposure
variable {need : Set B} (E : Exposure (fun m => (s m).budget) g need)

def face : Set M := {m | ∀ n, E.K n (s m).budget ≤ E.goal}

lemma comparison {m} (hm : m ∈ E.face) {v l H}
    (f : Comparison (s m) (s ∘ v) l H) (i) : v i ∈ E.face := by
  intro k
  suffices f.wt i * (E.K k (s (v i)).budget - E.goal) ≤ E.goal - E.goal by
    by_contra! bad
    linarith [mul_pos (f.pos i) (sub_pos.mpr bad)]
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub E.limit).const_mul _)
    (tendsto_const_nhds.sub E.limit)
  filter_upwards [eventually_ge_atTop k] with n hn
  calc
    _ ≤ f.wt i * (E.K n (s (v i)).budget - E.lower n) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (E.mono (v i) hn) le_rfl) (f.pos i).le
    _ ≤ ∑ j, f.wt j * (E.K n (s (v j)).budget - E.lower n) :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (f.pos j).le (sub_nonneg.mpr (E.bound n (v j)))) (Finset.mem_univ i)
    _ ≤ E.goal - E.lower n := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, f.sum_one, one_mul]
      exact sub_le_sub ((comparison_fee f (E.fee n)).trans (hm n)) le_rfl

end Exposure

lemma exists_optimal (space : Conjectures.Bsd.ShaAvImpossibleV2.Ops.SpaceV2 s) (fee : ∀ n, IsFee (g n))
    (init : ∃ m, ∀ n, g n (s m).budget ≤ 1)
    (score : Site w B → ℕ → ℝ)
    (cont : ∀ {v t}, Transfer ultra v t → ∀ n,
      Tendsto (fun i => score (v i) n) ultra (𝓝 (score t n))) :
    ∃ m, Optimal score (s m) ∧ (∃ᶠ n in atTop, g n (s m).budget ≤ 2) := by
  obtain ⟨need, count, compact⟩ := space.compact
  obtain ⟨E⟩ := exists_exposure (b := fun m => (s m).budget)
    (fun m => (s m).budget_nonneg) fee init count
  obtain ⟨a, -, above, tend⟩ := exists_seq_strictAnti_tendsto E.goal
  have lim := tend.mono_left ultra_le
  have diagonal (v : ℕ → M) (hv : ∀ i, E.K i (s (v i)).budget ≤ a i) :
      ∃ m ∈ E.face, ∀ n, Tendsto (fun i => score (s (v i)) n) ultra (𝓝 (score (s m) n)) := by
    have h (k) : ∀ᶠ i in ultra, E.K k (s (v i)).budget ≤ a i :=
      ((eventually_ge_atTop k).filter_mono ultra_le).mono fun i hi => (E.mono (v i) hi).trans (hv i)
    obtain ⟨m, ⟨f⟩⟩ := compact v (by
      intro b hb
      obtain ⟨k, C, hC⟩ := E.control b hb
      use C
      filter_upwards [h k, lim.eventually (ge_mem_nhds (lt_add_one _))] with i h1 h2
      exact hC _ (h1.trans h2))
    exact ⟨m, fun k => transfer_fee f (E.fee k) lim (h k), cont f⟩
  have ne : E.face.Nonempty := by
    choose v hv using fun i => E.approx i (above i)
    obtain ⟨m, hm, _⟩ := diagonal v (fun i => (hv i).le)
    exact ⟨m, hm⟩
  obtain ⟨m, hm, win⟩ := optimize ne (score ∘ s)
    (fun v hv => diagonal v (fun i => (hv i i).trans (above i).le))
  refine ⟨m, ?_, E.often m hm⟩
  constructor
  · intro e d hd r
    obtain ⟨v, f, hf⟩ := space.main m e d hd r
    exact ⟨_, (fun i n => win n _ (E.comparison hm f i)), f, ⟨hf.1,hf.2⟩⟩
  · intro e x hx r
    obtain ⟨v, f, hf⟩ := space.auxiliary m e x hx r
    exact ⟨_, (fun i n => win n _ (E.comparison hm f i)), f, ⟨hf⟩⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Test -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

abbrev Query (V : Type) := V → Chamber.Sample

def question (q : Query V) : V → Chamber := Chamber.ofSample ∘ q

inductive Test (V : Type) where
  | atom (q : Query V)
  | zero
  | lift (x : Test V) (a : ℚ)
  | stretch (x : Test V) (a : ℚ)
  | join (x y : Test V)
  | meet (x y : Test V)

namespace Test

section
omit [FlagTheory.{1}]

private theorem countableSample : Countable Chamber.Sample := by
  letI : Countable (ℕ →₀ ℚ) := by
    let t : (ℕ →₀ ℚ) → (s : Finset ℕ) × (s → ℚ) := fun f => ⟨f.support,fun i => f i⟩
    refine Function.Injective.countable (f := t) ?_
    intro f g h
    apply Finsupp.ext
    intro i
    let u : ((s : Finset ℕ) × (s → ℚ)) → ℚ :=
      fun x => if hi : i ∈ x.1 then x.2 ⟨i,hi⟩ else 0
    by_cases hi : f i = 0 <;> by_cases hj : g i = 0 <;>
      simpa [u, t, Finsupp.mem_support_iff, hi, hj] using congrArg u h
  unfold Chamber.Sample
  infer_instance

local instance : Countable Chamber.Sample := countableSample

def queryCode (V : Type) [Fintype V] : Query V ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat _).choose_spec⟩

def code : Test V → ℕ
  | atom q => Nat.pair 0 (queryCode V q) + 1
  | zero => Nat.pair 1 0 + 1
  | lift x a => Nat.pair 2 (Nat.pair x.code (Encodable.encode a)) + 1
  | stretch x a => Nat.pair 3 (Nat.pair x.code (Encodable.encode a)) + 1
  | join x y => Nat.pair 4 (Nat.pair x.code y.code) + 1
  | meet x y => Nat.pair 5 (Nat.pair x.code y.code) + 1

lemma code_injective : Function.Injective (code (V := V)) := by
  intro x y
  induction x generalizing y <;> cases y <;>
    simp [code, Nat.pair_eq_pair, Encodable.encode_injective.eq_iff] <;> grind

variable (x y : Test V) (a : ℚ)

lemma lt_code_lift : x.code < (lift x a).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_stretch : x.code < (stretch x a).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_join₁ : x.code < (join x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_join₂ : y.code < (join x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_meet₁ : x.code < (meet x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_meet₂ : y.code < (meet x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))

end

def eval (s : Site w B) (e : ℕ ↪ ℕ) : Test V → s.X
  | atom q => s.atom (readdr e (question q))
  | zero => 0
  | lift x a => shift (x.eval s e) a
  | stretch x a => dil a (x.eval s e)
  | join x y => x.eval s e ⊔ y.eval s e
  | meet x y => x.eval s e ⊓ y.eval s e

lemma eval_atom (s : Site w B) (q) :
    (atom q).eval s (.refl _) = s.atom (question q) := by
  rw [eval]
  exact congrArg s.atom (funext fun v => Chamber.rename_refl _)

def result (s : Site w B) (e : ℕ ↪ ℕ) (x : Test V) : ℝ :=
  let v := x.eval s e
  match x with
  | atom _ => size v ^ 2
  | join .. => - len v
  | _ => len v

lemma eval_transfer {u s} {t : Site w B} (f : Transfer u s t)
    (e : ℕ ↪ ℕ) (x : Test V) :
    f.Rel (fun i => x.eval (s i) e) (x.eval t e) := by
  induction x with
  | atom => simp only [eval]; exact f.atom _
  | zero => simp only [eval]; exact f.zero
  | lift _ _ ih => simp only [eval]; exact f.shift ih _
  | stretch _ _ ih => simp only [eval]; exact f.dil ih _
  | join _ _ ih ik => simp only [eval]; exact f.sup ih ik
  | meet _ _ ih ik => simp only [eval]; exact f.inf ih ik

lemma result_transfer {u s} {t : Site w B} (f : Transfer u s t)
    (e : ℕ ↪ ℕ) (x : Test V) :
    Tendsto (fun i => x.result (s i) e) u (𝓝 (x.result t e)) := by
  have h := x.eval_transfer f e
  cases x with
  | atom => exact (f.size_limit h).pow _
  | join => exact (f.trace h).neg
  | _ => exact f.trace h

variable (s : Site w B) (e : ℕ ↪ ℕ)

private lemma locality (x : Test V) :
    ∃ A : Finset ℕ, ∀ g : Gate, (∀ z : Chamber, z.On A →
      s.meter.act g (s.meter.eval z) = s.meter.eval (z.rename e)) →
    gateAct s.meter.action g (x.eval s (.refl _)) = x.eval s e := by
  induction x with
  | atom q =>
    refine ⟨addresses (question q), fun g h => ?_⟩
    rw [eval_atom, eval]
    exact s.act_atom fun v => h _ (on_addresses _ v)
  | zero => exact ⟨∅, by simp [eval]⟩
  | lift _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun g h => by rw [eval, eval, gateAct_shift, hA g h]⟩
  | stretch _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun g h => by rw [eval, eval, gateAct_dil, hA g h]⟩
  | join _ _ ih ik | meet _ _ ih ik =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := ik
    refine ⟨A ∪ D, fun g h => ?_⟩
    rw [Finset.coe_union] at h
    rw [eval, eval, ← hA g (fun z hz => h z (hz.mono Set.subset_union_left)),
      ← hD g (fun z hz => h z (hz.mono Set.subset_union_right))]
    first | exact gateAct_sup .. | exact gateAct_inf ..

lemma result_rename (x : Test V) : x.result s (.refl _) = x.result s e := by
  obtain ⟨A, hA⟩ := x.locality s e
  obtain ⟨g, -, hg⟩ := s.meter.realize_rename_id e A
  unfold result
  rw [← hA g hg]
  cases x <;> simp

end Test
end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Match -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Test

def score (s : Site w B) : ℕ → ℝ :=
  Function.extend code (result s (.refl _)) (fun _ => 0)

lemma score_code (s : Site w B) (x : Test V) :
    score s x.code = x.result s (.refl _) :=
  code_injective.extend_apply ..

lemma score_default (s : Site w B) {n} (hn : n ∉ Set.range (code (V := V))) :
    score s n = 0 :=
  Function.extend_apply' _ _ _ hn

lemma score_transfer {v} {t : Site w B} (f : Transfer ultra v t) (n) :
    Tendsto (fun i => score (v i) n) ultra (𝓝 (score t n)) := by
  by_cases h : n ∈ Set.range (code (V := V))
  · obtain ⟨x, rfl⟩ := h
    simp only [score_code]
    exact result_transfer f _ x
  · simp only [score_default _ h]
    exact tendsto_const_nhds

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}
variable (f : Comparison s t l H) (e : ℕ ↪ ℕ)

structure Match (x : Test V) : Prop where
  res (i) : x.result (t i) (.refl _) = x.result s e
  trace (i) : len (x.eval (t i) (.refl _)) = len (x.eval s e)
  map (i) : f.g i (x.eval s e) = x.eval (t i) (.refl _)

private lemma match_normal (x : Test V)
    (trace : ∀ (u : Site w B) d, x.result u d = len (x.eval u d))
    (max : ∀ i, x.result (t i) (.refl _) ≤ x.result s e)
    (le : ∀ i, f.g i (x.eval s e) ≤ x.eval (t i) (.refl _)) : Match f e x := by
  simp only [trace] at max
  have h := f.match_len le max
  exact ⟨fun i => by rw [trace, trace, (h i).1], fun i => (h i).1, fun i => (h i).2⟩

variable (down : ∀ i, Before (score (t i)) (score s))
include down

private lemma max_of_match (x : Test V) (ih : ∀ y : Test V, y.code < x.code → Match f e y)
    (i) : x.result (t i) (.refl _) ≤ x.result s e := by
  rw [← x.result_rename s e, ← score_code, ← score_code]
  refine down i x.code fun k hk => ?_
  by_cases h : k ∈ Set.range (code (V := V))
  · obtain ⟨y, rfl⟩ := h
    rw [score_code, score_code, (ih y hk).res, y.result_rename s e]
  · rw [score_default _ h, score_default _ h]

lemma match_test (x : Test V)
    (nn : ∀ q, (atom q).code ≤ x.code → 0 ≤ f.surplus e (question q)) :
    Match f e x := by
  induction x using (measure (code (V := V))).wf.induction with
  | h x ih =>
    have previous (y : Test V) (hy : y.code < x.code) : Match f e y :=
      ih y hy (fun q hq => nn q (hq.trans hy.le))
    clear ih
    have max := max_of_match f e down x previous
    cases x with
    | atom q =>
      simp only [result, eval_atom] at max
      simp only [eval] at max
      have h := f.match_atom max (nn q le_rfl)
      constructor
      · intro i
        simp only [result, eval_atom]
        rw [eval]
        exact (h i).1
      · simp [eval, Site.len_atom]
      · intro i
        rw [eval_atom, eval]
        exact (h i).2
    | zero =>
      apply match_normal f e _ (fun _ _ => rfl) max
      simp [eval, f.zero]
    | lift x a =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, f.g_shift, (previous x (lt_code_lift x a)).map]
    | stretch x a =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, f.g_dil, (previous x (lt_code_stretch x a)).map]
    | meet x y =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, ← (previous x (lt_code_meet₁ x y)).map, ← (previous y (lt_code_meet₂ x y)).map]
      exact (f.mono i).map_inf_le ..
    | join x y =>
      simp only [result, neg_le_neg_iff] at max
      have le (i) : (join x y).eval (t i) (.refl _) ≤ f.g i ((join x y).eval s e) := by
        rw [eval, eval, ← (previous x (lt_code_join₁ x y)).map, ← (previous y (lt_code_join₂ x y)).map]
        exact (f.mono i).le_map_sup ..
      have h := f.match_neg le max
      exact ⟨fun i => congrArg Neg.neg (h i).1, fun i => (h i).1, fun i => (h i).2⟩

lemma energy_bound (q : Query V)
    (nn : ∀ r, (atom r).code < (atom q).code → 0 ≤ f.surplus e (question r)) :
    f.avgEnergy (question q) ≤ size (s.atom (readdr e (question q))) ^ 2 := by
  have max := max_of_match f e down (atom q) (fun y hy =>
    match_test f e down y (fun r hr => nn r (hr.trans_lt hy)))
  simp only [result, eval_atom] at max
  simp only [eval] at max
  exact f.avgEnergy_le max

lemma conditional_test (nn : ∀ q, 0 ≤ f.surplus e (question q)) (x : Test V) :
    pair (indic H) (x.eval s e) = len H * len (x.eval s e) := by
  have h := match_test f e down x (fun q _ => nn q)
  rw [f.conditional, h.map, h.trace]

end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Center -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Set hiding pair_comm

variable {A D : Set ℕ}

def Both (s : Site w B) (x y : V → s.X) : Prop :=
  pair (s.price y) (s.price x) = 0 ∧
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)

def Good (s : Site w B) (c : V → Chamber) : Prop :=
  ∀ (e : ℕ ↪ ℕ) (d : V → Chamber), (∀ v, (d v).On (range e)ᶜ) →
    Both s (s.meter.eval ∘ readdr e c) (s.meter.eval ∘ d)

omit [FlagTheory.{1}] in
lemma embedding_into (ha : A.Infinite) : ∃ f : ℕ ↪ ℕ, range f ⊆ A := by
  exact ⟨(ha.natEmbedding _).trans (.subtype _), range_subset_iff.mpr fun n => (ha.natEmbedding _ n).2⟩

variable {s : Site w B} {c : V → Chamber} (good : Good s c)
variable (e : ℕ ↪ ℕ) (y : s.X) (hy : ∀ g : Gate, g.On (range e) → s.meter.act g y = y)
include good hy

private lemma copies (n : ℕ) :
    let x := s.atom (readdr e c)
    ∃ d, size (s.atom d) ^ 2 = n * size x ^ 2 ∧ n * pair x y ≤ pair (s.atom d) y := by
  intro x
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨1, 0⟩, ?_⟩
    simp [Site.atom, Function.comp_def, ← Pi.zero_def, s.law.zero, size_zero, pair_zero_left]
  | succ n ih =>
    obtain ⟨d, energy, gain⟩ := ih
    obtain ⟨f, hf⟩ := embedding_into
      ((infinite_range_of_injective e.injective).sdiff (addresses d).finite_toSet)
    let b := readdr f c
    have hd : ∀ v, (d v).On (range f)ᶜ :=
      (addresses_subset d).mp (fun _ i j => (hf j).2 i)
    obtain ⟨zero, eq⟩ := good f d hd
    change pair (s.atom d) (s.atom b) = 0 at zero
    let k := fun v => (b v).combine (d v)
    have sum : s.atom k = cadd (s.atom d) (s.atom b) :=
      (congrArg s.price (funext fun v => s.meter.eval_combine
        ((c v).rename_range f) (hd v) disjoint_compl_right)).trans (eq.trans (cadd_comm ..))
    obtain ⟨g, support, move⟩ := s.meter.realize_rename e f (addresses c)
    have X : s.meter.act g x = s.atom b :=
      s.act_atom (fun v => move _ (on_addresses c v))
    have Y := hy g (support.mono (union_subset (image_subset_range _ _)
      ((image_subset_range _ _).trans (fun _ i => (hf i).1))))
    refine ⟨k, ?_, ?_⟩
    · rw [sum, size_sq_cadd, zero, energy, ← X, size_gateAct, Nat.cast_succ]; ring
    · have same : pair x y = pair (s.atom b) y :=
        (pair_gateAct s.meter.action g x y).symm.trans (congrArg₂ pair X Y)
      rw [sum, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add gain same.le).trans (pair_cadd ..)

lemma Good.center : pair y (s.atom (readdr e c)) ≤ 0 := by
  rw [pair_comm]
  set x := s.atom (readdr e c)
  by_contra! h
  have p : 0 < pair x y ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (size x ^ 2 * size y ^ 2 / pair x y ^ 2)
  have pos : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨d, energy, gain⟩ := copies good e y hy n
  change _ = _ * size x ^ 2 at energy
  change _ * pair x y ≤ _ at gain
  have sq := pow_le_pow_left₀ (by positivity) (gain.trans (pair_le _ _)) 2
  rw [mul_pow, mul_pow, energy] at sq
  linarith only [sq, mul_lt_mul_of_pos_left ((div_lt_iff₀ p).mp hn) pos]

end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- ApproxTest -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Set hiding pair_comm

variable (s : Site w B) {A D : Set ℕ} {e : ℕ ↪ ℕ}

lemma fixed_samples (he : EqOn e id A)
    (c : V → Chamber) (hc : ∀ v, (c v).On A) :
    ∃ q : ℕ → Query V,
      Tendsto (fun n => s.meter.eval ∘ readdr e (question (q n))) atTop
      (𝓝 (s.meter.eval ∘ c)) := by
  choose Q lim using fun v => Chamber.sample_approx s.meter e (c v)
  refine ⟨fun n v => Q v n, tendsto_pi_nhds.mpr fun v => ?_⟩
  have h := lim v
  rw [(hc v).rename_eq he] at h
  exact h

lemma term_approx (he : EqOn e id A)
    {x : s.X} (hx : s.Term A x) : x ∈ closure (range (Test.eval s e)) := by
  induction hx with
  | atom c hc =>
    obtain ⟨q, lim⟩ := fixed_samples s he c hc
    refine isClosed_closure.mem_of_tendsto ((s.price_continuous.tendsto _).comp lim)
      (.of_forall fun n => subset_closure ⟨.atom (q n), ?_⟩)
    rw [Test.eval]; rfl
  | zero => exact subset_closure ⟨.zero, by rw [Test.eval]⟩
  | shift _ a ih =>
    refine map_mem_closure₂ continuous_shift ih (Rat.denseRange_cast a) ?_
    rintro _ ⟨x, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨.lift x q, by rw [Test.eval]⟩
  | dil _ a ih =>
    refine map_mem_closure₂ continuous_dil (Rat.denseRange_cast a) ih ?_
    rintro _ ⟨q, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨.stretch x q, by rw [Test.eval]⟩
  | sup _ _ ih ik =>
    refine map_mem_closure₂ continuous_sup ih ik ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨.join x y, by rw [Test.eval]⟩
  | inf _ _ ih ik =>
    refine map_mem_closure₂ continuous_inf ih ik ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨.meet x y, by rw [Test.eval]⟩

omit [FlagTheory.{1}] in
lemma embedding_fix (ha : A.Finite) (hd : D.Finite) (h : Disjoint A D) :
    ∃ e : ℕ ↪ ℕ, EqOn e id A ∧ D ⊆ (range e)ᶜ := by
  classical
  obtain ⟨f, hf⟩ := embedding_into (ha.union hd).infinite_compl
  let g i := if i ∈ A then i else f i
  have inj : Function.Injective g := by
    intro i j eq
    unfold g at eq
    split at eq <;> split at eq
    · exact eq
    · subst i
      exact (hf ⟨j, rfl⟩ (Or.inl ‹_›)).elim
    · subst j
      exact (hf ⟨i, rfl⟩ (Or.inl ‹_›)).elim
    · exact f.injective eq
  refine ⟨⟨g, inj⟩, fun i hi => ite_eq_left hi, ?_⟩
  rintro _ hj ⟨i, rfl⟩
  change g i ∈ D at hj
  unfold g at hj
  split at hj
  · exact disjoint_left.mp h ‹_› hj
  · exact hf ⟨i, rfl⟩ (Or.inr hj)

end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Atom -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Test

variable {s : Site w B} {t : Bool → Site w B} {e : ℕ ↪ ℕ}

lemma main_surplus {c d : V → Chamber} (good : Good s c)
    (hd : ∀ v, (d v).On (Set.range e)ᶜ)
    {H} {f : Comparison s t (s.atom d) H} (hf : f.Main e d) :
    0 ≤ f.surplus e c := by
  apply le_trans _ (hf.lower c)
  have : pair (s.atom d) (s.atom (readdr e c)) = 0 := (good e d hd).1
  rw [this, neg_zero]

lemma aux_surplus {c : V → Chamber} (good : Good s c)
    {y : s.X} (hy : s.Term (Set.range e)ᶜ y)
    (zero : pair y (s.atom (readdr e c)) = 0)
    {H} {f : Comparison s t (s.aux y) H} (hf : f.Auxiliary e y) :
    0 ≤ f.surplus e c := by
  apply le_trans _ (hf.lower c)
  rw [zero]
  refine sub_nonneg.mpr (good.center e _ (fun g hg => ?_))
  rw [← s.aux_act, hy.fixed hg disjoint_compl_right]

namespace Optimal
variable (opt : Optimal score s)
include opt

private lemma infinitesimal (q : Query V)
    (ih : ∀ r, (atom r).code < (atom q).code → Good s (question r))
    (d : V → Chamber) (hd : ∀ v, (d v).On (Set.range e)ᶜ) :
    pair (s.atom d) (s.atom (readdr e (question q))) ≤ 0 := by
  let y := s.atom d
  let x := s.atom (readdr e (question q))
  have bound (a : ℝ) (ha : 0 < a) : pair y x ≤ a * (size y ^ 2 / 2) := by
    have hy : s.Term (Set.range e)ᶜ (dil a y) := (Site.Term.atom d hd).dil _
    obtain ⟨_, down, f, hf⟩ := opt.auxiliary e _ hy 0
    have E := energy_bound f e down q (by
      intro r h
      refine aux_surplus (ih r h) hy ?_ hf
      have zero : pair y (s.atom (readdr e (question r))) = 0 := (ih r h e d hd).1
      rw [pair_dil_left ha.le, zero, mul_zero])
    apply le_of_mul_le_mul_left _ ha
    rw [← pair_dil_left ha.le]
    apply le_trans (f.auxiliary_estimate hf E)
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _) (s.aux_size _) 2)
      (by norm_num))
    rw [size_dil ha.le]
    exact le_of_eq (by ring)
  have lim : Tendsto (fun a => a * (size y ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.mul_const (size y ^ 2 / 2)
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

lemma atom_good (q : Query V) : Good s (question q) := by
  induction q using (measure (fun r : Query V => (atom r).code)).wf.induction with
  | h q ih =>
    intro e d hd
    let c := readdr e (question q)
    let x := s.atom c
    let y := s.atom d
    let z := s.price (fun v => cadd (s.meter.eval (c v)) (s.meter.eval (d v)))
    obtain ⟨_, down, f, hf⟩ := opt.main e d hd 0
    have E := energy_bound f e down q (fun r h => main_surplus (ih r h) hd hf)
    have zero : pair y x = 0 := (opt.infinitesimal q ih d hd).antisymm
      (neg_nonpos.mp ((hf.lower _).trans (f.surplus_nonpos E)))
    have energy : size z ^ 2 ≤ size x ^ 2 + size y ^ 2 :=
      (hf.energy _).trans (add_le_add E le_rfl)
    have hc : ∀ v, (c v).On (Set.range e) := fun _ => Chamber.rename_range ..
    have px : size x ^ 2 ≤ pair z x := s.price_inc disjoint_compl_right c d hc hd
    have py : size y ^ 2 ≤ pair z y := by
      rw [show z = s.price (fun v => cadd (s.meter.eval (d v)) (s.meter.eval (c v))) from
        congrArg s.price (funext fun v => cadd_comm ..)]
      exact s.price_inc disjoint_compl_left d c hd hc
    change pair y x = 0 ∧ z = cadd x y
    refine ⟨zero, eq_cadd ?_⟩
    rw [pair_comm x y, pair_comm x z, pair_comm y z]
    linarith only [zero, energy, px, py]

end Optimal
end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Slice -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Optimal

open Set hiding pair_comm

variable {s : Site w B} {A D : Set ℕ}

lemma slice {e : ℕ ↪ ℕ} (l : s.X)
    (twist : ∀ r, ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), ∀ q, 0 ≤ f.surplus e (question q))
    {x : s.X} (hx : x ∈ closure (range (Test.eval s e))) :
    pair l x = len l * len x := by
  apply pair_eq_prod ((rate_F s.L).trans s.total_one)
  intro r
  obtain ⟨_, down, f, nn⟩ := twist r
  have closed : IsClosed {z : s.X | pair (ind (cut l r)) z = len (cut l r) * len z} :=
    isClosed_eq (continuous_pair_comp continuous_const continuous_id) (continuous_const.mul continuous_len)
  exact closure_minimal (range_subset_iff.mpr (conditional_test f e down nn)) closed hx

variable (opt : Optimal score s)
include opt

lemma atom_term (h : Disjoint A D) {x : s.X} (hx : s.Term A x)
    {d : V → Chamber} (hd : ∀ v, (d v).On D) : pair x (s.atom d) = 0 := by
  obtain ⟨_, af, ha, hx'⟩ := hx.finite
  obtain ⟨_, df, hD, hd'⟩ := chamber_finite hd
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.mono ha hD)
  have outside := fun v => (hd' v).mono avoid
  have fact := slice (s.atom d) (fun r => by
      obtain ⟨_, down, f, hf⟩ := opt.main e d outside r
      exact ⟨_, down, f, fun q => main_surplus (opt.atom_good q) outside hf⟩)
    (term_approx s he hx')
  rw [pair_comm, fact, s.len_atom, zero_mul]

lemma aux_term (h : Disjoint D A) {x y : s.X} (hy : s.Term D y) (hx : s.Term A x) :
    pair (s.aux y) x = len (s.aux y) * len x := by
  obtain ⟨_, af, ha, hx'⟩ := hx.finite
  obtain ⟨_, df, hd, hy'⟩ := hy.finite
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.symm.mono ha hd)
  have outside := hy'.mono avoid
  refine slice (s.aux y) ?_ (term_approx s he hx')
  intro r
  obtain ⟨_, down, f, hf⟩ := opt.auxiliary e y outside r
  exact ⟨_, down, f, fun q => aux_surplus (opt.atom_good q) outside
    (opt.atom_term disjoint_compl_left outside (fun _ => Chamber.rename_range ..)) hf⟩

lemma term_pair (h : Disjoint A D) {x y : s.X} (hx : s.Term A x) (hy : s.Term D y) :
    pair x y = len x * len y := by
  have closed : IsClosed {z | pair z y = len z * len y} :=
    isClosed_eq (continuous_pair_comp continuous_id continuous_const) (continuous_len.mul continuous_const)
  apply closed.mem_of_tendsto (s.aux_asymptote x)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hi := inv_nonneg.mpr ht
  rw [pair_dil_left hi, len_dil hi, opt.aux_term h (hx.dil t) hy, mul_assoc]

lemma price_add (h : Disjoint A D) {x y : V → s.X}
    (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y) := by
  choose c hc ex using hx
  choose d hd ey using hy
  obtain ⟨_, af, ha, hc'⟩ := chamber_finite hc
  obtain ⟨_, df, hD, hd'⟩ := chamber_finite hd
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.mono ha hD)
  obtain ⟨q, lim⟩ := fixed_samples s he c hc'
  rw [← show s.meter.eval ∘ d = y from funext ey, ← show s.meter.eval ∘ c = x from funext ex]
  let Y := s.meter.eval ∘ d
  have pc := s.price_continuous
  have closed : IsClosed {X : V → s.X |
      s.price (fun v => cadd (X v) (Y v)) = cadd (s.price X) (s.price Y)} :=
    isClosed_eq (pc.comp (continuous_pi fun v => continuous_cadd_comp (continuous_apply v) continuous_const))
      (continuous_cadd_comp pc continuous_const)
  exact closed.mem_of_tendsto lim (.of_forall fun n =>
    (opt.atom_good (q n) e d (fun v => (hd' v).mono avoid)).2)

end Optimal
end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Selection -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

namespace Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure Pre (s : Site w B) where
  block : BlockSystem s.L
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  tensor : s.meter.Tensor

def Selection {M : Type*} (s : M → Site w B) : Prop :=
  ∀ g : ℕ → (B → ℝ) → ℝ, (∀ n, IsFee (g n)) →
    (∃ m : M, ∀ n, g n (s m).budget ≤ 1) →
    ∃ m : M, Nonempty (Pre (s m)) ∧ ∃ᶠ n in atTop, g n (s m).budget ≤ 2

end Tensor
end Conjectures.Bsd.ShaAvImpossibleV1

/- Select -/
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Optimal

variable (s : Site w B)

def field (A : Set ℕ) := closure {x | s.Term A x}

def lattice (A : Set ℕ) : CompleteSublattice (Obj s.X) := by
  refine Conjectures.Bsd.ShaAvImpossibleV1.CS.ofClosed {c | ind c ∈ field s A} ?_ ?_ ?_ ?_
    (isClosed_closure.preimage continuous_ind)
  · rw [Set.mem_ofPred, ind_bot]
    exact subset_closure (show s.Term A 0 from .zero)
  · rw [Set.mem_ofPred, ind_top]
    exact subset_closure (show s.Term A _ from .shift .zero _)
  · intro c d hc hd
    rw [Set.mem_ofPred, ind_sup]
    exact map_mem_closure₂ continuous_sup hc hd (fun _ h _ k => Site.Term.sup h k)
  · intro c d hc hd
    rw [Set.mem_ofPred, ind_inf]
    exact map_mem_closure₂ continuous_inf hc hd (fun _ h _ k => Site.Term.inf h k)

variable {s} {A D : Set ℕ}

lemma lives {x} (hx : s.Term A x) : Lives (lattice s A) x :=
  fun t => isClosed_closure.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    subset_closure (show s.Term A _ from
      (((hx.dil _).shift _).inf (.shift .zero _)).sup (.shift .zero _)))

lemma chamber {x} (hx : s.meter.Ch A x) : Lives (lattice s A) x := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← s.law.diag]
  exact lives (.atom (fun _ => z) (fun _ => hz))

variable (opt : Optimal score s)
include opt

lemma field_pair (h : Disjoint A D) {x y}
    (hx : x ∈ field s A) (hy : y ∈ field s D) :
    pair x y = len x * len y := by
  have extend (z : s.X) (hz : s.Term A z) : pair z y = len z * len y := by
    have cl : IsClosed {w | pair z w = len z * len w} := isClosed_eq (continuous_pair_comp continuous_const continuous_id) (continuous_const.mul continuous_len)
    exact closure_minimal (fun _ hw => opt.term_pair h hz hw) cl hy
  have cl : IsClosed {z | pair z y = len z * len y} := isClosed_eq (continuous_pair_comp continuous_id continuous_const) (continuous_len.mul continuous_const)
  exact closure_minimal (fun _ => extend _) cl hx

def block (opt : Optimal score s) : BlockSystem (Obj s.X) where
  total_eq := s.total_one
  lattice := lattice s
  mono _ _ le _ hx := closure_mono (fun _ h => Site.Term.mono h le) hx
  indep h _ _ hx hy := by
    rw [← pair_ind, ← len_ind, ← len_ind]
    exact opt.field_pair h hx hy

def pre (opt : Optimal score s) : Pre s where
  block := opt.block
  ch_on := chamber
  price_on {_} {x} hx := by
    choose c hc eq using hx
    rw [← show s.meter.eval ∘ c = x from funext eq]
    exact lives (.atom c hc)
  price_add := opt.price_add
  tensor := by
    intro A D h x x' y y' hx hx' hy hy'
    exact opt.block.dist_sq_add h
      (chamber (s.meter.ch_eval hx)) (chamber (s.meter.ch_eval hy))
      (chamber (s.meter.ch_eval hx')) (chamber (s.meter.ch_eval hy')) (by simp)

end Optimal

lemma select {M : Type*} {s : M → Site w B} (space : Conjectures.Bsd.ShaAvImpossibleV2.Ops.SpaceV2 s) : Selection s := by
  intro g fee init
  obtain ⟨m, opt, often⟩ := exists_optimal space fee init score (fun f => score_transfer f)
  exact ⟨m, ⟨opt.pre⟩, often⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tensor

/- Grids -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

namespace Tensor.Grids
open Filter Topology

def count (n : ℕ) : ℕ := (n+1) * n.factorial
def point (n i : ℕ) : ℚ := -(n:ℚ) - i / (n.factorial : ℚ)

lemma pos (n) : 0 < (count n : ℝ) := by
  have := n.factorial_pos
  unfold count
  positivity

def avg (n : ℕ) : (ℚ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i ∈ Finset.range (count n), f (point n i)) / count n
  map_add' := by intros; simp [Finset.sum_add_distrib, add_div]
  map_smul' := by intros; simp [← Finset.mul_sum, mul_div_assoc]

lemma avg_apply (n) (f) : avg n f =
    (∑ i ∈ Finset.range (count n), f (point n i)) / count n := rfl

lemma const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  simp [avg_apply, (pos n).ne']

lemma mono (n) : Monotone (avg n) := by
  intro f g h
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (pos n).le

lemma fee {B : Type*} {bill : ℚ → (B → ℝ) → ℝ} (hf : ∀ q, IsFee (bill q))
    (n) : IsFee (fun b => avg n (bill · b)) :=
  (IsFee.sum (fun _ _ => hf _)).div_const (pos n).le

private lemma boundary {f : ℕ → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) (n k : ℕ) :
    |(∑ i ∈ Finset.range n, f (k+i)) - ∑ i ∈ Finset.range n, f i| ≤ k * (2*C) := by
  have e := (Finset.sum_range_add f k n).symm
  rw [add_comm k n, Finset.sum_range_add] at e
  have bound (g : ℕ → ℕ) : |∑ i ∈ Finset.range k, f (g i)| ≤ k * C := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => hf _)).trans ?_)
    simp
  obtain ⟨h1,h2⟩ := abs_le.mp (bound (n + ·))
  obtain ⟨h3,h4⟩ := abs_le.mp (bound (fun i => i))
  rw [abs_le]
  constructor <;> linarith

private lemma match_index {p : ℚ} (hp : 0 ≤ p) {n : ℕ} (hn : p.den ≤ n) :
    ∃ k : ℕ, (k : ℚ) = p * n.factorial := by
  obtain ⟨m,hm⟩ := Nat.dvd_factorial p.den_pos hn
  refine ⟨p.num.toNat * m, ?_⟩
  have he : (p.num.toNat : ℚ) = p.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)
  rw [hm, Nat.cast_mul, Nat.cast_mul, he, ← p.den_mul_eq_num]
  ring

private lemma tendsto_sub_nonneg {p : ℚ} (hp : 0 ≤ p)
    {f : ℚ → ℝ} {C : ℝ} (hf : ∀ q, |f q| ≤ C) :
    Tendsto (fun n => avg n (fun q => f (q - p)) - avg n f) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => p * (2*C) / ((n:ℝ)+1)) ?_
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop p.den] with n hn
  obtain ⟨k,hk⟩ := match_index hp hn
  have := n.factorial_pos
  have step (i) : point n i - p = point n (k+i) := by
    rw [point, point, Nat.cast_add, hk]
    field_simp
    ring
  simp only [Real.norm_eq_abs, avg_apply, step, ← sub_div, abs_div, abs_of_pos (pos n)]
  refine (div_le_div_of_nonneg_right (boundary (f := f ∘ point n) (fun i => hf _) _ k)
    (pos n).le).trans ?_
  have hk' : (k:ℝ) = p * (n.factorial:ℝ) := by exact_mod_cast hk
  rw [hk', count]
  push_cast
  apply le_of_eq
  field_simp

lemma tendsto_translate (p : ℚ) {f : ℚ → ℝ} {C : ℝ} (hf : ∀ q, |f q| ≤ C) :
    Tendsto (fun n => avg n (fun q => f (q + p)) - avg n f) atTop (𝓝 0) := by
  rcases le_total p 0 with h|h
  · simpa using tendsto_sub_nonneg (neg_nonneg.mpr h) hf
  · simpa using (tendsto_sub_nonneg h (f := fun q => f (q+p)) (fun q => hf _)).neg

end Tensor.Grids
end Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.CAT

/- GridCenter -/
namespace Conjectures.Bsd.ShaAvImpossibleV1
namespace Tensor.Grids
open Conjectures.Bsd.ShaAvImpossibleV1.AR Filter Topology
open scoped unitInterval

lemma upper {f : ℚ → ℝ} {c : ℝ} (h : ∀ q, f q ≤ c) (n : ℕ) :
    avg n f ≤ c := (mono n h).trans (const n c).le

lemma lower {f : ℚ → ℝ} {c : ℝ} (h : ∀ q, c ≤ f q) (n : ℕ) :
    c ≤ avg n f := (const n c).ge.trans (mono n h)

structure Family (X : Type*) [Cat X] where
  f : ℚ → X
  bdd : ∃ B, ∀ q, size (f q) ≤ B

namespace Family
variable {X : Type*} [Cat X]
variable (a : Family X) (u : Ultrafilter ℕ)

lemma bdd_dist (x : X) : ∃ B, ∀ q, dist (a.f q) x ≤ B := by
  obtain ⟨B,hB⟩ := a.bdd
  exact ⟨B + dist 0 x, fun q => (dist_triangle _ 0 x).trans (add_le_add (hB q) le_rfl)⟩

def cost (x : X) (q : ℚ) : ℝ := dist (a.f q) x ^ 2

def energy (x : X) : ℝ := limUnder (u : Filter ℕ) (fun n => avg n (a.cost x))

lemma avg_cost_nn (x : X) (n) : 0 ≤ avg n (a.cost x) := lower (fun _ => sq_nonneg _) _

lemma tendsto (x : X) :
    Tendsto (fun n => avg n (a.cost x)) ↑u (𝓝 (a.energy u x)) := by
  obtain ⟨B,hB⟩ := a.bdd_dist x
  have mem (n) : avg n (a.cost x) ∈ Set.Icc 0 (B^2) :=
    ⟨a.avg_cost_nn _ _, upper (fun q => pow_le_pow_left₀ dist_nonneg (hB q) _) _⟩
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (u.map (fun n => avg n (a.cost x))) (show Set.Icc 0 (B^2) ∈ _ from
      Eventually.of_forall (f := (u : Filter ℕ)) mem)
  exact tendsto_nhds_limUnder ⟨z,hz⟩

lemma energy_nn (x : X) : 0 ≤ a.energy u x :=
  ge_of_tendsto' (a.tendsto u x) (a.avg_cost_nn x)

lemma quad : Quad Set.univ (a.energy u) := by
  intro x _ y _ t
  refine le_of_tendsto_of_tendsto' (a.tendsto _ _)
    ((((a.tendsto u x).const_mul _).add ((a.tendsto u y).const_mul _)).sub_const _) (fun n => ?_)
  have h : a.cost (chord x y t) ≤ (1 - (t:ℝ)) • a.cost x + (t:ℝ) • a.cost y -
    (fun _ => (1 - (t:ℝ)) * t * dist x y ^ 2) := fun q => cn x y t _
  simpa [const] using mono n h

lemma closed (r : ℝ) : IsClosed {x | a.energy u x ≤ r} := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨B,hB⟩ := a.bdd_dist z
  have inc : closure {x | a.energy u x ≤ r} ⊆
      {x | a.energy u z ≤ r + 2 * dist x z * B} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro x (hx : a.energy u x ≤ r)
    refine le_trans ?_ (add_le_add hx le_rfl)
    refine le_of_tendsto_of_tendsto' (a.tendsto u z) ((a.tendsto u x).add_const _) (fun n => ?_)
    rw [← sub_le_iff_le_add', ← map_sub]
    refine upper (fun q => ?_) _
    change dist (a.f q) z ^ 2 - dist (a.f q) x ^ 2 ≤ _
    nlinarith [hB q, dist_nonneg (x := x) (y := z), dist_triangle (a.f q) x z,
      dist_nonneg (x := a.f q) (y := z), sq_nonneg (dist (a.f q) x - dist (a.f q) z)]
  simpa using inc hz

lemma hasMin : ∃ x ∈ Set.univ, IsMinOn (a.energy u) Set.univ x := by
  refine (a.quad u).exists_min .univ isClosed_univ.isComplete ⟨0,trivial⟩ ?_
    (fun r => isClosed_univ.inter (a.closed u r))
  use 0
  rintro _ ⟨x,_,rfl⟩
  exact a.energy_nn u x

def center : X := (a.hasMin u).choose

lemma minimal (x : X) : a.energy u (a.center u) ≤ a.energy u x :=
  (a.hasMin u).choose_spec.2 (Set.mem_univ x)

lemma unique {x : X} (h : a.energy u x ≤ a.energy u (a.center u)) :
    x = a.center u :=
  (a.quad u).unique .univ trivial (fun _ _ => a.minimal u _) trivial h

lemma reindex {a b : Family X} {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (p : ℚ) (e : ∀ q, a.f (q + p) = b.f q) :
    a.center u = b.center u := by
  have key (x : X) : b.energy u x = a.energy u x := by
    rw [← sub_eq_zero]
    obtain ⟨B,hB⟩ := a.bdd_dist x
    have h (q) : |a.cost x q| ≤ B ^ 2 := by
      rw [cost, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (hB q) _
    have ht := (tendsto_translate p h).mono_left hu
    have e' : (fun q => a.cost x (q+p)) = b.cost x := by funext q; simp only [cost, e]
    rw [e'] at ht
    exact tendsto_nhds_unique ((b.tendsto u x).sub (a.tendsto u x)) ht
  apply b.unique
  rw [key, key]
  exact a.minimal u _

end Family
end Tensor.Grids
end Conjectures.Bsd.ShaAvImpossibleV1

/- GridBlend -/
namespace Conjectures.Bsd.ShaAvImpossibleV1
namespace Tensor.Grids
open Conjectures.Bsd.ShaAvImpossibleV1.AR Filter Topology
open scoped unitInterval

variable {X : Type*} [Cat X] (u : Ultrafilter ℕ)
namespace Family
variable (a : Family X)

def error (t : Blend ℚ) := dist (a.center u) (t.eval a.f) ^ 2

lemma step (t : Blend ℚ) (s : I) :
    ∃ L : ℕ → ℝ, Tendsto L ↑u
        (𝓝 ((1 - (s:ℝ)) * a.error u t + (s:ℝ)^2 * a.energy u (a.center u))) ∧
      ∀ n, avg n (fun q => a.error u (t.fork (.leaf q) s)) ≤ L n := by
  let x := t.eval a.f
  let z := a.center u
  let rhs := (1 - (s:ℝ)) * a.error u t
  let k := (1 - (s:ℝ)) * s
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr s.2.2) s.2.1
  refine ⟨fun n => rhs + s * avg n (a.cost z) - k * avg n (a.cost x) +
    k * (a.energy u x - a.energy u z), ?_, ?_⟩
  · have e : rhs + (s:ℝ)^2 * a.energy u z = rhs + s * a.energy u z -
        k * a.energy u x + k * (a.energy u x - a.energy u z) := by unfold k; ring
    rw [e]
    exact ((((a.tendsto _ _).const_mul _).const_add rhs).sub
      ((a.tendsto _ _).const_mul _)).add_const _
  · intro n
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hk (sub_nonneg.mpr (a.minimal u x)))
    have h : (fun q => a.error u (t.fork (.leaf q) s)) ≤
        (fun _ => rhs) + (s:ℝ) • a.cost z - k • a.cost x := by
      intro q
      have he := cn x (a.f q) s z
      rw [dist_comm z (a.f q), dist_comm x (a.f q)] at he
      exact he
    simpa [const] using mono n h

end Family

private lemma descent {c : Blend ℚ → ℝ} (D R : ℝ)
    (step : ∀ t (s : I), iInf c ≤ (1 - (s:ℝ)) * c t + s * R + (s:ℝ)^2 * D)
    {r : ℝ} (hr : R < r) :
    ∃ t, c t < r := by
  have := Nonempty.intro (Blend.leaf (0 : ℚ))
  obtain ⟨s,hs,hs'⟩ := exists_between
    (show 0 < min 1 ((r - R) / (|D| + 1)) by
      exact lt_min zero_lt_one (div_pos (by linarith) (by positivity)))
  obtain ⟨s1,h⟩ := lt_min_iff.mp hs'
  rw [lt_div_iff₀ (by positivity)] at h
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf c) (sq_pos_of_pos hs))
  have h' := step t ⟨s,hs.le,s1.le⟩
  change _ ≤ (1 - s) * _ + s * _ + s^2 * _ at h'
  refine ⟨t, lt_of_mul_lt_mul_left ?_ hs.le⟩
  linarith only [ht, h', mul_lt_mul_of_pos_left h hs,
    mul_le_mul_of_nonneg_left (le_abs_self D) (sq_nonneg s)]

private lemma cap {g : ℚ → ℝ} (hg : ∀ q, g q ≤ 1) (t : Blend ℚ) : t.avg g ≤ 1 := by
  induction t with
  | leaf => exact hg _
  | fork l r s hl hr =>
    rw [Blend.avg]
    nlinarith [s.2.1, s.2.2]

def loss (S : Finset (Family X)) (g : ℚ → ℝ) (k : ℝ) (t : Blend ℚ) :=
  (∑ a ∈ S, a.error u t) + k * (1 - t.avg g)

variable {u} {g : ℚ → ℝ}

private lemma small_loss (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g)
    (S : Finset (Family X)) {k : ℝ} (hk : 0 < k) :
    ∃ t, loss u S g k t < k/10 := by
  let c := loss u S g k
  let D := ∑ a ∈ S, a.energy u (a.center u)
  have bd : BddBelow (Set.range c) := by
    use 0
    rintro _ ⟨t,rfl⟩
    exact add_nonneg (Finset.sum_nonneg (fun a _ => sq_nonneg _))
      (mul_nonneg hk.le (sub_nonneg.mpr (cap hg t)))
  refine descent (c := c) D (k * (2/21)) (fun t s => ?_) (by linarith)
  choose L Lt Lb using (fun a : Family X => a.step u t s)
  let B := k * ((1 - (s:ℝ)) * (1 - t.avg g) + s * (2/21))
  have tend : Tendsto (fun n => (∑ a ∈ S, L a n) + B) (u : Filter ℕ)
      (𝓝 ((1 - (s:ℝ)) * c t + s * (k * (2/21)) + (s:ℝ)^2 * D)) := by
    convert (tendsto_finsetSum S (fun a _ => Lt a)).add_const B using 2
    simp only [B, c, loss, D, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ge_of_tendsto tend ?_
  filter_upwards [high] with n hn
  refine (lower (fun q => ciInf_le bd (t.fork (.leaf q) s)) n).trans ?_
  have e : (fun q => c (t.fork (.leaf q) s)) =
      (∑ a ∈ S, fun q => a.error u (t.fork (.leaf q) s)) +
        k • ((fun _ => 1 - (1 - (s:ℝ)) * t.avg g) - (s:ℝ) • g) := by
    ext q
    simp only [c, loss, Blend.avg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, map_add, map_sum, map_smul, map_sub, map_smul, const]
  refine add_le_add (Finset.sum_le_sum (fun a _ => Lb a n))
    (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hn s.2.1]

private lemma finite_approx (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g)
    (S : Finset (Family X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Blend ℚ, 9/10 ≤ t.avg g ∧ ∀ a ∈ S, dist (t.eval a.f) (a.center u) < ε := by
  have h := sq_pos_of_pos hε
  obtain ⟨t,ht⟩ := small_loss hg high S h
  unfold loss at ht
  have nn (a : Family X) : 0 ≤ a.error u t := sq_nonneg _
  refine ⟨t, le_of_mul_le_mul_right ?_ h, fun a ha => ?_⟩
  · linarith [Finset.sum_nonneg (s := S) (fun a _ => nn a)]
  · rw [dist_comm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    change a.error u t < _
    linarith [Finset.single_le_sum (fun a _ => nn a) ha,
      mul_nonneg h.le (sub_nonneg.mpr (cap hg t))]

theorem blend_filter (X : Type*) [Cat X] (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g) :
    ∃ F : Filter (Blend ℚ), F.NeBot ∧ (∀ᶠ t in F, 9/10 ≤ t.avg g) ∧
      ∀ a : Family X, Tendsto (fun t => t.eval a.f) F (𝓝 (a.center u)) := by
  classical
  have := Nonempty.intro (Blend.leaf (0 : ℚ))
  choose! b hb hb' using
    (fun i : Finset (Family X) × ℝ => finite_approx hg high i.1 (ε := i.2))
  let F := (atTop : Filter (Finset (Family X))) ×ˢ (𝓝[>] (0 : ℝ))
  have pos : ∀ᶠ i in F, 0 < i.2 := tendsto_snd.eventually self_mem_nhdsWithin
  refine ⟨F.map b, inferInstance, eventually_map.mpr (pos.mono hb), fun a => ?_⟩
  refine Metric.tendsto_nhds.mpr (fun ε hε => eventually_map.mpr ?_)
  filter_upwards [pos, tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)),
    tendsto_fst.eventually (eventually_ge_atTop {a})] with i hi hi' ha
  exact (hb' i hi a (ha (Finset.mem_singleton_self a))).trans hi'

end Tensor.Grids
end Conjectures.Bsd.ShaAvImpossibleV1

/- Compatible -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

namespace Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
open Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Pre
variable {s : Site w B} (P : Pre s)

structure Compatible (p : (V → s.X) → s.X) : Prop extends PriceLaw w s.meter p where
  on_block {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → P.block.On A (p x)
  add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    p (fun v => cadd (x v) (y v)) = cadd (p x) (p y)

lemma compatible_leaf (q : ℚ) : P.Compatible (fun x => Site.leaf s x q) := by
  have h := scale_pos q
  have i := inv_pos.mpr h
  unfold Site.leaf
  refine { zero := ?_, lip := ?_, mono := ?_, cash := ?_, trace := ?_,
           act := ?_, diag := ?_, on_block := ?_, add := ?_ }
  · simp [← Pi.zero_def, s.law.zero, dil_zero]
  · intro x y
    rw [dist_dil i.le]
    refine (mul_le_mul_of_nonneg_left (s.law.lip _ _) i.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by rw [dist_dil h.le]; apply le_of_eq; field_simp
  · exact fun _ _ xy => dil_mono _ (s.law.mono (fun v => dil_mono _ (xy v)))
  · intro x r
    simp only [dil_shift h.le]
    rw [s.law.cash, dil_shift i.le, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by field_simp
  · intro x
    rw [len_dil i.le, s.law.trace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [len_dil h.le]; field_simp
  · intro x g
    simp only [Meter.act, ← gateAct_dil]
    rw [s.law.act, gateAct_dil]
  · intro z
    obtain ⟨y,_,ey⟩ := (s.meter.ch_eval z.on_univ).dil (scale q)
    dsimp only
    rw [← ey, s.law.diag, ey, inv_dil_dil h]
  · intro A x hx
    exact (P.price_on (fun v => (hx v).dil _)).dil _
  · intro A D dis x y hx hy
    simp only [dil_cadd]
    rw [P.price_add dis (fun v => (hx v).dil _) (fun v => (hy v).dil _), dil_cadd]

variable {P} {p : (V → s.X) → s.X}

lemma Compatible.chord (hp : P.Compatible p)
    {q} (hq : P.Compatible q) (t : unitInterval) :
    P.Compatible (fun x => chord (p x) (q x) t) where
  zero := by rw [hp.zero, hq.zero, chord_same]
  lip x y := by
    refine (dist_chord_le ..).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hp.lip x y) (sub_nonneg.mpr t.2.2),
      mul_le_mul_of_nonneg_left (hq.lip x y) t.2.1]
  mono _ _ h := chord_mono (hp.mono h) (hq.mono h) _
  cash x r := by rw [hp.cash, hq.cash, shift_chord]
  trace x := by rw [len_chord, hp.trace, hq.trace]; ring
  act x g := by rw [hp.act, hq.act]; exact (gateAct_chord ..).symm
  diag z := by rw [hp.diag, hq.diag, chord_same]
  on_block h := (hp.on_block h).chord (hq.on_block h) t
  add h _ _ hx hy := by
    rw [hp.add h hx hy, hq.add h hx hy]
    exact P.block.chord_add h (hp.on_block hx) (hp.on_block hy) (hq.on_block hx) (hq.on_block hy) t

lemma compatible_blend (P : Pre s) (t : Blend ℚ) :
    P.Compatible (fun x => t.eval (Site.leaf s x)) := by
  induction t with
  | leaf q => exact P.compatible_leaf q
  | fork _ _ t hl hr => exact hl.chord hr t

lemma compatible_limit {ι : Type*} {f : Filter ι} [f.NeBot]
    {q : ι → (V → s.X) → s.X} (hq : ∀ i, P.Compatible (q i))
    (lim : ∀ x, Tendsto (q · x) f (𝓝 (p x))) :
    P.Compatible p where
  zero := tendsto_nhds_unique_of_eventuallyEq (lim 0) tendsto_const_nhds
    (.of_forall fun i => (hq i).zero)
  lip x y := le_of_tendsto' ((lim x).dist (lim y)) (fun i => (hq i).lip x y)
  mono _ _ h := le_of_tendsto_of_tendsto' (lim _) (lim _) (fun i => (hq i).mono h)
  cash x r := tendsto_nhds_unique_of_eventuallyEq (lim _) (tendsto_shift (lim x) tendsto_const_nhds)
    (.of_forall fun i => (hq i).cash x r)
  trace x := tendsto_nhds_unique_of_eventuallyEq (tendsto_len (lim x)) tendsto_const_nhds
    (.of_forall fun i => (hq i).trace x)
  act x g := tendsto_nhds_unique_of_eventuallyEq (lim _)
    (((isometry_gateAct _ g).continuous.tendsto _).comp (lim x)) (.of_forall fun i => (hq i).act x g)
  diag z := tendsto_nhds_unique_of_eventuallyEq (lim _) tendsto_const_nhds
    (.of_forall fun i => (hq i).diag z)
  on_block h := (P.block.on_closed _).mem_of_tendsto (lim _) (.of_forall fun i => (hq i).on_block h)
  add h x y hx hy := tendsto_nhds_unique_of_eventuallyEq (lim _) (tendsto_cadd (lim x) (lim y))
    (.of_forall fun i => (hq i).add h hx hy)

end Pre
end Tensor
end Conjectures.Bsd.ShaAvImpossibleV1

/- Homogenize -/
namespace Conjectures.Bsd.ShaAvImpossibleV1

namespace Tensor
open Conjectures.Bsd.ShaAvImpossibleV1.Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Pre

open Grids

variable {s : Site w B} (P : Pre s)

def family (P : Pre s) (x : V → s.X) : Family s.X where
  f := Site.leaf s x
  bdd := by
    refine ⟨∑ v, w v * dist (x v) 0, fun q => ?_⟩
    have h := (P.compatible_leaf q).lip x 0
    rw [(P.compatible_leaf q).zero] at h
    exact h

variable (u : Ultrafilter ℕ)

def mean (x : V → s.X) : s.X := (P.family x).center u

lemma compatible : P.Compatible (P.mean u) := by
  obtain ⟨F,_,_,h⟩ := blend_filter s.X (u := u) (g := fun _ => 1)
    (fun _ => le_rfl) (.of_forall fun n => by rw [Grids.const]; norm_num)
  exact compatible_limit P.compatible_blend (fun x => h (P.family x))

variable {u}

private lemma scaled (hu : (u : Filter ℕ) ≤ atTop) (p : ℚ) (x : V → s.X) :
    P.mean u (fun v => dil (scale p) (x v)) = dil (scale p) (P.mean u x) := by
  let a := P.family x
  let b : Family s.X := ⟨fun q => a.f (q + p), by
    obtain ⟨R,hR⟩ := a.bdd; exact ⟨R, fun _ => hR _⟩⟩
  let c := P.family (fun v => dil (scale p) (x v))
  change c.center u = dil (scale p) (a.center u)
  rw [Family.reindex (b := b) (a := a) hu p (fun _ => rfl)]
  obtain ⟨F,hF,_,h⟩ := blend_filter s.X (u := u) (g := fun _ => 1)
    (fun _ => le_rfl) (.of_forall fun n => by rw [Grids.const]; norm_num)
  refine tendsto_nhds_unique_of_eventuallyEq (h c)
    (tendsto_dil tendsto_const_nhds (h b)) (.of_forall fun t => ?_)
  induction t with
  | fork _ _ _ hl hr => simp only [Blend.eval, hl, hr, dil_chord]
  | leaf q =>
      change Site.leaf s _ q = dil (scale p) (Site.leaf s x (q + p))
      have hp := scale_pos p
      have hq := scale_pos q
      simp only [Site.leaf, dil_dil hq.le hp.le,
        dil_dil hp.le (inv_nonneg.mpr (scale_pos _).le)]
      rw [scale_add, show scale p * (scale q * scale p)⁻¹ = (scale q)⁻¹ by field_simp]

lemma dilate (hu : (u : Filter ℕ) ≤ atTop) (x : V → s.X) (r : ℝ) :
    P.mean u (fun v => dil r (x v)) = dil r (P.mean u x) := by
  rcases le_or_gt r 0 with hr|hr
  · simp only [dil_nonpos hr]
    exact (P.compatible u).zero
  rw [← Real.exp_log hr]
  generalize Real.log r = z
  refine Rat.denseRange_cast.induction_on z ?_ (fun q => P.scaled hu q x)
  have := (P.compatible u).cont
  exact isClosed_eq (this.comp (continuous_pi fun v => continuous_dil_comp Real.continuous_exp continuous_const))
    (continuous_dil_comp Real.continuous_exp continuous_const)

def model (hu : (u : Filter ℕ) ≤ atTop) : TensorModel s where
  block := P.block
  phi := P.mean u
  law := (P.compatible u).toPriceLaw
  dilate := P.dilate hu
  ch_on := P.ch_on
  price_on := P.price_on
  phi_on := (P.compatible u).on_block
  price_add := P.price_add
  phi_add := (P.compatible u).add
  tensor := P.tensor

lemma approx (hu : (u : Filter ℕ) ≤ atTop)
    (bill : ℚ → (B → ℝ) → ℝ) (fee : ∀ q, IsFee (bill q))
    (low : ∀ᶠ n in (u : Filter ℕ), avg n (bill · s.budget) ≤ 2) :
    TensorModel.Approx (P.model hu) bill := by
  let g (q : ℚ) := if bill q s.budget ≤ 21 then (1 : ℝ) else 0
  have hg (q) : g q ≤ 1 := by unfold g; split <;> norm_num
  have high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g := by
    filter_upwards [low] with n hn
    have pt : (fun _ => (21 : ℝ)) ≤ (21 : ℝ) • g + (bill · s.budget) := by
      intro q
      change 21 ≤ 21 * g q + bill q s.budget
      unfold g
      split <;> linarith [(fee q).nonneg s.budget_nonneg]
    have h := Grids.mono n pt
    rw [Grids.const, map_add, map_smul, smul_eq_mul] at h
    linarith
  obtain ⟨F,hF,hg',lim⟩ := blend_filter s.X hg high
  intro x ε hε
  obtain ⟨t,ht,ht'⟩ := ((Metric.tendsto_nhds.mp (lim (P.family x)) ε hε).and hg').exists
  exact ⟨t,ht.le,ht'⟩

end Pre

theorem Selection.tensorize {M : Type*} {s : M → Site w B} (select : Selection s)
    (bill : ℚ → (B → ℝ) → ℝ)
    (fee : ∀ q, IsFee (bill q))
    (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), TensorModel.Approx T bill := by
  obtain ⟨i,hi⟩ := init
  let g (n : ℕ) (b : B → ℝ) := Grids.avg n (bill · b)
  obtain ⟨m,⟨P⟩,hm⟩ := select g (Grids.fee fee) ⟨i, Grids.upper hi⟩
  let f := atTop ⊓ 𝓟 {n | g n (s m).budget ≤ 2}
  have : f.NeBot := frequently_iff_neBot.mp hm
  have h := Ultrafilter.of_le f
  exact ⟨m, _, P.approx (h.trans inf_le_left) bill fee
    (le_principal_iff.mp (h.trans inf_le_right))⟩

end Tensor
end Conjectures.Bsd.ShaAvImpossibleV1

end

theorem Conjectures.Bsd.ShaAvImpossibleV2Tensorization : (Conjectures.Bsd.ShaAvImpossibleV2.BlockTensorizationV2) := by
  unfold Conjectures.Bsd.ShaAvImpossibleV2.BlockTensorizationV2
  constructor
  intro _ V B _ w M s space bill fee init
  exact Conjectures.Bsd.ShaAvImpossibleV1.Tensor.Selection.tensorize
    (Conjectures.Bsd.ShaAvImpossibleV1.Tensor.select space) bill fee init

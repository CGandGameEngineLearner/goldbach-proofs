import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/BSD/RADCOM/Cat/{Back/Mirror,Back/Kit,Length/Build,
Length/Product,Tensor/Basic,Tensor/RectTemplate,Tensor/Reg}.lean.
Ported to the Goldbach Sheet definitions. The image lifting argument uses
a difference map, and the tensor image of a copair is proved directly below.
-/
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.MegaC14C15.Sheet


/-! Consequences of core mirror laws. Used in both proof and applications of BackAPI. -/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Sheet.Mirror.Laws

variable {C : Sheet} {m : Mirror C} (L : m.Laws)
include L

theorem src_back (f) : (m.arr f).src = m.ob f.tgt := (L.arr_on f).src
theorem tgt_back (f) : (m.arr f).tgt = m.ob f.src := (L.arr_on f).tgt

theorem back_par (f g) : (m.arr f).Par (m.arr g) ↔ f.Par g := by
  simp only [Arr.par_iff, L.src_back, L.tgt_back, EmbeddingLike.apply_eq_iff_eq]
  exact and_comm

theorem perp_orth_eq {X V} (h : V ≤ (m.ob X).full) :
    m.perp X (m.orth X V) = V :=
  (L.perp_orth ..).trans (inf_of_le_left h)
theorem orth_perp_eq {X U} (h : U ≤ X.full) :
    m.orth X (m.perp X U) = U :=
  (L.orth_perp ..).trans (inf_of_le_left h)

theorem perp_inf_full (X U) : m.perp X (U ⊓ X.full) = m.perp X U := by
  rw [← L.orth_perp, L.perp_orth_eq (L.perp_le ..)]
theorem orth_inf_full (X V) :
    m.orth X (V ⊓ (m.ob X).full) = m.orth X V := by
  rw [← L.perp_orth, L.orth_perp_eq (L.orth_le ..)]

theorem perp_le_iff {X U V} : m.perp X U ≤ V ↔ m.orth X V ≤ U :=
  ⟨fun h => le_trans (L.orth_anti _ h) ((L.orth_perp ..).trans_le inf_le_left),
   fun h => le_trans (L.perp_anti _ h) ((L.perp_orth ..).trans_le inf_le_left)⟩

theorem le_perp_iff {X U V} (hu : U ≤ X.full) (hv : V ≤ (m.ob X).full) :
    V ≤ m.perp X U ↔ U ≤ m.orth X V :=
  ⟨fun h => (L.orth_perp_eq hu).symm.trans_le (L.orth_anti _ h),
   fun h => (L.perp_orth_eq hv).symm.trans_le (L.perp_anti _ h)⟩

theorem perp_le_perp_iff {X U U'} (hu : U' ≤ X.full) :
    m.perp X U ≤ m.perp X U' ↔ U' ≤ U := by rw [L.perp_le_iff, L.orth_perp_eq hu]
theorem orth_le_orth_iff {X V V'} (hv : V' ≤ (m.ob X).full) :
    m.orth X V ≤ m.orth X V' ↔ V' ≤ V := by rw [← L.perp_le_iff, L.perp_orth_eq hv]

theorem perp_inj {X U U'} (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    m.perp X U = m.perp X U' ↔ U = U' :=
  ⟨fun e => by rw [← L.orth_perp_eq hu, e, L.orth_perp_eq hu'], congrArg _⟩
theorem orth_inj {X V V'} (hv : V ≤ (m.ob X).full) (hv' : V' ≤ (m.ob X).full) :
    m.orth X V = m.orth X V' ↔ V = V' :=
  ⟨fun e => by rw [← L.perp_orth_eq hv, e, L.perp_orth_eq hv'], congrArg _⟩

theorem perp_full (X) : m.perp X X.full = ⊥ :=
  le_bot_iff.mp (L.perp_le_iff.mpr (L.orth_le ..))
theorem orth_full (X) : m.orth X (m.ob X).full = ⊥ :=
  le_bot_iff.mp (L.perp_le_iff.mp (L.perp_le ..))
theorem perp_bot (X) : m.perp X ⊥ = (m.ob X).full := by
  rw [← L.orth_full X, L.perp_orth_eq le_rfl]
theorem orth_bot (X) : m.orth X ⊥ = X.full := by
  rw [← L.perp_full X, L.orth_perp_eq le_rfl]

theorem perp_inf (X U U') :
    m.perp X (U ⊓ U') = m.perp X U ⊔ m.perp X U' := by
  refine eq_of_forall_ge_iff fun V => ?_
  rw [sup_le_iff, L.perp_le_iff, L.perp_le_iff, L.perp_le_iff, le_inf_iff]
theorem orth_inf (X V V') :
    m.orth X (V ⊓ V') = m.orth X V ⊔ m.orth X V' := by
  refine eq_of_forall_ge_iff fun U => ?_
  rw [sup_le_iff, ← L.perp_le_iff, ← L.perp_le_iff, ← L.perp_le_iff, le_inf_iff]

theorem perp_sup (X U U') :
    m.perp X (U ⊔ U') = m.perp X U ⊓ m.perp X U' := by
  refine (L.orth_inj (L.perp_le ..) (inf_le_of_left_le (L.perp_le ..))).mp ?_
  rw [L.orth_inf, L.orth_perp, L.orth_perp, L.orth_perp, Cut.sup_inf_full_distrib]
theorem orth_sup (X V V') :
    m.orth X (V ⊔ V') = m.orth X V ⊓ m.orth X V' := by
  refine (L.perp_inj (L.orth_le ..) (inf_le_of_left_le (L.orth_le ..))).mp ?_
  rw [L.perp_inf, L.perp_orth, L.perp_orth, L.perp_orth, Cut.sup_inf_full_distrib]

theorem perp_comap_all (f : C.Arr) (U) :
    m.perp f.src (f.comap U) = (m.arr f).map (m.perp f.tgt U) := by
  rw [← f.comap_inf_tgt, L.perp_comap f inf_le_right, L.perp_inf_full]
theorem orth_map (f : C.Arr) (V) :
    m.orth f.src ((m.arr f).map V) = f.comap (m.orth f.tgt V) := by
  refine (L.perp_inj (L.orth_le ..) (f.comap_le_full _)).mp ?_
  rw [L.perp_comap_all, L.perp_orth, L.perp_orth, ← L.tgt_back, ← L.src_back,
    Arr.map_inf_src, inf_of_le_left (Arr.map_le_full ..)]

theorem perp_map (f : C.Arr) (U) :
    m.perp f.tgt (f.map U) = (m.arr f).comap (m.perp f.src U) := by
  suffices e : ∀ V ≤ (m.ob f.tgt).full, V ≤ m.perp f.tgt (f.map U) ↔
      V ≤ (m.arr f).comap (m.perp f.src U) by
    exact le_antisymm ((e _ (L.perp_le ..)).mp le_rfl)
      ((e _ (by rw [← L.src_back]; exact Arr.comap_le_full ..)).mpr le_rfl)
  intro V hV
  rw [L.le_perp_iff (f.map_le_full _) hV, Arr.map_le_iff_inf_le_comap,
    ← (m.arr f).map_le_iff_le_comap (by rwa [L.src_back]),
    ← L.perp_inf_full f.src U, L.le_perp_iff inf_le_right, L.orth_map]
  rw [← L.tgt_back]; exact Arr.map_le_full ..

theorem orth_comap (f : C.Arr) (V) :
    m.orth f.tgt ((m.arr f).comap V) = f.map (m.orth f.src V) := by
  refine (L.perp_inj (L.orth_le ..) (f.map_le_full _)).mp ?_
  rw [L.perp_map, L.perp_orth, L.perp_orth, ← L.src_back, ← L.tgt_back,
    Arr.comap_inf_tgt, inf_of_le_left (Arr.comap_le_full ..)]

theorem perp_im (f : C.Arr) : m.perp f.tgt f.im = (m.arr f).ker := by
  rw [Arr.im, L.perp_map, L.perp_full]; rfl
theorem perp_ker (f : C.Arr) : m.perp f.src f.ker = (m.arr f).im := by
  rw [Arr.ker, L.perp_comap_all, L.perp_bot, ← L.src_back]; rfl
theorem orth_im (f : C.Arr) : m.orth f.src (m.arr f).im = f.ker := by
  rw [← L.perp_ker, L.orth_perp_eq f.ker_le_full]
theorem orth_ker (f : C.Arr) : m.orth f.tgt (m.arr f).ker = f.im := by
  rw [← L.perp_im, L.orth_perp_eq f.im_le_full]

theorem mono_back (f : C.Arr) : (m.arr f).Mono ↔ f.Epi := by
  rw [Arr.Mono, Arr.Epi, ← L.perp_im, ← L.perp_full f.tgt, L.perp_inj f.im_le_full le_rfl]
theorem epi_back (f : C.Arr) : (m.arr f).Epi ↔ f.Mono := by
  rw [Arr.Mono, Arr.Epi, ← L.perp_ker, L.tgt_back, ← L.perp_bot, L.perp_inj f.ker_le_full bot_le]

theorem exact_back (f g : C.Arr) : Exact (m.arr g) (m.arr f) ↔ Exact f g := by
  constructor
  · intro e
    have mid : f.tgt = g.src := m.ob.injective (by rw [← L.src_back, ← L.tgt_back, e.mid])
    exact ⟨mid, by rw [← L.orth_ker, mid, ← e.eq, L.orth_im]⟩
  · intro e
    exact ⟨by rw [L.src_back, L.tgt_back, e.mid],
      by rw [← L.perp_im, e.mid, e.eq, L.perp_ker]⟩

theorem back_zero_arr (X Y : C.Ob) :
    m.arr (X.zero Y) = (m.ob Y).zero (m.ob X) := by
  apply (Arr.eq_zero_iff_im (L.arr_on (X.zero Y))).mpr
  rw [ ← L.perp_ker]
  rw [Ob.ker_zero, Ob.src_zero, L.perp_full]

theorem back_comp (g f : C.Arr) : m.arr (Arr.comp g f) = Arr.comp (m.arr f) (m.arr g) := by
  by_cases e : g.src = f.tgt
  · exact L.arr_comp e.symm
  rw [Arr.comp_of_ne e, L.back_zero_arr, Arr.comp_of_ne, L.src_back, L.tgt_back]
  rw [L.src_back, L.tgt_back]
  exact m.ob.injective.ne (Ne.symm e)

end Conjectures.Bsd.MegaC14C15.Sheet.Mirror.Laws
end


/-! # Building charges and lengths from the fibers -/


noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}

namespace Cut
variable (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)

/-- Extending from fibers by sums. -/
def fiberSum (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, e X (U ⊓ X.full)

theorem fiberSum_bot : fiberSum e ⊥ = 0 := by simp [fiberSum, support_bot]

include hz

theorem fiberSum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) := by
  unfold fiberSum
  exact Finset.sum_subset h (fun X _ hx => by rw [not_mem_support.mp hx, hz])

theorem fiberSum_single (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (support_singleton h), Finset.sum_singleton, inf_of_le_left h]

theorem fiberSum_val (U V : C.Cut)
    (h : ∀ X, let A := U ⊓ X.full; let B := V ⊓ X.full
              e X (A ⊓ B) + e X (A ⊔ B) = e X A + e X B) :
    fiberSum e (U ⊓ V) + fiberSum e (U ⊔ V) = fiberSum e U + fiberSum e V := by
  have expand {A : C.Cut} (ha : A ≤ U ⊔ V) := fiberSum_subset e hz (support_mono ha)
  rw [expand (inf_le_left.trans le_sup_left), expand le_rfl, expand le_sup_left,
    expand le_sup_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sup_inf_full_distrib, inf_inf_distrib_right]
  exact h X

theorem fiberSum_mono (h : U ≤ V)
    (he : ∀ X, e X (U ⊓ X.full) ≤ e X (V ⊓ X.full)) :
    fiberSum e U ≤ fiberSum e V := by
  rw [fiberSum_subset e hz (support_mono h), fiberSum]
  exact Finset.sum_le_sum (fun _ _ => he _)

end Cut

namespace Charge
open Cut

section
variable (e : C.Ob → C.Cut → ℝ)
  (hv : ∀ X U V, U ≤ X.full → V ≤ X.full →
    e X (U ⊓ V) + e X (U ⊔ V) = e X U + e X V)
  (hm : ∀ (f : C.Arr) U, U ≤ f.src.full →
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)

include hm in
theorem zero_of_map (X : C.Ob) : e X ⊥ = 0 := by
  simpa [Ob.tgt_id, Ob.src_id, Arr.map_bot] using hm X.id ⊥ bot_le

/-- Build a charge from evaluations on cuts on objects satisfying valuation
and rank-nullity. -/
def ofFiber : C.Charge where
  eval := fiberSum e
  zero := fiberSum_bot _
  val U V := fiberSum_val e (zero_of_map e hm) U V fun X =>
    hv X _ _ inf_le_right inf_le_right
  map f U h := by
    have hz := zero_of_map e hm
    rw [fiberSum_single e hz (f.map_le_full U),
      fiberSum_single e hz (inf_le_left.trans h), fiberSum_single e hz h, hm f U h]

variable {e hv hm}

theorem ofFiber_eval (hu : U ≤ X.full) : ofFiber e hv hm U = e X U :=
  fiberSum_single e (zero_of_map e hm) hu

theorem ofFiber_obj (X : C.Ob) : (ofFiber e hv hm).obj X = e X X.full :=
  ofFiber_eval le_rfl

end

variable (q : C.Charge)

theorem finset_sup_fiber (s : Finset C.Ob) (A : C.Ob → C.Cut)
    (h : ∀ X, A X ≤ X.full) :
    q (s.sup A) = ∑ X ∈ s, q (A X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q.zero]
  | insert X s hx ih =>
    have hd : Disjoint (A X) (s.sup A) := by
      refine Disjoint.mono_left (h X) (Disjoint.symm ?_)
      rw [disjoint_iff, finset_sup_inf_full_distrib]
      refine bot_unique (Finset.sup_le fun Y hy => ?_)
      exact (inf_full_ne (h Y) (ne_of_mem_of_not_mem hy hx)).le
    rw [Finset.sup_insert, q.sup hd, ih, Finset.sum_insert hx]

theorem eq_sum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    q U = ∑ X ∈ s, q (U ⊓ X.full) :=
  (congrArg q (sup_inf_full_of_subset h)).symm.trans
    (q.finset_sup_fiber _ _ fun _ => inf_le_right)

theorem eq_sum (U : C.Cut) : q U = ∑ X ∈ U.support, q (U ⊓ X.full) :=
  q.eq_sum_subset (Finset.Subset.refl _)

theorem mono_of_fiber
    (h : ∀ (X : C.Ob) U V, U ≤ V → V ≤ X.full → q U ≤ q V) : Monotone q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv), q.eq_sum V]
  exact Finset.sum_le_sum (fun _ _ => h _ _ _ (inf_le_inf_right _ huv) inf_le_right)

theorem strict_of_fiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → q U < q V) : StrictMono q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv.le), q.eq_sum V]
  have hl (X : C.Ob) : U ⊓ X.full ≤ V ⊓ X.full := inf_le_inf_right _ huv.le
  apply Finset.sum_lt_sum
  · intro X _
    rcases (hl X).eq_or_lt with e | e
    · exact (congrArg q e).le
    · exact (h X _ _ e inf_le_right).le
  · obtain ⟨X, hx⟩ := not_forall.mp (mt eq_of_inf_full_eq huv.ne)
    have lt := lt_of_le_of_ne (hl X) hx
    exact ⟨X, mem_support.mpr ((bot_le.trans_lt lt).ne'), h X _ _ lt inf_le_right⟩

/-- Turn a monotone charge into a length. -/
abbrev toLength (h : Monotone q) : C.Length := ⟨q, h⟩

end Charge

variable [C.Length]

theorem Ranked.ofFiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → len U < len V) : C.Ranked :=
  ⟨(Length.charge C).strict_of_fiber h⟩

theorem Cut.len_eq_sum (U : C.Cut) :
    len U = ∑ X ∈ U.support, len (U ⊓ X.full) :=
  (Length.charge C).eq_sum U

open Topology
theorem Complete.ofFiber [C.Ranked]
    (h : ∀ X : C.Ob, IsComplete (Iic X.full)) : C.Complete := by
  constructor
  intro U
  rw [completeSpace_coe_iff_isComplete]
  intro f hf hfU
  have := hf.1
  have per (X : C.Ob) : ∃ V, Tendsto (· ⊓ X.full) f (𝓝 V) := by
    have unif : UniformContinuous (· ⊓ X.full) :=
      (show LipschitzWith 1 (· ⊓ X.full) from .of_dist_le_mul
        (fun A B => by simpa [Cut.dist_eq] using d1_inf_right_le A B X.full)).uniformContinuous
    obtain ⟨V, -, hV⟩ := h X _ (hf.map unif)
      (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun A _ =>
        show A ⊓ X.full ≤ X.full from inf_le_right)))
    exact ⟨V, hV⟩
  choose V hV using per
  have hlim (s : Finset C.Ob) :
      Tendsto (fun A => s.sup (fun X => A ⊓ X.full)) f (𝓝 (s.sup V)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using tendsto_const_nhds
    | insert X s _ ih =>
      simp only [Finset.sup_insert]
      exact (hV X).sup_nhds ih
  have hu : ∀ᶠ A in f, A ≤ U := le_principal_iff.mp hfU
  have ht : Tendsto id f (𝓝 (U.support.sup V)) :=
    (hlim U.support).congr' (hu.mono fun _ ha =>
      Cut.sup_inf_full_of_subset (Cut.support_mono ha))
  exact ⟨_, le_of_tendsto ht hu, tendsto_id'.mp ht⟩

end Conjectures.Bsd.SeedC03.Sheet
end


namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Tensor] {f g h k : C.Arr} {X Y Z : C.Ob}

theorem Ob.id_one : (1 : C.Ob).id = 1 := Tensor.id_one
theorem Ob.id_mul (X Y : C.Ob) : (X*Y).id = X.id * Y.id := Tensor.id_mul ..

namespace Arr
theorem src_mul (f g : C.Arr) : (f*g).src = f.src * g.src := Tensor.src_mul ..
theorem tgt_mul (f g : C.Arr) : (f*g).tgt = f.tgt * g.tgt := Tensor.tgt_mul ..
theorem Par.mul (hf : f.Par h) (hg : g.Par k) : (f*g).Par (h*k) :=
  par_iff.mpr ⟨by rw [src_mul, src_mul, hf.src, hg.src],
    by rw [tgt_mul, tgt_mul, hf.tgt, hg.tgt]⟩

theorem comp_mul_comp (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    (f.comp g) * (h.comp k) = (f * h).comp (g * k) :=
  Tensor.comp_mul_comp e e'

theorem comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    (f.comp g) * X.id = (f * X.id).comp (g * X.id) := by
  rw [← comp_mul_comp e rfl, comp_id (src_id X)]

theorem id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * (f.comp g) = (X.id * f).comp (X.id * g) := by
  rw [← comp_mul_comp rfl e, comp_id (src_id X)]

theorem mul_eq_comp (f g : C.Arr) :
    f * g = (f * g.tgt.id).comp (f.src.id * g) := by
  rw [← comp_mul_comp rfl rfl, comp_id rfl, id_comp rfl]

end Arr

namespace Ob
theorem swap_on (X Y : C.Ob) : (X.swap Y).On (X*Y) (Y*X) := Tensor.braid_on ..
theorem src_swap (X Y : C.Ob) : (X.swap Y).src = X*Y := (swap_on ..).src
theorem tgt_swap (X Y : C.Ob) : (X.swap Y).tgt = Y*X := (swap_on ..).tgt
theorem swap_swap (X Y : C.Ob) : (X.swap Y).comp (Y.swap X) = (Y*X).id :=
  Tensor.braid_braid ..
theorem mono_swap (X Y : C.Ob) : (X.swap Y).Mono :=
  mono_of_left_inv (g := Y.swap X) (by rw [swap_swap, src_swap])
theorem epi_swap (X Y : C.Ob) : (X.swap Y).Epi :=
  epi_of_right_inv (g := Y.swap X) (by rw [swap_swap, tgt_swap])
theorem swap_nat (f g : C.Arr) :
    (f.tgt.swap g.tgt).comp (f * g) = (g * f).comp (f.src.swap g.src) :=
  Tensor.braid_nat ..
theorem swap_mul_left (X Y Z : C.Ob) :
    (X*Y).swap Z = (X.swap Z * Y.id).comp (X.id * Y.swap Z) :=
  Tensor.braid_mul ..
theorem swap_mul_right (X Y Z : C.Ob) :
    X.swap (Y*Z) = (Y.id * X.swap Z).comp (X.swap Y * Z.id) := by
  apply (epi_swap (Y*Z) X).cancel
  · simp only [tgt_swap, src_swap]
  · simp only [tgt_swap, src_comp, src_mul, src_swap, src_id, mul_assoc]
  rw [swap_swap, swap_mul_left, comp_assoc,
      ← comp_assoc (X.swap Y * Z.id), ← comp_mul_id, swap_swap, ← id_mul,
      id_comp, ← id_mul_comp, swap_swap, ← id_mul, mul_assoc]
  all_goals simp only [tgt_swap, src_swap, src_id, tgt_id, tgt_mul, src_mul,
    tgt_comp, src_comp, mul_assoc]

theorem swap_one_left (X : C.Ob) :
    (1 : C.Ob).swap X = X.id := by
  apply (epi_swap 1 X).cancel
  · rw [tgt_swap, src_swap, mul_one, one_mul]
  · rw [tgt_swap, src_id, mul_one]
  rw [id_comp (by rw [tgt_swap, mul_one])]
  simpa only [one_mul,id_one,mul_one] using (swap_mul_left 1 1 X).symm

theorem swap_one_right (X : C.Ob) : X.swap 1 = X.id := by
  simpa only [swap_one_left, id_comp (show (X.swap 1).tgt = X by rw [tgt_swap,one_mul]),
    mul_one] using swap_swap (1 : C.Ob) X

end Ob
end Conjectures.Bsd.SeedC03.Sheet


/-!
# Local builder for tensor rectangles

`t : C.RectTemplate`: supply a product on cuts bounded in each host, with
typed laws. We extend bilinearly for arbitrary cuts. `t.rectangle` is
the resulting `C.Rectangle`, with `t.mul_eq` for agreement on typed inputs.
-/


noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet

open Arr Ob
variable {C : Sheet} [C.Tensor]
theorem Arr.zero_mul_arr (X Y : C.Ob) (f : C.Arr) :
    X.zero Y * f = (X * f.src).zero (Y * f.tgt) := by
  have e := Tensor.add_mul (Par.refl (X.zero Y)) f
  rw [add_zero_arr] at e
  refine Arr.ext (by rw [src_mul, src_zero, src_zero]) (by rw [tgt_mul, tgt_zero, tgt_zero]) fun x => ?_
  have h := congr_apply e x
  rw [add_apply (Par.refl _)] at h
  rw [zero_apply]
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

structure RectTemplate (C : Sheet) [C.Tensor] where
  op : C.Ob → C.Ob → C.Cut → C.Cut → C.Cut
  unit {X : C.Ob} {U : C.Cut} : U ≤ X.full → op X 1 U (1 : C.Ob).full = U
  assoc {X Y Z : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ Y.full → W ≤ Z.full →
    op (X*Y) Z (op X Y U V) W = op X (Y*Z) U (op Y Z V W)
  full (X Y) : op X Y X.full Y.full = (X*Y).full
  sup {X Y : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ X.full → W ≤ Y.full →
    op X Y (U ⊔ V) W = op X Y U W ⊔ op X Y V W
  map {f g : C.Arr} {U V : C.Cut} :
    U ≤ f.src.full → V ≤ g.src.full →
    (f*g).map (op f.src g.src U V) = op f.tgt g.tgt (f.map U) (g.map V)
  swap {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → (X.swap Y).map (op X Y U V) = op Y X V U

namespace RectTemplate
open Ob Arr Cut

variable {C : Sheet} [C.Tensor]
  (t : C.RectTemplate)
  {X Y : C.Ob} {U V W : C.Cut}

theorem le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.op X Y U V ≤ (X*Y).full := by
  rw [← t.swap hv hu, ← tgt_swap Y X]
  exact map_le_full ..

theorem unit_left (hu : U ≤ X.full) : t.op 1 X (1 : C.Ob).full U = U := by
  rw [← t.swap hu le_rfl, t.unit hu, swap_one_right, map_id, inf_of_le_left hu]

theorem bot_left (X : C.Ob) (hv : V ≤ Y.full) : t.op X Y ⊥ V = ⊥ := by
  have h := t.map (f := X.zero X) (g := Y.id) bot_le hv
  rw [zero_mul_arr, map_zero_arr, map_zero_arr, map_id, inf_of_le_left hv] at h
  exact h.symm

theorem bot_right (hu : U ≤ X.full) (Y : C.Ob) : t.op X Y U ⊥ = ⊥ := by
  rw [← t.swap bot_le hu, t.bot_left _ hu, map_bot]

theorem sup_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    t.op X Y U (V ⊔ W) = t.op X Y U V ⊔ t.op X Y U W := by
  rw [← t.swap (sup_le hv hw) hu, t.sup hv hw hu, map_sup, t.swap hv hu, t.swap hw hu]

def product (U V : C.Cut) : C.Cut :=
  extend (fun X P => extend (fun Y Q => t.op X Y P Q) V) U

private theorem extend_bot_left (V : C.Cut) (X : C.Ob) :
    extend (fun Y Q => t.op X Y ⊥ Q) V = ⊥ := by
  apply bot_unique
  exact Finset.sup_le fun Y _ => (t.bot_left X (Y := Y) inf_le_right).le

theorem product_le :
    t.product U V ≤ W ↔
    ∀ X Y, t.op X Y (U ⊓ X.full) (V ⊓ Y.full) ≤ W := by
  rw [product, extend_le _ (t.extend_bot_left V)]
  apply forall_congr'
  intro X
  exact extend_le _ (t.bot_right inf_le_right)

theorem product_single (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.product U V = t.op X Y U V := by
  rw [product, extend_single _ (t.extend_bot_left V) X hu]
  exact extend_single _ (t.bot_right hu) Y hv

theorem bot_product (V : C.Cut) : t.product ⊥ V = ⊥ := extend_bot _

theorem product_bot (U : C.Cut) : t.product U ⊥ = ⊥ := by
  apply bot_unique
  rw [product_le]
  intro X Y
  rw [bot_inf_eq, t.bot_right inf_le_right]

theorem sup_product (U V W : C.Cut) :
    t.product (U ⊔ V) W = t.product U W ⊔ t.product V W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_sup (U V W : C.Cut) :
    t.product U (V ⊔ W) = t.product U V ⊔ t.product U W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup_right inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_assoc (U V W : C.Cut) :
    t.product (t.product U V) W = t.product U (t.product V W) := by
  induction U using induction_sup with
  | sup _ _ ih₁ ih₂ => rw [sup_product, sup_product, sup_product, ih₁, ih₂]
  | single X U hu =>
    induction V using induction_sup with
    | sup _ _ ih₁ ih₂ =>
      rw [product_sup, sup_product, sup_product, product_sup, ih₁, ih₂]
    | single Y V hv =>
      induction W using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, product_sup, product_sup, ih₁, ih₂]
      | single Z W hw =>
        rw [t.product_single hu hv, t.product_single hv hw,
            t.product_single (t.le_full hu hv) hw,
            t.product_single hu (t.le_full hv hw), t.assoc hu hv hw]

 def rectangle : C.Rectangle where
  cutMonoid := {
    mul := t.product
    one := (1 : C.Ob).full
    mul_assoc := t.product_assoc
    one_mul := by
      intro U
      change t.product (1 : C.Ob).full U = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single le_rfl hu, t.unit_left hu]
    mul_one := by
      intro U
      change t.product U (1 : C.Ob).full = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [sup_product, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single hu le_rfl, t.unit hu]
  }
  full_one := rfl
  full_mul X Y := by
    change _ = t.product X.full Y.full
    rw [t.product_single le_rfl le_rfl, t.full]
  bot_mul := t.bot_product
  mul_bot := t.product_bot
  sup_mul := t.sup_product
  mul_sup := t.product_sup
  map_mul {f g U V} hu hv := by
    change (f*g).map (t.product U V) = t.product (f.map U) (g.map V)
    rw [t.product_single hu hv, t.product_single (map_le_full ..) (map_le_full ..), t.map hu hv]
  map_swap {X Y U V} hu hv := by
    change (X.swap Y).map (t.product U V) = t.product V U
    rw [t.product_single hu hv, t.product_single hv hu, t.swap hu hv]

theorem mul_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    letI := t.rectangle
    U * V = t.op X Y U V :=
  t.product_single hu hv

end RectTemplate
end Conjectures.Bsd.SeedC03.Sheet
end


namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

/-- Realise the graph of the lift as the kernel of the difference of
    the two maps on the biproduct. -/
theorem Arr.Mono.exists_epi_over {C : Sheet} {f i : C.Arr} (hi : i.Mono)
    (ht : f.tgt = i.tgt) (he : f.im = i.im) :
    ∃ u : C.Arr, u.tgt = i.src ∧ u.Epi ∧ i.comp u = f := by
  have h (x : C.El) : ∃ y ∈ i.src.full, i.run y = f.run x := by
    apply mem_im.mp
    rw [← he]
    exact mem_im.mpr ⟨_, f.src.id_mem x, apply_id rfl x⟩
  choose val hv hh using h
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := hi.inj (hv _) (Cut.zero_mem _) (by rw [hh, map_zero, map_zero])
    map_add' := fun x y => hi.inj (hv _) (Cut.add_mem _ (hv x) (hv y))
      (by rw [hh, map_add, map_add, hh, hh])
  }
  have good : g ∈ C.arrows f.src i.src := by
    refine C.graph_rule f.src i.src g ?_ hv ?_
    · intro x
      change val (f.src.id.run x) = val x
      exact hi.inj (hv _) (hv _) (by rw [hh, hh, apply_id rfl])
    let F := f.comp (f.src.fst i.src)
    let G := i.comp (f.src.snd i.src)
    have par : F.Par G := par_iff.mpr ⟨rfl,ht⟩
    have e : (C.fiber f.src).map (C.inl f.src i.src + (C.inr f.src i.src).comp g) =
        (F-G).ker.sg := by
      ext z
      change (∃ x ∈ f.src.full, f.src.zip i.src x (val x) = z) ↔ z ∈ (F-G).ker
      rw [mem_ker, sub_apply par, sub_eq_zero, src_sub]
      change _ ↔ z ∈ (f.src.plus i.src).full ∧
        f.run ((f.src.fst i.src).run z) = i.run ((f.src.snd i.src).run z)
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨zip_mem .., ?_⟩
        rw [fst_zip, snd_zip, id_apply hx, id_apply (hv _), hh]
      · rintro ⟨hz,hz'⟩
        refine ⟨(f.src.fst i.src).run z, fst_mem z, ?_⟩
        have hi' : val ((f.src.fst i.src).run z) = (f.src.snd i.src).run z :=
          hi.inj (hv _) (snd_mem z) (by rw [hh,hz'])
        rw [hi',unzip _ hz]
    rw [e]
    exact (F-G).ker.adm
  let u : C.Arr := ⟨f.src, i.src, g, good⟩
  have eq : i.comp u = f := Arr.ext rfl ht.symm (fun x => hh x)
  refine ⟨u, rfl, ?_, eq⟩
  change u.im = i.src.full
  apply (hi.map_inj (show u.im ≤ i.src.full from u.im_le_full) le_rfl).mp
  rw [← im_comp, eq, he]
  rfl

end Conjectures.Bsd.SeedC03.Sheet


namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} {f g h k : C.Arr} {X Y Z : C.Ob}

namespace Arr
theorem cpPar (e : f.tgt = g.tgt) :
    (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) := par_iff.mpr ⟨rfl,e⟩
theorem cpInl (e : f.tgt = g.tgt) : (f.copair g).comp (f.src.inl g.src) = f := by
  rw [copair, add_comp (cpPar e), comp_assoc, comp_assoc, fst_inl, snd_inl, comp_id rfl,
    comp_zero, add_zero_arr]
theorem cpInr (e : f.tgt = g.tgt) : (f.copair g).comp (f.src.inr g.src) = g := by
  rw [copair, add_comp (cpPar e), comp_assoc, comp_assoc, fst_inr, snd_inr, comp_id rfl,
    comp_zero]
  refine Arr.ext ?_ ?_ ?_
  · rfl
  · exact e
  intro x
  rw [add_apply (show (g.src.zero f.tgt).Par g from par_iff.mpr ⟨rfl,e⟩), zero_apply, zero_add]
theorem cpImage (e : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · exact (im_add_le ..).trans (sup_le_sup (im_comp_le_im ..) (im_comp_le_im ..))
  · exact (congrArg Arr.im (cpInl e)).symm.le.trans (im_comp_le_im ..)
  · exact (congrArg Arr.im (cpInr e)).symm.le.trans (im_comp_le_im ..)
variable [C.Tensor]
theorem cpMulImage (e : f.tgt = g.tgt) (k : C.Arr) :
    (f.copair g * k).im = (f*k).im ⊔ (g*k).im := by
  have lift (u v : C.Arr) (ev : v.tgt = u.src) :
      (u.comp v * k).im ≤ (u * k).im := by
    have h : u.comp v * k = (u*k).comp (v * k.src.id) := by
      rw [← comp_mul_comp ev rfl, comp_id rfl]
    rw [h]
    exact im_comp_le_im ..
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [copair, Tensor.add_mul (cpPar e)]
    exact (im_add_le ..).trans (sup_le_sup (lift f _ rfl) (lift g _ rfl))
  · simpa only [cpInl e] using lift (f.copair g) (f.src.inl g.src) rfl
  · simpa only [cpInr e] using lift (f.copair g) (f.src.inr g.src) rfl

theorem epiTensor [C.Biexact] (f g : C.Arr) (ef : f.Epi) (eg : g.Epi) :
    (f*g).Epi := by
  have right (u : C.Arr) (hu : u.Epi) (X : C.Ob) : (u * X.id).Epi := by
    have q : Exact u (u.tgt.zero u.tgt) :=
      ⟨rfl, by rw [ker_zero]; exact hu⟩
    have e := (Biexact.flat X q).eq
    rw [zero_mul_arr, ker_zero, src_id] at e
    rw [Epi, tgt_mul, tgt_id]
    exact e
  have left (u : C.Arr) (hu : u.Epi) (X : C.Ob) : (X.id * u).Epi := by
    have e := (epi_swap _ _).comp (right u hu X)
      (by rw [tgt_mul, tgt_id, src_swap] : (u*X.id).tgt = (u.tgt.swap X).src)
    change ((u.tgt.swap X.id.tgt).comp (u * X.id)).Epi at e
    rw [swap_nat] at e
    exact Epi.of_comp e
  rw [mul_eq_comp]
  exact (right f ef _).comp (left g eg _) (by rw [tgt_mul, src_mul, tgt_id, src_id])
end Arr
end Conjectures.Bsd.SeedC03.Sheet


noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Tensor] {f g h k : C.Arr} {X Y Z : C.Ob}
variable [C.Reg] [C.Biexact] {U V W : C.Cut}

namespace Reg

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.incl U * Y.incl V).im

theorem product_im (hf : f.tgt = X) (hg : g.tgt = Y) :
    product X Y f.im g.im = (f*g).im := by
  obtain ⟨u,t,a,c⟩ :=
    (mono_incl X f.im).exists_epi_over (f := f) (by rw [tgt_incl,hf])
      (im_incl (show f.im ≤ X.full by rw [← hf]; exact im_le_full _)).symm
  obtain ⟨v,s,b,d⟩ :=
    (mono_incl Y g.im).exists_epi_over (f := g) (by rw [tgt_incl,hg])
      (im_incl (show g.im ≤ Y.full by rw [← hg]; exact im_le_full _)).symm
  conv => rhs; rw [← c, ← d]
  rw [comp_mul_comp t s, (epiTensor _ _ a b).im_comp (by rw [src_mul,tgt_mul,t,s])]
  rfl

omit [C.Tensor] [C.Biexact] in
theorem represented (hu : U ≤ X.full) : ∃ f : C.Arr, f.tgt = X ∧ f.im = U :=
  ⟨_,tgt_incl X U,im_incl hu⟩

def template (C : Sheet) [C.Tensor] [C.Reg] [C.Biexact] : C.RectTemplate where
  op := product
  unit {X U} hu := by
    obtain ⟨f,tf,rfl⟩ := represented hu
    rw [← im_id, product_im tf (tgt_id 1), id_one, mul_one]
  assoc {X Y Z U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := represented hu
    obtain ⟨g,tg,rfl⟩ := represented hv
    obtain ⟨h,th,rfl⟩ := represented hw
    rw [product_im tf tg, product_im tg th,
      product_im (show (f*g).tgt = X*Y by rw [tgt_mul,tf,tg]) th,
      product_im tf (show (g*h).tgt = Y*Z by rw [tgt_mul,tg,th]), mul_assoc]
  full X Y := by
    rw [← im_id X, ← im_id Y, product_im (tgt_id X) (tgt_id Y), ← id_mul, im_id]
  sup {X Y U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := represented hu
    obtain ⟨g,tg,rfl⟩ := represented hv
    obtain ⟨h,th,rfl⟩ := represented hw
    have e := tf.trans tg.symm
    rw [← cpImage e, product_im (show (f.copair g).tgt = X from tf) th,
      product_im tf th, product_im tg th, cpMulImage e]
  map {f g U V} hu hv := by
    obtain ⟨u,tu,rfl⟩ := represented hu
    obtain ⟨v,tv,rfl⟩ := represented hv
    rw [product_im tu tv, ← im_comp, ← im_comp f, ← im_comp g,
      product_im (tgt_comp f u) (tgt_comp g v), comp_mul_comp tu tv]
  swap {X Y U V} hu hv := by
    obtain ⟨f,tf,rfl⟩ := represented hu
    obtain ⟨g,tg,rfl⟩ := represented hv
    subst X; subst Y
    rw [product_im rfl rfl, ← im_comp, swap_nat, product_im rfl rfl,
      (epi_swap ..).im_comp (by rw [tgt_swap, src_mul])]
end Reg

def regRectangle (C : Sheet) [C.Tensor] [C.Biexact] [C.Reg] : C.Rectangle :=
  (Reg.template C).rectangle

end Conjectures.Bsd.SeedC03.Sheet
end


/-! # Length on rectangles -/

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Cut Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {U V W : C.Cut} {X Y : C.Ob}

omit [C.Length] in
theorem Arr.im_mul (f g : C.Arr) : (f * g).im = f.im * g.im := by
  rw [Arr.im, Arr.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]
  rfl

theorem ProductLength.ofArr [C.Reg] (h1 : len (1 : C.Arr) = 1)
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.ProductLength where
  len_one := by
    rw [← Rectangle.full_one, Ob.len_full, ← Ob.len_id, Ob.id_one, h1]
  len_mul hu hv := by
    rw [← Ob.im_incl hu, ← Ob.im_incl hv, ← im_mul, len_im, h, len_im, len_im]

variable [C.ProductLength]

theorem Cut.len_one : len (1 : C.Cut) = 1 := ProductLength.len_one
theorem Cut.len_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (U * V) = len U * len V := ProductLength.len_mul hu hv

theorem Ob.rk_one : (1 : C.Ob).rk = 1 := by
  rw [← len_full, Rectangle.full_one, Cut.len_one]

theorem Ob.rk_mul (X Y : C.Ob) : (X * Y).rk = X.rk * Y.rk := by
  rw [← len_full, Rectangle.full_mul, Cut.len_mul le_rfl le_rfl, len_full, len_full]

theorem Arr.len_one : len (1 : C.Arr) = 1 := by
  rw [← Ob.id_one, Ob.len_id, Ob.rk_one]

theorem Arr.len_mul (f g : C.Arr) : len (f * g) = len f * len g := by
  rw [← len_im, im_mul, Cut.len_mul f.im_le_full g.im_le_full, len_im, len_im]

end Conjectures.Bsd.SeedC03.Sheet


namespace Conjectures.Bsd.MegaC14C15.Sheet
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Mirror
variable {C : Sheet} (m : Mirror C)

abbrev laws [Fact m.Laws] : m.Laws := Fact.out

section Ab
variable [C.Ab] [Fact m.Laws]

local instance abInst : m.cat.Ab where
  incl X V _ := m.arr <| (m.ob.symm X).proj (m.orth (m.ob.symm X) V)
  incl_tgt X V _ := by rw [m.laws.tgt_back, Ob.src_proj, Equiv.apply_symm_apply]
  incl_mono X V _ := (m.laws.mono_back _).mpr (Ob.epi_proj ..)
  incl_im X V h := by rw [← m.laws.perp_ker, Ob.src_proj, Ob.ker_proj (m.laws.orth_le ..),
    m.laws.perp_orth, Equiv.apply_symm_apply, inf_of_le_left h]
  proj X V _ := m.arr <| (m.ob.symm X).incl (m.orth (m.ob.symm X) V)
  proj_src X V _ := by rw [m.laws.src_back, Ob.tgt_incl, Equiv.apply_symm_apply]
  proj_epi X V _ := (m.laws.epi_back _).mpr (Ob.mono_incl ..)
  proj_ker X V h := by rw [← m.laws.perp_im, Ob.tgt_incl, Ob.im_incl (m.laws.orth_le ..),
    m.laws.perp_orth, Equiv.apply_symm_apply, inf_of_le_left h]

lemma arr_incl (X U) : m.arr (X.incl U) = (m.ob X).proj (m.perp X U) := by
  change _ = m.arr ((m.ob.symm (m.ob X)).incl (m.orth _ (_ ⊓ _)))
  rw [Equiv.symm_apply_apply, m.laws.orth_inf_full, m.laws.orth_perp, Ob.incl_inf]

lemma arr_proj (X U) : m.arr (X.proj U) = (m.ob X).incl (m.perp X U) := by
  change _ = m.arr ((m.ob.symm (m.ob X)).proj (m.orth _ (_ ⊓ _)))
  rw [Equiv.symm_apply_apply, m.laws.orth_inf_full, m.laws.orth_perp, Ob.proj_inf]

end Ab

section Tensor
variable [C.Tensor]

section Monoid
local instance obMonoid : Monoid m.cat.Ob := m.ob.symm.monoid
local instance arrMonoid : Monoid m.cat.Arr := m.arr.symm.monoid

lemma one_ob : 1 = m.ob 1 := rfl
lemma one_arr : 1 = m.arr 1 := rfl

lemma mul_ob (X Y) : m.ob X * m.ob Y = m.ob (X * Y) := by
  change m.ob (m.ob.symm _ * m.ob.symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
lemma mul_arr (f g) : m.arr f * m.arr g = m.arr (f * g) := by
  change m.arr (m.arr.symm _ * m.arr.symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def braid (X Y) := m.arr <| (m.ob.symm Y).swap (m.ob.symm X)
lemma braid_ob (X Y) : m.braid (m.ob X) (m.ob Y) = m.arr (Y.swap X) := by simp [braid]

variable [Fact m.Laws]

local instance tensorInst : m.cat.Tensor where
  braid := m.braid
  src_mul f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, m.laws.src_back, m.laws.src_back, m.laws.src_back, Tensor.tgt_mul, mul_ob]
  tgt_mul f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, m.laws.tgt_back, m.laws.tgt_back, m.laws.tgt_back, Tensor.src_mul, mul_ob]
  id_one := by rw [m.one_ob, ← m.laws.arr_id, Tensor.id_one, m.one_arr]
  id_mul X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [mul_ob, ← m.laws.arr_id, ← m.laws.arr_id, ← m.laws.arr_id, mul_arr, Tensor.id_mul]
  comp_mul_comp {f g h k} e e' := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    obtain ⟨h, rfl⟩ := m.arr.surjective h
    obtain ⟨k, rfl⟩ := m.arr.surjective k
    rw [m.laws.tgt_back, m.laws.src_back] at e e'
    rw [← m.laws.back_comp, ← m.laws.back_comp, mul_arr, mul_arr, mul_arr, ← m.laws.back_comp,
      Tensor.comp_mul_comp (m.ob.injective e.symm) (m.ob.injective e'.symm)]
  addMul {f g} p h := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    obtain ⟨h, rfl⟩ := m.arr.surjective h
    have pf := (m.laws.back_par ..).mp p
    rw [← m.laws.arr_add pf, mul_arr, mul_arr, mul_arr, Tensor.add_mul pf,
      m.laws.arr_add (pf.mul (.refl _))]
  braid_on X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [braid_ob, mul_ob, mul_ob]
    simpa only [Ob.tgt_swap, Ob.src_swap] using m.laws.arr_on (Y.swap X)
  braid_braid X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [braid_ob, braid_ob, ← m.laws.back_comp, Ob.swap_swap, m.laws.arr_id, mul_ob]
  braid_nat f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [m.laws.tgt_back, m.laws.tgt_back, m.laws.src_back, m.laws.src_back,
      braid_ob, braid_ob, mul_arr, mul_arr, ← m.laws.back_comp, ← m.laws.back_comp, Ob.swap_nat]
  braid_mul X Y Z := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    obtain ⟨Z, rfl⟩ := m.ob.surjective Z
    rw [mul_ob, braid_ob, braid_ob, braid_ob, ← m.laws.arr_id, ← m.laws.arr_id,
      mul_arr, mul_arr, ← m.laws.back_comp, Ob.swap_mul_right]

end Monoid
end Tensor


variable [Fact m.Laws]

local instance dualAb [C.Ab] : m.cat.Ab := m.abInst
local instance dualTensor [C.Tensor] : m.cat.Tensor := m.tensorInst

local instance biInst [C.Tensor] [C.Biexact] : m.cat.Biexact where
  flat X f g h := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [← m.laws.arr_id, mul_arr, mul_arr, m.laws.exact_back]
    exact Biexact.flat X ((m.laws.exact_back ..).mp h)

local instance rectInst [C.Tensor] [C.Ab] [C.Biexact] : m.cat.Rectangle :=
  regRectangle _

section Charge
variable (q : C.Charge)

def price (X V) :=
  q.obj (m.ob.symm X) - q (m.orth (m.ob.symm X) V)

def charge : m.cat.Charge :=
  Charge.ofFiber (m.price q)
    (by
      intro X U V _ _
      unfold price
      rw [m.laws.orth_inf, m.laws.orth_sup]
      linear_combination -q.val (m.orth (m.ob.symm X) U) (m.orth (m.ob.symm X) V))
    (by
      intro f U _
      obtain ⟨f, rfl⟩ := m.arr.surjective f
      unfold price
      rw [m.laws.src_back, m.laws.tgt_back, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        m.laws.orth_map, m.laws.orth_inf, m.laws.orth_ker,
        q.comap, sup_comm _ f.im]
      have e := q.arr_add_ker f
      rw [Charge.arr] at e
      linear_combination -q.val f.im (m.orth f.tgt U) - e)

lemma charge_eval {X V} (h : V ≤ (m.ob X).full) :
    m.charge q V = q.obj X - q (m.orth X V) := by
  rw [charge, Charge.ofFiber_eval h, price, Equiv.symm_apply_apply]

lemma charge_perp {X U} (h : U ≤ X.full) :
    m.charge q (m.perp X U) = q.obj X - q U := by
  rw [charge_eval _ _ (m.laws.perp_le ..), m.laws.orth_perp_eq h]

end Charge

section Length
variable [C.Length]

local instance lengthInst : m.cat.Length :=
  (m.charge (Length.charge C)).toLength (Charge.mono_of_fiber _ (by
    intro X U V h hV
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    rw [m.charge_eval _ (h.trans hV), m.charge_eval _ hV]
    exact sub_le_sub_left (Length.mono (m.laws.orth_anti _ h)) _))

lemma len_eval {X V} (h : V ≤ (m.ob X).full) :
    len V = X.rk - len (m.orth X V) := m.charge_eval (Length.charge C) h

lemma len_perp {X U} (h : U ≤ X.full) :
    len (m.perp X U) = X.rk - len U := m.charge_perp (Length.charge C) h

lemma len_arr (f : C.Arr) : len (m.arr f) = len f := by
  rw [← Arr.len_im, ← m.laws.perp_ker, len_perp _ f.ker_le_full, ← f.len_add_ker]
  abel

local instance rankedInst [C.Ranked] : m.cat.Ranked :=
  Ranked.ofFiber (by
    intro X U V h hV
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    rw [m.len_eval (h.le.trans hV), m.len_eval hV]
    exact sub_lt_sub_left (Ranked.strict <| lt_of_le_not_ge (m.laws.orth_anti _ h.le)
      (mt (m.laws.orth_le_orth_iff hV).mp h.not_ge)) _)

lemma dist_perp {X U U'} (h : U ≤ X.full) (h' : U' ≤ X.full) :
    dist (m.perp X U) (m.perp X U') = dist U U' := by
  simp only [Cut.dist_eq, d1, gap]
  rw [inf_comm (m.perp X U'), ← m.laws.perp_sup, inf_comm U' U, m.len_perp h,
    m.len_perp h', m.len_perp (sup_le h h')]
  linear_combination 2 * len_val U U'

local instance completeInst [C.Complete] : m.cat.Complete :=
  Complete.ofFiber (by
    intro X
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    let f (U : Set.Iic X.full) := m.perp X U
    have iso : Isometry f :=
      Isometry.of_dist_eq fun U U' ↦ m.dist_perp U.prop U'.prop
    have := Complete.complete X.full
    have r : Set.range f = Set.Iic (m.ob X).full :=
      Set.Subset.antisymm
        (Set.range_subset_iff.mpr fun _ => m.laws.perp_le ..)
        (fun V h => ⟨⟨_, m.laws.orth_le X V⟩, m.laws.perp_orth_eq h⟩)
    exact r ▸ iso.isUniformInducing.isComplete_range)

local instance prodInst [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.ProductLength] :
    m.cat.ProductLength := by
  refine ProductLength.ofArr ?_ ?_
  · rw [m.one_arr, m.len_arr, Arr.len_one]
  · intro f g
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, len_arr, len_arr, len_arr, Arr.len_mul]

end Length

def kit : BackKit C where
  toMirror := m
  ab := m.abInst
  tens := m.tensorInst
  rect := m.rectInst
  bi := m.biInst
  charge := m.charge
  length := m.lengthInst
  ranked := m.rankedInst
  complete := m.completeInst
  prod := m.prodInst

theorem kit_laws : m.kit.Laws where
  toLaws := m.laws
  arr_incl := m.arr_incl
  arr_proj := m.arr_proj
  ob_one := m.one_ob.symm
  ob_mul X Y := (m.mul_ob X Y).symm
  arr_mul f g := (m.mul_arr f g).symm
  arr_swap X Y := (m.braid_ob Y X).symm
  charge_perp := m.charge_perp
  len_perp := m.len_perp

end Mirror

end
end Conjectures.Bsd.MegaC14C15.Sheet

theorem Conjectures.Bsd.ClosureMegaBackApi : (
∀ [Conjectures.Bsd.MegaC14C15.Sheet.MirrorExists], Conjectures.Bsd.MegaC14C15.Sheet.BackAPI
) := by
  intro hm
  refine ⟨fun C => (BackKit.pick C).property ?_⟩
  obtain ⟨m,h⟩ := MirrorExists.mirror C
  let : Fact m.Laws := ⟨h⟩
  exact ⟨_, m.kit_laws⟩

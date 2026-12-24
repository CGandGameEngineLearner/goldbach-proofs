import Mathlib
import Conjectures.Bsd.ClosureExportShaPackE
import Conjectures.Bsd.ClosureShaThermalPacking.Localization

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Upstream sources under lean/OAI/NumberTheory/ShaFiniteness:
Activation/Replica.lean, Activation/Tally.lean.
SPDX-License-Identifier: Apache-2.0. See lean/LICENSE in the upstream repository.
This version reuses the merged tensorization results for disjoint copies
and works with the published marker and cost interfaces.
-/

noncomputable section

namespace Conjectures.Bsd.ShaPackE
open OAI.NumberTheory.ShaFiniteness Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.ShaPackA
open Conjectures.Bsd.ShaPackA.Ops

variable {V B : Type} [Fintype V] {w : V → ℝ} {s : Site w B}

namespace Ops.Site

variable {A I : Finset ℕ} {x : s.X}

namespace Marker

lemma ch (h : s.meter.Ch A x) : Marker s A x := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_, fun _ => ⟨z,hz,rfl⟩, s.law.diag z⟩

lemma len_zero (h : Marker s A x) : len x = 0 := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [s.law.trace]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨_,_,h⟩ := hy v
  rw [← h, Meter.len_eval, mul_zero]

lemma fixed (h : Marker s A x) {J : Set ℕ} {g : Gate} (hg : g.On J)
    (d : Disjoint J (A : Set ℕ)) :
    s.meter.act g x = x := by
  obtain ⟨y, hy, rfl⟩ := h
  rw [← s.law.act]
  exact congrArg _ (funext fun v => (hy v).fixed hg d)

lemma on (h : Marker s A x) (T : TensorModel s) :
    T.block.On A x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact T.price_on hy

lemma copy (h : Marker s A x) (e : ℕ ↪ ℕ) :
    ∃ g : Gate, g.On ((A : Set ℕ) ∪ e '' (A : Set ℕ)) ∧
      Marker s (A.map e) (s.meter.act g x) := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨g,hg,h⟩ := s.meter.realize_rename_id e A
  refine ⟨g,hg,_,fun v => ?_,s.law.act y g⟩
  obtain ⟨z,hz,he⟩ := hy v
  rw [← he, h z hz, Finset.coe_map]
  exact s.meter.ch_eval (hz.rename _)

lemma fresh (h : Marker s A x) (d : Disjoint I A) (J : Finset ℕ) :
    ∃ (g : Gate), g.On (I : Set ℕ)ᶜ ∧
      ∃ K : Finset ℕ, Disjoint J K ∧ Marker s K (s.meter.act g x) := by
  let k := (I ∪ J).sup id
  let e : ℕ ↪ ℕ := ⟨fun i => i + k + 1, fun _ _ h => by dsimp at h; omega⟩
  obtain ⟨g,hg,hg'⟩ := h.copy e
  have hmini : ∀ i, e i ∉ I ∪ J := by
    intro i hi
    have hle : i + k + 1 ≤ k := Finset.le_sup (f := id) hi
    omega
  refine ⟨g, hg.mono ?_, A.map e, ?_, hg'⟩
  · rintro _ (hi | ⟨i,_,rfl⟩)
    · exact Finset.disjoint_left.mp d.symm hi
    · exact fun h => hmini i (Finset.mem_union_left _ h)
  · apply Finset.disjoint_left.mpr
    intro _ hi hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    exact hmini i (Finset.mem_union_right _ hi)

theorem replica (h : Marker s A x) (T : TensorModel s) (d : Disjoint I A)
    (f : s.X → ℝ) (h0 : f 0 = 0)
    (hs : ∀ y z, f y + f z ≤ f (cadd y z))
    (hi : ∀ g : Gate, g.On (I : Set ℕ)ᶜ → f (s.meter.act g x) = f x)
    (C : ℝ) (hb : ∀ y, f y ≤ C * size y) :
    f x ≤ 0 := by
  have aux (n : ℕ) : ∃ y : s.X,
      n * f x ≤ f y ∧ size y ^ 2 = n * size x ^ 2 ∧ ∃ J : Finset ℕ, T.block.On J y := by
    induction n with
    | zero => exact ⟨0, by simp [h0], by simp, ∅, T.block.on_zero _⟩
    | succ n ih =>
      obtain ⟨y,hyf,hys,J,hy⟩ := ih
      obtain ⟨g,hg,K,hk,hx⟩ := h.fresh d J
      have hu := hx.on T
      refine ⟨cadd y (s.meter.act g x), ?_, ?_, J ∪ K, ?_⟩
      · push_cast; rw [add_mul, one_mul]
        exact (add_le_add hyf (hi g hg).ge).trans (hs _ _)
      · rw [size_sq_cadd, T.block.pair_eq (Finset.disjoint_coe.mpr hk) hy hu,
          hx.len_zero, hys, size_gateAct]
        push_cast; ring
      · rw [Finset.coe_union]
        exact (hy.mono Set.subset_union_left).cadd (hu.mono Set.subset_union_right)
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C * size x / f x))
  obtain ⟨hn,hc⟩ := max_lt_iff.mp hn
  obtain ⟨y,hy,hys,_⟩ := aux (n ^ 2)
  push_cast at hys hy
  rw [← mul_pow] at hys
  have he := (sq_eq_sq₀ (size_nonneg _) (mul_nonneg hn.le (size_nonneg _))).mp hys
  refine (div_lt_iff₀ hp).mp hc |>.not_ge ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, mul_left_comm _ C, ← he]
  exact hy.trans (hb y)

end Marker
end Ops.Site


namespace Activation
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set
universe u

variable {L : Type u} [RankLat L]

variable {D : Set L} {x y : F L} {a b c d : ℝ} {f g : L → ℝ}

lemma tally_mono (hx : Simple x) (hy : Simple y)
    (h : ∀ t ∈ Ioc a b, f (cut x t) ≤ g (cut y t)) : tally f x a b ≤ tally g y a b :=
  setIntegral_mono_on (hx.integrableOn _) (hy.integrableOn _) measurableSet_Ioc h

lemma tally_sub_le (hx : Simple x) (h : ∀ t, 0 ≤ f (cut x t)) (ha : c ≤ a) (hb : b ≤ d) :
    tally f x a b ≤ tally f x c d :=
  setIntegral_mono_set (hx.integrableOn _) (.of_forall h) (ae_of_all _ (Ioc_subset_Ioc ha hb))

lemma tally_nonneg (h : ∀ t, 0 ≤ f (cut x t)) : 0 ≤ tally f x a b := integral_nonneg h

lemma tally_const (x : F L) (r : ℝ) (hab : a ≤ b) :
    tally (fun _ => r) x a b = (b - a) * r := by
  simp [tally, Real.volume_real_Ioc, hab]

lemma tally_add (hx : Simple x) (f g : L → ℝ) (a b : ℝ) :
    tally (fun U => f U + g U) x a b = tally f x a b + tally g x a b :=
  integral_add (hx.integrableOn _) (hx.integrableOn _)

lemma tally_shift (f : L → ℝ) (x : F L) (s a b : ℝ) :
    tally f (shift x s) a b = tally f x (a-s) (b-s) := by
  unfold tally
  simp_rw [cut_shift]
  rw [← (measurePreserving_sub_right volume s).setIntegral_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding _ (Ioc (a-s) (b-s))]
  simp

namespace GoodCost
variable (hf : GoodCost D f)
include hf

lemma tally_eq (hx : Simple x) (h : InCap a b x) (hab : a ≤ b) :
    tally (deficit f) x a b = spread f x - b * f ⊤ := by
  unfold deficit tally
  rw [hx.spread_eq hf.bot h, integral_sub (hx.integrableOn _) (integrable_const _),
    setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
  ring

lemma deficit_sup {U V} (hU : U ∈ D) (hV : V ∈ D) :
    deficit f (U ⊔ V) ≤ deficit f U + deficit f V := by
  have h := hf.nonneg _ (hf.base.infClosed hU hV)
  unfold deficit at *
  linarith only [hf.submod _ hU _ hV, h]

lemma tally_sup (hx : SimpleOn D x) (hy : SimpleOn D y) (a b) :
    tally (deficit f) (x ⊔ y) a b ≤ tally (deficit f) x a b + tally (deficit f) y a b := by
  unfold tally
  rw [← integral_add (hx.simple.integrableOn _) (hy.simple.integrableOn _)]
  refine integral_mono ((hx.simple.sup hy.simple).integrableOn _)
    ((hx.simple.integrableOn _).add (hy.simple.integrableOn _)) fun t => ?_
  rw [cut_sup]
  exact hf.deficit_sup (hx.mem _) (hy.mem _)

omit hf in
lemma cap_cadd (h : InCap a b x) (k : InCap c d y) : InCap (a+c) (b+d) (cadd x y) :=
  ⟨by simpa only [cadd_anchor, shift_anchor] using cadd_mono h.1 k.1,
    by simpa only [cadd_anchor, shift_anchor] using cadd_mono h.2 k.2⟩

lemma tally_cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : InCap c d y) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (a+c) (b+d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  rw [hf.tally_eq hx.simple h hab, hf.tally_eq hy.simple h' hcd,
    hf.tally_eq (hx.simple.cadd hy.simple) (cap_cadd h h') (add_le_add hab hcd)]
  linarith only [hx.spread_cadd_le hy hf.base.toIsSublattice hf.bot hf.submod]

end GoodCost

lemma cadd_anchor_sup (x y : F L) (c : ℝ) :
    cadd x (anchor c ⊔ y) = shift x c ⊔ cadd x y := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have ha := hS.anchor_mem c
  have hc := hS.flat.cadd_mem hx hy
  have hd := hS.shift_mem hx c
  have hm := hS.sup_mem ha hy
  refine h.eq_of_ae hS (hS.flat.cadd_mem hx hm) (hS.sup_mem hd hc) ?_
  filter_upwards [h.ae_cadd hx hy, h.ae_shift hx c, h.ae_anchor c,
    h.ae_cadd hx hm, h.ae_sup ha hy, h.ae_sup hd hc]
  intros
  simp [*, add_max]

lemma GoodCost.tally_cadd_tail (hf : GoodCost D f)
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  let z := anchor c ⊔ y
  have hz : SimpleOn D z :=
    (hf.base.simpleOn_anchor _).sup hy hf.base.toIsSublattice
  have hz' : InCap c d z := ⟨le_sup_left, sup_le (anchor_mono hcd) h'⟩
  have hcost := hf.tally_cadd hx hz h hz' hab hcd
  have he : tally (deficit f) z c d = tally (deficit f) y c d :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp [z, cut_sup, cut_anchor, ht.1.not_ge]
  rw [he] at hcost
  have hm := hx.cadd hz hf.base.toIsSublattice
  refine le_trans ?_ ((tally_sub_le hm.simple (fun t => hf.nonneg _ (hm.mem t))
    (add_le_add hab (le_refl c)) le_rfl).trans hcost)
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
  simp [z, cadd_anchor_sup, cut_sup, cut_shift, h.cut_bot (lt_sub_iff_add_lt.mpr ht.1)]

lemma GoodCost.tally_cadd_tax (hf : GoodCost D f)
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d)
    {tax : L → ℝ} (htax : MonotoneOn tax D) :
    tally (fun U => deficit f U + tax U) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b + tally (fun U => deficit f U + tax U) y c d := by
  have hm := hx.cadd hy hf.base.toIsSublattice
  have hn := hy.shift b
  have hle : cadd x y ≤ shift y b := (cadd_mono h.2 le_rfl).trans_eq (anchor_cadd ..)
  have he : tally tax (shift y b) (b+c) (b+d) = tally tax y c d := by simp [tally_shift]
  rw [tally_add hm.simple, tally_add hy.simple, ← add_assoc, ← he]
  apply add_le_add (hf.tally_cadd_tail hx hy h h' hab hcd)
  exact tally_mono hm.simple hn.simple fun t _ => htax (hm.mem t) (hn.mem t) (cut_mono hle t)

end Activation
end Conjectures.Bsd.ShaPackE

end

theorem Conjectures.Bsd.ClosureShaMarkerReplicaTally : (Conjectures.Bsd.ShaPackE.Activation.MarkerReplicaTheory.{1}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact @Conjectures.Bsd.ShaPackE.Ops.Site.Marker.replica
  · intros; apply Conjectures.Bsd.ShaPackE.Activation.GoodCost.tally_eq <;> assumption
  · intros; apply Conjectures.Bsd.ShaPackE.Activation.GoodCost.tally_sup <;> assumption
  · intros; apply Conjectures.Bsd.ShaPackE.Activation.GoodCost.tally_cadd <;> assumption
  · intro L _ _ D f hf x y a b c d hx hy h h' hab hcd
    exact hf.tally_cadd_tail hx hy h h' hab hcd
  · intro L _ _ D f hf x y a b c d hx hy h h' hab hcd tax ht
    exact hf.tally_cadd_tax hx hy h h' hab hcd ht

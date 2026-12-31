import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.MatchCuts
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.MatchNear
import Conjectures.Erdos.P89.Tone

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Short comparisons whose two matches run from a prescribed set to another set.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial
open Motion Spin

variable {P X Y : Finset ℂ} {C v a b : ℝ} {i : Bool} {g : Motion}

def sends (X Y : Finset ℂ) (x y : ℂ) : Prop := x ∈ X ∧ y ∈ Y

def switches (X Y : Finset ℂ) (x y : ℂ) : Prop := sends X Y x y ∨ sends Y X x y

def closeCmp (X Y : Finset ℂ) (u : ℝ) :=
  (Motion.cross X Y).filter fun z => lengthOf z.1 ≤ u

def closeDom (i : Bool) (P X Y : Finset ℂ) (g : Motion) (v : ℝ) :=
  ((kept (sends X Y) i P g).offDiag).filter fun p => lengthOf p ≤ 2*v

theorem switch_union (i : Bool) (P X Y : Finset ℂ) (g : Motion) :
    kept (switches X Y) i P g = kept (sends X Y) i P g ∪ kept (sends Y X) i P g := by
  ext x
  simp only [kept,mem_filter,mem_union]
  unfold switches
  exact and_or_left

theorem switch_pairs (i : Bool) (P X Y : Finset ℂ) (g : Motion) (hv : 0 ≤ v) :
    (Near.pairs (kept (switches X Y) i P g) (kept (switches X Y) i P g) v).card ≤
      3*(2*Spin.freq i P g + ((closeDom i P X Y g v).card + (closeDom i P Y X g v).card)) := by
  rw [switch_union]
  apply (Near.union_cost _ _ hv).trans
  have h (A B : Finset ℂ) :
      (Near.pairs (kept (sends A B) i P g) (kept (sends A B) i P g) (2*v)).card ≤
        Spin.freq i P g + (closeDom i P A B g v).card :=
    (Near.diagonal _ (2*v)).trans (Nat.add_le_add (card_filter_le ..) le_rfl)
  have h₁ := h X Y
  have h₂ := h Y X
  omega

theorem close_dom_bound (P X Y : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) (v : ℝ) :
    (closeDom i P X Y g v).card ≤ (fiber i (closeCmp X Y (2*v)) g).card := by
  apply card_le_card_of_injOn (fun p => (p,twin i g p)) _ (fun _ _ _ _ e => congrArg Prod.fst e)
  intro p hp
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have ht := mem_fiber.mp (twin_mem (i:=i) (P:=P) (p:=p) (mem_offDiag.mpr ⟨hx,hy,hn⟩) hg)
  have hh := mem_comparisons.mp ht.1
  exact mem_fiber.mpr ⟨mem_filter.mpr ⟨mem_cross.mpr ⟨mem_offDiag.mpr ⟨hx'.1,hy'.1,hn⟩,
    mem_offDiag.mpr ⟨hx'.2,hy'.2,(mem_offDiag.mp hh.2.1).2.2⟩,hh.2.2⟩,hl⟩,ht.2⟩

theorem close_sum_bound (P X Y : Finset ℂ) (i : Bool) (v : ℝ) :
    (∑ g ∈ (All P).image (move i), ((closeDom i P X Y g v).card:ℝ)) ≤
      (closeCmp X Y (2*v)).card := by
  let G := (All P).image (move i)
  let A := closeCmp X Y (2*v)
  have h : ∀ g ∈ G, ‖g.u‖ = 1 := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact unit_move i hz
  have e : (∑ g ∈ G, (fiber i A g).card) ≤ A.card := by
    calc
      _ = ∑ z ∈ A, (G.filter fun g => move i z = g).card := by
        simp only [fiber,card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ A, 1 := by
        apply sum_le_sum
        intro z _
        apply card_le_one.mpr
        intro x hx y hy
        exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
      _ = _ := by simp
  exact (sum_le_sum fun g hg => Nat.cast_le.mpr (close_dom_bound P X Y i (h g hg) v)).trans
    (by exact_mod_cast e)

theorem short_local {u : ℝ} (hu : 0 < u) {p : Segment}
    (hp : p ∈ X.offDiag) (hl : lengthOf p ≤ u) :
    ∃ l ∈ labels X u, p ∈ (patch X u l).offDiag := by
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  refine ⟨label u p.1,mem_image_of_mem _ hx,mem_offDiag.mpr
    ⟨mem_filter.mpr ⟨hx,p.1,hx,rfl,by simpa using hu.le⟩,
      mem_filter.mpr ⟨hy,p.1,hx,rfl,?_⟩,hn⟩⟩
  rwa [norm_sub_rev,← dist_eq_norm]

theorem close_cover (X Y : Finset ℂ) {u : ℝ} (hu : 0 < u) :
    ((closeCmp X Y u).card:ℝ) ≤
    ∑ j ∈ labels X u, ∑ k ∈ labels Y u, ((Motion.cross (patch X u j) (patch Y u k)).card:ℝ) := by
  let Q (j k : Label) := Motion.cross (patch X u j) (patch Y u k)
  have ht : closeCmp X Y u ⊆ (labels X u).biUnion fun j => (labels Y u).biUnion (Q j) := by
    intro z hz
    obtain ⟨hz,hl⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,e⟩ := mem_cross.mp hz
    obtain ⟨j,hj,ha⟩ := short_local hu hx hl
    obtain ⟨k,hk,hb⟩ := short_local hu hy (e ▸ hl)
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨k,hk,mem_cross.mpr ⟨ha,hb,e⟩⟩⟩
  have hc : (closeCmp X Y u).card ≤ ∑ j ∈ labels X u, ∑ k ∈ labels Y u, (Q j k).card :=
    (card_le_card ht).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  exact_mod_cast hc

def localBound (X : Finset ℂ) (v a : ℝ) :=
  ∀ j ∈ labels X (2*v), ((patch X (2*v) j).card:ℝ) ≤ a

set_option maxHeartbeats 2000000 in
theorem short_two (hc : SparseCount C) (hc' : 0 ≤ C)
    (hx : X ⊆ P) (hy : Y ⊆ P) (hv : 0 < v) (ha : 0 ≤ a)
    (hX : localBound X v a) (hY : localBound Y v b) :
    ((closeCmp X Y (2*v)).card:ℝ) ≤
      40000*C*L P.card*(P.card:ℝ)^2*√(a*b) := by
  let A (j : Label) : ℝ := (patch X (2*v) j).card
  let B (j : Label) : ℝ := (patch Y (2*v) j).card
  have hl := log_scale_nonneg P.card
  have hu : 0 < 2*v := by positivity
  have hA : (∑ j ∈ labels X (2*v), A j) ≤ 49*P.card :=
    (patch_total X hu).trans (by gcongr)
  have hB : (∑ j ∈ labels Y (2*v), B j) ≤ 49*P.card :=
    (patch_total Y hu).trans (by gcongr)
  have h₀ (j) : 0 ≤ A j := Nat.cast_nonneg _
  have h₁ (j) : 0 ≤ B j := Nat.cast_nonneg _
  apply (close_cover X Y hu).trans
  calc
    _ ≤ ∑ j ∈ labels X (2*v), ∑ k ∈ labels Y (2*v),
        16*C*L P.card * (A j*B k) * √(a*b) := by
      refine sum_le_sum fun j hj => sum_le_sum fun k hk =>
        (hc.cross_bound (A := patch X (2*v) j) (B := patch Y (2*v) k) (P := P) hc'
          ((filter_subset ..).trans hx) ((filter_subset ..).trans hy)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.sqrt_le_sqrt (mul_le_mul (hX j hj) (hY k hk) (h₁ k) ha)
    _ = 16*C*L P.card * ((∑ j ∈ labels X (2*v), A j)*(∑ k ∈ labels Y (2*v), B k)) *
        √(a*b) := by
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
    _ ≤ 16*C*L P.card * ((49*P.card:ℝ)*(49*P.card)) * √(a*b) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hA hB (sum_nonneg fun _ _ => h₁ _) (by positivity)) (by positivity))
        (by positivity)
    _ = 38416*C*L P.card*(P.card:ℝ)^2*√(a*b) := by ring
    _ ≤ _ := by gcongr; norm_num

end Erdos89.Spatial
end

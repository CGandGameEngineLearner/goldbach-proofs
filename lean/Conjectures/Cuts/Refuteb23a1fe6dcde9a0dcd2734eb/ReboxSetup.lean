import Mathlib
import Conjectures.Erdos.P89.PrimeAbundance
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxGraph

/- SPDX-License-Identifier: Apache-2.0
Based on Liam Price's Erdős problem 89, as adapted to 4.36.0 by Goldbach.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Adapts Mismatch, LargeOrders and PrimeAbundance. The center used in the
intersection bound can now lie outside the given line. Coordinates and counts
are shared by two equal parts of the point set.
-/

noncomputable section
open Finset Real Filter
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial
open Motion Spin Beck
variable {P A B : Finset ℂ}

set_option maxHeartbeats 600000 in
theorem section_size_side (hb : B.Nonempty) (g : Motion) :
    (sectionOf A conj g).card ≤ 2*Cross661.count A B := by
  obtain ⟨a,ha⟩ := hb
  let T := sectionOf A conj g
  have he : T.image (fun x => dist x a) ⊆ Cross661.lengths A B := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Cross661.mem_lengths.mpr ⟨x,(mem_section.mp hx).1,a,ha,rfl⟩
  have ht : ((T.image (fun x => dist x a)).card:ℝ) ≤ (Cross661.count A B:ℝ) :=
    Nat.cast_le.mpr (card_le_card he)
  have norm (z : ℂ) (hz : z ∈ T) :
      (z-a)*(g.u*z+g.v-conj a) = ((dist z a:ℝ):ℂ)^2 := by
    have h := (mem_section.mp hz).2
    unfold act at h
    rw [h,dist_eq_norm,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,map_sub]
  have hs : (T.card:ℝ) ≤ (Cross661.count A B:ℝ)*2 := by
    refine occupancy ht (by norm_num) fun x hx => ?_
    let r := a-x+(conj a-g.v)/g.u
    have hd : T.filter (fun y => dist y a = dist x a) ⊆ {x,r} := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      rw [mem_insert,mem_singleton]
      by_cases hu : g.u = 0
      · apply Or.inl
        apply (starRingEnd ℂ).injective
        have h₁ := (mem_section.mp hx).2
        have h₂ := (mem_section.mp hy).2
        simp only [act,hu,zero_mul,zero_add] at h₁ h₂
        exact h₂.symm.trans h₁
      have hh : (y-a)*(g.u*y+g.v-conj a) = (x-a)*(g.u*x+g.v-conj a) := by
        rw [norm y hy,norm x hx,he]
      have hf : (y-x)*(g.u*(y+x-a)+g.v-conj a) = 0 := by
        linear_combination hh
      rcases mul_eq_zero.mp hf with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      right
      apply mul_left_cancel₀ hu
      unfold r
      rw [mul_add,mul_div_cancel₀ _ hu]
      linear_combination h
    exact_mod_cast (card_le_card hd).trans ((card_insert_le ..).trans (by simp :
      ({r}:Finset ℂ).card + 1 ≤ 2))
  rw [mul_comm] at hs
  exact_mod_cast hs

set_option maxHeartbeats 450000 in
theorem section_size_cross (he : P = A ∪ B) (ha : A.Nonempty) (hb : B.Nonempty)
    (g : Motion) : (sectionOf P conj g).card ≤ 4*Cross661.count A B := by
  have hs : sectionOf P conj g ⊆ sectionOf A conj g ∪ sectionOf B conj g := by
    intro x hx
    obtain ⟨hp,hg⟩ := mem_section.mp hx
    rw [he] at hp
    rcases mem_union.mp hp with h|h
    · exact mem_union.mpr (.inl (mem_section.mpr ⟨h,hg⟩))
    exact mem_union.mpr (.inr (mem_section.mpr ⟨h,hg⟩))
  have h₁ := section_size_side (A:=A) hb g
  have h₂ := section_size_side (A:=B) ha g
  rw [Cross661.comm B A] at h₂
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem line_saving_cross {A B : Finset ℂ} (he : P = A ∪ B)
    (ha : A.Nonempty) (hb' : B.Nonempty) {b : ℕ} (hb : 0 < b) :
    ((P.offDiag.filter fun p => ¬ LineCap P (8*b) p).card:ℝ) ≤
      192*P.card^2/b + (4*Cross661.count A B:ℝ)*(P.card*(b:ℝ)) := by
  have hp : P.Nonempty := by rw [he]; exact ha.mono subset_union_left
  have hs := rich_pairs hp hb (section_size_cross he ha hb')
  push_cast at hs
  apply le_trans _ hs
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(lt_of_not_ge h).le.trans (card_le_card (joined_le hp))⟩

end Erdos89.Spatial

namespace Erdos89.Classes
open Motion Spin

def lineCostCross (P A B : Finset ℂ) (cap : ℕ) : ℝ :=
  (P.card:ℝ) + (192*(P.card:ℝ)^2/cap + (4*Cross661.count A B:ℝ)*(P.card*(cap:ℝ)))

theorem lineBad_cross {P A B : Finset ℂ} {cap : ℕ} (he : P = A ∪ B)
    (ha : A.Nonempty) (hb : B.Nonempty) (hn : 0 < cap) :
    ((lineBad P cap).card:ℝ) ≤ lineCostCross P A B cap := by
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [diag_card,Nat.cast_add]
  exact add_le_add le_rfl (Spatial.line_saving_cross he ha hb hn)

end Erdos89.Classes

namespace Erdos89.Rotation.Signal.Wide.Terminal
open Motion Progress Growth Descent Initial Erdos89.FinitePlace
open Erdos89.Spatial NumberField Erdos89.Lattice
open scoped nonZeroDivisors

variable {P U V A B : Finset ℂ} {F : StableField} {θ t Y : ℝ}
    {S₀ : Finset (Place F.K)}

structure BiConditions (P : Finset ℂ) (F : StableField) (θ : ℝ) where
  room : Room P F (exp (3*θ))
  many : 2 ≤ P.card
  space : exp (1000000000000*θ) ≤ L P.card
  deg : (F.degree:ℝ) ≤ θ^3
  nonreal : Nonreal F
  red : Finset ℂ
  blue : Finset ℂ
  part : P = red ∪ blue
  sep : Disjoint red blue
  eq : red.card = blue.card
  count : (Cross661.count red blue:ℝ)*√(L P.card) ≤ P.card

namespace BiConditions
variable (ctx : BiConditions P F θ)

def edges := Local.crossEdges ctx.red ctx.blue

theorem red_sub : ctx.red ⊆ P := by
  intro x hx
  simpa only [← ctx.part] using mem_union_left ctx.blue hx

theorem blue_sub : ctx.blue ⊆ P := by
  intro x hx
  simpa only [← ctx.part] using mem_union_right ctx.red hx

theorem all_edges : ctx.edges ⊆ P ×ˢ P := Local.edges_sub ctx.red_sub ctx.blue_sub

theorem full : P.card = ctx.red.card+ctx.blue.card :=
  (congrArg Finset.card ctx.part).trans (card_union_of_disjoint ctx.sep)

theorem red_pos : ctx.red.Nonempty :=
  card_pos.mp (by have := ctx.many; have := ctx.full; have := ctx.eq; omega)

theorem blue_pos : ctx.blue.Nonempty :=
  card_pos.mp (by have := ctx.many; have := ctx.full; have := ctx.eq; omega)

theorem quarter : (P.card:ℝ)^2 = 4*((ctx.red.card:ℝ)*ctx.blue.card) := by
  have he : (P.card:ℝ) = ctx.red.card+ctx.blue.card := by exact_mod_cast ctx.full
  rw [he,ctx.eq]
  ring

theorem area (ht : 4 ≤ θ) :
    exp (-θ)*(P.card:ℝ)^2 ≤ (ctx.red.card:ℝ)*ctx.blue.card := by
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _),ctx.quarter,mul_comm _ (exp θ)]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp θ]) (by positivity)

end BiConditions

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiConditions.Lpos (ctx : BiConditions P F θ) : 0 < L P.card :=
  (exp_pos _).trans_le ctx.space

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiConditions.npos (ctx : BiConditions P F θ) : 0 < (P.card:ℝ) :=
  by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ctx.many
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiConditions.large (ctx : BiConditions P F θ) :
    1000000000000*θ ≤ W P.card := by
  have h := log_le_log (exp_pos _) ctx.space
  rwa [log_exp] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiConditions.upper (ctx : BiConditions P F θ) (hy : High (exp (3*θ)) Y)
    (hr : Range S₀ (L P.card) Y) (hl : Y ≤ L P.card) :
    volume S₀ ≤ W P.card + 13 := by
  have hi := ctx.room.interval hy hr
  refine (hi.volume_le hl).trans ?_
  have h := log_nonneg (by linarith [hi.start] : 1 ≤ Y)
  unfold W
  linarith

namespace Rebox

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Start.bi_conditions (s : Start P F t) (hs : V ⊆ P) (hv : P.card ≤ 2*V.card)
    (hV : V = A ∪ B) (hd : Disjoint A B) (heq : A.card = B.card)
    (hr : (Cross661.count A B:ℝ)*√(L V.card) ≤ V.card) :
    ∃ q : BiConditions V F t, q.red = A ∧ q.blue = B := by
  have hn := s.many
  have ht := s.large
  have hl := half_log (by omega : 1 ≤ P.card) (by omega : 1 ≤ V.card) hv
  have hh : 1 + exp (2*t) ≤ exp (3*t) :=
    grow_exp (by linarith) (by linarith)
  have he : exp (2*t) ≤ exp (3*t) := by linarith
  let r := s.room
  have rm : Room V F (exp (3*t)) := {
    min := r.min.trans he
    dim := r.dim.trans he
    disc := r.disc.trans he
    den := r.den
    pos := fun _ h => r.pos _ (hs h)
    den_le := fun _ h => (r.den_le _ (hs h)).trans (exp_le_exp.mpr he)
    ok := fun _ h => r.ok _ (hs h)
    cap := fun _ h => (r.cap _ (hs h)).mono (by
      rw [radius,radius,exp_le_exp]
      linarith only [hh,half_stretch F hl]) }
  refine ⟨⟨rm,by omega,?_,s.deg,s.nonreal,A,B,hV,hd,heq,hr⟩,rfl,rfl⟩
  have hw : 1 + exp (1000000000000*t) ≤ exp (100000000000000*t) :=
    grow_exp (by linarith) (by linarith)
  linarith only [hw,s.space,hl]

end Rebox
end Erdos89.Rotation.Signal.Wide.Terminal
end

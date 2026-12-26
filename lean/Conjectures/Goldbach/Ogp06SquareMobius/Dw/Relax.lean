import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Sheets

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Relax.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and generalized from the Goldbach-Proofs contributors'
-- RedTeamAHeckeProgressionMoments, blocks B01–B05.

namespace OGP.Dw
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_one has_read rawCut raw_limit)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High Cycle high_get diff_null direct_zero)
open R54 (previous)
open R49 (row_zero wall wall_iff wall_closed read_witness diff_witness)
open R50 (focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
open R49 (Principal Fits Minor)
open R50 (Root)
open R51
structure Room (Ω : Spec) (p : ℕ) where
  fine : 1344*(Ω.d+1) ≤ p
  a : ℕ
  alo : 192 ≤ a
  ahi : a ≤ p
  price : ∀ j, load (fun _ => a) (Ω.home j) ≤ p

-- LooseChart
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : Room Ω p)
abbrev Board (Ω : Spec) (p : ℕ) [Fact p.Prime] := Box ℂ_[p] (Tile Ω)
def cost (x : (Tile Ω)) := ∑ i, (x.pos i).natAbs
theorem original_cost (x : (Tile Ω)) : degree (curveChart h.fine).r x = cost x := by
  change level (fun _ => 1) x.pos=_
  simp [level,cost]
def loose : Chart p (core Ω) Ω.home where
  r := fun _ => h.a
  positive := fun _ => by have := h.alo; omega
  step := (curveChart h.fine).step
  price := h.price
  large := (curveChart h.fine).large
theorem loose_cost (x : (Tile Ω)) : degree (loose h).r x = h.a*cost x := by
  rw [cost,Finset.mul_sum]
  rfl
abbrev fineW := (curveChart h.fine).space D
abbrev wideW := (loose h).space D
theorem fine_norm (x : (Tile Ω)) : ‖(fineW D h).val x‖ = base D^cost x := by
  rw [fineW,Chart.norm_space,original_cost h]
theorem wide_norm (x : (Tile Ω)) : ‖(wideW D h).val x‖ = base D^(h.a*cost x) := by
  rw [wideW,Chart.norm_space,loose_cost]
theorem wide_le (x : (Tile Ω)) : ‖(fineW D h).val x‖ ≤ ‖(wideW D h).val x‖ := by
  rw [fine_norm,wide_norm]
  exact pow_le_pow_right₀ (base_large D).le (Nat.le_mul_of_pos_left _ (by have := h.alo;omega))
def relax (x : Board Ω p) :=
  (wideW D h).build ((fineW D h).get x) (B:=‖x‖) (fun i => ((fineW D h).size x i).trans
    (mul_le_mul_of_nonneg_right (wide_le D h i) (norm_nonneg _)))
theorem relaxed (x : Board Ω p) :
    (wideW D h).get (relax D h x) = (fineW D h).get x := Weight.build_get _ _ _
theorem relax_inj : Function.Injective (relax D h) := by
  intro x y e
  have r := congrArg (wideW D h).get e
  rw [relaxed,relaxed] at r
  exact (fineW D h).ext (congrFun r)
end
end

-- Regain
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : Room Ω p)
include h in
theorem bridge_cost {a : Ω.Seed → ℕ} {x y : (Tile Ω)}
    (e : Step Ω.home p a x.pos y.pos) : h.a*cost y ≤ cost x+order a := by
  have l := (e.level_bound (loose h).r).trans
    (Nat.add_le_add_left (low_load (loose h).price a) _)
  change p * degree (loose h).r y ≤ degree (loose h).r x+p*order a at l
  rw [loose_cost,loose_cost] at l
  apply Nat.le_of_mul_le_mul_left _ (hp.out.pos)
  rw [mul_add]
  exact l.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.ahi) _)
theorem piece_cross {a : Ω.Seed → ℕ} {x y : (Tile Ω)}
    (e : (((loose h).packet D).flow.rule 1 a).hit x y) :
    ‖piece D a‖ * ‖(wideW D h).val y‖ ≤ ‖(fineW D h).val x‖ := by
  have m := bridge_cost h (((loose h).first D a x y).mp e).2
  rw [wide_norm,fine_norm]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_large D).le
    (show h.a*cost y ≤ 2*order a+cost x by omega)) (norm_nonneg _)).trans
  rw [pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (base_pos D).le _)
    (piece_bound D (by have := h.fine;omega) a)
theorem regains (x : Board Ω p) (i : (Tile Ω)) :
    ‖(wideW D h).get (((loose h).packet D).total x) i‖ ≤ ‖(fineW D h).val i‖*‖x‖ := by
  let F := (loose h).packet D
  refine le_of_tendsto (F.read_sum x i).norm (.of_forall fun s => ?_)
  refine R42.ultra_sum _ _ (by positivity) (fun a _ => ?_)
  by_cases l : ∃ j, (F.flow.rule 1 a).hit i j
  · obtain ⟨j,e⟩ := l
    rw [(F.flow.rule 1 a).get e,norm_mul]
    apply (mul_le_mul_of_nonneg_left (F.S.U.size _ _) (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (piece_cross D h e) (norm_nonneg _)
  rw [(F.flow.rule 1 a).off l,mul_zero,norm_zero]
  positivity
end
end

-- Relate
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : Room Ω p)
theorem relax_zero : relax D h 0=0 := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,Weight.get_zero,Weight.get_zero]
theorem relax_iff (x : Board Ω p) (v : (Tile Ω)) : relax D h x v=0 ↔ x v=0 := by
  rw [← row_zero (wideW D h),relaxed,row_zero]
theorem relax_marked (x : Board Ω p) (B : Faces Ω.Axis) :
    Marked B (relax D h x) ↔ Marked B x := by
  simp only [Marked,ne_eq,relax_iff]
theorem relax_diff (i : Ω.Axis) (x : Board Ω p) :
    R47.diff (loose h) D i (relax D h x) = relax D h (R47.diff (curveChart h.fine) D i x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,wideW,fineW,diff_get,diff_get]
  rw [show ((loose h).space D).get (relax D h x)=_ from relaxed D h x]
theorem relax_total (x : Board Ω p) :
    ((loose h).packet D).total (relax D h x) = relax D h (((curveChart h.fine).packet D).total x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed]
  have g := ((loose h).packet D).read_sum (relax D h x) v
  rw [show ((loose h).packet D).S.U.get (relax D h x)=_ from relaxed D h x] at g
  exact g.unique (((curveChart h.fine).packet D).read_sum x v)
theorem relax_frob (x : Board Ω p) :
    (loose h).frob D (relax D h x) = relax D h ((curveChart h.fine).frob D x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,Chart.frob,Chart.frob,mul_apply_eq_comp,mul_apply_eq_comp,relax_total,
    adjusted.read _ (fun _ => rfl),adjusted.read _ (fun _ => rfl),relaxed]
theorem smooth (x : Board Ω p) : ∃ y, (loose h).frob D x=relax D h y := by
  let v := (wideW D h).get (((loose h).packet D).total x)
  let y := (fineW D h).build v (regains D h x)
  refine ⟨adjust p (core Ω) y,?_⟩
  apply (wideW D h).ext
  intro i
  have g : (fineW D h).get y=v := Weight.build_get _ _ _
  rw [relaxed,Chart.frob,mul_apply_eq_comp,adjusted.read _ (fun _ => rfl),
    adjusted.read _ (fun _ => rfl),g]
end
end

-- Solvable
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : Room Ω p)
variable (C : Chart p (core Ω) Ω.home) (S : Set Ω.Axis) (i : Ω.Axis) (B : Faces Ω.Axis)
abbrev fixed := Stay S (R47.diff C D) B
theorem fixed_stable : Keeps (fixed D C S B) (C.frob D).toLinearMap := by
  intro x r
  change C.frob D x ∈ fixed D C S B
  rw [fixed,stay_iff,marked_iff] at r ⊢
  refine ⟨?_,fun j e => ?_⟩
  · rw [← mul_apply_eq_comp,(section_frob C D B).eq,mul_apply_eq_comp,r.1]
  rw [← mul_apply_eq_comp,(diff_link C D j core_ready).eq,mul_apply_eq_comp,r.2 j e,map_zero]
theorem fixed_relax (x : Board Ω p) :
    relax D h x ∈ fixed D (loose h) S B ↔ x ∈ fixed D (curveChart h.fine) S B := by
  rw [fixed,fixed,stay_iff,stay_iff,relax_marked]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ => by
    rw [relax_diff,← (relax_inj D h).eq_iff (a:=(R47.diff (curveChart h.fine) D j) x) (b:=0),relax_zero])
def Pre :=
  ∀ y∈fixed D (curveChart h.fine) S (lowOn S i),
    ∃ x∈fixed D (loose h) S (highOn S i), R47.diff (loose h) D i x = relax D h y
end
end

-- PreOnto
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : Room Ω p)
variable {z : ℂ_[p]} (hz : z≠0) {S : Set Ω.Axis} {i : Ω.Axis}
include hz in
theorem Pre.onto (l : Pre D h S i) : Onto (curveChart h.fine) D z S i := by
  intro y a
  have := box_ultra (K:=ℂ_[p]) (I:=(Tile Ω))
  obtain ⟨R⟩ := (focus ((curveChart h.fine).approx D) hz).1
  obtain ⟨t,g,r⟩ := previous (fixed_stable D (curveChart h.fine) S (lowOn S i)) hz a.2 a.1
  obtain ⟨x,m,e⟩ := l t g
  obtain ⟨u,w⟩ := smooth D h x
  have k := fixed_stable D (loose h) S (highOn S i) x m
  change (loose h).frob D x∈_ at k
  rw [w,fixed_relax] at k
  have v : R47.diff (curveChart h.fine) D i u=y := by
    apply relax_inj D h
    rw [← relax_diff,← w,← mul_apply_eq_comp,(diff_link (loose h) D i core_ready).eq,
      mul_apply_eq_comp,e,relax_frob]
    exact congrArg (relax D h) r
  have b := stay_proj R (section_frob (curveChart h.fine) D (highOn S i))
    (A:=R47.diff (curveChart h.fine) D) (fun j _ => curve_link h.fine D j) u k
  exact ⟨R.P u,⟨R.into _,b⟩,by
    rw [← R.follows (curve_link h.fine D i),v,R.fix _ a.1]⟩
end
end

end OGP.Dw

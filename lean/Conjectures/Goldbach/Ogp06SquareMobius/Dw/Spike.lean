import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Sheets

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Spike.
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
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witness)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)

-- Spikes
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
def chief : Big Ω k → Term Ω k
  | some t => .inr (.inl t)
  | none => .inr (.inr (.inr ()))
def spike (i : Big Ω k) := amp (chief i)
def cap : Big Ω k → ℕ
  | some _ => (336*(Ω.d+1))
  | none => (1056*(Ω.d+1))
def floorCost : Big Ω k → ℕ
  | some _ => (672*(Ω.d+1))
  | none => (1344*(Ω.d+1))
theorem spike_none (i : Big Ω k) :
    spike i none = if i=none then 7 else 1 := by
  cases i <;> simp [spike,chief,amp,atom]
theorem spike_inner (i : Big Ω k) (t : Blocks Ω k) :
    spike i (some t) = if i=some t then (18*(Ω.d+1)) else 0 := by
  cases i <;> simp [spike,chief,amp,atom,eq_comm]
theorem spike_self (i : Big Ω k) :
    spike i i = if i=none then 7 else (18*(Ω.d+1)) := by
  cases i
  · exact spike_none _
  simp [spike_inner]
theorem spike_pos (i : Big Ω k) : 0<spike i i := by rw [spike_self];split <;> omega
theorem room (i : Big Ω k) : 192≤cap i ∧ cap i < floorCost i := by
  cases i <;> simp [cap,floorCost] <;> omega
theorem lower_term {i : Big Ω k} {j : Term Ω k} (e : j≠chief i) (b : amp j i ≠ 0) :
    load gain (amp j)≤cap i := by
  rcases j with ⟨l,d⟩|(t|(⟨u,v⟩|_))
  · rw [amp,spread_load]
    refine (Ω.cost _).trans ?_
    cases i <;> norm_num [cap]
  · cases i with
    | none => simp [cap,amp,load_add,load_atom,gain]; omega
    | some s =>
      have m : s≠t := by rintro rfl;exact e rfl
      simp [amp,atom,m] at b
  · simp only [amp,tie,inside,load_add,load_atom,gain]
    cases i <;> norm_num [cap] <;> omega
  cases i
  · exact (e rfl).elim
  simp [amp,atom] at b
theorem b_width {t : Blocks Ω k} {j : Term Ω k} (e : amp j (some t) ≠ 0) :
    amp j none ≤ 1 := by
  rcases j with ⟨l,d⟩|(w|(⟨u,v⟩|_))
  · rw [free_none];decide
  · simp [amp,atom]
  · simp [amp,tie,inside,atom]
  simp [amp,atom] at e
end
end

-- SpikeRows
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable (i : Big Ω k) (x : BigKey Ω k)
def ascend : BigKey Ω k :=
  ⟨raised i x,shove x.pos (spike i),
    (affine_ready torus amp).grow i (chief i) x.valid (spike_pos i).ne'⟩
def mayDrop := x.face i=true ∧ (spike i i:ℤ) ≤ x.pos i
theorem ascending (v : BigKey Ω k) (w : Blocks Ω k) :
    (if v.face (some w) then 1 else 0:ℤ) ≤ v.pos (some w) :=
  (v.valid (some w)).resolve_left (by simp [torus])
theorem inner_nonneg (t : Blocks Ω k) : 0 ≤ x.pos (some t) := by
  have a := ascending x t
  split at a <;> omega
def descend (b : mayDrop i x) : BigKey Ω k where
  face := setAt i false x.face
  pos := fun j => x.pos j-(spike i j:ℤ)
  valid := by
    rintro (_ | t)
    · exact Or.inl rfl
    right
    by_cases e : some t=i
    · subst i
      rw [set_self]
      exact sub_nonneg.mpr b.2
    simp only [set_else e,spike_inner,Ne.symm e,ite_false,Nat.cast_zero,sub_zero]
    exact ascending x t
theorem down_front (b : mayDrop i x) : (descend i x b).face i=false := set_self _ _ _
theorem asc_desc (b : mayDrop i x) : ascend i (descend i x b)=x := by
  apply Key.ext
  · simp only [ascend,raised,descend,set_twice,set_no b.1]
  funext j
  simp only [ascend,descend,shove,sub_add_cancel]
theorem desc_asc (e : x.face i=false) (b : mayDrop i (ascend i x)) :
    descend i (ascend i x) b=x := by
  apply Key.ext
  · simp only [ascend,raised,descend,set_twice,set_no e]
  funext j
  simp only [ascend,descend,shove,add_sub_cancel_right]
theorem can_asc (e : 0 ≤ x.pos i) : mayDrop i (ascend i x) :=
  ⟨set_self _ _ _,le_add_of_nonneg_left e⟩
theorem down_nonneg (b : mayDrop i x) : 0 ≤ (descend i x b).pos i := sub_nonneg.mpr b.2
end
end

-- GainStep
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable (x : BigKey Ω k)
theorem inner_grows (s t : Blocks Ω k) :
    ((ascend (some t) x).pos (some s)).natAbs =
      (x.pos (some s)).natAbs + if t=s then (18*(Ω.d+1)) else 0 := by
  have e := inner_nonneg x s
  have g : (ascend (some t) x).pos (some s) =
      x.pos (some s) + (spike (some t) (some s):ℤ) := rfl
  rw [g,spike_inner]
  by_cases b : t=s <;> simp only [b,Option.some.injEq,ite_true,ite_false] <;> omega
theorem inner_spent (t : Blocks Ω k) :
    (∑ s, 48*((ascend (some t) x).pos (some s)).natAbs) =
      (∑ s, 48*(x.pos (some s)).natAbs) + (864*(Ω.d+1)) := by
  simp only [inner_grows,mul_add,sum_add_distrib,← Finset.mul_sum,
    sum_ite_eq,mem_univ,ite_true]
  omega
theorem rise_cost (i : Big Ω k) (e : 0 ≤ x.pos i) :
    degree gain x+floorCost i ≤ degree gain (ascend i x) := by
  simp only [degree,level,Fintype.sum_option,gain]
  cases i with
  | some t =>
    rw [inner_spent,floorCost]
    have h : (ascend (some t) x).pos none=x.pos none+1 := by
      change shove x.pos (spike (some t)) none = _
      simp [shove,spike_none]
    rw [h]
    have hv : (x.pos none).natAbs ≤ (x.pos none+1).natAbs+1 := by omega
    nlinarith only [Nat.mul_le_mul_left (192*(Ω.d+1)) hv]
  | none =>
    have h : (ascend none x).pos none=x.pos none+7 := by
      change shove x.pos (spike none) none = _
      simp [shove,spike_none]
    have b (s) : (ascend none x).pos (some s)=x.pos (some s) := by
      change shove x.pos (spike none) (some s)=_
      simp [shove,spike_inner]
    simp only [b,h,floorCost]
    have hv : (x.pos none + 7).natAbs = (x.pos none).natAbs+7 := by omega
    rw [hv]
    exact le_of_eq (by ring)
end
end

-- SpikeBounds
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
def amount (i : Big Ω k) := D.pi * (spike i i:ℂ_[p])
theorem amount_nz (i : Big Ω k) : amount D i ≠ 0 :=
  mul_ne_zero D.pi_ne (Nat.cast_ne_zero.mpr (spike_pos i).ne')
theorem pi_inv : ‖D.pi‖⁻¹=base D^192 := by
  rw [← norm_inv,show 192=8*24 from rfl,pow_mul,base_power]
  exact D.c_norm
include h in
theorem amount_norm (i : Big Ω k) : ‖(amount D i)⁻¹‖=base D^192 := by
  have l : spike i i<p := by rw [spike_self];split <;> omega
  rw [amount,norm_inv,norm_mul,cp_unit p (spike_pos i) l,mul_one,pi_inv]
def invRate (i : Big Ω k) := base D^192 / base D^floorCost i
def errRate (i : Big Ω k) := ‖D.pi‖*base D^cap i
theorem inv_nonneg (i : Big Ω k) : 0 ≤ invRate D i := by
  have := base_pos D
  unfold invRate
  positivity
theorem inv_le (i : Big Ω k) : invRate D i ≤ 1 := by
  unfold invRate
  have b := base_pos D
  rw [div_le_one (by positivity)]
  exact pow_le_pow_right₀ (base_large D).le ((room i).1.trans (room i).2.le)
theorem err_big (i : Big Ω k) : 1 ≤ errRate D i := by
  rw [errRate,mul_comm,← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr D.pi_ne),pi_inv]
  exact pow_le_pow_right₀ (base_large D).le (room i).1
theorem strict_gap (i : Big Ω k) : invRate D i * errRate D i < 1 := by
  have u := base_pos D
  rw [invRate,errRate,← pi_inv,div_mul_eq_mul_div,← mul_assoc,inv_mul_cancel₀
    (norm_pos_iff.mpr D.pi_ne).ne',one_mul,div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (base_large D) (room i).2
end
end

-- Backward
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (i : Big Ω k)
def lowerSlot : Slot (BigKey Ω k) (BigKey Ω k) where
  hit v w := ∃ b : mayDrop i v, w=descend i v b
  unique := by
    rintro v w z ⟨b,rfl⟩ ⟨a,rfl⟩
    rfl
theorem backwards_bound (v w : BigKey Ω k) (e : (lowerSlot i).hit v w) :
    ‖(amount D i)⁻¹‖*‖((machine k h).space D).val w‖ ≤
      ‖((machine k h).space D).val v‖*invRate D i := by
  obtain ⟨b,rfl⟩ := e
  have l := rise_cost (descend i v b) i (down_nonneg _ _ _)
  rw [asc_desc] at l
  have r := base_pos D
  rw [amount_norm _ h,Chart.norm_space,Chart.norm_space,invRate,← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_assoc,← pow_add,mul_comm _ (base D^192)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_large D).le l) (by positivity)
def back := ((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
    (inv_nonneg D i) (backwards_bound D h i)).choose
theorem back_norm (x : Box ℂ_[p] (BigKey Ω k)) :
    ‖back D h i x‖ ≤ invRate D i*‖x‖ :=
  ((back D h i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
      (inv_nonneg D i) (backwards_bound D h i)).choose_spec.1) (norm_nonneg _))
open Classical in
theorem back_get (x : Box ℂ_[p] (BigKey Ω k)) (v : BigKey Ω k) :
    ((machine k h).space D).get (back D h i x) v =
      if b : mayDrop i v then (amount D i)⁻¹*((machine k h).space D).get x (descend i v b)
      else 0 := by
  rw [back,((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
    (inv_nonneg D i) (backwards_bound D h i)).choose_spec.2]
  split
  next b => rw [Slot.get _ (show (lowerSlot i).hit v (descend i v b) from ⟨b,rfl⟩)]
  next b => rw [(lowerSlot i).off (i:=v) (fun ⟨_,t,_⟩ => b t),mul_zero]
end
end

-- MinorTerms
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (i : Big Ω k)
theorem tap_norm {V J : Type} [Fintype V] [Fintype J] {E : Region V} {ν : J → V → ℕ}
    (C : Chart p E ν) (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (b : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) :
    ‖tap C D g w b e‖ ≤ A*base D^load C.r w :=
  (tap_exists C D g w b e).choose_spec.1
theorem toe_bound (j : Term Ω k) (e : j≠chief i) :
    ‖toe (machine k h) D i j‖ ≤ errRate D i := by
  have l := base_pos D
  rw [toe]
  apply (tap_norm _ _ _ _ _ _).trans
  by_cases t : amp j i=0
  · rw [t,Nat.cast_zero,mul_zero,norm_zero,zero_mul]
    exact zero_le_one.trans (err_big _ _)
  rw [norm_mul,errRate]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _))
    (pow_le_pow_right₀ (base_large D).le (lower_term e t)) (by positivity) (norm_nonneg _)
theorem vertical_bound :
    ‖vertical (machine k h) D i‖ ≤ errRate D i := by
  rw [vertical]
  apply (tap_norm _ _ _ _ _ _).trans
  simpa only [load,mul_zero,sum_const_zero,pow_zero,one_mul] using err_big D i
open Classical R42 in
theorem other_bound (x : Box ℂ_[p] (BigKey Ω k)) :
    ‖(∑ j ∈ univ.erase (chief i), toe (machine k h) D i j) x‖ ≤ errRate D i*‖x‖ := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  rw [sum_apply]
  have b := zero_le_one.trans (err_big D i)
  refine ultra_sum _ _ (by positivity) (fun j hj => ?_)
  exact ((toe (machine k h) D i j).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (toe_bound D h i j (mem_erase.mp hj).1) (norm_nonneg _))
end
end

-- ForwardTerm
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (i : Big Ω k)
def front :=
  sectionOp ℂ_[p] (wide Ω k) (fun f => f i=false) * toe (machine k h) D i (chief i)
variable (x : Box ℂ_[p] (BigKey Ω k))
theorem front_get (v : BigKey Ω k) :
    ((machine k h).space D).get (front D h i x) v =
      if v.face i then 0 else amount D i*((machine k h).space D).get x (ascend i v) := by
  rw [front,mul_apply_eq_comp,section_read,toe_get,leg]
  cases e : v.face i
  · simp only [ite_true,Bool.false_eq_true,ite_false]
    exact congrArg (_*·) (read_valid _ (ascend i v).valid)
  simp
theorem mask_norm {K I : Type} [NontriviallyNormedField K] {E : Region I}
    (b : (I → Bool) → Prop) (y : Box K (Key E)) : ‖sectionOp K E b y‖ ≤ ‖y‖ := by
  apply supremum (norm_nonneg _)
  intro v
  rw [section_get]
  split
  · exact at_most _ _
  rw [norm_zero]
  exact norm_nonneg y
theorem front_error :
    ‖(diff (machine k h) D i - front D h i) x‖ ≤ errRate D i*‖x‖ := by
  classical
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  have e : fullOp (machine k h) D i - toe (machine k h) D i (chief i) =
      vertical (machine k h) D i + ∑ j ∈ univ.erase (chief i), toe (machine k h) D i j := by
    rw [fullOp,add_sub_assoc,sum_erase_eq_sub (mem_univ (chief i))]
  rw [diff,front,← mul_sub,mul_apply_eq_comp,e,add_apply]
  apply (mask_norm _ _).trans
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (((vertical (machine k h) D i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (vertical_bound D h i) (norm_nonneg _))) (other_bound D h i x))
end
end

-- FrontBack
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (i : Big Ω k)
variable (x : Box ℂ_[p] (BigKey Ω k))
theorem row_zero {K I : Type} [NontriviallyNormedField K]
    (U : Weight K I) (v : Box K I) (i : I) :
    U.get v i=0 ↔ v i=0 := by rw [Weight.get,mul_eq_zero];simp [U.nz]
theorem row_same {K I : Type} [NontriviallyNormedField K]
    (U : Weight K I) (v w : Box K I) (i : I) :
    U.get v i=U.get w i ↔ v i=w i := by
  rw [Weight.get,Weight.get,mul_right_inj' (U.nz _)]
theorem front_back (a : ∀ v, x v≠0 → v.face i=false ∧ 0≤v.pos i) :
    front D h i (back D h i x)=x := by
  apply ((machine k h).space D).ext
  intro v
  rw [front_get]
  by_cases e : v.face i=false ∧ 0≤v.pos i
  · rw [e.1,back_get,dite_eq_left (can_asc i v e.2),desc_asc _ _ e.1,
      mul_inv_cancel_left₀ (amount_nz _ _)]
    rfl
  rw [(row_zero _ _ _).mpr (not_ne_iff.mp (mt (a v) e))]
  split
  · rfl
  next b =>
    have t : ¬mayDrop i (ascend i v) := by
      intro l
      have y : (spike i i:ℤ) ≤ v.pos i+(spike i i:ℤ) := l.2
      exact e ⟨Bool.eq_false_iff.mpr b,by omega⟩
    rw [back_get,dite_eq_right t,mul_zero]
theorem back_front : ‖x-back D h i (front D h i x)‖ ≤ ‖x‖ := by
  apply supremum (norm_nonneg _)
  intro v
  change ‖x v-back D h i (front D h i x) v‖ ≤ _
  by_cases b : mayDrop i v
  · have t : back D h i (front D h i x) v = x v := by
      rw [← row_same ((machine k h).space D),back_get,dite_eq_left b,front_get,
        down_front,asc_desc,ite_eq_right Bool.false_ne_true,inv_mul_cancel_left₀ (amount_nz _ _)]
    rw [t,sub_self,norm_zero]
    exact norm_nonneg _
  have t : back D h i (front D h i x) v=0 := by
    rw [← row_zero ((machine k h).space D),back_get,dite_eq_right b]
  rw [t,sub_zero]
  exact at_most _ _
end
end

-- BlocksWall
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable {K : Type} [NontriviallyNormedField K]
abbrev BandFace (Ω : Spec) (k : ℕ) := (Big Ω k → Bool) → Prop
def strip (B : BandFace Ω k) (P : ℤ → Prop) :=
  wall K (BigKey Ω k) (fun v => B v.face ∧ P (v.pos none))
def below (B : BandFace Ω k) (i : Big Ω k) : BandFace Ω k :=
  fun f => f i=false ∧ B (setAt i true f)
end
end

-- DropInterchange
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable (s t : Blocks Ω k) (v : BigKey Ω k) (e : s≠t)
include e in
theorem other_up : (ascend (some t) v).face (some s)=v.face (some s) :=
  set_else (show some s ≠ some t by simpa using e) true _
include e in
theorem other_down (b : mayDrop (some t) v) : (descend (some t) v b).face (some s)=v.face (some s) :=
  set_else (show some s ≠ some t by simpa using e) false _
include e in
theorem may_swap : mayDrop (some s) (ascend (some t) v) ↔ mayDrop (some s) v := by
  rw [mayDrop,other_up s t v e,mayDrop]
  have b : (ascend (some t) v).pos (some s) = v.pos (some s) := by
    change shove v.pos (spike (some t)) (some s)=_
    simp [shove,spike_inner,Ne.symm e]
  rw [b]
include e in
theorem drop_swap (b : mayDrop (some s) v) (a : mayDrop (some s) (ascend (some t) v)) :
    ascend (some t) (descend (some s) v b) = descend (some s) (ascend (some t) v) a := by
  apply Key.ext
  · exact set_swap (show some t ≠ some s by simpa using e.symm) _ _ _
  funext i
  simp only [ascend,descend,shove]
  omega
end
end

-- BackSwap
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
theorem back_swap (s t : Blocks Ω k) (e : t≠s) :
    Commute (back D h (some s)) (front D h (some t)) := by
  apply op_ext
  intro x v
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  change ((machine k h).space D).get _ v=((machine k h).space D).get _ v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,back_get,front_get,back_get]
  by_cases b : mayDrop (some s) v
  · have r := (may_swap s t v e.symm).mpr b
    rw [dite_eq_left b,dite_eq_left r,front_get,other_down t s v e,drop_swap s t v e.symm b r]
    split
    · rw [mul_zero]
    rw [mul_left_comm]
  have t := mt (may_swap s t v e.symm).mp b
  rw [dite_eq_right b,dite_eq_right t,mul_zero,ite_self]
end
end

-- StripMoves
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (i : Big Ω k)
theorem width_all {i : Big Ω k} {j : Term Ω k} (b : amp j i ≠ 0) :
    amp j none ≤ spike i none := by
  rw [spike_none]
  cases i
  · rcases j with a|(s|(⟨t,v⟩|_))
    · rw [free_none];simp
    · simp [amp,atom]
    · simp [amp,tie,atom,inside]
    simp [amp,atom]
  exact b_width b
def target (B : BandFace Ω k) (P : ℤ → Prop) (i : Big Ω k) :=
  strip (K:=ℂ_[p]) (below B i) (fun n => P (n+spike i none))
variable (B : BandFace Ω k) (P : ℤ → Prop) (x : Box ℂ_[p] (BigKey Ω k))
theorem strip_diff (m : Monotone P) (e : x∈strip B P) :
    diff (machine k h) D i x ∈ target (p:=p) B P i := by
  intro v t
  obtain ⟨a,w,b,g,r⟩ := diff_witness (machine k h) D i x v t
  have l : B w.face ∧ P (w.pos none) := e w b
  refine ⟨⟨a,by rw [g] at l;exact l.1⟩,m (a:=w.pos none) ?_ l.2⟩
  rcases r with r|⟨j,y,r⟩
  · rw [r]
    omega
  rw [r,shove]
  have := width_all y
  omega
theorem strip_back (e : x∈target (p:=p) B P i) :
    back D h i x∈strip B P := by
  intro v t
  have a := mt (row_zero ((machine k h).space D) _ _).mp t
  rw [back_get] at a
  split at a
  next b =>
    have m := mt (row_zero _ _ _).mpr (right_ne_zero_of_mul a)
    have l : below B i (descend i v b).face ∧
        P ((descend i v b).pos none+spike i none) := e _ m
    exact ⟨by simpa only [descend,set_twice,set_no b.1] using l.1.2,
      by simpa only [descend,sub_add_cancel] using l.2⟩
  exact (a rfl).elim
end
end

-- TorusRegime
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
abbrev outerD (k : ℕ) := diff (machine k h) D none
variable (B : BandFace Ω k)
set_option maxRecDepth 20000 in
def toric : Principal (fun _ : Unit => outerD D h k) univ
    (strip B (fun t => 7≤t)) (fun _ => target (p:=p) B (fun t => 7≤t) none) where
  L _ := front D h none
  A _ := back D h none
  a := invRate D (none : Big Ω k)
  b := errRate D (none : Big Ω k)
  pa := inv_nonneg D (none : Big Ω k)
  pb := zero_le_one.trans (err_big D (none : Big Ω k))
  one := inv_le D (none : Big Ω k)
  gap := strict_gap D (none : Big Ω k)
  closed := wall_closed _
  comm _ _ _ _ := Commute.refl _
  maps _ _ x e := strip_diff D h none B _ x (fun _ _ d t => le_trans t d) e
  lifts _ _ x e := strip_back D h none B _ x e
  norm _ _ := back_norm D h none
  error _ _ := front_error D h none
  undo _ _ w e := by
    apply front_back D h none
    intro v b
    have t := (e v b).2
    change 7≤v.pos none + (spike none none:ℤ) at t
    rw [spike_none,ite_eq_left rfl] at t
    exact ⟨(e v b).1.1,by omega⟩
  proj _ _ := back_front D h none
  swap _ _ _ _ b := (b (Subsingleton.elim _ _)).elim
theorem toric_solve (x : Box ℂ_[p] (BigKey Ω k)) (e : x∈strip (below B none) (fun t => 0≤t)) :
    ∃ y∈strip B (fun t => 7≤t), ‖y‖≤‖x‖ ∧ outerD D h k y=x := by
  have := box_ultra (I:=BigKey Ω k) (K:=ℂ_[p])
  have t : x∈target (p:=p) B (fun t => 7≤t) none := by
    intro v b
    refine ⟨(e v b).1,?_⟩
    change 7≤v.pos none + (spike none none:ℤ)
    rw [spike_none,ite_eq_left rfl]
    have a : 0≤v.pos none := (e v b).2
    omega
  obtain ⟨y,m,a,b⟩ := (toric D h B).control.solve (v:=fun _ => x)
    ⟨fun _ _ => t,fun _ _ _ _ => rfl⟩ (norm_nonneg x) (fun _ _ => le_rfl)
  exact ⟨y,m,a,b () (mem_univ _)⟩
end
end

-- AffineRegime
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
abbrev derivs (k : ℕ) (t : Blocks Ω k) := diff (machine k h) D (some t)
abbrev outputs (B : BandFace Ω k) (P : ℤ → Prop) (t : Blocks Ω k) :=
  target (p:=p) B P (some t)
variable (B : BandFace Ω k) (P : ℤ → Prop) (S : Finset (Blocks Ω k))
set_option maxRecDepth 20000 in
def regime (m : Monotone P) :
    Principal (derivs D h k) S (strip B P) (outputs (p:=p) B P) where
  L t := front D h (some t)
  A t := back D h (some t)
  a := invRate D (some ((0,Ω.anchor) : Blocks Ω k))
  b := errRate D (some ((0,Ω.anchor) : Blocks Ω k))
  pa := inv_nonneg D (some ((0,Ω.anchor) : Blocks Ω k))
  pb := zero_le_one.trans (err_big D (some ((0,Ω.anchor) : Blocks Ω k)))
  one := inv_le D (some ((0,Ω.anchor) : Blocks Ω k))
  gap := strict_gap D (some ((0,Ω.anchor) : Blocks Ω k))
  closed := wall_closed _
  comm i _ j _ := diff_swap (machine k h) D (some i) (affine_ready _ _) (some j)
  maps i _ x e := strip_diff D h (some i) B P x m e
  lifts i _ x e := strip_back D h (some i) B P x e
  norm i _ := back_norm D h (some i)
  error i _ := front_error D h (some i)
  undo i _ w a := front_back D h (some i) w (fun v b => ⟨(a v b).1.1,inner_nonneg _ _⟩)
  proj i _ := back_front D h (some i)
  swap i _ j _ := back_swap D h i j
theorem affine_solve (m : Monotone P) {v : Blocks Ω k → Box ℂ_[p] (BigKey Ω k)}
    (a : Fits (derivs D h k) S (outputs (p:=p) B P) v) {M : ℝ} (u : 0≤M)
    (l : Minor S v M) :
    ∃ x∈strip (K:=ℂ_[p]) B P, ‖x‖≤M ∧ ∀ i∈S, derivs D h k i x = v i := by
  have := box_ultra (I:=BigKey Ω k) (K:=ℂ_[p])
  exact (regime D h B P S m).control.solve a u l
theorem affine_correct (m : Monotone P) {x : Box ℂ_[p] (BigKey Ω k)} (e : x∈strip B P)
    {M : ℝ} (u : 0≤M) (l : ∀ i∈S, ‖derivs D h k i x‖ ≤ M) :
    ∃ y∈strip B P, ‖x-y‖≤M ∧ ∀ i∈S, derivs D h k i y=0 := by
  have := box_ultra (I:=BigKey Ω k) (K:=ℂ_[p])
  exact (regime D h B P S m).control.correct e u l
end
end

-- TorusRows
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable (x : BigKey Ω k)
def minusSeven : BigKey Ω k where
  face := setAt none false x.face
  pos v := x.pos v - (spike none v:ℤ)
  valid := by
    rintro (_|t)
    · exact Or.inl rfl
    right
    simpa only [set_else (show some t ≠ (none : Big Ω k) by simp),spike_inner,
      reduceCtorEq,ite_false,Nat.cast_zero,sub_zero] using ascending x t
theorem pre_none : (minusSeven x).face none=false := set_self none false x.face
theorem pre_pos : (minusSeven x).pos none=x.pos none-7 := by
  simp [minusSeven,spike_none]
theorem post_pos : (ascend none x).pos none=x.pos none+7 := by
  simp [ascend,shove,spike_none]
theorem pre_post (e : x.face none=false) : minusSeven (ascend none x)=x := by
  apply Key.ext
  · simp only [minusSeven,ascend,raised,set_twice,set_no e]
  funext i
  simp only [minusSeven,ascend,shove,add_sub_cancel_right]
theorem post_pre (e : x.face none=true) : ascend none (minusSeven x)=x := by
  apply Key.ext
  · simp only [minusSeven,ascend,raised,set_twice,set_no e]
  funext i
  simp only [minusSeven,ascend,shove,sub_add_cancel]
theorem pre_cost : degree gain (minusSeven x) ≤ degree gain x + (1344*(Ω.d+1)) := by
  have b (s) : (minusSeven x).pos (some s)=x.pos (some s) := by
    simp [minusSeven,spike_inner]
  simp only [degree,level,Fintype.sum_option,gain,pre_pos,b]
  have hv : (x.pos none-7).natAbs ≤ (x.pos none).natAbs+7 := by omega
  nlinarith only [Nat.mul_le_mul_left (192*(Ω.d+1)) hv]
theorem only_high {j : Term Ω k} (e : j≠chief none) : amp j none ≤ 1 := by
  rcases j with a | (_| (⟨i,v⟩|_))
  · rw [free_none];decide
  · simp [amp,atom]
  · simp [amp,tie,atom,inside]
  exact (e rfl).elim
end
end

-- PreData
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (x : Box ℂ_[p] (BigKey Ω k))
def preData (v : BigKey Ω k) :=
  if v.face none then (amount D (none : Big Ω k))⁻¹*
    ((machine k h).space D).get x (minusSeven v) else 0
theorem pre_bound (v : BigKey Ω k) :
    ‖preData D h x v‖ ≤ ‖((machine k h).space D).val v‖ *
      (base D^192*(base D^(1344*(Ω.d+1))*‖x‖)) := by
  have r := base_pos D
  rw [preData]
  split
  · rw [norm_mul,amount_norm D h]
    apply (mul_le_mul_of_nonneg_left (((machine k h).space D).size x (minusSeven v))
      (show 0 ≤ base D ^ 192 by positivity)).trans
    rw [Chart.norm_space,Chart.norm_space,mul_left_comm (base D^degree (machine k h).r v),
      ← mul_assoc (base D^degree (machine k h).r v),← pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_large D).le (pre_cost v)) (norm_nonneg _))
      (by positivity)
  rw [norm_zero]
  positivity
def takePre := ((machine k h).space D).build (preData D h x) (pre_bound D h x)
theorem pre_read (v : BigKey Ω k) :
    ((machine k h).space D).get (takePre D h x) v=preData D h x v := by
  rw [takePre,Weight.build_get]
end
end

-- LowestTerm
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
def BoundedAt (n : ℤ) (x : Box ℂ_[p] (BigKey Ω k)) :=
  ∀ v, x v ≠ 0 → n ≤ v.pos none
theorem light {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)} (g : BoundedAt n x)
    (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (a : u none<n) :
    read (((machine k h).space D).get x) f u=0 := by
  by_contra t
  obtain ⟨w,y,_,b⟩ := read_witness _ _ t
  have := g w y
  rw [b] at this
  omega
theorem alone {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)} (g : BoundedAt n x)
    (v : BigKey Ω k) (e : v.pos none + 1 < n) (r : v.face none=false) :
    ((machine k h).space D).get (outerD D h k x) v =
      amount D (none : Big Ω k)*((machine k h).space D).get x (ascend none v) := by
  classical
  rw [outerD,diff_get,r,ite_eq_right Bool.false_ne_true,direct,light D h g _ _ (by omega),
    mul_zero,zero_add,sum_eq_single (chief none)]
  · rw [leg]
    exact congrArg (_*·) (read_valid _ (ascend none v).valid)
  · intro j _ t
    have := only_high t
    rw [leg,light D h g _ _ (by rw [shove];omega),mul_zero]
  simp
end
end

-- TorusResidual
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (B : BandFace Ω k) {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)}
abbrev since (n t : ℤ) := n ≤ t
abbrev slab (p : ℕ) [Fact p.Prime] (B : BandFace Ω k) (n : ℤ) :=
  strip (K:=ℂ_[p]) B (since n)
theorem bound_of (a : x∈slab p B n) : BoundedAt n x := fun v e => (a v e).2
theorem pre_mem (a : x∈slab p (below B none) n) :
    takePre D h x ∈ slab p B (n+7) := by
  intro v e
  have m := mt (row_zero ((machine k h).space D) _ _).mp e
  rw [pre_read,preData] at m
  split at m
  next b =>
    have y := mt (row_zero _ _ _).mpr (right_ne_zero_of_mul m)
    have t := a _ y
    have l : n ≤ (minusSeven v).pos none := t.2
    rw [pre_pos] at l
    exact ⟨by simpa only [minusSeven,set_twice,set_no b] using t.1.2,by unfold since;omega⟩
  exact (m rfl).elim
theorem slab_output (a : x∈slab p B (n+7)) :
    outerD D h k x ∈ slab p (below B none) n := by
  have l := strip_diff D h none B (since (n+7)) x (fun _ _ e t => le_trans t e) a
  intro v e
  have r := l v e
  have t : n+7≤v.pos none+(spike none none:ℤ) := r.2
  rw [spike_none,ite_eq_left rfl] at t
  exact ⟨r.1,by unfold since;omega⟩
theorem residual (a : x∈slab p (below B none) n) :
    x-outerD D h k (takePre D h x) ∈ slab p (below B none) (n+1) := by
  have b := pre_mem D h B a
  have l := (slab p (below B none) n).sub_mem a (slab_output D h B b)
  intro v e
  have m := l v e
  refine ⟨m.1,?_⟩
  unfold since
  by_contra c
  have f := m.1.1
  have r := alone D h (bound_of B b) v (by omega) f
  have j : (ascend none v).face none = true := set_self none true v.face
  rw [pre_read,preData,ite_eq_left j,pre_post v f,mul_inv_cancel_left₀ (amount_nz _ _)] at r
  exact e (sub_eq_zero.mpr ((row_same _ _ _ _).mp r).symm)
end
end

-- TorusKernel
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)}
theorem drops_more (g : BoundedAt n x) (m : ∀ v, x v≠0 → v.face none=true)
    (e : outerD D h k x=0) : BoundedAt (n+1) x := by
  intro v b
  by_contra r
  have t := alone D h g (minusSeven v) (by rw [pre_pos];omega) (pre_none v)
  rw [e,Weight.get_zero,post_pre _ (m v b)] at t
  exact b ((row_zero _ _ _).mp ((mul_eq_zero.mp t.symm).resolve_left (amount_nz D _)))
theorem toric_kernel (g : BoundedAt n x) (m : ∀ v, x v≠0 → v.face none=true)
    (e : outerD D h k x=0) : x=0 := by
  have r (j : ℕ) : BoundedAt (n+j) x := by
    induction j with
    | zero => simpa only [Nat.cast_zero,add_zero] using g
    | succ j y =>
      rw [Nat.cast_succ,← add_assoc]
      exact drops_more D h y m e
  apply box_ext
  intro v
  change x v=0
  by_contra b
  have t := r (v.pos none-n+1).toNat v b
  omega
theorem outer_keeps_bound (g : BoundedAt n x) (i : Blocks Ω k) :
    BoundedAt (n-1) (derivs D h k i x) := by
  intro v b
  obtain ⟨_,w,c,_,r⟩ := diff_witness (machine k h) D (some i) x v b
  have l := g w c
  rcases r with r | ⟨j,y,r⟩
  · rw [r] at l
    omega
  rw [r,shove] at l
  have := b_width y
  omega
end
end

-- AllSlab
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (B : BandFace Ω k) {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)}
theorem weaken_slab {r : ℤ} (a : x∈slab p B n) (e : r ≤ n) : x∈slab p B r :=
  fun v b => ⟨(a v b).1,e.trans (a v b).2⟩
theorem solve_neg (m : ℕ) (a : x∈slab p (below B none) (-(m:ℤ))) :
    ∃ y∈slab p B (-(m:ℤ)+7), outerD D h k y=x := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_add] at a ⊢
    obtain ⟨y,b,_,e⟩ := toric_solve D h B x a
    exact ⟨y,b,e⟩
  | succ m ih =>
    have r := residual D h B a
    rw [show -(↑(m+1):ℤ)+1= -(m:ℤ) by omega] at r
    obtain ⟨y,b,e⟩ := ih r
    exact ⟨y+takePre D h x,(slab p B _).add_mem (weaken_slab B b (by omega)) (pre_mem D h B a),
      by rw [map_add,e,sub_add_cancel]⟩
theorem all_slab (a : x∈slab p (below B none) n) :
    ∃ y∈slab p B (min n 0+7), outerD D h k y=x := by
  have t : -(↑(-n).toNat:ℤ)=min n 0 := by omega
  rw [← t]
  exact solve_neg D h B _ (weaken_slab _ a (by omega))
def Relative (x : Box ℂ_[p] (BigKey Ω k)) := ∀ i, derivs D h k i x=0
theorem pre_relative (a : x∈slab p B n) (b : ∀ f, B f → f none=true)
    (r : Relative D h (outerD D h k x)) :
    Relative D h x := by
  intro i
  have t := outer_keeps_bound D h (bound_of B a) i
  apply toric_kernel D h t
  · intro v e
    obtain ⟨_,w,c,g,_⟩ := diff_witness (machine k h) D (some i) x v e
    have m := b _ (a w c).1
    rw [g,raised,set_else (show (none : Big Ω k) ≠ some i from by simp)] at m
    exact m
  have g : Commute (outerD D h k) (derivs D h k i) :=
    diff_swap _ _ _ (affine_ready _ _) _
  rw [← mul_apply_eq_comp,g.eq,mul_apply_eq_comp]
  exact r i
end
end

-- Trim
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable {I K : Type} [NontriviallyNormedField K] {T : Op K I}
open Classical in
theorem trim (h : Tail T) (x : Box K I) {ε : ℝ} (e : 0<ε) :
    ∃ s : Finset I, ∃ y : Box K I, (∀ i, y i=if i∈s then T x i else 0) ∧
      ‖T x-y‖ < ε := by
  classical
  obtain ⟨s,l⟩ := h (ε/(‖x‖+1)) (by positivity)
  refine ⟨s,truncate T s x,trunc_apply _ _ _,?_⟩
  have a := ((T-truncate T s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (trunc_le (by positivity) l) (norm_nonneg _))
  apply a.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_add,mul_one]
  exact lt_add_of_pos_right _ e
variable (B : BandFace Ω k) (x : Box ℂ_[p] (BigKey Ω k))
theorem trim_slab (e : ∀ v, (machine k h).frob D x v≠0 → B v.face)
    {ε : ℝ} (t : 0<ε) :
    ∃ n : ℤ, ∃ y∈slab p B n, ‖(machine k h).frob D x-y‖ < ε := by
  classical
  obtain ⟨s,y,b,l⟩ := trim ((machine k h).tight D).outer x t
  refine ⟨-↑(s.sup depth),y,?_,l⟩
  intro v j
  rw [b] at j
  split at j
  next u =>
    have d : depth v ≤ s.sup depth := le_sup u
    refine ⟨e v j,?_⟩
    rw [depth] at d
    unfold since
    omega
  exact (j rfl).elim
end
end

-- NearRelative
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
theorem fee (k : ℕ) : ∃ C : ℝ, 1≤C ∧ ∀ i, ‖derivs D h k i‖ ≤ C := by
  classical
  let g := fun i => ‖derivs D h k i‖
  refine ⟨1+∑ i,g i,le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _),?_⟩
  exact fun i => (single_le_sum (f:=g) (fun j _ => norm_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
variable {x : Box ℂ_[p] (BigKey Ω k)} (B : BandFace Ω k)
theorem approximate_rel (e : ∃ w, (machine k h).frob D w=x)
    (a : ∀ v, x v≠0 → B v.face) (r : Relative D h x) {ε : ℝ} (t : 0<ε) :
    ∃ n, ∃ y∈slab p B n, Relative D h y ∧ ‖x-y‖<ε := by
  obtain ⟨C,b,u⟩ := fee D h k
  have c := zero_lt_one.trans_le b
  obtain ⟨w,g⟩ := e
  obtain ⟨n,y,m,l⟩ := trim_slab D h B w (by rw [g];exact a)
    (show 0<ε/2/C by positivity)
  rw [g] at l
  have j := (lt_div_iff₀' c).mp l
  have q (i) : ‖derivs D h k i y‖ ≤ ε/2 := by
    have v := (((derivs D h k i).le_opNorm (x-y)).trans
      (mul_le_mul_of_nonneg_right (u i) (norm_nonneg _))).trans j.le
    rwa [map_sub,r i,zero_sub,norm_neg] at v
  obtain ⟨v,z,f,d⟩ := affine_correct D h B (since n) univ
    (fun _ _ e t => le_trans t e) m (show 0≤ε/2 by positivity) (fun i _ => q i)
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  have yx := (le_mul_of_one_le_left (norm_nonneg _) b).trans j.le
  have o := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le yx f)
  rw [sub_add_sub_cancel] at o
  exact ⟨n,v,z,fun i => d i (mem_univ _),o.trans_lt (half_lt_self t)⟩
end
end

-- TorusOnto
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (B : BandFace Ω k) {x : Box ℂ_[p] (BigKey Ω k)}
theorem dense_rel (b : ∀ f, B f → f none=true)
    (e : ∃ w, (machine k h).frob D w=x)
    (a : Marked (below B none) x) (r : Relative D h x) :
    ∀ ε : ℝ, 0<ε → ∃ y∈Stay Set.univ (derivs D h k) B, ‖x-outerD D h k y‖<ε := by
  intro ε t
  obtain ⟨n,v,g,c,l⟩ := approximate_rel D h _ e a r t
  obtain ⟨y,u,m⟩ := all_slab D h B g
  have j := pre_relative D h B u b (by rw [m];exact c)
  exact ⟨y,(stay_iff _ _ _ _).mpr
    ⟨fun i e => (u i e).1,fun i _ => j i⟩,by rw [m];exact l⟩
abbrev bigRoots (k : ℕ) (z : ℂ_[p]) := Root ((machine k h).frob D) z
theorem toric_onto (b : ∀ f, B f → f none=true)
    {z : ℂ_[p]} (hz : z≠0) (g : x∈bigRoots D h k z)
    (a : Marked (below B none) x) (r : Relative D h x) :
    ∃ y∈bigRoots D h k z, Marked B y ∧ Relative D h y ∧ outerD D h k y=x := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  have := R45.eig_finite (machine k h) D hz
  obtain ⟨⟨R⟩,e⟩ := focus ((machine k h).approx D) hz
  have l := dense_rel D h B b (e x g) a r
  obtain ⟨y,u,m,t⟩ := spot_range R g (wide_link h D k none) _
    (stay_proj R (section_frob (machine k h) D B)
      (S:=Set.univ) (A:=derivs D h k) (fun i _ => wide_link h D k (some i))) l
  rw [stay_iff] at u
  exact ⟨y,m,u.1,fun i => u.2 i (Set.mem_univ _),t⟩
end
end

-- RelativeOnto
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (B : BandFace Ω k) {x : Box ℂ_[p] (BigKey Ω k)}
    {S : Finset (Blocks Ω k)} {t : Blocks Ω k}
theorem affine_pre (d : t∉S) (a : Marked (below B (some t)) x)
    (e : ∀ i∈S, derivs D h k i x=0) :
    ∃ y, Marked B y ∧ (∀ i∈S, derivs D h k i y=0) ∧ derivs D h k t y=x := by
  classical
  let v (i : Blocks Ω k) := if i=t then x else 0
  have m (i) (hi : i∈S) : v i=0 := ite_eq_right (show i≠t from fun j => d (j ▸ hi))
  have w : v t=x := ite_eq_left rfl
  have u : Fits (derivs D h k) (insert t S) (outputs (p:=p) B (fun _ => True)) v := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with b | b
      · subst i
        rw [w]
        exact fun j hj => ⟨a j hj,trivial⟩
      rw [m i b]
      exact Submodule.zero_mem _
    intro i hi j hj
    rcases mem_insert.mp hi with c'|b <;> rcases mem_insert.mp hj with c|c
    · rw [c,c']
    · subst i
      rw [w,e _ c,m _ c,map_zero]
    · subst j
      rw [w,e _ b,m _ b,map_zero]
    rw [m _ b,m _ c,map_zero,map_zero]
  have z : Minor (insert t S) v ‖x‖ := by
    intro i _
    simp only [v]
    split
    · exact le_rfl
    simp
  obtain ⟨y,r,_,g⟩ := affine_solve D h B (fun _ => True) _ (fun _ _ _ _ => trivial)
    u (norm_nonneg x) z
  exact ⟨y,fun i b => (r i b).1,fun i b => (g i (mem_insert_of_mem b)).trans (m _ b),
    (g t (mem_insert_self _ _)).trans w⟩
end
end

-- BothOnto
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable (B : BandFace Ω k) {x : Box ℂ_[p] (BigKey Ω k)}
    {S : Finset (Blocks Ω k)} {t : Blocks Ω k}
theorem relative_onto {z : ℂ_[p]} (hz : z≠0) (g : x∈bigRoots D h k z)
    (d : t∉S) (a : Marked (below B (some t)) x)
    (e : ∀ i∈S, derivs D h k i x=0) :
    ∃ y∈bigRoots D h k z, Marked B y ∧ (∀ i∈S, derivs D h k i y=0) ∧
      derivs D h k t y=x := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  obtain ⟨R⟩ := (focus ((machine k h).approx D) hz).1
  obtain ⟨v,b,c,r⟩ := affine_pre D h B d a e
  have l : v∈Stay (S : Set (Blocks Ω k)) (derivs D h k) B := (stay_iff _ _ _ _).mpr ⟨b,c⟩
  have u := stay_proj R (section_frob (machine k h) D B)
      (A:=derivs D h k) (fun i _ => wide_link h D k (some i)) v l
  rw [stay_iff] at u
  exact ⟨_,R.into v,u.1,u.2,by
    exact (R.follows (A:=derivs D h k t) (wide_link h D k (some t)) v).symm.trans
      ((congrArg R.P r).trans (R.fix _ g))⟩
end
end

end OGP.Dw

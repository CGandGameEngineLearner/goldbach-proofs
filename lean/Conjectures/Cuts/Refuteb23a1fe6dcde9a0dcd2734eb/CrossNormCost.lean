import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossPrimeFew
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxControl

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.NormCost.
The scene carries the two colors through restriction, counting and field generation.
The selected segments lie in one oriented rectangle. The motion bounds remain ambient.
-/

/- NormCost -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def prescribed (T : Finset (Place L₀)) (f : Place L₀ → ℕ) : NZ L₀ :=
  ∏ p ∈ T, packet {p} (f p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prescribed_order (T : Finset (Place L₀)) (f : Place L₀ → ℕ) (p : Place L₀) :
    ord p (prescribed T f) = if p ∈ T then f p else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    have h := ord_mul p (I := 1) (J := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [prescribed,prod_empty,Submonoid.coe_one,if_neg (notMem_empty p)]
    omega
  | @insert a T ha ih =>
    rw [prescribed,prod_insert ha,Submonoid.coe_mul]
    change ord p ((packet {a} (f a)).val * (prescribed T f).val) = _
    rw [ord_mul p (nonZeroDivisors.ne_zero
      (packet {a} (f a)).property) (nonZeroDivisors.ne_zero (prescribed T f).property),
      packet_order,ih]
    by_cases hh : p = a
    · subst p; simp [ha]
    simp [hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def back (c : Comparison) := (rotation c)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem back_unit (hc : c ∈ Motion.all P) : ‖back c‖ = 1 := by
  rw [back,norm_inv,rotation,Motion.unit hc,inv_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem back_in (sh : CrossScene P F b X) (hc : c ∈ Motion.all P) : back c ∈ F.K :=
  F.K.inv_mem (rot_in sh hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem back_order (sh : CrossScene P F b X) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (back c) p = -step F (rotation c) p := by
  rw [back,Descent.step,Descent.step,rates_inv (rot_in sh hc),WithZero.log_inv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def recordIdeal (sh : CrossScene P F b X) (Z : ℝ) (u : ℂ) :=
  prescribed (excluded sh ∪ belowLog F.K Z) (plus F u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem record_order (sh : CrossScene P F b X) (Z : ℝ) (u : ℂ) (p : Place F.K) :
    ord p (recordIdeal sh Z u) = if Records sh Z p then plus F u p else 0 := by
  simp only [recordIdeal,prescribed_order,mem_union,belowLog_iff,Records]
  split <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def profileTail (sh : CrossScene P F b X) (u : ℂ) := negative sh u⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Heavy.profile (h : Heavy s₀ c) (sc : Screening s₀) :
    Profile (F := F) (recordIdeal s₀ (exp (0.1*X)) (back c)) (back c)
      (profileTail s₀ (back c)) := by
  refine ⟨back_in s₀ h.pair,back_unit h.pair,nonZeroDivisors.ne_zero
    (recordIdeal _ _ _).property,fun p => ?_⟩
  have hi : (back c)⁻¹ = rotation c := inv_inv _
  simp only [record_order,bit,profileTail,hi,h.negative_iff sc]
  by_cases hh : Records s₀ (exp (0.1*X)) p
  · simp [hh,Outer]
  have ho : Outer s₀ p := hh
  rw [if_neg hh, zero_add,plus,back_order s₀ h.pair]
  by_cases hn : step F (rotation c) p < 0
  · rw [if_pos ⟨ho,hn⟩,(h.at_prime sc ho hn).1]; norm_num
  rw [if_neg (fun he => hn he.2)]
  omega

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def coarseLog (F : StableField) (X : ℝ) :=
  (big 0.00001 X+1) + (F.degree+1)*(big 0.00001 X+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coarseLog_pos (F : StableField) (X : ℝ) : 0 ≤ coarseLog F X := by
  unfold coarseLog big; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem displacement_limit (sh : CrossScene P F b X) (hx : x ∈ P-P) :
    Limited F x (big 0.00001 X+1) := by
  have hh := big_pos' 0.00001 X
  refine ⟨1,one_pos,by rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by positivity),?_⟩
  rw [Nat.cast_one,one_mul,exp_add]
  exact (sh.segment_whole hx).mono (by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (big 0.00001 X)).le])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rotation_limit (sh : CrossScene P F b X) (hc : c ∈ Motion.all P) :
    Limited F (rotation c) (coarseLog F X) ∧ Limited F (back c) (coarseLog F X) := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  have hl := displacement_limit sh (vec_mem' h₁)
  have hr := displacement_limit sh (vec_mem' h₂)
  change Limited F (vec c.2 / vec c.1) _ ∧ Limited F (vec c.2 / vec c.1)⁻¹ _
  rw [inv_div,div_eq_mul_inv,div_eq_mul_inv (vec c.1)]
  exact ⟨hr.mul (limited_inverse hl (vec_ne_zero h₁)),hl.mul (limited_inverse hr (vec_ne_zero h₂))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order_budget :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      orderLimit F (coarseLog F X) ≤ big 0.001 X ∧
      (2*((F.degree+1)*coarseLog F X+2)+1)^F.degree ≤ big 0.001 X := by
  apply uniform_field (by norm_num)
  intro F hf
  unfold orderLimit coarseLog
  rw [eventually_and]; constructor <;> ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))

structure Checked (sh : CrossScene P F b X) (c : Comparison) : Prop where
  pair : c ∈ Motion.all P
  src : Clean sh (vec c.1)
  dst : Clean sh (vec c.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def doubleRecord (sh : CrossScene P F b X) (Z : ℝ) (c : Comparison) :=
  (record sh Z c.1, record sh Z c.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem by_records {c' : Comparison} (hc : Checked s₀ c) (hc' : Checked s₀ c')
    (he : doubleRecord s₀ Z c = doubleRecord s₀ Z c') (hp : Records s₀ Z p₀) :
    step F (rotation c) p₀ = step F (rotation c') p₀ := by
  obtain ⟨hl,hr,_⟩ := mem_comparisons.mp hc.pair
  obtain ⟨hl',hr',_⟩ := mem_comparisons.mp hc'.pair
  rw [rot_order s₀ hc.pair,rot_order s₀ hc'.pair]
  exact congrArg₂ (·-·)
    (record_eq (general_off hr) (general_off hr') hc.dst hc'.dst (congrArg Prod.snd he) hp)
    (record_eq (general_off hl) (general_off hl') hc.src hc'.src (congrArg Prod.fst he) hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem double_bound (ha : 0.025 ≤ a) (hu : a ≤ 1) (hc : 0.051 < d) (hd : a+0.012 < d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
        ((S.image (doubleRecord sh (exp (a*X)))).card:ℝ) ≤ (big d X)^2 := by
  filter_upwards [record_limit ha hu hc hd] with X hx P F b sh S h
  let I := P.offDiag.filter (fun t => Clean sh (vec t))
  let A := I.image (record sh (exp (a*X)))
  have hh : (A.card:ℝ) ≤ big d X :=
    hx P F b sh I ((filter_subset ..).trans product_off) (fun _ ht => (mem_filter.mp ht).2)
  have hs : S.image (doubleRecord sh (exp (a*X))) ⊆ A ×ˢ A := by
    intro v hv
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hv
    obtain ⟨hl,hr,_⟩ := mem_comparisons.mp (h c hc').pair
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hl,(h c hc').src⟩),
      mem_image_of_mem _ (mem_filter.mpr ⟨hr,(h c hc').dst⟩)⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.deg' (sh : CrossScene P F b X) : (F.degree:ℝ) ≤ exp (0.001*X) :=
  sh.deg.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_information :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      (∀ c ∈ S, Limited F (rotation c) (exp (2*X))) → Bounds.Information P S F X := by
  have hh : ∀ᶠ X in atTop, (big 0.07 X)^2+1 ≤ big 0.11 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [double_bound (a := 0.025) (d := 0.07) le_rfl (by norm_num)
    (by norm_num) (by norm_num),hh] with X hR ht P F b sh S hc hl
  refine ⟨sh.deg',fun _ h => (hc _ h).pair,hl,le_trans (add_le_add_left
    (le_trans (Nat.cast_le.mpr (Classes.image_refine ?_)) (hR _ _ _ sh _ hc)) _) ht⟩
  intro c h c' h' he
  funext p
  simp only [Function.comp_apply,early]
  split
  next hh =>
    have hp : Records sh (exp (0.025*X)) p := .inr
      (((log_le_iff_le_exp (Counting.rat_pos _)).mpr hh).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by norm_num) sh.xp)))
    have h₁ := (hc c h).pair
    have h₂ := (hc c' h').pair
    exact (step_iff (rot_in sh h₁) (rot_in sh h₂) (nz_of_unit (Motion.unit h₁))
      (nz_of_unit (Motion.unit h₂))).mp (by_records (hc _ h) (hc _ h') he hp)
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem record_same {c' : Comparison} (hc : Checked s₀ c) (hc' : Checked s₀ c')
    (he : doubleRecord s₀ Z c = doubleRecord s₀ Z c') :
    recordIdeal s₀ Z (back c) = recordIdeal s₀ Z (back c') := by
  apply Subtype.ext
  refine ord_ext (nonZeroDivisors.ne_zero (recordIdeal _ _ _).property)
    (nonZeroDivisors.ne_zero (recordIdeal _ _ _).property) (fun p => ?_)
  rw [record_order,record_order]
  split
  next hp => rw [plus,plus,back_order s₀ hc.pair,back_order s₀ hc'.pair,by_records hc hc' he hp]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem profile_same {B₀ : Ideal (𝓞 F.K)} (h : Nonreal F)
    (hu : Profile B₀ u T₀) (hv : Profile B₀ v S₀)
    (he : (packet T₀ 1).val = (packet S₀ 1).val) : rates F u = rates F v := by
  have ht : plus F u = plus F v := by
    funext p
    rw [hu.balance,hv.balance,bit,bit,← packet_order,← packet_order,he]
  funext p
  apply (step_iff hu.field hv.field (nz_of_unit hu.unit) (nz_of_unit hv.unit)).mp
  rw [step_plus h hu.field hu.unit,step_plus h hv.field hv.unit,ht]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packet_log (T : Finset (Place L₀)) :
    logN (packet T 1).val = price T := by
  change log (sizeI (packet T 1)) = _
  rw [packet_size,log_exp,Nat.cast_one,one_mul]

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_packets :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
     ∀ (S : Finset Comparison) (T : Comparison → Finset (Place F.K)),
       (∀ c ∈ S, price (T c) ≤ exp X) →
       ((S.image (fun c => (packet (T c) 1).val)).card:ℝ) ≤ big 1.01 X := by
  have ht : ∀ᶠ X : ℝ in atTop, exp X + (24+16*(exp X+1))*exp (0.00001*X) ≤ exp (1.01*X) := by
    have h : ∀ᶠ X : ℝ in atTop, exp (1*X) + (24+16*(exp (1*X)+1))*exp (0.00001*X) ≤ exp (1.01*X) := by
      with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    simpa only [one_mul] using h
  filter_upwards [ht] with X h F hd S T he
  refine le_trans (Counting.ideal_count (exp_pos X).le ?_) (exp_le_exp.mpr (le_trans ?_ h))
  · intro I hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    exact ⟨nonZeroDivisors.ne_zero (packet (T c) 1).property, (packet_log _).le.trans (he c hc)⟩
  unfold Counting.bonus
  apply add_le_add_right
  exact mul_le_mul (by linarith [log_le_sub_one_of_pos (show 0 < exp X+1 by positivity)])
    hd (Nat.cast_nonneg _) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def SmallList (X : ℝ) (S : Finset Comparison) :=
  ((S.image rotation).card:ℝ) ≤ big 1.1 X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem list_bound :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      ∀ (T : Comparison → Finset (Place F.K)),
      (∀ c ∈ S, price (T c) ≤ exp X) →
      (∀ c ∈ S, ∀ c' ∈ S, doubleRecord sh (exp X) c = doubleRecord sh (exp X) c' →
        (packet (T c) 1).val = (packet (T c') 1).val →
        rates F (back c) = rates F (back c')) → SmallList X S := by
  have hh : ∀ᶠ X in atTop, big 1.02 X ^ 2 * (big 1.01 X * big 0.001 X) ≤ big 1.1 X := by
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [double_bound (a := 1) (d := 1.02) (by norm_num) le_rfl
    (by norm_num) (by norm_num),count_packets,order_budget,hh] with X hR hp ho ht
  intro P F b sh S hc T he hr
  have hl : (S.image rotation).card ≤ (S.image back).card :=
    Classes.image_refine (fun _ _ _ _ h => inv_injective h)
  have hd := hR _ _ _ sh S hc
  rw [one_mul] at hd
  refine (Nat.cast_le.mpr hl).trans (le_trans (image_by back hd
    (mul_nonneg (big_pos' ..).le (big_pos' ..).le) ?_) ht)
  intro V hv hv'
  refine image_by back (hp F sh.deg V T (fun _ h => he _ (hv h))) (big_pos' ..).le ?_
  intro U hu hu'
  refine le_trans (order_size (coarseLog_pos F X) ?_ ?_) (ho F sh.deg).1
  · intro u h
    obtain ⟨c,hc',rfl⟩ := mem_image.mp h
    have hm := (hc _ (hv (hu hc'))).pair
    exact ⟨nz_of_unit (back_unit hm),(rotation_limit sh hm).2⟩
  · intro u h v h'
    obtain ⟨c,hc',rfl⟩ := mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    exact hr _ (hv (hu hc')) _ (hv (hu hq)) (hv' _ (hu hc') _ (hu hq)) (hu' _ hc' _ hq)

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem outer_list :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      (∀ c ∈ S, Heavy sh c) →
      (∀ c ∈ S, price (negative sh (rotation c)) ≤ exp X) → SmallList X S := by
  filter_upwards [list_bound, screening] with X h hs P F b sh S hc ht hp
  refine h P F b sh S hc (fun c => negative sh (rotation c)) hp ?_
  intro c h₁ c' h₂ he hq
  have hr := (ht c h₁).profile (hs P F b sh)
  have hr' := (ht c' h₂).profile (hs P F b sh)
  have hh : recordIdeal sh (exp (0.1*X)) (back c) = recordIdeal sh (exp (0.1*X)) (back c') := by
    apply Subtype.ext
    refine ord_ext (nonZeroDivisors.ne_zero (recordIdeal _ _ _).property)
      (nonZeroDivisors.ne_zero (recordIdeal _ _ _).property) (fun p => ?_)
    rw [record_order,record_order]
    split
    next hp =>
      have ha := record_mono sh (exp_le_exp.mpr (mul_le_of_le_one_left sh.xp (by norm_num))) hp
      rw [plus,plus,back_order sh (hc _ h₁).pair,back_order sh (hc _ h₂).pair,
        by_records (hc _ h₁) (hc _ h₂) he ha]
    rfl
  rw [hh] at hr
  refine profile_same sh.nonreal hr hr' ?_
  simpa only [profileTail,back,inv_inv] using hq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_list :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      (∀ c ∈ S, ∀ p, ¬ Records sh (exp X) p → step F (rotation c) p = 0) →
      SmallList X S := by
  filter_upwards [list_bound] with X h P F b sh S hc hp
  refine h P F b sh S hc (fun _ => ∅) (by simp [price, (exp_pos X).le]) ?_
  intro c h₁ c' h₂ he _
  funext p
  have h₁' := (hc _ h₁).pair
  have h₂' := (hc _ h₂).pair
  apply (step_iff (back_in sh h₁') (back_in sh h₂')
    (nz_of_unit (back_unit h₁')) (nz_of_unit (back_unit h₂'))).mp
  rw [back_order sh h₁',back_order sh h₂']
  by_cases hh : Records sh (exp X) p
  · exact congrArg Neg.neg (by_records (hc _ h₁) (hc _ h₂) he hh)
  rw [hp _ h₁ _ hh,hp _ h₂ _ hh]

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_group {α β : Type*} [DecidableEq β] {A : Finset α} {f : α → β} {g : α → ℝ}
    (ha : ((A.image f).card:ℝ) ≤ C) (hb : 0 ≤ R)
    (h : ∀ y ∈ A.image f, ∀ B ⊆ A, (∀ x ∈ B, f x = y) → ∑ x ∈ B, g x ≤ R) :
    ∑ x ∈ A, g x ≤ C * R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [← nsmul_eq_mul,← sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem f h)]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ hy =>
    h _ hy _ (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def poolTag (sh : CrossScene P F b X) (u : ℂ) :=
  (recordIdeal sh (exp (0.1*X)) u, Rotation.flags F u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pool_count :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
       (((S.image back).image (poolTag sh)).card:ℝ) ≤ big 0.14 X := by
  have hh : ∀ᶠ X in atTop, big 0.12 X^2 * big 0.001 X ≤ big 0.14 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [hh,double_bound (a := 0.1) (d := 0.12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),order_budget] with X hx hr ho P F b sh S hc
  let A := (S.image back).image (recordIdeal sh (exp (0.1*X)))
  let B := (S.image back).image (Rotation.flags F)
  have ha : (A.card:ℝ) ≤ (big 0.12 X)^2 := by
    unfold A; rw [image_image]
    exact le_trans (Nat.cast_le.mpr (Classes.image_refine
      (fun x hx y hy he => record_same (hc _ hx) (hc _ hy) he))) (hr _ _ _ sh S hc)
  have hb : (B.card:ℝ) ≤ big 0.001 X := by
    refine le_trans (flag_card (coarseLog_pos F X) ?_) (ho F sh.deg).2
    intro u hu
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hu
    have hm := (hc _ hc').pair
    exact ⟨nz_of_unit (back_unit hm),(rotation_limit sh hm).2⟩
  have hs : (S.image back).image (poolTag sh) ⊆ A ×ˢ B := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_image_of_mem _ hu, mem_image_of_mem _ hu⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact le_trans (mul_le_mul ha hb (Nat.cast_nonneg _) (sq_nonneg _)) hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.disc_max :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (_ : CrossScene P F b X),
      delta F.K ≤ big 0.01 X := by
  filter_upwards [scene_costs] with X h P F b sh
  refine le_trans (prepared_discr sh.toPrepared) (le_trans (h F sh.deg).2.2.2 ?_)
  exact exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))

structure Costly (sh : CrossScene P F b X) (c : Comparison) : Prop where
  clean : Checked sh c
  heavy : Heavy sh c
  sound : Sound sh c.1
  large : exp X ≤ price (negative sh (rotation c))

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tail_back (sh : CrossScene P F b X) (c : Comparison) :
    profileTail sh (back c) = negative sh (rotation c) := by rw [profileTail,back,inv_inv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem costly_weight (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      exp (0.8*X) ≤ delta F.K → ∀ S : Finset Comparison, (∀ c ∈ S, Costly sh c) →
        ∑ u ∈ S.image back, exp (-price (profileTail sh u)) ≤ dust 0.4 X := by
  have he : ∀ᶠ X in atTop, exp (b*X) ≤ big 0.01 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  have hj : ∀ᶠ X in atTop, big 0.14 X * dust 0.5 X ≤ dust 0.4 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [weighted,CrossScene.disc_max,screening,pool_count,he,hj]
    with X hw hm hs hc he hj P F sh hd S ha
  have ht := hs P F b sh
  refine le_trans (sum_group (hc P F b sh S (fun c h => (ha c h).clean))
    (dust_pos ..).le ?_) hj
  intro y _ V hv hy
  have hl : (expLen X:ℝ) ≤ exp (0.005*X) :=
    (len_le X).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))
  refine hw F sh.deg' sh.nonreal hd (hm P F b sh) (expLen X) hl V y.1.val
    (profileTail sh) ?_ ?_ ?_ ?_
  · intro u hu v hv'
    exact congrArg Prod.snd ((hy u hu).trans (hy v hv').symm)
  · intro u hu
    have hh : recordIdeal sh (exp (0.1*X)) u = y.1 := congrArg Prod.fst (hy u hu)
    rw [← hh]
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    exact (ha c hc).heavy.profile ht
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    rw [tail_back]
    exact ((ha _ hc).heavy.ready (ha _ hc).sound).few
  intro u hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
  rw [tail_back]
  exact ⟨(ha _ hc).large,((ha _ hc).heavy.price_limit ht (ha _ hc).sound).2.trans he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sources (S : Finset Comparison) := S.image (fun c => vec c.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sources_sub (hs : S ⊆ Motion.all P) : sources S ⊆ P-P := by
  intro u hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  exact vec_mem' (mem_comparisons.mp (hs hc)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem comparison_bound (hs : S ⊆ Motion.all P)
    (hr : ∀ c ∈ S, ∀ e ∈ S, rotation c = rotation e) :
    (S.card:ℝ) ≤ ((sources S).card:ℝ) * (P.card:ℝ)^2 := by
  let f := fun c : Comparison => (vec c.1,c.1.1,c.2.1)
  have hm : S.image f ⊆ sources S ×ˢ (P ×ˢ P) := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hr,_⟩ := mem_comparisons.mp (hs hc)
    exact mem_product.mpr ⟨mem_image_of_mem _ hc,
      mem_product.mpr ⟨(mem_offDiag.mp hl).1,(mem_offDiag.mp hr).1⟩⟩
  have hj : Set.InjOn f (S:Set Comparison) := by
    intro c hc d hd he
    obtain ⟨hv,h₁,h₂⟩ : vec c.1 = vec d.1 ∧ c.1.1 = d.1.1 ∧ c.2.1 = d.2.1 := by
      simpa only [f,Prod.mk.injEq] using he
    have ht : vec c.2 = vec d.2 := by
      rw [← rot_vec (hs hc),← rot_vec (hs hd),hv,hr _ hc _ hd]
    exact Prod.ext (Prod.ext h₁ (by rw [← vec_expr c.1,← vec_expr d.1,h₁,hv]))
      (Prod.ext h₂ (by rw [← vec_expr c.2,← vec_expr d.2,h₂,ht]))
  rw [← card_image_of_injOn hj,sq,← Nat.cast_mul,← Nat.cast_mul,← card_product,← card_product]
  exact Nat.cast_le.mpr (card_le_card hm)

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_cost (sc : Screening s₀) (h : ∀ c ∈ S, Costly s₀ c)
    (hu : u ∈ S.image back) {V : Finset Comparison} (hv : V ⊆ S) (he : ∀ c ∈ V, back c = u) :
    (V.card:ℝ) ≤ budget X^2 * (P.card:ℝ)^3 * exp (-price (profileTail s₀ u)) := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  have hs : V ⊆ Motion.all P := fun _ hh => (h _ (hv hh)).heavy.pair
  have hr : ∀ d ∈ V, rotation d = rotation c := fun d hd => inv_injective (he d hd)
  have ht := ((h c hc).heavy.price_limit sc (h c hc).sound).1
  rw [tail_back]
  refine (comparison_bound hs (fun d hd e hy => (hr d hd).trans (hr _ hy).symm)).trans ?_
  have hw : ∀ x ∈ sources V, x ≠ 0 → ∀ p ∈ negative s₀ (rotation c), ((1:ℕ):ℤ) ≤ step F x p := by
    intro x hx _ p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    have hh := (h d (hv hd)).heavy.ratio p
    rw [hr d hd] at hh
    have hn := (mem_filter.mp hp).2
    omega
  refine (mul_le_mul_of_nonneg_right (sc.screen.pay ht (sources_sub hs) hw) (sq_nonneg _)).trans ?_
  rw [Nat.cast_one,neg_mul,one_mul]
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem costly_count (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      exp (0.8*X) ≤ delta F.K → ∀ S : Finset Comparison, (∀ c ∈ S, Costly sh c) →
        (S.card:ℝ) ≤ dust 0.3 X * (P.card:ℝ)^3 := by
  have hh : ∀ᶠ X in atTop, budget X^2 * dust 0.4 X ≤ dust 0.3 X := by
    unfold budget; ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [costly_weight b,screening,hh] with X hw hs hx P F sh hd S ha
  have ht := mul_le_mul_of_nonneg_left (hw P F sh hd S ha)
    (by positivity : 0 ≤ budget X^2 * (P.card:ℝ)^3)
  rw [Finset.mul_sum,mul_right_comm] at ht
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right hx (by positivity)))
  exact cover_sum (fun c u => back c = u) (fun _ h => ⟨_,mem_image_of_mem back h,rfl⟩) _
    (fun u hu _ hv he => one_cost (hs _ _ _ sh) ha hu hv he)

end BiInitial

end Signal
end Erdos89.Rotation

end
end


/- LargeDiscriminant -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_height (sh : CrossScene P F b X) (hs : S ⊆ Motion.all P)
    (hc : c ∈ Motion.all P) (hr : ∀ d ∈ S, rotation d = rotation c)
    (hh : ¬ Limited F (rotation c) (exp (2*X))) (hx : 10 ≤ exp (2*X)) :
    (S.card:ℝ) ≤ exp (53 * exp (0.00001*X) - exp (2*X)/4) * (P.card:ℝ)^3 := by
  have hl : exp (exp (2*X)/4) ≤ (sh.chart.M sh.o:ℝ) := by
    refine le_trans (exp_le_exp.mpr ?_) sh.long
    exact (div_le_self (exp_pos _).le (by norm_num)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))
  have ht : ∀ x ∈ sources S, rotation c * x + 0 ∈ P-P := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    rw [← hr _ hd,add_zero,rot_vec (hs hd)]
    exact vec_mem' (mem_comparisons.mp (hs hd)).2.1
  have he := diff_overlap sh.small (chart_run sh.chart sh.o) (sources_sub hs) ht
    (rot_in sh hc) (nz_of_unit (Motion.unit hc)) hx hl hh
  refine (comparison_bound hs (fun d hd e h => (hr _ hd).trans (hr _ h).symm)).trans
    ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_)
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith only [sh.doubling])) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SmallList.mono (h : SmallList X S) {S' : Finset Comparison} (hs : S' ⊆ S) :
    SmallList X S' := le_trans (Nat.cast_le.mpr (card_le_card (image_mono _ hs))) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem height_discard :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (_sh : CrossScene P F b X)
      (S : Finset Comparison), S ⊆ Motion.all P → SmallList X S →
      (∀ c ∈ S, ¬ Limited F (rotation c) (exp (2*X))) →
        (S.card:ℝ) ≤ dust 1 X * (P.card:ℝ)^3 := by
  have hx : ∀ᶠ X : ℝ in atTop, 10 ≤ exp (2*X) := by with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have ht : ∀ᶠ X : ℝ in atTop,
      4 * (exp (1.1*X) + 53 * exp (0.00001*X) + exp (1*X)) ≤ exp (2*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [ht,hx] with X hh hx P F b sh S hs hn hc
  have hm : big 1.1 X * exp (53*exp (0.00001*X)-exp (2*X)/4) ≤ dust 1 X := by
    unfold big dust; rw [← exp_add,exp_le_exp]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [mul_assoc]
  refine count_by (fun _ h => mem_image_of_mem rotation h) hn (by positivity) ?_
  intro V hv hr
  rcases V.eq_empty_or_nonempty with h|⟨c,hc'⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  exact one_height sh (hv.trans hs) (hs (hv hc')) (fun _ h => hr _ h c hc') (hc _ (hv hc')) hx

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

structure Choices (P : Finset ℂ) (D E : Finset Segment) (b X ω : ℝ) : Prop where
  pos : exp (-b*X) ≤ ω
  passing : exp (0.4*X) ≤ ω * √(L P.card)
  pairs : D ⊆ P ×ˢ P
  retain : E ⊆ D
  basic : Bounds.coarse P D ω 2 X
  soft : Bounds.fine P D ω X
  kept : ω * (1/20) * (P.card:ℝ)^2 ≤ E.card

structure Coding [DecidableEq α] (sh : CrossScene P F b X) (E : Finset Segment)
    (ω : ℝ) (col : Segment → α) (S : Finset Comparison) : Prop where
  cross : E ⊆ sh.rect
  count : ((E.image col).card:ℝ) ≤ Cross661.count sh.few.A sh.few.B * exp (0.04*X)
  valid : ∀ c ∈ S, Checked sh c
  few : SmallList X S
  loss : ((comparisons E col \ S).card:ℝ) ≤ ω * exp (0.2*X) * (P.card:ℝ)^3

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dust_linear (ha : 0 < a) (b : ℝ) :
    ∀ᶠ X in atTop, dust a X ≤ exp (-b*X) := by
  have hh : ∀ᶠ X : ℝ in atTop, b*X ≤ exp (a*X) := by with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith)); assumption
  filter_upwards [hh] with X hx
  exact exp_le_exp.mpr (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.nbig :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (_ : CrossScene P F b X),
      big 9 X < (P.card:ℝ) := by
  have hh : ∀ᶠ X in atTop, 2*big 9 X + 1 ≤ big 10 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [hh] with X hx P F b sh
  have ht : big 10 X ≤ big b X := exp_le_exp.mpr
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) sh.xp))
  linarith only [hx,ht,sh.total]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem color_box (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (D E : Finset Segment) (ω : ℝ), Choices P D E b X ω →
      ∀ (α : Type) (_ : DecidableEq α) (col : Segment → α) (S : Finset Comparison),
      Coding sh E ω col S → Bounds.CrossYields sh.few.A sh.few.B F X (1/40) := by
  have hh : ∀ᶠ X : ℝ in atTop, exp (0.2*X) + 1 ≤ exp (0.22*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [Bounds.cross_first_transfer (C := 2) (c₀ := 1/20) (by norm_num) (by norm_num),
    initial_information,height_discard,CrossScene.nbig,dust_linear (a := 1) (by norm_num) b,hh]
    with X hf hi ht hn hd hx P F sh D E ω he α i col S hc
  let S' := S.filter fun c => Limited F (rotation c) (exp (2*X))
  have hp : 0 < ω := lt_of_lt_of_le (exp_pos _) he.pos
  have hl : ((S \ S').card:ℝ) ≤ dust 1 X * (P.card:ℝ)^3 := by
    refine ht _ _ _ sh _ (fun _ h => (hc.valid _ (mem_sdiff.mp h).1).pair)
      (hc.few.mono sdiff_subset) ?_
    intro c h hx
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hx⟩)
  have ha : ((comparisons E col \ S').card:ℝ) ≤ ω * exp (0.22*X) * (P.card:ℝ)^3 := by
    have hs : comparisons E col \ S' ⊆ (comparisons E col \ S) ∪ (S \ S') := by
      intro c h
      obtain ⟨hu,hv⟩ := mem_sdiff.mp h
      by_cases hy : c ∈ S
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hv⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hy⟩)
    refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))) ?_
    rw [Nat.cast_add]
    refine le_trans (add_le_add hc.loss hl) ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left hx hp.le)) (by positivity)
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (hd.trans he.pos)
  have ho := hi P F b sh S' (fun _ h => hc.valid _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have hrect : E ∩ (sh.few.A ×ˢ sh.few.B) = E := inter_eq_left.mpr hc.cross
  have hhits : ω * (1/20) * (P.card : ℝ)^2 ≤ Passing.hits E (sh.few.A ×ˢ sh.few.B) := by
    rw [Passing.hits, hrect]
    exact he.kept
  have hC : Bounds.BiData P sh.few.A sh.few.B F X ω 2 D E S' := by
    refine ⟨sh.card, sh.count_bound, hn P F b sh, ⟨_,exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) sh.xp),⟨sh.toLayout⟩⟩,hp,he.passing,
      he.pairs,he.retain,he.basic,he.soft,ho,?_⟩
    rw [hrect]
    exact Initial.by_cross_colors col hc.count ha hp.le
  have hbox := hf P sh.few.A sh.few.B F ω D E S' hC sh.left_nonempty sh.right_nonempty
    sh.few.disjoint sh.few.whole hhits
  simpa only [show (1/20 : ℝ) / 2 = 1/40 by norm_num] using hbox

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trivial_pass (P : Finset ℂ) (D : Finset Segment) (hh : 1 ≤ ω*C)
    (he : 0 ≤ ε) (hw : 0 ≤ ω) : Passing.Upper P D ω C ε := by
  intro A _ B _
  have ht : Passing.hits D (A ×ˢ B) ≤ ((A ×ˢ B).card:ℝ) := Nat.cast_le.mpr
    (card_le_card inter_subset_right)
  rw [card_product,Nat.cast_mul] at ht
  refine le_trans ht ?_
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hh)
      (Nat.cast_nonneg _)) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.sqrt_size (sh : CrossScene P F b X) : √(L P.card) = exp ((b/2)*X) := by
  rw [sh.log_size]
  have hh : exp (b*X) = (exp (b/2*X))^2 := by rw [sq,← exp_add]; ring_nf
  rw [hh,sqrt_sq (exp_pos _).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.full (sh : CrossScene P F b X) (hs : E ⊆ P.offDiag)
    (he : (1:ℝ) * (1/20) * (P.card:ℝ)^2 ≤ E.card) :
    Choices P (P ×ˢ P) E b X 1 := by
  have hb : 0 < b := by linarith [sh.large]
  have hx := sh.xp
  refine ⟨exp_le_one_iff.mpr ?_,?_,Subset.rfl,hs.trans product_off,?_,?_,he⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hx
  · rw [one_mul,sh.sqrt_size]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) hx)
  · exact trivial_pass P _ (by norm_num) (mul_self_nonneg _) zero_le_one
  exact trivial_pass P _ (by rw [one_mul]; exact big_one' ..) (exp_pos _).le zero_le_one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_constant (ha : 0 < a) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, exp (-a*X) ≤ C := by
  have hh : ∀ᶠ X : ℝ in atTop, C⁻¹ ≤ exp (a*X) := by
    filter_upwards [eventually_ge_atTop (C⁻¹/a)] with X h
    exact ((div_le_iff₀' ha).mp h).trans (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _))
  filter_upwards [hh] with X h
  rw [neg_mul,exp_neg]
  exact (inv_le_comm₀ (exp_pos _) hc).mpr h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unsound_cost (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (D : Finset Segment), D ⊆ P.offDiag → (∀ s ∈ D, ¬ Sound sh s) →
        (D.card:ℝ) ≤ (1/5) * (P.card:ℝ)^2 := by
  filter_upwards [safe_discard b, high_cost b, dust_linear (a := 0.007) (by norm_num) 0.003,
    small_constant (a := 0.003) (C := 1/10) (by norm_num) (by norm_num)]
    with X hs hh hx he P F sh D hd ht
  have hm : dust 0.007 X + exp (-0.003*X) ≤ 1/5 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [add_mul]
  refine either_count (fun s => ¬ Safe sh s)
    (fun s => expLen X < (markedAt F (channels sh) s).card)
    (fun _ h => hs _ _ sh _ (h.trans hd)) (fun _ h => hh _ _ sh _ (h.trans (hd.trans product_off))) ?_
  intro s h
  by_contra! hr
  exact ht s h ⟨hr.1,hr.2⟩

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ordinary (sh : CrossScene P F b X) := sh.rect.filter (Sound sh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem many_ordinary (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      Choices P (P ×ˢ P) (ordinary sh) b X 1 := by
  filter_upwards [unsound_cost b] with X h P F sh
  have hs : ordinary sh ⊆ sh.rect := filter_subset ..
  have hl := h P F sh _ ((sdiff_subset (s := sh.rect) (t := ordinary sh)).trans sh.rect_off)
    (fun _ hd ht => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,ht⟩))
  refine sh.full (hs.trans sh.rect_off) ?_
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add, sh.card_rect] at he
  linarith only [hl, he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def light (sh : CrossScene P F b X) :=
  (comparisons (ordinary sh) lengthOf).filter fun c =>
    Heavy sh c ∧ price (negative sh (rotation c)) ≤ exp X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordinary_checked (h : c ∈ comparisons (ordinary s₀) lengthOf) :
    Checked s₀ c ∧ Sound s₀ c.1 := by
  obtain ⟨hl,hr,he⟩ := mem_comparisons.mp h
  have ha := (mem_filter.mp hl).2
  have hb := (mem_filter.mp hr).2
  exact ⟨⟨mem_comparisons.mpr ⟨ha.safe.off,hb.safe.off,he⟩,ha.safe.clean,hb.safe.clean⟩,ha⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plain_loss (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      exp (0.8*X) ≤ delta F.K →
        ((comparisons (ordinary sh) lengthOf \ light sh).card:ℝ) ≤
          1 * exp (0.2*X) * (P.card:ℝ)^3 := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  have hh : ∀ᶠ X : ℝ in atTop, exp (0.10*X)+1 ≤ exp (0.2*X) := by with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [short_band hC (zero_le_one.trans hc),costly_count b,hh] with X hb ht hx P F sh hd
  have hm : exp (0.10*X) + dust 0.3 X ≤ exp (0.2*X) := add_le_add le_rfl
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)) |>.trans hx
  rw [one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [add_mul]
  refine either_count (fun c => mass P (ofPair c) ≤ big 0.09 X) (Costly sh)
    (fun V hv => hb _ _ (fun _ h => (ordinary_checked (mem_sdiff.mp (hv h)).1).1.pair))
    (fun V _ => ht P F sh hd V) ?_
  intro c h
  obtain ⟨hc',he⟩ := mem_sdiff.mp h
  obtain ⟨hs,hr⟩ := ordinary_checked hc'
  by_cases hh : mass P (ofPair c) ≤ big 0.09 X
  · exact .inl hh
  have hH : Heavy sh c := ⟨hs.pair,hr.safe,le_of_not_ge hh⟩
  exact .inr ⟨hs,hH,hr,le_of_not_ge fun hq => he (mem_filter.mpr ⟨hc',hH,hq⟩)⟩

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_discriminant (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      exp (0.8*X) ≤ delta F.K → Bounds.CrossYields sh.few.A sh.few.B F X (1/40) := by
  filter_upwards [color_box b,plain_loss b,many_ordinary b,outer_list] with
    X hc he ha hl P F sh hd
  refine hc P F sh _ _ _ (ha P F sh) ℝ inferInstance lengthOf (light sh)
    ⟨filter_subset ..,?_,?_,?_,he P F sh hd⟩
  · exact (sh.rect_count (show ordinary sh ⊆ sh.rect from filter_subset ..)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_exp_iff.mpr (mul_nonneg (by norm_num) sh.xp)))
  · intro c h
    exact (ordinary_checked (mem_filter.mp h).1).1
  exact hl P F b sh _ (fun _ h => (ordinary_checked (mem_filter.mp h).1).1)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)

end BiInitial

end Signal
end Erdos89.Rotation

end
end

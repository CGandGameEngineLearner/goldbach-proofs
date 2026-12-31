import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxOrderRegisters
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxControl

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: use the common model and the mixed part of the comparison family.
-/

/- CommonModel -/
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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def returns (P : Finset ℂ) (u : ℂ) := (P-P).filter fun x => x ≠ 0 ∧ u*x ∈ P-P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev countReturns (P : Finset ℂ) (u : ℂ) : ℝ := (returns P u).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem feature_count {Γ : Finset Motion} (hu : ∀ g ∈ Γ, g.u ∈ U) :
    (((Γ.sigma fun g => (domain P g).offDiag).image feature).card:ℝ) ≤
      ∑ u ∈ U, countReturns P u := by
  have h : (Γ.sigma fun g => (domain P g).offDiag).image feature ⊆
      U.biUnion fun u => ({u}:Finset ℂ) ×ˢ returns P u := by
    apply image_subset_iff.mpr
    rintro ⟨g,s⟩ ht
    obtain ⟨hg,hs⟩ := mem_sigma.mp ht
    obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp hs
    obtain ⟨hx,hx'⟩ := mem_domain.mp h₁
    obtain ⟨hy,hy'⟩ := mem_domain.mp h₂
    refine mem_biUnion.mpr ⟨g.u,hu _ hg,mem_product.mpr ⟨mem_singleton_self _,
      mem_filter.mpr ⟨sub_mem_sub hy hx,sub_ne_zero.mpr hn.symm,?_⟩⟩⟩
    change g.u * vec s ∈ P-P
    rw [show g.u * vec s = g.act s.2 - g.act s.1 by unfold vec Motion.act; ring]
    exact sub_mem_sub hy' hx'
  refine (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans ?_
  simp [countReturns]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem double_domains {Γ : Finset Motion} (hu : ∀ g ∈ Γ, g.u ∈ U)
    (ht : ∀ g ∈ Γ, 2 ≤ Motion.mass P g) :
    ∑ g ∈ Γ, Motion.mass P g ^ 2 ≤ 2 * (∑ u ∈ U, countReturns P u) * (P.card:ℝ)^2 := by
  have hh := domain_count (V₀:=fun g => (domain P g).offDiag)
    (fun _ _ _ hs => (mem_offDiag.mp hs).1) (feature_count hu)
  rw [mul_assoc 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh zero_le_two)
  rw [Finset.mul_sum]
  refine sum_le_sum fun g hg => ?_
  have hm := ht _ hg
  unfold Motion.mass Motion.k at hm ⊢
  have hn : 2 ≤ (domain P g).card := by exact_mod_cast hm
  rw [offDiag_card,Nat.cast_sub (Nat.le_mul_of_pos_left _ (by omega)),Nat.cast_mul]
  nlinarith only [hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem comparison_domains (hu : Small.PairUpper P D w₁ r₁)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D) :
    (S.card:ℝ) ≤ w₁ * (2 * (∑ u ∈ S.image rotation, countReturns P u) +
      (S.image rotation).card / r₁ * P.card) * (P.card:ℝ)^2 := by
  let Γ := S.image ofPair
  have ht : ∀ g ∈ Γ, g.u ∈ S.image rotation ∧ 2 ≤ Motion.mass P g := by
    intro g hg
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hg
    exact ⟨mem_image_of_mem rotation hc,mass_lower (hs hc)⟩
  have he := comparison_sum (V₀ := fun g => domain P g ×ˢ domain P g)
    hs hd (fun c h => mem_product.mpr ⟨(act_first (hs h)).1,(act_second (hs h)).1⟩)
  have hf (g : Motion) : Passing.hits D (domain P g ×ˢ domain P g) ≤
      w₁*(Motion.mass P g ^ 2 + (P.card:ℝ)/r₁*Motion.mass P g) := by
    refine (hu.square _ (domain_sub P g) _ inter_subset_left inter_subset_right).trans ?_
    unfold Motion.mass Motion.k
    exact le_of_eq (by ring)
  refine he.trans ((sum_le_sum fun g _ => hf g).trans ?_)
  simp only [← mul_sum,sum_add_distrib]
  have h₁ := double_domains (fun g hg => (ht g hg).1) (fun g hg => (ht g hg).2)
  have h₂ := linear_count P (fun g hg => (ht g hg).1)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
    (div_nonneg (Nat.cast_nonneg _) hu.positive.le))) hu.weight).trans_eq ?_
  ring

end Rebox

end Terminal

end Wide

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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev colorPairs (P : Finset ℂ) (F : StableField) (E : Finset Segment) :=
  comparisons E (shade P F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem charged_event :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (ctx : BiConditions P F t)
      {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      Small.PairUpper P (Orders.clean ctx S₀) (Orders.fee t*passingRate S₀) (big 116 t) ∧
      (((colorPairs P F (Orders.clean ctx S₀)).image rotation).card:ℝ) ≤ big 115 t := by
  have he : ∀ᶠ t : ℝ in atTop, 3*exp (116*t) ≤ exp (120*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [scale_event,he,ratio_cost_event,eventually_ge_atTop (0:ℝ)]
    with t sc ht hc hp P F ctx S₀ hh
  have h := sc P ctx.space
  constructor
  · refine Orders.lift_cutoff ctx.room h.ample h.high (half_range (swap_range _ _ _) hh)
      (Orders.clean_pass ..) (Orders.clean_off ..) (one_le_exp_iff.mpr
        (by positivity : 0 ≤ 20*t)) (big_pos' ..) ?_
    rw [big,exp_le_exp,← exp_add,show 20*t+100*t = 120*t by ring]
    linarith
  refine (ratio_list (rm:=ctx.room) h ctx.nonreal hh).trans ?_
  apply le_of_mul_le_mul_left _ (exp_pos (18-exp (115*t)/2))
  refine (hc F ctx.deg).trans ?_
  rw [big,← exp_add,one_le_exp_iff]
  linarith [exp_pos (115*t)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Negligible (P : Finset ℂ) (X : ℝ) (S : Finset Comparison) :=
  (∑ u ∈ S.image rotation, countReturns P u) ≤ dust 0.15 X * P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Negligible.mono (h : Negligible P X S) {S' : Finset Comparison} (hs : S' ⊆ S) :
    Negligible P X S' :=
  le_trans (sum_le_sum_of_subset_of_nonneg (image_mono _ hs) (fun _ _ _ => Nat.cast_nonneg _)) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem return_cost :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ∀ {S : Finset Comparison}, S ⊆ colorPairs P F (a₁.safe S₀) → Negligible P X S →
        (S.card:ℝ) ≤ dust 0.1 X * passingRate S₀ * (P.card:ℝ)^3 := by
  have hr : ∀ᶠ X : ℝ in atTop, big 115 (old X) / big 116 (old X) ≤ dust 0.15 X := by
    unfold big old
    simp only [← mul_assoc (115:ℝ) 10000,← mul_assoc (116:ℝ) 10000]
    change ∀ᶠ X : ℝ in atTop, big (115*10000) X / big (116*10000) X ≤ dust 0.15 X
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  have hc : ∀ᶠ X : ℝ in atTop, 3*Orders.fee (old X) * dust 0.15 X ≤ dust 0.1 X := by
    unfold Orders.fee old
    simp only [← mul_assoc (20:ℝ) 10000]
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [old_top.eventually charged_event,hr,hc] with X h hr hc P F a₁ S₀ ht S hs hn
  obtain ⟨hu,hh⟩ := h a₁.ctx ht
  have hb := hs.trans (comparisons_mono a₁.safe_sub (shade P F))
  have hs' : S ⊆ Motion.all P := hb.trans match_all
  have hl : ((S.image rotation).card:ℝ) / big 116 (old X) ≤ dust 0.15 X :=
    (div_le_div_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (image_mono _ hb))).trans hh)
      (big_pos' ..).le).trans hr
  have hw : 0 ≤ passingRate S₀ := (exp_pos _).le
  refine (comparison_domains hu hs' (fun c h => (mem_comparisons.mp (hb h)).1)).trans ?_
  have hm := add_le_add (mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ 2 by norm_num))
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg P.card))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hu.weight)
    (sq_nonneg (P.card:ℝ))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) (by positivity))
  exact le_of_eq (by ring)

end Rebox

end Terminal

end Wide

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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_points :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (_a : WindowData P F X),
      big 9 X < (P.card:ℝ) := by
  have hg : ∀ᶠ X : ℝ in atTop, log 2 + exp (9*X) < exp (10000000000000000*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hg] with X hx P F a₁
  have he := a₁.ctx.space
  rw [old,show (1000000000000:ℝ)*(10000*X) = 10000000000000000*X by ring] at he
  have hp := a₁.ctx.npos
  unfold L at he
  rw [log_mul (by norm_num) hp.ne'] at he
  exact (exp_lt_exp.mpr (show exp (9*X) < log P.card by linarith)).trans_eq (exp_log hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem long_axis :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X),
      ∃ i, exp (exp (2*X)/4) ≤ (a₁.chart.M i:ℝ) := by
  filter_upwards [large_points,side_estimate (by norm_num : (0:ℝ)<2)
    (by norm_num : (0.00001:ℝ)+2<9)] with X hn hs P F a₁
  obtain ⟨o,ho⟩ := a₁.toLayout.wide (exp_pos _).le (exp_pos _).le (hs.trans (hn a₁))
  exact ⟨o,(exp_le_exp.mpr (div_le_self (exp_pos _).le (by norm_num))).trans ho⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tall_discard :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (_a : WindowData P F X)
      {S : Finset Comparison}, S ⊆ Motion.all P → SmallList X S →
      (∀ c ∈ S, ¬Limited F (rotation c) (exp (2*X))) → Negligible P X S := by
  have he : ∀ᶠ X : ℝ in atTop, 10 ≤ exp (2*X) := by with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have ht : ∀ᶠ X : ℝ in atTop,
      4 * (exp (1.1*X) + 53 * exp (0.00001*X) + exp (0.15*X)) ≤ exp (2*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [long_axis,he,ht] with X hl he ht P F a₁ S hs hn hh
  obtain ⟨o,ho⟩ := hl a₁
  have hm : big 1.1 X * exp (53*exp (0.00001*X)-exp (2*X)/4) ≤ dust 0.15 X := by
    unfold big dust; rw [← exp_add,exp_le_exp]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg P.card))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro u hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  have hi : ∀ x ∈ returns P (rotation c), rotation c * x + 0 ∈ P-P := fun x hx => by
    rw [add_zero]; exact (mem_filter.mp hx).2.2
  have hd := diff_overlap a₁.small (chart_run a₁.chart o) (filter_subset ..) hi
    (comparison_in a₁.ctx.room (hs hc)) (nz_of_unit (Motion.unit (hs hc))) he ho (hh c hc)
  exact hd.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith only [a₁.doubling])) (Nat.cast_nonneg _))

namespace WindowData
variable (a₁ : WindowData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev pairs (S₀ : Finset (Place F.K)) := colorPairs P F (a₁.safe S₀)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs_all : a₁.pairs S₀ ⊆ Motion.all P := shade_all (fun _ h => a₁.good h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_left (hc : c ∈ a₁.pairs S₀) : c.1 ∈ a₁.safe S₀ := (mem_comparisons.mp hc).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_right (hc : c ∈ a₁.pairs S₀) : c.2 ∈ a₁.safe S₀ := (mem_comparisons.mp hc).2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem high_fixed (h : Abundant P F (old X)) (ht : Half F (Main P F (old X)) S₀)
    (hc : c ∈ a₁.pairs S₀) (hp : highMark X < log (primeSize p₀)) :
    Descent.step F (rotation c) p₀ = 0 := by
  rw [by_rotation a₁.ctx.room (a₁.pairs_all hc)]
  rw [← high_eq] at hp
  exact sub_eq_zero.mpr (high_match h.scale a₁.ctx.nonreal ht
    (a₁.safe_sub (a₁.pair_left hc)) (a₁.safe_sub (a₁.pair_right hc))
    (mem_comparisons.mp hc).2.2 hp).symm

end WindowData

end Rebox

end Terminal

end Wide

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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

namespace WindowData
variable (a₁ : WindowData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def duo (Z : ℝ) (c : Comparison) := (a₁.record Z c.1,a₁.record Z c.2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tag (Z : ℝ) (c : Comparison) := (a₁.duo Z c,flags F (rotation c))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem duo_count (hs : S ⊆ a₁.pairs S₀)
    (hh : (((a₁.safe S₀).image (a₁.record Z)).card:ℝ) ≤ C) :
    ((S.image (a₁.duo Z)).card:ℝ) ≤ C^2 := by
  let R := (a₁.safe S₀).image (a₁.record Z)
  have hi : S.image (a₁.duo Z) ⊆ R ×ˢ R := image_subset_iff.mpr fun c hc =>
    mem_product.mpr ⟨mem_image_of_mem _ (a₁.pair_left (hs hc)),mem_image_of_mem _ (a₁.pair_right (hs hc))⟩
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem flag_count (hs : S ⊆ a₁.pairs S₀) :
    (((S.image rotation).image (flags F)).card:ℝ) ≤
      (2*(exp (10*old X)+2+3)+1)^F.degree := by
  refine flags_card (b:=0) (by positivity) ?_
  intro u hu σ
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  rw [sub_zero]
  exact log_rot (a₁.good (a₁.pair_left (hs hc))) (a₁.good (a₁.pair_right (hs hc))) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tag_count (hs : S ⊆ a₁.pairs S₀)
    (hh : (((a₁.safe S₀).image (a₁.record Z)).card:ℝ) ≤ C) :
    ((S.image (a₁.tag Z)).card:ℝ) ≤ C^2 * (2*(exp (10*old X)+2+3)+1)^F.degree := by
  have hi : S.image (a₁.tag Z) ⊆ (S.image (a₁.duo Z)) ×ˢ ((S.image rotation).image (flags F)) :=
    image_subset_iff.mpr fun c hc => mem_product.mpr ⟨mem_image_of_mem _ hc,
      mem_image_of_mem _ (mem_image_of_mem _ hc)⟩
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul (a₁.duo_count hs hh) (a₁.flag_count hs) (Nat.cast_nonneg _) (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem duo_eq (hc : c ∈ a₁.pairs S₀) (hc' : c' ∈ a₁.pairs S₀)
    (he : a₁.duo Z c = a₁.duo Z c') (hu : log (primeSize p₀) ≤ highMark X) (hp : a₁.Records Z p₀) :
    Descent.step F (rotation c) p₀ = Descent.step F (rotation c') p₀ := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  rw [by_rotation a₁.ctx.room (a₁.pairs_all hc),by_rotation a₁.ctx.room (a₁.pairs_all hc'),
    a₁.record_eq (a₁.pair_left hc) (a₁.pair_left hc') hl hu hp,
    a₁.record_eq (a₁.pair_right hc) (a₁.pair_right hc') hr hu hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem angle (hc : c ∈ a₁.pairs S₀) : Weighted.Angle F (rotation c) :=
  ⟨comparison_in a₁.ctx.room (a₁.pairs_all hc),Motion.unit (a₁.pairs_all hc),a₁.ctx.nonreal⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem early_eq (hc : c ∈ a₁.pairs S₀) (hc' : c' ∈ a₁.pairs S₀)
    (he : a₁.duo (lowMark X) c = a₁.duo (lowMark X) c') :
    early F (exp (0.012*X)) (rotation c) = early F (exp (0.012*X)) (rotation c') := by
  funext p
  unfold early
  split
  next hp =>
    have hd : log (primeSize p) ≤ lowMark X := by
      refine (prime_norm_log p).trans ((mul_le_mul a₁.dim
        ((log_le_iff_le_exp (rat_pos p)).mpr hp)
        (log_nonneg (by exact_mod_cast (natPrime p).one_le : (1:ℝ) ≤ prime p)) (exp_pos _).le).trans ?_)
      rw [← exp_add,lowMark,exp_le_exp]
      linarith [a₁.pos]
    exact (step_iff (a₁.angle hc).field (a₁.angle hc').field (nz_of_unit (a₁.angle hc).unit)
      (nz_of_unit (a₁.angle hc').unit)).mp (a₁.duo_eq hc hc' he (hd.trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos))) (Or.inr hd))
  rfl

end WindowData

end Rebox

end Terminal

end Wide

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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Short (P : Finset ℂ) (F : StableField) (X : ℝ) (E : Finset Segment) :=
  ∃ S ⊆ colorPairs P F E, SmallList X S ∧ Negligible P X (colorPairs P F E \ S)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev factor (X : ℝ) := exp (2000000*X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem early_information :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)} {S : Finset Comparison}, S ⊆ a₁.pairs S₀ →
      (∀ c ∈ S, Limited F (rotation c) (exp (2*X))) → Bounds.Information P S F X := by
  have he : ∀ᶠ X : ℝ in atTop, big 0.07 X^2 + 1 ≤ big 0.11 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [registerLimit (a:=0.025) (d:=0.07) le_rfl (by norm_num) (by norm_num),
    he] with X hl he P F a₁ S₀ S hs hh
  have hd := a₁.dim.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by norm_num : (0.00001:ℝ) ≤ 0.001) a₁.pos))
  refine ⟨hd,hs.trans a₁.pairs_all,hh,le_trans (add_le_add ?_ le_rfl) he⟩
  exact Orders.determined_card (fun _ hc _ hc' he => a₁.early_eq (hs hc) (hs hc') he)
    (a₁.duo_count hs (hl a₁ (Subset.refl _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem color_transfer :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ∀ {E : Finset Segment} {ω : ℝ}, E ⊆ a₁.safe S₀ → passingRate S₀ ≤ factor X*ω →
      Short P F X E → ∃ S, Bounds.Information P S F X ∧ Bounds.CrossControl P S
        (E ∩ (a₁.ctx.red ×ˢ a₁.ctx.blue)) ω X (Cross661.count a₁.ctx.red a₁.ctx.blue) := by
  have he : ∀ᶠ X : ℝ in atTop, 2*factor X*dust 0.1 X ≤ 1 := by
    have h : ∀ᶠ X : ℝ in atTop, 2*factor X*dust 0.1 X ≤ dust 0.01 X := by
      unfold factor; ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
    exact h.mono fun _ h => h.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
  have hc : ∀ᶠ X : ℝ in atTop, shadeCost ≤ exp (0.04*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [old_top.eventually bi_abundant,return_cost,tall_discard,early_information,he,hc]
    with X ha hr ht hi he hc P F a₁ S₀ hh E ω hE hw hs
  have hp : 0 < ω := pos_of_mul_pos_right ((omega_pos S₀).trans_le hw) (exp_pos _).le
  obtain ⟨S,hS,hl,hn⟩ := hs
  let A := S.filter fun c => Limited F (rotation c) (exp (2*X))
  have hA : A ⊆ S := filter_subset ..
  have h₁ : colorPairs P F E ⊆ a₁.pairs S₀ := comparisons_mono hE _
  have h₂ : S ⊆ a₁.pairs S₀ := hS.trans h₁
  refine ⟨A,hi a₁ (hA.trans h₂) (fun _ h => (mem_filter.mp h).2),
    by_cross_colors (shade P F) ?_ ?_ hp.le⟩
  · exact (cross_shade_count (ha a₁.ctx).scale a₁.ctx.nonreal
      (fun _ h => a₁.good (hE (mem_inter.mp h).1)) inter_subset_right).trans
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  have hmix : colorPairs P F (E ∩ (a₁.ctx.red ×ˢ a₁.ctx.blue)) \ A ⊆
      colorPairs P F E \ A := sdiff_subset_sdiff (comparisons_mono inter_subset_left _) Subset.rfl
  refine (Nat.cast_le.mpr (card_le_card hmix)).trans ?_
  have h₃ := hr a₁ hh (sdiff_subset.trans h₁) hn
  have h₄ : Negligible P X (S \ A) := by
    refine ht a₁ (sdiff_subset.trans (h₂.trans a₁.pairs_all)) (hl.mono sdiff_subset) ?_
    exact fun _ h ht => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,ht⟩)
  have h₅ := hr a₁ hh (sdiff_subset.trans h₂) h₄
  have h₆ : colorPairs P F E \ A ⊆ (colorPairs P F E \ S) ∪ (S \ A) := by
    intro c h
    obtain ⟨hx,hy⟩ := mem_sdiff.mp h
    by_cases hz : c ∈ S
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,hy⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hz⟩)
  refine (Nat.cast_le.mpr ((card_le_card h₆).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add h₃ h₅).trans ?_
  have hv := (mul_le_mul_of_nonneg_right he hp.le).trans
    ((one_mul ω).le.trans (le_mul_of_one_le_right hp.le (one_le_exp_iff.mpr
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.22) a₁.pos))))
  have hk := mul_le_mul_of_nonneg_left hw (exp_pos (-exp (0.1*X))).le
  rw [← two_mul,← mul_assoc 2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold dust at *
  linarith only [hk,hv]

end Rebox

end Terminal

end Wide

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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def approximate (P : Finset ℂ) (D : Finset Segment) (ω X : ℝ) :=
  Bounds.coarse P D ω 4 X ∧ Passing.Lower P D ω (1/4) (Bounds.error X * Bounds.error X)

structure SieveData (a₁ : WindowData P F X) (S₀ : Finset (Place F.K))
    (D : Finset Segment) (ω : ℝ) : Prop where
  base : D ⊆ pass F S₀ P
  positive : 0 < ω
  rate : passingRate S₀ ≤ factor X * ω
  ample : exp (0.4*X) ≤ ω * √(L P.card)
  tests : approximate P D ω X
  list : Short P F X (D ∩ a₁.safe S₀)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shrink_upper (hu : Passing.Upper P E w₁ C ε) (hd : D ⊆ E)
    (hw : 0 ≤ ω) (hc : 0 ≤ C) (he : 0 ≤ ε) (hf : w₁ ≤ K*ω) (hc' : K*C ≤ a) (he' : K*ε ≤ b) :
    Passing.Upper P D ω a b := by
  intro A hA B hB
  have hh : Passing.hits D (A ×ˢ B) ≤ Passing.hits E (A ×ˢ B) :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter hd Subset.rfl))
  refine hh.trans ((hu _ hA _ hB).trans ((mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_))
  rw [mul_comm K ω,mul_assoc ω,mul_add K]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [← mul_assoc K,← mul_assoc K,← mul_assoc K (ε*_ ),← mul_assoc K ε]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _)) (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fine_transfer :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ∀ {D : Finset Segment} {ω : ℝ}, SieveData a₁ S₀ D ω → Bounds.fine P D ω X := by
  have hc : ∀ᶠ X : ℝ in atTop, factor X*2 ≤ big 0.11 X := by unfold factor; ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  have he : ∀ᶠ X : ℝ in atTop,
      3*(2000000*X+exp (20*X)) ≤ exp (1000000*X) := by with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [old_top.eventually bi_abundant,hc,he] with X ha hc he P F a₁ S₀ ht D ω h
  have sc := (ha a₁.ctx).scale
  exact shrink_upper (Room.bounds (rm:=a₁.ctx.room) sc.ample sc.high
    (half_range (swap_range _ _ _) ht)).1 h.base h.positive.le (by norm_num)
      (exp_pos _).le h.rate hc (by
        rw [high_eq,highMark,factor,← exp_add,exp_le_exp]; linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem loss_transfer :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ∀ {D : Finset Segment} {ω : ℝ}, SieveData a₁ S₀ D ω →
        (D.card:ℝ) ≤ (D ∩ a₁.safe S₀).card + ω*exp (-0.04*X)*P.card^2 := by
  have he : ∀ᶠ X : ℝ in atTop, 5*exp (0.003*X) ≤ exp (100000*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hf : ∀ᶠ X : ℝ in atTop, 2*factor X*dust 0.003 X ≤ dust 0.001 X := by
    unfold factor; ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [old_top.eventually bi_abundant,he,hf,dust_linear (by norm_num :
    (0:ℝ)<0.001) 0.04,light_discard] with X ha he hf hd hl P F a₁ S₀ ht D ω h
  have hm := (hf.trans hd)
  have hr : exp (-exp (10*old X) / 5) ≤ dust 0.003 X := by
    rw [old,show (10:ℝ)*(10000*X) = 100000*X by ring,dust,exp_le_exp]; linarith
  have hs := (cleanup a₁.ctx.room (ha a₁.ctx).scale (half_range (swap_range _ _ _) ht)).trans
    (mul_le_mul_of_nonneg_left hr (mul_nonneg (omega_pos _).le (sq_nonneg _)))
  have hx := hl a₁ ht
  have hu : D \ a₁.safe S₀ ⊆ (pass F S₀ P \ a₁.passing S₀) ∪ (a₁.passing S₀ \ a₁.safe S₀) := by
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hs
    by_cases h₃ : s ∈ a₁.passing S₀
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h₃,h₂⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h.base h₁,h₃⟩)
  rw [← card_sdiff_add_card_inter D (a₁.safe S₀),Nat.cast_add,add_comm]
  refine add_le_add le_rfl ((Nat.cast_le.mpr
    ((card_le_card hu).trans (card_union_le ..))).trans ?_)
  rw [Nat.cast_add]
  refine (add_le_add hs hx).trans ?_
  have hm' := mul_le_mul_of_nonneg_left hm h.positive.le
  have hr' := mul_le_mul_of_nonneg_right h.rate (show 0 ≤ dust 0.003 X from (exp_pos _).le)
  have hj : 2 * passingRate S₀ * dust 0.003 X ≤ ω*exp (-0.04*X) := by linarith only [hm',hr']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
  exact le_of_eq (by ring)

end Rebox

end Terminal

end Wide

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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem model_transfer :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ∀ {D : Finset Segment} {ω : ℝ}, SieveData a₁ S₀ D ω →
        Bounds.CrossYields a₁.ctx.red a₁.ctx.blue F X (1 - exp (-0.03*X)) := by
  filter_upwards [large_points,fine_transfer,loss_transfer,color_transfer,
    Bounds.cross_improve_transfer (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ)<1/4)]
    with X hn hf hl hc hm P F a₁ S₀ ht D ω h
  obtain ⟨S,hs,hs'⟩ := hc a₁ ht inter_subset_right h.rate h.list
  have he : exp (0.00001*X) ≤ exp (0.11*X) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos)
  exact hm P a₁.ctx.red a₁.ctx.blue F ω D (D ∩ a₁.safe S₀) S
    ⟨a₁.ctx.many,a₁.ctx.count,hn a₁,⟨_,he,⟨a₁.toLayout⟩⟩,h.positive,h.ample,
      h.base.trans (pass_subset ..),inter_subset_left,h.tests.1,hf a₁ ht h,hs,hs'⟩
    a₁.ctx.red_pos a₁.ctx.sep a₁.ctx.part a₁.ctx.eq h.tests.2 (hl a₁ ht h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem high_data :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      Short P F X (a₁.safe S₀) → SieveData a₁ S₀ (pass F S₀ P) (passingRate S₀) := by
  have he : ∀ᶠ X : ℝ in atTop, 6 * exp (0.27*X) ≤ exp (1000000*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [old_top.eventually bi_abundant,he] with X ha he P F a₁ S₀ ht h
  have sc := (ha a₁.ctx).scale
  have hl : exp (100*old X) ≤ L P.card :=
    sc.log_cap.trans (div_le_self a₁.ctx.Lpos.le (by norm_num))
  have hp := a₁.large
  have hd := half_density (a₁.ctx.room.interval sc.high (swap_range _ _ _)) hl ht
  rw [log_exp,old] at hd
  have hw := omega_pos S₀
  refine ⟨Subset.rfl,hw,le_mul_of_one_le_left hw.le (one_le_exp_iff.mpr (by linarith)),
    le_trans (exp_le_exp.mpr (by linarith)) hd,?_,?_⟩
  · have hh := Room.bounds (rm:=a₁.ctx.room) sc.ample sc.high (half_range (swap_range _ _ _) ht)
    have he' : exp (-exp (100*old X)/3) ≤ Bounds.error X*Bounds.error X := by
      rw [high_eq,highMark,Bounds.error,← exp_add,exp_le_exp]; linarith
    refine ⟨shrink_upper (K:=1) hh.1 Subset.rfl hw.le (by norm_num) (exp_pos _).le
      (by rw [one_mul]) (by norm_num) (by rw [one_mul]; exact he'),?_⟩
    intro A hA B hB
    refine le_trans ?_ ((hh.2 A hA B hB).trans ?_)
    · gcongr; norm_num
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _)) (by positivity)) hw.le)
  rw [inter_eq_right.mpr (a₁.safe_sub.trans (Orders.clean_pass ..))]
  exact h

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end

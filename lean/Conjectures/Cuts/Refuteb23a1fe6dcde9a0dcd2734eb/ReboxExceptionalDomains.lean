import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxDomainBound

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: carry the bound on mixed distances through the original estimates.
-/

/- ExceptionalDomains -/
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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exp_degree_bound (F : StableField) (hx : 0 ≤ X) :
    (2*(X+1+3)+1)^F.degree * (2*exp 1+1)^F.degree ≤
      exp (20*(F.degree:ℝ)^2 + X/2) := by
  let d := (F.degree:ℝ)
  have hd : 1 ≤ d := dim_one F
  have hp : 0 < d := by linarith
  have ht : 0 ≤ X/(2*d) := by positivity
  have h₁ : 2*(X+1+3)+1 ≤ exp (10*d + X/(2*d)) := by
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (X/(2*d))) (exp_pos (10*d)).le
    have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp (10*d))
      (show 0 ≤ X/(2*d)+1 by positivity)
    rw [exp_add]
    have he : d*(X/(2*d)) = X/2 := by field_simp
    linarith
  have h₂ : 2*exp 1+1 ≤ exp (10*d) := by
    refine le_trans ?_ (exp_le_exp.mpr (by linarith : 1+2 ≤ 10*d))
    rw [exp_add]
    nlinarith [add_one_le_exp 2,add_one_le_exp 1,exp_pos 1]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ F.degree)
    (pow_le_pow_left₀ (by positivity) h₂ F.degree) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : d*(X/(2*d)) = X/2 := by field_simp
  change d * (10*d + X/(2*d)) + d*(10*d) ≤ 20*d^2+X/2
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem degree_slice (hu : ∀ u ∈ U, Angle F u)
    (hh : ∀ u ∈ U, ∀ v ∈ U, denom F u = denom F v) (k : ℕ)
    (hk : ∀ u ∈ U, ⌊expansion F u⌋₊ = k) :
    ∑ u ∈ U, exp (-expansion F u) ≤
      exp (20*(F.degree:ℝ)^2) * exp (-(1/2)) ^ k := by
  have hf : ∀ u ∈ U, ∀ σ, |logs F u σ - 0| ≤ k+1 := by
    intro u h σ
    rw [sub_zero,← hk _ h]
    exact ((hu _ h).logs_le σ).trans (Nat.lt_floor_add_one _).le
  have hc : (U.card:ℝ) ≤ exp (20*(F.degree:ℝ)^2 + k/2) := by
    refine le_trans ?_ (exp_degree_bound F (Nat.cast_nonneg k))
    refine count_by (fun u h => mem_image_of_mem (Rotation.flags F) h)
      (flags_card (by positivity) hf) (by positivity) ?_
    intro A ha he
    refine order_flag_size (fun _ h => ⟨(hu _ (ha h)).field,(hu _ (ha h)).ne⟩) ?_ he
    exact fun _ h _ h' => (hu _ (ha h)).rates (hu _ (ha h')) (hh _ (ha h) _ (ha h'))
  calc
    _ ≤ ∑ _u ∈ U, exp (-(k:ℝ)) := sum_le_sum fun u h => by
      rw [← hk _ h]; exact exp_le_exp.mpr (neg_le_neg (Nat.floor_le (expansion_nn ..)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem angle_sum (hu : ∀ u ∈ U, Angle F u)
    (hh : ∀ u ∈ U, ∀ v ∈ U, denom F u = denom F v) :
    ∑ u ∈ U, exp (-expansion F u) ≤ exp (20*(F.degree:ℝ)^2+2) := by
  let f (u : ℂ) := ⌊expansion F u⌋₊
  let m := U.sup f + 1
  have hf : ∀ u ∈ U, f u ∈ range m := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  rw [← sum_fiberwise_of_maps_to hf]
  have hb : 1/(exp (1/2)-1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [add_one_le_exp (1/2)] : 0 < exp (1/2)-1)]
    linarith [add_one_le_exp (1/2)]
  calc
    _ ≤ ∑ j ∈ range m, exp (20*(F.degree:ℝ)^2) * exp (-(1/2)) ^ j :=
      sum_le_sum fun k _ => degree_slice (fun u h => hu _ (mem_filter.mp h).1)
        (fun u h v h' => hh _ (mem_filter.mp h).1 _ (mem_filter.mp h').1)
        k (fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := by
      rw [← mul_sum,exp_add]
      exact mul_le_mul_of_nonneg_left
        ((geo_bound (by norm_num : (0:ℝ) < 1/2) m).trans (exp_le_exp.mpr hb)) (exp_pos _).le

end Tilted

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def discount (S₀ : Finset (Place F.K)) (a : ℝ) (u : ℂ) :=
  a ^ (marked F S₀ u).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def summand (S₀ : Finset (Place F.K)) (a b : ℝ) (u : ℂ) :=
  discount S₀ a u * exp (b * markedVol F S₀ u) * exp (-charge F u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem summand_nn (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (u : ℂ) :
    0 ≤ summand S₀ a b u := by unfold summand discount; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem summand_eq (hu : Angle F u) (S₀ : Finset (Place F.K)) (a b : ℝ) :
    summand S₀ a b u = weight S₀ a b (denom F u).val * exp (-expansion F u) := by
  rw [weight,marked_eq hu,summand,discount,markedVol,charge,neg_add,exp_add]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_multipliers :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BiConditions P F t → ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 →
      ∀ {U : Finset ℂ}, (∀ u ∈ U, Angle F u ∧ logN (denom F u).val ≤ 2*L P.card) →
      ∑ u ∈ U, summand (tests P F t) a (parameter t) u ≤
        big 2 t * L P.card * model (1-a) (tests P F t) := by
  have ht : ∀ᶠ t : ℝ in atTop, 20*(t^3)^2 + 2 + exp (1*t) ≤ exp (2*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [sum_weights,ht] with t he ht P F ctx a ha ha' U hu
  let f (u : ℂ) := (denom F u).val
  let S₀ := tests P F t
  have hs : ∀ I ∈ U.image f, I ≠ 0 ∧ logN I ≤ 2*L P.card := by
    intro I hi
    obtain ⟨u,h,rfl⟩ := mem_image.mp hi
    exact ⟨nz _,(hu _ h).2⟩
  have hh := he ctx ha ha' hs
  rw [← sum_fiberwise_of_maps_to (fun u h => mem_image_of_mem (s:=U) f h)]
  calc
    _ ≤ ∑ I ∈ U.image f, exp (20*(F.degree:ℝ)^2+2)*weight S₀ a (parameter t) I := by
      apply sum_le_sum
      intro I _
      let B := U.filter fun u => f u = I
      have h₁ : ∀ u ∈ B, Angle F u := fun _ h => (hu _ (mem_filter.mp h).1).1
      have h₂ : ∀ u ∈ B, f u = I := fun _ h => (mem_filter.mp h).2
      have hb := angle_sum h₁ (fun _ h _ h' => Subtype.ext ((h₂ _ h).trans (h₂ _ h').symm))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (weight_nn ha _ _ _))
      rw [Finset.sum_mul]
      exact le_of_eq (sum_congr rfl fun u h => by
        rw [summand_eq (h₁ _ h),mul_comm (exp (-expansion F u)),← h₂ u h])
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
      rw [← mul_assoc,← mul_assoc]
      have hl : exp (20*(F.degree:ℝ)^2+2) * big 1 t ≤ big 2 t := by
        rw [big,big,← exp_add,exp_le_exp]
        refine le_trans ?_ ht
        gcongr
        exact ctx.deg
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl ctx.Lpos.le)
        (model_pos ..).le

end Tilted

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pairs (o : Bool) (P : Finset ℂ) := P.image (twist o) ×ˢ P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs_sub (o : Bool) (P : Finset ℂ) : pairs o P ⊆ pool o P ×ˢ pool o P :=
  fun _ hs => mem_product.mpr ⟨mem_union_right _ (mem_product.mp hs).1,
    mem_union_left _ (mem_product.mp hs).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs_card (o : Bool) (P : Finset ℂ) : (pairs o P).card = P.card^2 := by
  rw [pairs,card_product,card_image_of_injective _ (twist_iso o).injective,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs_pop (o : Bool) (P : Finset ℂ) (g : Motion) :
    Motion.pop (pairs o P) g = Spin.freq o P g := by
  let f (x : ℂ) := (twist o x,send o g x)
  have hf : Function.Injective f := fun _ _ h => (twist_iso o).injective (congrArg Prod.fst h)
  have he : matchesOf (pairs o P) g = (dom o P g).image f := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      obtain ⟨h₁,h₂⟩ := mem_product.mp hs
      obtain ⟨x,hx,hx'⟩ := mem_image.mp h₁
      have ht : send o g x = s.2 := by rw [send,hx',he]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ht.symm ▸ h₂⟩,Prod.ext hx' ht⟩
    intro hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,hx'⟩,rfl⟩
  rw [Motion.pop,he,card_image_of_injective _ hf]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem freq_sum (o : Bool) (P : Finset ℂ) (hh : ∀ g ∈ Γ, g.u = u) :
    ∑ g ∈ Γ, (Spin.freq o P g:ℝ) ≤ (P.card:ℝ)^2 := by
  simpa only [pairs_pop,pairs_card,Nat.cast_pow] using pop_first_moment (pairs o P) Γ u hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weighted_first (o : Bool) (P : Finset ℂ) (Γ : Finset Motion) {w : ℂ → ℝ}
    (hw : ∀ u, 0 ≤ w u) :
    ∑ g ∈ Γ, w g.u * (Spin.freq o P g:ℝ) ≤
      (∑ u ∈ Γ.image Motion.u, w u)*(P.card:ℝ)^2 := by
  rw [← sum_fiberwise_of_maps_to (fun g h => mem_image_of_mem (s:=Γ) Motion.u h),Finset.sum_mul]
  apply sum_le_sum
  intro u _
  let B := Γ.filter fun g => g.u = u
  have h : ∀ g ∈ B, g.u = u := fun _ h => (mem_filter.mp h).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (freq_sum o P h) (hw u))
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun g hg => by rw [h _ hg])

end Tilted

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

structure Live (P : Finset ℂ) (F : StableField) (o : Bool) (g : Motion) : Prop where
  angle : Angle F g.u
  freq : 2 ≤ Spin.freq o P g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Exceptional (P : Finset ℂ) (F : StableField) (θ : ℝ) (o : Bool) (g : Motion) :=
  exp (10*θ) < gap F P g.u (Spin.freq o P g) ∨ 1 < markedVol F (tests P F θ) g.u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordinary (h : ¬Exceptional P F θ o g) :
    EFactor F P θ g.u (Spin.freq o P g) ≤ exp 2 := by
  unfold Exceptional at h
  push Not at h
  rw [EFactor,exp_le_exp,excess,max_eq_left (sub_nonpos.mpr h.1)]
  linarith [h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem suppression (d : ℝ) (hs : 0 ≤ X) (hb : 0 ≤ b)
    (h : d ≤ 0 ∨ (d ≤ exp (10*θ)/2 ∧ (exp (10*θ) < X ∨ 1 < b))) :
    d + 5*(excess θ X + 2*b) ≤ X + parameter θ*b := by
  have hh : 5*excess θ X ≤ X/2 := by
    unfold excess
    rcases le_total 0 (X-exp (10*θ)) with h|h
    · rw [max_eq_right h]; linarith [exp_pos (10*θ)]
    rw [max_eq_left h]; linarith
  unfold parameter
  rcases h with h|⟨h,h'|h'⟩ <;> nlinarith [exp_pos (10*θ)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem damp (ctx : BiConditions P F θ) (ha : 0 ≤ a) (hl : Live P F o g)
    (hd : d ≤ 0 ∨ (d ≤ exp (10*θ)/2 ∧ Exceptional P F θ o g)) :
    let S₀ := tests P F θ
    let k := Spin.freq o P g
    discount S₀ a g.u * (k:ℝ)^2 * EFactor F P θ g.u k ^ 5 ≤
      (P.card * exp (15*exp (3*θ)^2-d)) * (summand S₀ a (parameter θ) g.u * k) := by
  intro S₀ k
  have h₁ := suppression d (gap_nonneg F P g.u k) (marked_nn F S₀ g.u) hd
  have hb := freq_cost ctx.room hl.angle hl.freq
  have h₂ : (k:ℝ) * EFactor F P θ g.u k ^ 5 ≤ P.card *
      exp (15*exp (3*θ)^2-d) * exp (parameter θ * markedVol F S₀ g.u) * exp (-charge F g.u) := by
    refine (mul_le_mul_of_nonneg_right hb (by unfold EFactor; positivity)).trans ?_
    rw [EFactor,← exp_nat_mul _ 5,mul_assoc,← exp_add,mul_assoc,mul_assoc,← exp_add,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    push_cast
    unfold S₀ k at *
    linarith only [h₁]
  have h₃ : 0 ≤ discount S₀ a g.u * (k:ℝ) := by unfold discount; positivity
  rw [summand]
  linarith only [mul_le_mul_of_nonneg_left h₂ h₃]

end Tilted

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def base (P : Finset ℂ) := L P.card * P.card^3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem base_pos (ctx : BiConditions P F θ) : 0 < base P :=
  mul_pos ctx.Lpos (pow_pos ctx.npos _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def priceOf (P : Finset ℂ) (F : StableField) (θ a : ℝ) (o : Bool) (g : Motion) :=
  discount (tests P F θ) a g.u * (Spin.freq o P g:ℝ)^2 * EFactor F P θ g.u (Spin.freq o P g)^5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_domains :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a : ℝ}
      {o : Bool} {Γ : Finset Motion} {d : ℝ},
      BiConditions P F t → 0 ≤ a → a ≤ 1 → (∀ g ∈ Γ, Live P F o g) →
      (∀ g ∈ Γ, d ≤ 0 ∨ (d ≤ exp (10*t)/2 ∧ Exceptional P F t o g)) →
      ∑ g ∈ Γ, priceOf P F t a o g ≤
        base P * model (1-a) (tests P F t) * exp (exp (8*t)-d) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 15*exp (3*t)^2 + exp (2*t) ≤ exp (8*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁,bi_abundant,sum_multipliers] with t h₁ h₂ h₃ P F a o Γ d ctx ha ha' hh hd
  have hl : ∀ u ∈ Γ.image Motion.u, Angle F u ∧ logN (denom F u).val ≤ 2*L P.card := by
    intro u h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    have hv := hh g hg
    exact ⟨hv.angle,denom_limit ctx.room (h₂ ctx).scale.ample hv.angle hv.freq⟩
  have h₄ := h₃ ctx ha ha' hl
  let S₀ := tests P F t
  let w := summand S₀ a (parameter t)
  have h₅ := (weighted_first o P Γ (w:=w) (summand_nn ha _ _)).trans
    (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))
  have hm := model_pos (1-a) S₀
  have hp := ctx.Lpos
  have hp' := ctx.npos
  calc
    _ ≤ ∑ g ∈ Γ, P.card*exp (15*exp (3*t)^2-d)*(w g.u*Spin.freq o P g) :=
      sum_le_sum fun g hg => damp ctx ha (hh _ hg) (hd _ hg)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans ?_
      have he : exp (15*exp (3*t)^2-d)*big 2 t ≤ exp (exp (8*t)-d) := by
        rw [big,← exp_add,exp_le_exp]; linarith
      unfold base
      unfold S₀ at hm
      linarith only [mul_le_mul_of_nonneg_right he
        (by positivity : 0 ≤ L P.card * P.card^3 * model (1-a) (tests P F t))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exceptional_domains :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a : ℝ}
      {o : Bool} {Γ : Finset Motion},
      BiConditions P F t → 0 ≤ a → a ≤ 1 → (∀ g ∈ Γ, Live P F o g) →
      (∑ g ∈ Γ, priceOf P F t a o g ≤ base P * model (1-a) (tests P F t) * big 8 t) ∧
      (∑ g ∈ Γ with Exceptional P F t o g, priceOf P F t a o g ≤
        base P * model (1-a) (tests P F t) * dust 9 t) := by
  have ht : ∀ᶠ t : ℝ in atTop, 2*(exp (8*t)+exp (9*t)) ≤ exp (10*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [ht,all_domains] with t ht h P F a o Γ ctx ha ha' hl
  constructor
  · simpa only [sub_zero,big] using h ctx ha ha' hl (d:=0) (fun _ _ => Or.inl le_rfl)
  have he := h ctx ha ha' (o:=o) (Γ:=Γ.filter (Exceptional P F t o))
    (fun _ hg => hl _ (mem_filter.mp hg).1)
    (d:=exp (10*t)/2) (fun _ hg => Or.inr ⟨le_rfl,(mem_filter.mp hg).2⟩)
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_pos (base_pos ctx) (model_pos ..)).le)

end Tilted

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- LastDouble -/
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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem freq_count (o : Bool) (P : Finset ℂ) (g : Motion) : Spin.freq o P g ≤ P.card :=
  card_le_card (filter_subset _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem freq_cap (hC : SparseCount C) (hc : 0 ≤ C) (hp : 1 ≤ P.card)
    (hh : ∀ g ∈ Γ, Live P F o g)
    (hz : 0 < Z) (hm : ∀ g ∈ Γ, L (Spin.freq o P g) ≤ Z) :
    ∑ g ∈ Γ, (Spin.freq o P g:ℝ)^2 ≤ 72*C*P.card^3*Z := by
  obtain rfl|⟨g,hg⟩ := Γ.eq_empty_or_nonempty
  · rw [sum_empty]; positivity
  have hn : 0 < (P.card:ℝ) := by exact_mod_cast hp
  let u := min (P.card:ℝ) (exp Z)
  have h₀ : ∀ g ∈ Γ, 2 ≤ Motion.pop (pairs o P) g ∧ Motion.pop (pairs o P) g ≤ u := by
    intro g hg
    have h := (hh g hg).freq
    rw [pairs_pop]
    refine ⟨by exact_mod_cast h,le_min (Nat.cast_le.mpr (freq_count ..)) ?_⟩
    have ht := exp_le_exp.mpr (hm _ hg)
    rw [exp_length (by omega : 0 < Spin.freq o P g)] at ht
    linarith [Nat.cast_nonneg (α:=ℝ) (Spin.freq o P g)]
  have h₁ : 2 ≤ u := (h₀ _ hg).1.trans (h₀ _ hg).2
  have h₂ := (hC.band hc (pairs_sub o P) (fun g h => (hh _ h).angle.unit)
    (by norm_num : (2:ℝ) ≤ 2) h₁ h₀).1
  simp only [pairs_pop,pairs_card,Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _)] at h₂
  have h₃ : (Spin.pool o P).card ≤ 2*P.card := (card_union_le ..).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  have h₄ : u + (Spin.pool o P).card/2 + P.card ≤ 3*P.card := by
    have ht : ((Spin.pool o P).card:ℝ) ≤ 2*P.card := by exact_mod_cast h₃
    linarith [show u ≤ P.card from min_le_left ..]
  have hv : 1+log u-log 2 ≤ 3*Z := by
    have h := (log_le_iff_le_exp (by linarith : 0 < u)).mpr (show u ≤ exp Z from min_le_right ..)
    have h' := (hh g hg).freq
    have h'' : (1:ℝ) ≤ Spin.freq o P g := by exact_mod_cast (by omega : 1 ≤ Spin.freq o P g)
    linarith [log_two_gt_d9,(log_scale h'').trans (hm _ hg)]
  refine h₂.trans ?_
  rw [show 72*C*P.card^3*Z = 8*(C*(3*P.card)*(P.card:ℝ)^2)*(3*Z) by ring]
  exact mul_le_mul (by gcongr) hv
    (by linarith [log_le_log (by norm_num : (0:ℝ) < 2) h₁]) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def qPower (n k : ℕ) := exp (0.9375*(W n-W k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem W_smaller (h : 1 ≤ k) (hl : k ≤ n) : W k ≤ W n :=
  log_le_log (L_pos h) (L_mono h hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem qPower_ge (h : 1 ≤ k) (hl : k ≤ n) : 1 ≤ qPower n k :=
  one_le_exp_iff.mpr (by linarith [W_smaller h hl])

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem q_slice (hC : SparseCount C) (hc : 0 ≤ C) (hp : 1 ≤ P.card)
    (hh : ∀ g ∈ Γ, Live P F o g) (j : ℕ)
    (hj : ∀ g ∈ Γ, ⌊W P.card - W (Spin.freq o P g)⌋₊ = j) :
    ∑ g ∈ Γ, qPower P.card (Spin.freq o P g) * (Spin.freq o P g:ℝ)^2 ≤
      72*C*exp 1*Tilted.base P*exp (-(1/16))^j := by
  have hp' := L_pos hp
  have hz : 0 < L P.card * exp (-(j:ℝ)) := by positivity
  have hm : ∀ g ∈ Γ, L (Spin.freq o P g) ≤ L P.card * exp (-(j:ℝ)) := by
    intro g hg
    have hk := le_trans (by decide : 1 ≤ 2) (hh g hg).freq
    have h₁ := W_smaller hk (freq_count o P g)
    have h₂ : (j:ℝ) ≤ W P.card - W (Spin.freq o P g) := by
      rw [← hj g hg]; exact Nat.floor_le (by linarith)
    rw [← exp_W (L_pos hk),← exp_W hp',← exp_add,exp_le_exp]
    linarith
  have h₀ (g : Motion) (hg : g ∈ Γ) : qPower P.card (Spin.freq o P g) ≤ exp (1+0.9375*j) := by
    rw [qPower,exp_le_exp,← hj g hg]
    linarith [Nat.lt_floor_add_one (W P.card-W (Spin.freq o P g))]
  have he := freq_cap hC hc hp hh hz hm
  calc
    _ ≤ ∑ g ∈ Γ, exp (1+0.9375*j)*(Spin.freq o P g:ℝ)^2 :=
      sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (h₀ _ hg) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
      have ha : exp (1+0.9375*j)*exp (-(j:ℝ)) = exp 1*exp (-(1/16))^j := by
        rw [← exp_nat_mul,← exp_add,← exp_add]; congr 1; ring
      unfold Tilted.base
      linarith only [congrArg (fun x : ℝ => x*(72*C*P.card^3*L P.card)) ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def momentCost (C : ℝ) := 72*C*exp 1*exp 16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem q_moment (hC : SparseCount C) (hc : 0 ≤ C) (hp : 1 ≤ P.card)
    (hh : ∀ g ∈ Γ, Live P F o g) :
    ∑ g ∈ Γ, qPower P.card (Spin.freq o P g) * (Spin.freq o P g:ℝ)^2 ≤ momentCost C * Tilted.base P := by
  let f (g : Motion) := ⌊W P.card - W (Spin.freq o P g)⌋₊
  let m := Γ.sup f + 1
  have hf : ∀ g ∈ Γ, f g ∈ range m := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  rw [← sum_fiberwise_of_maps_to hf]
  have hb : 1/(exp (1/16)-1) ≤ 16 := by
    rw [div_le_iff₀ (by linarith [add_one_le_exp (1/16)] : 0 < exp (1/16)-1)]
    linarith [add_one_le_exp (1/16)]
  have hp' : 0 < Tilted.base P := by unfold Tilted.base; have := L_pos hp; positivity
  calc
    _ ≤ ∑ j ∈ range m, 72*C*exp 1*Tilted.base P*exp (-(1/16))^j :=
      sum_le_sum fun j _ => q_slice hC hc hp (fun _ hg => hh _ (mem_filter.mp hg).1)
        j (fun _ hg => (mem_filter.mp hg).2)
    _ ≤ _ := by
      rw [← mul_sum,momentCost,mul_right_comm _ (exp 16)]
      exact mul_le_mul_of_nonneg_left
        ((geo_bound (by norm_num : (0:ℝ) < 1/16) m).trans (exp_le_exp.mpr hb)) (by positivity)

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem logSquares (j : ℕ) (hy : 1000 ≤ Y)
    (ht : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hr : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y) :
    ∑ p ∈ S₀, log (primeSize p) * chance p ^ 2 ≤ exp (15-Y/2) := by
  induction j generalizing S₀ Y with
  | zero =>
    have he : S₀ = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h₁,h₂⟩ := hr _ hp
      simp only [pow_zero,one_mul] at h₂
      exact h₁.not_ge h₂
    rw [he,sum_empty]; positivity
  | succ j ih =>
    let f (p : Place F.K) := log (primeSize p) ≤ 2*Y
    have hb : ∀ p ∈ S₀.filter f, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y :=
      fun p hp => ⟨(hr _ (mem_filter.mp hp).1).1.le,(mem_filter.mp hp).2⟩
    have bl : Block (S₀.filter f) Y :=
      ⟨hy,hb,vol_band le_rfl (by linarith) ht hb⟩
    have hd : ∀ p ∈ S₀.filter (fun p => ¬f p),
        2*Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*(2*Y) := by
      intro p hp
      rw [← mul_assoc,← pow_succ]
      exact ⟨lt_of_not_ge (mem_filter.mp hp).2,(hr _ (mem_filter.mp hp).1).2⟩
    rw [← sum_filter_add_sum_filter_not S₀ f]
    have he : exp (15-2*Y/2) ≤ exp (14-Y/2) := exp_le_exp.mpr (by linarith)
    have hlog : ∑ p ∈ S₀.filter f, log (primeSize p) * chance p ^ 2 ≤ exp (14-Y/2) := by
      have h₁ : 2*Y ≤ exp (Y/2) := by
        nlinarith [quadratic_le_exp_of_nonneg (show 0 ≤ Y/2 by linarith)]
      refine (sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_right ((hb p hp).2.trans h₁) (sq_nonneg (chance p))).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left bl.squares (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]; linarith
    refine (add_le_add hlog (ih (by linarith) (by linarith) hd)).trans ?_
    rw [show 15-Y/2 = 14-Y/2+1 by ring,exp_add]
    nlinarith [add_one_le_exp 1,exp_pos (14-Y/2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_square (hi : Interval S₀ Λ Y) (hl : 0 ≤ Λ) :
    ∑ p ∈ S₀, log (primeSize p) * chance p ^ 2 ≤ exp (15-Y/2) := by
  obtain ⟨j,_,hj⟩ := hi.depth hl
  exact logSquares _ hi.start hi.good hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raised_model (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    model 0.75 (raiseTo S₀ Z) ≤ model 0.75 S₀ * exp 13 * Z := by
  have hy := hi.start
  have hl := low_end hi hz
  have hv : volume (lowEnd S₀ Z) + volume (raiseTo S₀ Z) = volume S₀ := by
    simpa only [volume,lowEnd,raiseTo,not_le] using
      sum_filter_add_sum_filter_not S₀ (fun p => log (primeSize p) ≤ Z) chance
  have h₁ := log_nonneg (show 1 ≤ Y by linarith)
  have h₂ := log_nonneg (show 1 ≤ Z by linarith)
  have hz' : 0 < Z := by linarith
  have he : -(0.75*volume (raiseTo S₀ Z)) ≤ -(0.75*volume S₀)+13+log Z := by linarith
  simpa only [model,exp_add,exp_log hz'] using exp_le_exp.mpr he

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem last_one (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) (hp : p₀ ∈ S₀) :
    ∑ s ∈ P ×ˢ P with Double F s p₀, value F 0.75 (raiseTo S₀ (log (primeSize p₀))) s ≤
      model 0.75 S₀ * P.card^2 * exp (13+71*H^2) * (log (primeSize p₀) * chance p₀^2) := by
  let A := pair F p₀
  let B := raiseTo S₀ (log (primeSize p₀))
  have hb : B ⊆ S₀ := filter_subset _ _
  have hs : A ⊆ S₀ := pair_sub ht hp
  obtain ⟨he,he',hn⟩ := pair_value (ht.moved _ hp)
  have hi : logN (packet A 1).val ≤ L P.card/32 := by
    rw [packet_log,he]
    have h := (hr p₀ hp).2
    unfold limit at h
    have h' : 0 ≤ L P.card := le_trans (by positivity) hh
    linarith
  have hf : Free (packet A 1) B := by
    apply packet_free
    refine disjoint_left.mpr ?_
    intro q hq hh'
    have hl : log (primeSize p₀) < log (primeSize q) := (mem_filter.mp hh').2
    rcases mem_insert.mp hq with rfl|hj
    · rw [F.mirror.size] at hl; exact lt_irrefl _ hl
    rw [mem_singleton.mp hj] at hl; exact lt_irrefl _ hl
  have hu := value_test rm hh hy (hr.mono hb) (by norm_num : (0:ℝ) ≤ 0.75)
    (by norm_num) hi hf
  have hm := raised_model (rm.interval hy hr) (hr _ hp).1.le
  refine le_trans ?_ (hu.trans ?_)
  · rw [sum_filter]
    apply sum_le_sum
    intro s hs'
    split_ifs with hd
    · have h : rm.test (packet A 1) s = 1 := by
        apply if_pos
        apply Ideal.dvd_span_singleton.mp
        apply packet_iff.mpr
        intro q hq
        rw [pow_one]
        have h' : Hit F s q := by
          rcases mem_insert.mp hq with rfl|hj
          · exact hd.2
          rw [mem_singleton.mp hj]
          exact hd.1
        exact hit_dvd rm hy (hr _ (hs hq)).1 hs' h'
      rw [h,one_mul]
    exact mul_nonneg (rm.test_nonneg ..) (val_nonneg _ (by norm_num) _ _)
  rw [hn,exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (exp_pos _).le)
    (sq_nonneg _)).trans (le_of_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def surcharge (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :=
  ∑ p ∈ S₀ with Double F s p, value F 0.75 (raiseTo S₀ (log (primeSize p))) s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem surcharge_nn (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :
    0 ≤ surcharge F S₀ s := sum_nonneg fun _ _ => val_nonneg _ (by norm_num) _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem surcharge_bound (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) (hd : D ⊆ P ×ˢ P) :
    ∑ s ∈ D, surcharge F S₀ s ≤ model 0.75 S₀ * P.card^2 * exp (-Y/3) := by
  have hl : 0 ≤ L P.card := le_trans (by positivity) hh
  have hw := model_pos 0.75 S₀
  refine (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => surcharge_nn ..)).trans ?_
  unfold surcharge
  simp only [sum_filter]
  rw [sum_comm]
  have hs := sum_le_sum fun p hp => last_one rm hh hy hr ht hp
  simp only [sum_filter] at hs
  apply hs.trans
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (log_square (rm.interval hy hr) hl) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold High at hy
  nlinarith [rm.min,sq_nonneg (H^2-4)]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- RawBound -/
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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem corrected_bound {b : ℝ}
    (h : ∀ T ⊆ S₀, Paired F T → Single F T s → b ≤ value F 0.75 T s)
    (ht : Paired F S₀) :
    b ≤ value F 0.75 S₀ s + surcharge F S₀ s := by
  by_cases hn : Single F S₀ s
  · exact (h _ (Subset.refl _) ht hn).trans (le_add_of_nonneg_right (surcharge_nn ..))
  have he : (S₀.filter (Double F s)).Nonempty := by
    unfold Single at hn
    push Not at hn
    obtain ⟨p,hp,hd⟩ := hn
    exact ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image (S₀.filter (Double F s)) (fun q => log (primeSize q)) he
  have h₁ : Paired F (raiseTo S₀ (log (primeSize p))) := by
    refine ⟨fun q hq => mem_filter.mpr ⟨ht.stable _ (mem_filter.mp hq).1,?_⟩,
      fun _ hq => ht.moved _ (mem_filter.mp hq).1⟩
    rw [F.mirror.size]; exact (mem_filter.mp hq).2
  have h₂ : Single F (raiseTo S₀ (log (primeSize p))) s := by
    intro q hq hd
    exact (hm q (mem_filter.mpr ⟨(mem_filter.mp hq).1,hd⟩)).not_gt (mem_filter.mp hq).2
  refine (h _ (filter_subset _ _) h₁ h₂).trans ?_
  apply le_add_of_nonneg_of_le (val_nonneg _ (by norm_num) _ _)
  exact single_le_sum (f:=fun p => value F 0.75 (raiseTo S₀ (log (primeSize p))) s)
    (fun _ _ => val_nonneg _ (by norm_num) _ _) hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recentered_debt (rm : Room P F H) (hc : c ∈ All P) (o : Bool)
    (ha : Balanced F H (move o c).u r₀) (hu : Angle F (move o c).u) (z : ℂ)
    (he : ∀ p ∈ T₀, 3*H < log (primeSize p) ∧ step F (move o c).u p = 0)
    (ht : Paired F T₀) (hp : p₀ ∈ T₀)
    (hs : Single F T₀ (Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1)) :
    score F (Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1) p₀ ≤
      debt F (move (!o) c).u (F.mirror.act p₀) := by
  let t := Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1
  have hn := vec_ne_zero (mem_comparisons.mp hc).1
  have ho := vec_in rm (off_sub _ (mem_comparisons.mp hc).1)
  have ht' : vec t ≠ 0 := by
    rw [show vec t = r₀ * twist o (vec c.1) from recenter_vec ..]
    exact mul_ne_zero ha.ne (twist_ne hn _)
  rw [score]
  split_ifs with hh
  · have h₁ := hh.resolve_left ht'
    have h₂ : ¬1 ≤ step F (vec t) (F.mirror.act p₀) := fun h => hs p₀ hp ⟨hh,Or.inr h⟩
    have hm := he _ (ht.stable p₀ hp)
    have hm' := hm.2
    rw [step_move rm hc] at hm'
    rw [recenter_step ha hu ho hn (he _ hp).1 (he _ hp).2] at h₁
    unfold t at h₂
    rw [recenter_step ha hu ho hn hm.1 hm.2] at h₂
    have hr : reflectPlace F (!o) (F.mirror.act p₀) = reflectPlace F o p₀ := by
      cases o
      · exact F.mirror.inv _
      rfl
    rw [debt,step_move rm hc,hr,if_pos (by omega)]
  exact Nat.zero_le _

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def rawTotal (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K))
    (D : Finset Segment) (o : Bool) (g : Motion) :=
  ∑ c ∈ fiber o (raw P D) g, crossWeight F S₀ (!o) c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_le (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) :
    rawTotal P F S₀ D o g ≤ occurrences P D o g := by
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => zed_le _ _ _)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_transfer (ctx : BiConditions P F θ) (h : Abundant P F θ)
    (ha : Balanced F (exp (3*θ)) g.u r₀) (hu : Angle F g.u) (o : Bool) (k : ℕ) (z : ℂ) :
    rawTotal P F (tests P F θ) D o g ≤
      ∑ s ∈ (drawn o g D).image (Prod.map (recenter o r₀ z) (recenter o r₀ z)),
        (value F 0.75 (localTests F P θ g.u k) s + surcharge F (localTests F P θ g.u k) s) := by
  have hi := recenter_inj o ha.ne z
  have hs : (fiber o (raw P D) g).image Prod.fst ⊆ drawn o g D := by
    intro s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨hca,hcg⟩ := mem_fiber.mp hc
    rw [← hcg]
    exact raw_drawn hca _
  rw [sum_image (hi.prodMap hi).injOn]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => add_nonneg (val_nonneg _ (by norm_num) _ _) (surcharge_nn ..)))
  rw [sum_image (source_inj (raw_sub _ _) _ _)]
  apply sum_le_sum
  intro c hc
  obtain ⟨hc',rfl⟩ := mem_fiber.mp hc
  refine corrected_bound ?_ (local_paired hu P θ k)
  intro T hb ht hx
  have he : ∀ p ∈ T, 3*exp (3*θ) < log (primeSize p) ∧ step F (move o c).u p = 0 := by
    intro p hp
    obtain ⟨hp,_,_,he⟩ := window_iff.mp (hb hp)
    have h₁ := (test_range F P θ p hp).1
    have h₂ := test_high h
    unfold High at h₂
    have hm := ctx.room.min
    refine ⟨?_,he⟩
    nlinarith [sq_nonneg (exp (3*θ)^2-1)]
  rw [crossWeight,Zed,value_eq,show (1:ℝ)-0.75 = 0.25 by norm_num]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [count_hits,card_marked (test_paired ..) true]
  have ht' : T ⊆ tests P F θ := hb.trans (filter_subset _ _)
  exact (sum_le_sum (g:=fun p => debt F (move (!o) c).u (reflectPlace F true p))
    (fun _ hp => recentered_debt ctx.room (raw_sub _ _ hc') o ha hu z he ht hp hx)).trans
      (sum_le_sum_of_subset_of_nonneg ht' fun _ _ _ => Nat.zero_le _)

end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_sieve (ctx : BiConditions P F θ) (hd : LargeFamily P θ D)
    (h : Abundant P F θ) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g)
    (hl : lowerCut F P θ g.u (Spin.freq o P g) < limit (L (Spin.freq o P g))) :
    let k := Spin.freq o P g
    rawTotal P F (tests P F θ) D o g ≤ model 0.75 (localTests F P θ g.u k) *
      (2*(1.05*(drawn o g D).card +
        big 200 θ * big 200 θ * (exp (-lowerCut F P θ g.u k/3) * k^2))) := by
  intro k
  obtain ⟨z,hz⟩ := dom_nonempty hf
  obtain ⟨r,ha⟩ := balance_domain ctx.room g.u
  let f := recenter o r z
  have hi := recenter_inj o ha.ne z
  let U := (dom o P g).image f
  let E := (drawn o g D).image (Prod.map f f)
  have hsub : E ⊆ U ×ˢ U := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp (drawn_sub hd.sub hs)
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  have he : U.card = k := card_image_of_injective _ hi
  have he' : E.card = (drawn o g D).card := card_image_of_injective _ (hi.prodMap hi)
  have hbox : DomainBox F P (exp (3*θ)) g.u U := recenter_box ctx.room ha hu hz hf
  obtain ⟨rm⟩ := hbox.room ctx.room
  have hra : Range (localTests F P θ g.u k) (L U.card) (lowerCut F P θ g.u k) := by
    rw [he]; exact window_range _ _ _ _ _
  have hh : Ample U (5*exp (3*θ)+gap F P g.u U.card) := by
    rw [Ample,he]; exact (ready_local hl).1
  have hy : High (5*exp (3*θ)+gap F P g.u U.card) (lowerCut F P θ g.u k) := by
    rw [he]; exact inner_high _ _ _ (exp_pos _).le
  have ht : Local.Tiled E (big 200 θ * big 200 θ) :=
    image_tiles hi (overlap_tiles _ hd.tiled hd.tiled)
  have hv := (tiled_sieve rm hh hy hra (by norm_num : (0:ℝ) ≤ 0.75)
    (by norm_num) ht hsub).upper
  rw [he,he'] at hv
  have hw := surcharge_bound rm hh hy hra (local_paired hu P θ k) hsub
  rw [he] at hw
  refine (raw_transfer ctx h ha hu o k z).trans ?_
  rw [sum_add_distrib]
  have hb : 1 ≤ big 200 θ := one_le_exp_iff.mpr (exp_pos _).le
  have h₁ := one_le_mul_of_one_le_of_one_le hb hb
  have h₂ := (model_pos 0.75 (localTests F P θ g.u k)).le
  have h₃ : (0:ℝ) ≤ (drawn o g D).card := Nat.cast_nonneg _
  linarith only [hv,hw,mul_nonneg h₂ h₃,mul_le_mul_of_nonneg_right h₁
    (mul_nonneg h₂ (mul_nonneg (exp_pos (-lowerCut F P θ g.u k/3)).le (sq_nonneg (k:ℝ))))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_bound :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → LargeFamily P t D → ∀ {g : Motion}, Angle F g.u →
      ∀ {o : Bool}, 2 ≤ Spin.freq o P g →
      let k := Spin.freq o P g
      rawTotal P F (tests P F t) D o g ≤
        model 0.75 (tests P F t) * exp 24 *
          (qFactor P.card k * EFactor F P t g.u k *
            (occurrences P D o g + dust 999 t*(k:ℝ)^2)) := by
  filter_upwards [bi_abundant,q_model,errors] with t ha hq he P F D ctx hd g hu o hf
  intro k
  have hk : 1 ≤ k := le_trans (by decide) hf
  have hl : k ≤ P.card := card_le_card (filter_subset _ _)
  have hh := hq ctx hu hk hl
  let C := occurrences P D o g
  let V := C + dust 999 t*(k:ℝ)^2
  have hc : 0 ≤ C := occ_nn ..
  have hv : C ≤ V := le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have hx := hc.trans hv
  have h₁ : rawTotal P F (tests P F t) D o g ≤
      model 0.75 (localTests F P t g.u k) * (8*V) := by
    rcases le_or_gt (limit (L k)) (lowerCut F P t g.u k) with h|h
    · rw [small_local h,model,volume,sum_empty,mul_zero,neg_zero,exp_zero,one_mul]
      exact (raw_le P D o g).trans (by change C ≤ _; linarith)
    refine (raw_sieve ctx hd (ha ctx) hu hf h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (model_pos ..).le
    have hn : ((drawn o g D).card:ℝ) ≤ C+k := by
      unfold C occurrences
      exact_mod_cast drawn_size hd.sub o hu.unit
    rw [show 8*V = 2*(4*V) by ring]
    exact mul_le_mul_of_nonneg_left (he hk (ready_local h).2 (inner_large _ _ _) hc hn)
      (by norm_num)
  refine (h₁.trans (mul_le_mul_of_nonneg_right hh (by positivity))).trans ?_
  have hq₁ := qFactor_pos P.card k
  have hq₂ : 0 < EFactor F P t g.u k := exp_pos _
  have hq₃ := model_pos 0.75 (tests P F t)
  have h₂ : exp 21*8 ≤ exp 24 := by
    rw [show (24:ℝ) = 21+3 by norm_num,exp_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]) (exp_pos _).le
  change _ ≤ _ * (qFactor P.card k * EFactor F P t g.u k * V)
  linarith only [mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ model 0.75 (tests P F t)*qFactor P.card k*EFactor F P t g.u k*V)]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end

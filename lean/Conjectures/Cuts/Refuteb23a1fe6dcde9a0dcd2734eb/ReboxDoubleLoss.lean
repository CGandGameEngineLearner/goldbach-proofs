import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxAbundant

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: count all line sections from opposite centers. Restrict the weighted lower bound to mixed edges.
-/

/- DoubleLoss -/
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tiled_nonneg (ht : Local.Tiled D K) : 0 ≤ K := by
  induction ht with
  | rect => norm_num
  | empty => exact le_rfl
  | join _ _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | mono _ h h' => exact h'.trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tiled_bound {w : Segment → ℝ}
    (hμ : 0 ≤ μ) (hm : 0 ≤ M₀)
    (h : ∀ U ⊆ P, ∀ V ⊆ P, Estimate (∑ s ∈ U ×ˢ V, w s) (U.card*V.card) μ M₀)
    (ht : Local.Tiled D K) (hd : D ⊆ P ×ˢ P) :
    Estimate (∑ s ∈ D, w s) D.card μ (K*M₀) := by
  induction ht with
  | rect U V =>
    rw [card_product,Nat.cast_mul,one_mul]
    obtain h₁|h₁ := U.eq_empty_or_nonempty
    · simp [Estimate,h₁,mul_nonneg hμ hm]
    obtain h₂|h₂ := V.eq_empty_or_nonempty
    · simp [Estimate,h₂,mul_nonneg hμ hm]
    have hs (x y : ℂ) (hx : x ∈ U) (hy : y ∈ V) : x ∈ P ∧ y ∈ P :=
      mem_product.mp (hd (show (x,y) ∈ U ×ˢ V from mem_product.mpr ⟨hx,hy⟩))
    exact h U (fun x hx => (hs x _ hx h₂.choose_spec).1)
      V (fun y hy => (hs _ y h₁.choose_spec hy).2)
  | empty => simp [Estimate]
  | @join D E x y ht₁ ht₂ hde ih₁ ih₂ =>
    have hh := add_le_add (ih₁ (subset_union_left.trans hd)) (ih₂ (subset_union_right.trans hd))
    unfold Estimate
    rw [sum_union hde,card_union_of_disjoint hde,Nat.cast_add,add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (hh.trans (le_of_eq (by ring)))
  | mono _ h ih => exact (ih hd).weaken hμ (mul_le_mul_of_nonneg_right h hm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tiled_sieve (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : Local.Tiled D K) (hd : D ⊆ P ×ˢ P) :
    Estimate (∑ s ∈ D, value F a S₀ s) D.card (model a S₀)
      (K*(exp (-Y/3)*(P.card:ℝ)^2)) := by
  refine tiled_bound (model_pos ..).le (by positivity) ?_ ht hd
  intro U hu V hv
  apply (Room.sieve (rm:=rm) hh hy hr ha ha' hu hv).weaken (model_pos ..).le
  have hv₁ : √(U.card:ℝ)*√(V.card:ℝ) ≤ P.card := by
    rw [← sqrt_mul (Nat.cast_nonneg _),← sqrt_sq (Nat.cast_nonneg P.card),
      sq (P.card:ℝ)]
    exact sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr (card_le_card hu))
      (Nat.cast_le.mpr (card_le_card hv)) (by positivity) (by positivity))
  rw [mul_assoc,sq]
  gcongr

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem squares_blocks (j : ℕ) (hy : 1000 ≤ Y)
    (ht : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hr : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y) :
    ∑ p ∈ S₀, chance p ^ 2 ≤ exp (15-Y) := by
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
    have he : exp (15-2*Y) ≤ exp (14-Y) := exp_le_exp.mpr (by linarith)
    refine (add_le_add bl.squares (ih (by linarith) (by linarith) hd)).trans ?_
    rw [show 15-Y = 14-Y+1 by ring,exp_add]
    nlinarith [add_one_le_exp 1,exp_pos (14-Y)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chance_square (hi : Interval S₀ Λ Y) (hl : 0 ≤ Λ) :
    ∑ p ∈ S₀, chance p ^ 2 ≤ exp (15-Y) := by
  obtain ⟨j,_,hj⟩ := hi.depth hl
  exact squares_blocks _ hi.start hi.good hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def hitList (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :=
  S₀.filter (Hit F s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem value_eq (F : StableField) (a : ℝ) (S₀ : Finset (Place F.K)) (s : Segment) :
    value F a S₀ s = (1-a)^(hitList F S₀ s).card := by
  rw [← prod_const,hitList,prod_filter]
  apply prod_congr rfl
  intro p _
  simp only [Bonferroni.scale,mark]
  split_ifs <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem val_nonneg (F : StableField) (ha : a ≤ 1) (S₀ : Finset (Place F.K)) (s : Segment) :
    0 ≤ value F a S₀ s := by rw [value_eq]; exact pow_nonneg (by linarith) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem val_sub (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : T₀ ⊆ S₀) (s : Segment) :
    value F a S₀ s ≤ value F a T₀ s := by
  rw [value_eq,value_eq]
  exact pow_le_pow_of_le_one (by linarith) (by linarith)
    (card_le_card (filter_subset_filter _ hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_eq (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :
    value F 0.5 S₀ s = exp (-(log 2 * (hitList F S₀ s).card)) := by
  rw [value_eq,mul_comm,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),← inv_pow]
  norm_num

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem value_test (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hi : logN I₀.val ≤ L P.card/32) (hf : Free I₀ S₀) :
    ∑ s ∈ P ×ˢ P, rm.test I₀ s * value F a S₀ s ≤
      (model a S₀*P.card^2) * exp (71*H^2) * (sizeI I₀)⁻¹ := by
  have hs := (rm.extra_sieve hh hy hr ha ha' hf hi
    (Subset.refl _) (Subset.refl _)).upper
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  have hp : 0 ≤ model a S₀ := (model_pos ..).le
  change _ ≤ model a S₀ * _ at hs
  apply hs.trans
  have h : 1.05*exp (70*H^2) + exp (-Y/3) ≤ exp (71*H^2) := by
    rw [show 71*H^2 = H^2+70*H^2 by ring,exp_add]
    have he : 3 ≤ exp (H^2) := by nlinarith [rm.min,add_one_le_exp (H^2)]
    have he' : 1 ≤ exp (70*H^2) := one_le_exp_iff.mpr (by positivity)
    nlinarith [tiny_error (hy.lower rm.min)]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_left (all_test rm hh hi) hp,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ model a S₀*P.card^2*(sizeI I₀)⁻¹)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem hit_dvd (rm : Room P F H) (hy : High H Y) (hp : Y < log (primeSize p₀))
    (hs : s ∈ P ×ˢ P) (hh : Hit F s p₀) :
    p₀.asIdeal ∣ principal (rm.integer s) := by
  by_cases hn : vec s = 0
  · exact Ideal.dvd_span_singleton.mpr (by
      have he : rm.clearedVec s = 0 := by rw [Room.clearedVec,dil,hn,mul_zero]
      rw [Room.integer,he,show reprZ F 0 = 0 by simpa using reprZ_nat F 0]
      exact Ideal.zero_mem _)
  have h := hh.resolve_left hn
  rw [intact rm hy hs hn hp,carrierI_val (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)] at h
  have hz : rm.integer s ≠ 0 := reprZ_ne (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)
  simpa only [pow_one] using (ord_ge p₀ (Lattice.principal_ne.mpr hz) (m:=1)).mp (by exact_mod_cast h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pair (F : StableField) (p : Place F.K) := ({F.mirror.act p,p} : Finset (Place F.K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_sub (h : Paired F S₀) (hp : p₀ ∈ S₀) : pair F p₀ ⊆ S₀ := by
  simp only [pair,insert_subset_iff,singleton_subset_iff]
  exact ⟨h.stable _ hp,hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_value (hp : F.mirror.act p₀ ≠ p₀) :
    price (pair F p₀) = 2*log (primeSize p₀) ∧
    volume (pair F p₀) = 2*chance p₀ ∧
    (sizeI (packet (pair F p₀) 1))⁻¹ = chance p₀^2 := by
  have he : price (pair F p₀) = 2*log (primeSize p₀) := by
    simp [price,pair,hp,F.mirror.size,two_mul]
  refine ⟨he,?_,?_⟩
  · simp [volume,pair,chance,hp,F.mirror.size,two_mul]
  rw [packet_size,he,Nat.cast_one,one_mul,two_mul,exp_add,exp_log (primeSize_pos _),
    chance,inv_pow,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packet_free {A : Finset (Place F.K)} (hd : Disjoint A S₀) : Free (packet A 1) S₀ := by
  intro p hp
  change IsCoprime (factors A ^ 1) _
  rw [pow_one]
  exact (other_prime (disjoint_right.mp hd hp)).symm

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Double (F : StableField) (s : Segment) (p : Place F.K) :=
  Hit F s p ∧ Hit F s (F.mirror.act p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Single (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ S₀, ¬Double F s p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem double_one (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) (hp : p₀ ∈ S₀) :
    ∑ s ∈ P ×ˢ P with Double F s p₀, value F 0.5 S₀ s ≤
      model 0.5 S₀ * P.card^2 * exp (1+71*H^2) * chance p₀^2 := by
  let A := pair F p₀
  let B := S₀ \ A
  have hb : B ⊆ S₀ := sdiff_subset
  have hs : A ⊆ S₀ := pair_sub ht hp
  obtain ⟨he,he',hn⟩ := pair_value (ht.moved _ hp)
  have hi : logN (packet A 1).val ≤ L P.card/32 := by
    rw [packet_log,he]
    have h := (hr p₀ hp).2
    unfold limit at h
    have h' : 0 ≤ L P.card := le_trans (by positivity) hh
    linarith
  have hf : Free (packet A 1) B := packet_free (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  have hu := value_test rm hh hy (hr.mono hb) (by norm_num : (0:ℝ) ≤ 0.5)
    (by norm_num) hi hf
  have hm : model 0.5 B ≤ model 0.5 S₀ * exp 1 := by
    have he₁ : volume B + volume A = volume S₀ := sum_sdiff hs
    unfold model
    rw [← exp_add,exp_le_exp]
    change volume A = _ at he'
    linarith [(chance_range p₀).2]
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
      exact val_sub (by norm_num) (by norm_num) hb _
    exact mul_nonneg (rm.test_nonneg ..) (val_nonneg _ (by norm_num) _ _)
  rw [hn,exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (exp_pos _).le)
    (sq_nonneg _)).trans (le_of_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem double_loss (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) :
    ∑ s ∈ P ×ˢ P with ¬Single F S₀ s, value F 0.5 S₀ s ≤
      model 0.5 S₀ * P.card^2 * exp (-Y/2) := by
  have hl : 0 ≤ L P.card := le_trans (by positivity) hh
  have hw := model_pos 0.5 S₀
  calc
    _ ≤ ∑ p ∈ S₀, ∑ s ∈ P ×ˢ P with Double F s p, value F 0.5 S₀ s := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun s hs => ?_
      have h (p : Place F.K) (_ : p ∈ S₀) :
          0 ≤ if Double F s p then value F 0.5 S₀ s else 0 := by
        split_ifs
        · exact val_nonneg _ (by norm_num) _ _
        exact le_rfl
      by_cases hn : ¬Single F S₀ s
      · rw [if_pos hn]
        unfold Single at hn
        push Not at hn
        obtain ⟨p,hp,hp'⟩ := hn
        simpa only [if_pos hp'] using single_le_sum h hp
      rw [if_neg hn]
      exact sum_nonneg h
    _ ≤ ∑ p ∈ S₀, model 0.5 S₀ * P.card^2 * exp (1+71*H^2) * chance p^2 :=
      sum_le_sum fun _ hp => double_one rm hh hy hr ht hp
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_left (chance_square (rm.interval hy hr) hl) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      unfold High at hy
      nlinarith [rm.min,sq_nonneg (H^2-2)]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- EnergyFloor -/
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cutoff (S₀ : Finset (Place F.K)) := exp (-0.342*volume S₀)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tilt (h : cutoff S₀ < value F 0.5 S₀ s) :
    value F 0.5 S₀ s ≤ exp (0.002475*volume S₀)*value F 0.50249 S₀ s := by
  let j := (hitList F S₀ s).card
  rw [cutoff,half_eq,exp_lt_exp] at h
  have hm : (j:ℝ) ≤ 0.495*volume S₀ := by
    change _ < -(log 2 * (j:ℝ)) at h
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) j,volume_nonneg S₀]
  have hp : 1-0.5 ≤ exp 0.005 * (1-0.50249) := by
    linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.005)]
  rw [value_eq,value_eq]
  refine (pow_le_pow_left₀ (by norm_num) hp j).trans ?_
  rw [mul_pow,← exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith))
    (pow_nonneg (by norm_num) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem full_weight (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∑ s ∈ P ×ˢ P, value F a S₀ s ≤ 2 * model a S₀ * P.card^2 := by
  have h := (Room.sieve (rm:=rm) hh hy hr ha ha' (Subset.refl _) (Subset.refl _)).upper
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (tiny_error (hy.lower rm.min))
    (by have := model_pos a S₀; positivity : 0 ≤ model a S₀ * P.card^2),
    show 0 ≤ model a S₀ * P.card^2 by have := model_pos a S₀; positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tilt_loss (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) :
    ∑ s ∈ P ×ˢ P with cutoff S₀ < value F 0.5 S₀ s, value F 0.5 S₀ s ≤
      model 0.5 S₀ * P.card^2 * (2*exp (-0.000015*volume S₀)) := by
  have hw := full_weight rm hh hy hr (by norm_num : (0:ℝ) ≤ 0.50249) (by norm_num)
  calc
    _ ≤ ∑ s ∈ P ×ˢ P, exp (0.002475*volume S₀)*value F 0.50249 S₀ s := by
      rw [sum_filter]
      apply sum_le_sum
      intro s _
      split_ifs with hs
      · exact tilt hs
      exact mul_nonneg (exp_pos _).le (val_nonneg _ (by norm_num) _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans (le_of_eq ?_)
      have he : exp (0.002475*volume S₀)*model 0.50249 S₀ =
          model 0.5 S₀ * exp (-0.000015*volume S₀) := by
        rw [model,model,← exp_add,← exp_add]
        congr 1
        ring
      linarith only [congrArg (fun x : ℝ => x * P.card^2) he]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lineLimit (n : ℕ) := ⌈exp (0.17*W n)⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lineLimit_pos (n : ℕ) : 0 < lineLimit n := Nat.ceil_pos.mpr (exp_pos _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lineLimit_le (hw : 0 ≤ W n) : (lineLimit n : ℝ) ≤ 2*exp (0.17*W n) := by
  unfold lineLimit
  linarith [Nat.ceil_lt_add_one (exp_pos (0.17*W n)).le,
    one_le_exp_iff.mpr (by positivity : 0 ≤ 0.17*W n)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exp_W (hl : 0 < L n) : exp (W n) = L n := exp_log hl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sqrt_W (hl : 0 < L n) : exp (W n/2) = √(L n) := by rw [exp_half,exp_W hl]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exp_frac (ctx : BiConditions P F θ) : exp (W P.card/2) ≤ P.card := by
  rw [sqrt_W ctx.Lpos]
  have hp := ctx.npos
  exact (Real.sqrt_le_iff.mpr ⟨hp.le,
    by unfold L; nlinarith [sq_nonneg ((P.card:ℝ)-1),log_le_sub_one_of_pos (show 0 < 2*(P.card:ℝ) by positivity)]⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem line_cost (ctx : BiConditions P F θ) (hw : 0 ≤ W P.card) :
    Classes.lineCostCross P ctx.red ctx.blue (lineLimit P.card) ≤ 201*P.card^2*exp (-(0.17*W P.card)) := by
  let R := exp (0.17*W P.card)
  have hp := ctx.npos
  have hh : R*R ≤ √(L P.card) := by
    rw [← sqrt_W ctx.Lpos]
    unfold R
    rw [← exp_add,exp_le_exp]
    linarith
  have hn : R ≤ P.card :=
    (exp_le_exp.mpr (by linarith : 0.17*W P.card ≤ W P.card/2)).trans (exp_frac ctx)
  have hb : (4*Cross661.count ctx.red ctx.blue:ℝ)*R*R ≤ 4*P.card := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    have hu := exp_frac ctx
    rw [sqrt_W ctx.Lpos] at hu
    linarith [ctx.count]
  have hr : 0 < R := exp_pos _
  rw [Classes.lineCostCross,exp_neg,← div_eq_mul_inv,le_div_iff₀ hr]
  have ha : 192*(P.card:ℝ)^2 / lineLimit P.card * R ≤ 192*(P.card:ℝ)^2 := by
    have hc : R ≤ (lineLimit P.card:ℝ) := Nat.le_ceil _
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
      (div_mul_cancel₀ _ (hr.trans_le hc).ne').le
  have hz := mul_le_mul_of_nonneg_right (lineLimit_le hw)
    (show 0 ≤ (4*Cross661.count ctx.red ctx.blue:ℝ)*P.card*R by positivity)
  change (lineLimit P.card:ℝ)*_ ≤ 2*R*_ at hz
  linarith only [ha,hz,mul_le_mul_of_nonneg_right hb hp.le,mul_le_mul_of_nonneg_left hn hp.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem line_loss (ctx : BiConditions P F θ) (hw : 0 ≤ W P.card)
    (hu : volume S₀ ≤ W P.card + 13) :
    ((Classes.lineBad P (lineLimit P.card)).card:ℝ) * cutoff S₀ ≤
      model 0.5 S₀ * P.card^2 * (201*exp (3-0.012*W P.card)) := by
  have hh := (Classes.lineBad_cross ctx.part ctx.red_pos ctx.blue_pos (lineLimit_pos _)).trans
    (line_cost ctx hw)
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  unfold model
  have he : exp (-(0.17*W P.card))*exp (-0.342*volume S₀) ≤
      exp (-(0.5*volume S₀))*exp (3-0.012*W P.card) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ))]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def usable (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K)) (D : Finset Segment) :=
  ((D.filter (Single F S₀)).filter fun s => ¬cutoff S₀ < value F 0.5 S₀ s) \
    Classes.lineBad P (lineLimit P.card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem usable_spec (hd : D ⊆ P ×ˢ P) (hs : s ∈ usable P F S₀ D) :
    s ∈ D ∧ Single F S₀ s ∧ value F 0.5 S₀ s ≤ cutoff S₀ ∧
    s ∈ P.offDiag ∧ LineCap P (8*lineLimit P.card) s := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hs
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp (hd hx)
  have he : s ∈ P.offDiag := mem_offDiag.mpr ⟨ha,hb,fun he =>
    hn (mem_union_left _ (mem_diag.mpr ⟨ha,he⟩))⟩
  exact ⟨hx,ht,le_of_not_gt hv,he,by
    by_contra hg
    exact hn (mem_union_right _ (mem_filter.mpr ⟨he,hg⟩))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_off (hd : D ⊆ P ×ˢ P) : usable P F S₀ D ⊆ P.offDiag :=
  fun _ hs => (usable_spec hd hs).2.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem usable_loss (hd : D ⊆ P ×ˢ P) :
    ∑ s ∈ D, value F 0.5 S₀ s ≤ (∑ s ∈ usable P F S₀ D, value F 0.5 S₀ s) +
      (∑ s ∈ P ×ˢ P with ¬Single F S₀ s, value F 0.5 S₀ s) +
      (∑ s ∈ P ×ˢ P with cutoff S₀ < value F 0.5 S₀ s, value F 0.5 S₀ s) +
      ((Classes.lineBad P (lineLimit P.card)).card:ℝ)*cutoff S₀ := by
  let v := value F 0.5 S₀
  let A := D.filter (Single F S₀)
  let B := A.filter fun s => ¬cutoff S₀ < v s
  let E := Classes.lineBad P (lineLimit P.card)
  have hv (s : Segment) : 0 ≤ v s := val_nonneg _ (by norm_num) _ _
  have h₁ := sum_filter_add_sum_filter_not D (Single F S₀) v
  have h₂ := sum_filter_add_sum_filter_not A (fun s => cutoff S₀ < v s) v
  have h₃ := sum_sdiff (f:=v) (inter_subset_left (s₁:=B) (s₂:=E))
  rw [show B \ (B ∩ E) = B \ E by ext; simp] at h₃
  have h₄ : ∑ s ∈ B ∩ E, v s ≤ (E.card:ℝ)*cutoff S₀ := by
    calc
      _ ≤ ∑ _ ∈ B ∩ E, cutoff S₀ := sum_le_sum fun _ h =>
        le_of_not_gt (mem_filter.mp (mem_inter.mp h).1).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
          (exp_pos _).le
  have h₅ := sum_le_sum_of_subset_of_nonneg (f:=v)
    (filter_subset_filter (fun s => ¬Single F S₀ s) hd) (fun s _ _ => hv s)
  have h₆ := sum_le_sum_of_subset_of_nonneg (f:=v)
    (filter_subset_filter (fun s => cutoff S₀ < v s) ((filter_subset (Single F S₀) D).trans hd))
      (fun s _ _ => hv s)
  change ∑ s ∈ D, v s ≤ (∑ s ∈ B \ E, v s) + _ + _ + _
  simp only [B,E,A,v] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_range (F : StableField) (P : Finset ℂ) (θ : ℝ) :
    Range (tests P F θ) (L P.card) (exp (1000*θ)) := swap_range _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_high (h : Abundant P F θ) : High (exp (3*θ)) (exp (1000*θ)) :=
  le_trans h.scale.high (exp_le_exp.mpr (by linarith [h.at_least]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_size (ctx : BiConditions P F θ) (h : Abundant P F θ) :
    999999990000*θ ≤ volume (tests P F θ) := by
  linarith [ctx.large,h.many,h.at_least]

structure LargeFamily (P : Finset ℂ) (θ : ℝ) (D : Finset Segment) : Prop where
  sub : D ⊆ P ×ˢ P
  tiled : Local.Tiled D (big 200 θ)
  area : exp (-(1000000*θ))*P.card^2 ≤ D.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem error_budget :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BiConditions P F t → Abundant P F t →
      big 200 t * exp (-exp (1000*t)/3) + exp (-exp (1000*t)/2) +
        2*exp (-0.000015*volume (tests P F t)) + 201*exp (3-0.012*W P.card) ≤
      0.4 * exp (-(1000000*t)) := by
  have hb : ∀ᶠ t : ℝ in atTop, 3*(exp (200*t) + 2000000*t) ≤ exp (1000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hb,eventually_ge_atTop 1] with t hb ht P F ctx h
  have he : big 200 t * exp (-exp (1000*t)/3) ≤ exp (-(2000000*t)) := by
    rw [big,← exp_add,exp_le_exp]
    linarith
  have he' : exp (-exp (1000*t)/2) ≤ exp (-(2000000*t)) :=
    exp_le_exp.mpr (by linarith [exp_pos (200*t)])
  have hl : exp (-0.000015*volume (tests P F t)) ≤ exp (-(2000000*t)) :=
    exp_le_exp.mpr (by linarith [test_size ctx h])
  have hl' : exp (3-0.012*W P.card) ≤ exp (-(2000000*t)) :=
    exp_le_exp.mpr (by linarith [ctx.large])
  have hm : 205*exp (-(2000000*t)) ≤ 0.4*exp (-(1000000*t)) := by
    rw [show -(1000000*t) = 1000000*t+-(2000000*t) by ring,exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1000000*t)]) (exp_pos _).le
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_lower :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → LargeFamily P t D →
      model 0.5 (tests P F t) * (exp (-(1000000*t)) * P.card^2) / 2 ≤
        ∑ s ∈ usable P F (tests P F t) D, value F 0.5 (tests P F t) s := by
  filter_upwards [error_budget,bi_abundant] with t he ha P F D ctx hd
  have h := ha ctx
  have h₁ := double_loss ctx.room h.scale.ample (test_high h) (test_range F P t) (swap_paired _ _ _)
  have h₂ := tilt_loss ctx.room h.scale.ample (test_high h) (test_range F P t)
  have h₃ := line_loss ctx (by linarith [ctx.large,h.at_least]) h.upper
  have h₄ := (tiled_sieve ctx.room h.scale.ample (test_high h) (test_range F P t)
    (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num) hd.tiled hd.sub).lower
  have h₅ := usable_loss (F:=F) (S₀:=tests P F t) hd.sub
  have hp := model_pos 0.5 (tests P F t)
  linarith only [h₁,h₂,h₃,h₄,h₅,
    mul_le_mul_of_nonneg_left hd.area hp.le,
    mul_le_mul_of_nonneg_left (he ctx h) (by positivity :
      0 ≤ model 0.5 (tests P F t) * P.card^2),
    show 0 ≤ model 0.5 (tests P F t) * exp (-(1000000*t)) * P.card^2 by positivity]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weighted_cs {A B : Finset ℂ} (hd : D ⊆ Local.crossEdges A B) (w : Segment → ℝ) :
    (∑ s ∈ D, w s)^2 ≤ Cross661.count A B *
      ∑ c ∈ comparisons D lengthOf, w c.1*w c.2 := by
  have h : ∀ s ∈ D, lengthOf s ∈ Cross661.lengths A B :=
    fun _ hs => Local.edge_length (hd hs)
  have h' : ∀ c ∈ comparisons D lengthOf, lengthOf c.1 ∈ Cross661.lengths A B :=
    fun c hc => h _ (mem_comparisons.mp hc).1
  have he := sum_mul_sq_le_sq_mul_sq (Cross661.lengths A B) (fun _ => (1:ℝ))
    (fun t => ∑ s ∈ D with lengthOf s = t, w s)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_fiberwise_of_maps_to h] at he
  refine he.trans (le_of_eq ?_)
  rw [← sum_fiberwise_of_maps_to (g:=fun c : Comparison => lengthOf c.1) h' (fun c : Comparison => w c.1*w c.2)]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [comparisons_fiber,sum_product,sq,sum_mul_sum]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def family (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K)) (D : Finset Segment) :=
  comparisons (usable P F S₀ D) lengthOf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem family_all (hd : D ⊆ P ×ˢ P) : family P F S₀ D ⊆ Motion.all P :=
  comparisons_mono (weight_off hd) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def amount (F : StableField) (S₀ : Finset (Place F.K)) (c : Comparison) :=
  value F 0.5 S₀ c.1 * value F 0.5 S₀ c.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem amount_nonneg (F : StableField) (S₀ : Finset (Place F.K)) (c : Comparison) :
    0 ≤ amount F S₀ c :=
  mul_nonneg (val_nonneg _ (by norm_num) _ _) (val_nonneg _ (by norm_num) _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_floor (ctx : BiConditions P F θ) (h : Abundant P F θ) :
    model 1.5 (tests P F θ) * L P.card * exp (-(3000000*θ)) ≤
      (model 0.5 (tests P F θ) * exp (-(1000000*θ)))^2 * √(L P.card) / 4 := by
  rw [← sqrt_W ctx.Lpos,← exp_W ctx.Lpos,model,model,le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 4] : (4:ℝ) ≤ exp 4)
    (by positivity)).trans ?_
  simp only [← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [h.many,h.at_least]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem energy_floor :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      ∀ ctx : BiConditions P F t, LargeFamily P t D → D ⊆ ctx.edges →
      model 1.5 (tests P F t) * L P.card * exp (-(3000000*t)) * P.card^3 ≤
        ∑ c ∈ family P F (tests P F t) D, amount F (tests P F t) c := by
  filter_upwards [weight_lower,bi_abundant] with t hw ha P F D ctx hd hed
  let S₀ := tests P F t
  have hh := (pow_le_pow_left₀ (by have := model_pos 0.5 S₀; unfold model; positivity)
    (hw ctx hd) 2).trans (weighted_cs (A:=ctx.red) (B:=ctx.blue)
      (D:=usable P F S₀ D) (fun _ h => hed (usable_spec hd.sub h).1) (value F 0.5 S₀))
  have hn : 0 ≤ ∑ c ∈ family P F S₀ D, amount F S₀ c :=
    sum_nonneg fun _ _ => amount_nonneg ..
  refine (mul_le_mul_of_nonneg_right (scale_floor ctx (ha ctx)) (by positivity)).trans ?_
  apply le_of_mul_le_mul_right _ ctx.npos
  unfold amount family at hn ⊢
  simp only [S₀] at hh hn
  linarith only [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (L P.card)),
    mul_le_mul_of_nonneg_right ctx.count hn]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- SplitWeights -/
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clear_frac (hx : x ∈ F.K) :
    ∃ v w : 𝓞 F.K, v ≠ 0 ∧ F.evalC w = x * F.evalC v := by
  obtain ⟨w,v,hv,he⟩ := IsFractionRing.div_surjective (𝓞 F.K) (pick F x)
  have hn := nonZeroDivisors.ne_zero hv
  refine ⟨v,w,hn,(div_eq_iff (eval_ne hn)).mp ?_⟩
  exact (congrArg F.K.subtype he).trans (pick_spec hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step_conj (hx : x ∈ F.K) (hn : x ≠ 0) (p : Place F.K) :
    step F (conj x) p = step F x (F.mirror.act p) := by
  obtain ⟨v,w,hv,he⟩ := clear_frac hx
  have hw : w ≠ 0 := fun h => mul_ne_zero hn (eval_ne hv) (by rw [← he,h,map_zero])
  have hf : F.evalC (F.flip w) = conj x * F.evalC (F.flip v) := by
    rw [F.eval_flip,F.eval_flip,he,map_mul]
  rw [step_eq (F.stable x hx) ((map_ne_zero _).mpr hn) (flip_ne hv) hf,
    step_eq hx hn hv he,ord_flip hw,ord_flip hv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def reflectPlace (F : StableField) (o : Bool) (p : Place F.K) := if o then F.mirror.act p else p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reflect_inv (F : StableField) (o : Bool) :
    Function.Involutive (reflectPlace F o) := by
  intro p
  cases o
  · rfl
  exact F.mirror.inv _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem twist_mem (hx : x ∈ F.K) (o : Bool) : twist o x ∈ F.K := by
  cases o
  · exact hx
  exact F.stable _ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem twist_ne (hx : x ≠ 0) (o : Bool) : twist o x ≠ 0 := by
  cases o
  · exact hx
  exact (map_ne_zero (starRingEnd ℂ)).mpr hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step_twist (hx : x ∈ F.K) (hn : x ≠ 0) (o : Bool) (p : Place F.K) :
    step F (twist o x) p = step F x (reflectPlace F o p) := by
  cases o
  · rfl
  exact step_conj hx hn p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem move_mem (rm : Room P F H) (hc : c ∈ All P) (o : Bool) : (move o c).u ∈ F.K := by
  obtain ⟨h,h',_⟩ := mem_comparisons.mp hc
  have he : (move o c).u = vec c.2 / twist o (vec c.1) :=
    (eq_div_iff (twist_ne (vec_ne_zero h) o)).mpr (send_vec o hc).symm
  rw [he]
  exact F.K.div_mem (vec_in rm (off_sub _ h')) (twist_mem (vec_in rm (off_sub _ h)) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step_move (rm : Room P F H) (hc : c ∈ All P) (o : Bool) (p : Place F.K) :
    step F (move o c).u p = step F (vec c.2) p - step F (vec c.1) (reflectPlace F o p) := by
  have h := (mem_comparisons.mp hc).1
  have hn := vec_ne_zero h
  have hm := vec_in rm (off_sub _ h)
  rw [send_vec o hc,step_mul (move_mem rm hc o) (twist_mem hm o) (nz_of_unit (unit_move o hc))
    (twist_ne hn o),step_twist hm hn,add_sub_cancel_right]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def debt (F : StableField) (u : ℂ) (p : Place F.K) : ℕ :=
  if step F u p < 0 then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def score (F : StableField) (s : Segment) (p : Place F.K) : ℕ :=
  if Hit F s p then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def marked (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :=
  S₀.filter fun p => step F u p < 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Zed (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :=
  (0.25:ℝ)^(marked F S₀ u).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem zed_pos (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :
    0 < Zed F S₀ u := by unfold Zed; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem zed_le (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :
    Zed F S₀ u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reflect_sum {M : Type} [AddCommMonoid M] (hp : Paired F S₀) (o : Bool)
    (f : Place F.K → M) : ∑ p ∈ S₀, f (reflectPlace F o p) = ∑ p ∈ S₀, f p := by
  have hm : ∀ p ∈ S₀, reflectPlace F o p ∈ S₀ := by
    intro p h
    cases o
    · exact h
    exact hp.stable _ h
  exact sum_bij' (fun p _ => reflectPlace F o p) (fun p _ => reflectPlace F o p) hm hm
    (fun p _ => reflect_inv ..) (fun p _ => reflect_inv ..) (fun p _ => rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_marked (hp : Paired F S₀) (o : Bool) (u : ℂ) :
    (marked F S₀ u).card = ∑ p ∈ S₀, debt F u (reflectPlace F o p) := by
  rw [reflect_sum hp,marked,card_filter]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem score_step (hn : vec s ≠ 0) (p : Place F.K) :
    score F s p = if 1 ≤ step F (vec s) p then 1 else 0 := by
  simp [score,Hit,hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem score_balance {i j k l : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (he : i+j = k+l) (hs : ¬(1 ≤ i ∧ 1 ≤ j)) (ht : ¬(1 ≤ k ∧ 1 ≤ l)) :
    ((if 1 ≤ i then 1 else 0) : ℕ) =
      (if k-i < 0 then 1 else 0) + (if l-i < 0 then 1 else 0) ∧
    ((if 1 ≤ l then 1 else 0) : ℕ) =
      (if k-i < 0 then 1 else 0) + (if k-j < 0 then 1 else 0) := by
  split_ifs <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem score_pair (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hf : Nonreal F) (hc : c ∈ All P) (hs : Single F S₀ c.1) (ht : Single F S₀ c.2)
    (hp : p₀ ∈ S₀) :
    score F c.1 p₀ =
      debt F (move false c).u p₀ + debt F (move true c).u (F.mirror.act p₀) ∧
    score F c.2 (F.mirror.act p₀) =
      debt F (move false c).u p₀ + debt F (move true c).u p₀ := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  have h := (hr p₀ hp).1
  have h' : Y < log (primeSize (F.mirror.act p₀)) := by rwa [F.mirror.size]
  have h₃ := vec_ne_zero h₁
  have h₄ := vec_ne_zero h₂
  have ha := hs _ hp
  have hb := ht _ hp
  simp only [Double,Hit,h₃,h₄,false_or] at ha hb
  simp only [score_step h₃,score_step h₄,debt,step_move rm hc,reflectPlace,Bool.false_eq_true,
    if_false,if_true,F.mirror.inv _]
  exact score_balance (step_nonneg rm hy (off_sub _ h₁) h₃ h)
    (step_nonneg rm hy (off_sub _ h₁) h₃ h')
    (step_nonneg rm hy (off_sub _ h₂) h₄ h)
    (step_nonneg rm hy (off_sub _ h₂) h₄ h') (by_length rm hf hc _) ha hb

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem charge_source (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hf : Nonreal F) (hc : c ∈ All P) (hs : Single F S₀ c.1) (ht : Single F S₀ c.2)
    (hp : p₀ ∈ S₀) (o : Bool) :
    score F c.1 p₀ =
      debt F (move o c).u (reflectPlace F o p₀) + debt F (move (!o) c).u (reflectPlace F (!o) p₀) := by
  have he := (score_pair rm hy hr hf hc hs ht hp).1
  cases o
  · exact he
  rw [add_comm]; exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_hits (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :
    (hitList F S₀ s).card = ∑ p ∈ S₀, score F s p := card_filter _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allocation (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hp : Paired F S₀) (hf : Nonreal F) (hc : c ∈ All P)
    (hs : Single F S₀ c.1) (ht : Single F S₀ c.2) (o : Bool) :
    amount F S₀ c = Zed F S₀ (move o c).u * Zed F S₀ (move (!o) c).u := by
  have h₁ : (hitList F S₀ c.1).card =
      (marked F S₀ (move false c).u).card + (marked F S₀ (move true c).u).card := by
    rw [count_hits,card_marked hp false,card_marked hp true (move true c).u,← sum_add_distrib]
    exact sum_congr rfl fun _ h => (score_pair rm hy hr hf hc hs ht h).1
  have h₂ : (hitList F S₀ c.2).card =
      (marked F S₀ (move false c).u).card + (marked F S₀ (move true c).u).card := by
    rw [count_hits,← reflect_sum hp true,card_marked hp false,
      card_marked hp false (move true c).u,← sum_add_distrib]
    exact sum_congr rfl fun _ h => (score_pair rm hy hr hf hc hs ht h).2
  rw [amount,value_eq,value_eq,h₁,h₂,← mul_pow,show (1-0.5:ℝ)*(1-0.5) = 0.25 by norm_num,pow_add]
  cases o
  · rfl
  rw [mul_comm]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unpaid (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hp : Paired F S₀) (hf : Nonreal F) (hc : c ∈ All P)
    (hs : Single F S₀ c.1) (ht : Single F S₀ c.2) (o : Bool)
    (hb : T₀ ⊆ S₀) (hm : ∀ p ∈ T₀, step F (move o c).u (reflectPlace F o p) = 0) :
    Zed F S₀ (move (!o) c).u ≤ value F 0.75 T₀ c.1 := by
  rw [Zed,value_eq,show (1:ℝ)-0.75 = 0.25 by norm_num]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [count_hits,card_marked hp (!o)]
  refine (sum_le_sum (s:=T₀) (g:=fun p => debt F (move (!o) c).u (reflectPlace F (!o) p))
    ?_).trans (sum_le_sum_of_subset_of_nonneg hb fun _ _ _ => Nat.zero_le _)
  intro p h
  rw [charge_source rm hy hr hf hc hs ht (hb h) o]
  have he : debt F (move o c).u (reflectPlace F o p) = 0 := by
    rw [debt,hm _ h,if_neg (lt_irrefl _)]
  rw [he,zero_add]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end

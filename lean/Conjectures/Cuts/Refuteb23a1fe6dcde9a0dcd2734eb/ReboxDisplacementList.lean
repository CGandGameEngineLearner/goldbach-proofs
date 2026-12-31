import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxInnerDegree

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: use a row test and count only mixed displacements. The shade bound adapts TerminalCleanup.
-/

/- DisplacementList -/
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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev widthZ (t : ℝ) := exp (400000000*t)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev highCost (t : ℝ) := big 110 t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_moment (hg : 0 < ξ) (hu : ξ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ t : ℝ in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ t^3 →
      Quotas k (exp (ξ*t)) d (widthZ t) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (200400000000/ξ)
  have hk' : 1 ≤ k := Nat.cast_pos.mp ((by positivity : (0:ℝ)<200400000000/ξ).trans hk)
  have hr : ∀ᶠ t : ℝ in atTop, exp (400000000*t)^501 ≤ exp (ξ*t)^k := by
    simp_rw [pow_scale ξ]
    have := (div_lt_iff₀ hg).mp hk
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (ξ*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨k,hk',?_⟩
  filter_upwards [hr,hs,Growth.grows hg 8,Growth.grows hg (2*k),eventually_ge_atTop 0]
    with t hr hs ht ht' hw d h₀ h₁
  exact ⟨ht,h₀,h₁.trans hs,hk',ht',
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : ξ ≤ 400000000) hw),hr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_windows (m : ℕ) (hm : 2 ≤ m) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, big 150 t ≤ n →
      Windows m n (widthZ t) (exp (b*t)) (big 150 t) (highCost t) := by
  obtain ⟨a,ha,h⟩ := windows_exponent m hm
  have ha' : (1024:ℝ) ≤ a := by exact_mod_cast ha
  have hw := fun x => Growth.grows (by norm_num : (0:ℝ)<400000000) x
  have hl : ∀ᶠ t : ℝ in atTop, big 110 t * exp (400000000*t)^202 ≤ big 150 t := by
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  refine ⟨↑a*400000000,by linarith,?_⟩
  filter_upwards [hw 2048,hw ((m:ℝ)*2*1024),hw (2^m*1024),
    hw (2*5^m),hw ((2*5^m)^m),hw (10^(2*(2*m))),
    big_bound (by norm_num : (0:ℝ)<110) ((100:ℝ)*(a*400000000)),hl,
    eventually_ge_atTop (0:ℝ)] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ ht ht' n hn
  rw [← pow_scale]
  refine h _ _ _ _ h₁ ((le_div_iff₀ (by norm_num)).mpr h₂)
    ((le_div_iff₀ (by norm_num)).mpr h₃) h₄ h₅ h₆ ?_
    ((big_mono ht' (by norm_num : (110:ℝ) ≤ 150)).trans hn) ht
  rw [widthZ,pow_scale,pow_scale]
  push_cast
  exact h₇

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_blocks (hg : 0 < ξ) (hb : 1 ≤ b) :
    ∀ᶠ t : ℝ in atTop, ∃ l : ℕ, (l:ℝ) ≤ exp (ξ*t) ∧
      highCost t ≤ (exp (b*t)^100)^(2^l : ℕ) := by
  filter_upwards [(bins_rate 220).le hg,eventually_ge_atTop 1] with t hl ht
  let l := bins 220 t
  have h₁ : 220*t ≤ l := Nat.le_ceil _
  have h₂ : exp (110*t) ≤ (2:ℝ)^l := by
    have he : (2:ℝ)^l = exp ((l:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [he,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have h₃ : 1 ≤ ((100:ℕ):ℝ)*(b*t) := by
    push_cast
    linarith [one_le_mul_of_one_le_of_one_le hb ht]
  refine ⟨l,hl,?_⟩
  rw [highCost,big,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
  apply h₂.trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact le_mul_of_one_le_right (by positivity) h₃

end Orders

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev RoomLaw (P : Finset ℂ) (C t : ℝ) :=
  BiRegion P C (big 150 t) (big 200 t) 0.000001 (100000000*t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lower_law (h : RoomLaw P C θ) (ht : 1 ≤ θ) :
    Local.RichRows P (big 150 θ) (exp (100000*θ)) (Local.scale P C / exp (70000000*θ)) := by
  obtain ⟨A,B,he,_,hb,hlaw⟩ := h.law
  rw [show 0.001*(100000000*θ) = 100000*θ by ring,
    show 0.7*(100000000*θ) = 70000000*θ by ring] at hlaw
  have ha : A ⊆ P := by rw [he]; exact subset_union_left
  have hb' : B ⊆ P := by rw [he]; exact subset_union_right
  have hh : 2 ≤ exp (100000*θ) := by linarith [add_one_le_exp (100000*θ)]
  refine hlaw.rows ha hb' (le_of_eq he) hb subset_union_left subset_union_right
    (big_one _ _) ?_ (exp_pos _).le
  have hs : 2 ≤ exp (100000*θ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hs (exp_pos (100000*θ)).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primes_cap :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (_ctx : BiConditions P F t)
      (Aₛ : Finset (Place F.K)), Aₛ ⊆ floorPrimes F t →
        (Aₛ.card:ℝ) ≤ big 200 t ∧ ∀ p ∈ Aₛ, (prime p:ℝ) ≤ big 100 t := by
  have h : ∀ᶠ t : ℝ in atTop, (big 100 t + 1)*t^3 ≤ big 200 t := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [h] with t ht P F ctx Aₛ hs
  have h' : ∀ p ∈ Aₛ, (prime p:ℝ) ≤ big 100 t :=
    fun p hp => (rat_size p).trans
      ((log_le_iff_le_exp (primeSize_pos p)).mp (below_iff.mp (hs hp)))
  exact ⟨(few_primes ctx h').trans ht,h'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regular_axes (hg : 0 < ξ) (m : ℕ) (hm : 2 ≤ m) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (_ctx : BiConditions P F t) (Aₛ : Finset (Place F.K)), Aₛ ⊆ floorPrimes F t →
      (∀ i ∈ Aₛ, exp (a*(100000000*t)) ≤ (prime i:ℝ)) →
      ∃ B ⊆ P, ((P \ B).card:ℝ) ≤ 193*P.card/exp (100000*t) ∧
        ∃ (axes : Place F.K → Pair P F) (l : ℕ), (l:ℝ) ≤ exp (ξ*t) ∧
          (∀ i ∈ Aₛ, B ⊆ (axes i).common i P) ∧
          Complete B axes id Aₛ m l (highCost t) (widthZ t) := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨b,hb,hw⟩ := choose_windows m hm
  obtain ⟨a,ha,hn⟩ := bi_all_normal (by norm_num : (0:ℝ)<0.000001)
    (show 100 ≤ 100*b by linarith)
  have he : ∀ᶠ t : ℝ in atTop, 192*exp (70000000*t)^2 ≤ widthZ t := by
    unfold widthZ
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨max a (100*b),ha.trans (le_max_left _ _),?_⟩
  filter_upwards [hw,stretch.eventually hn,Weighted.box_region hC hc,he,primes_cap,
    choose_blocks hg hb,eventually_ge_atTop (1:ℝ)] with t hw hn hreg he hp hl ht₁ P F ctx Aₛ hs hi
  have ht : 0 ≤ t := by linarith
  have hr := hreg ctx
  obtain ⟨U,axes,h₁,hU⟩ := hn hr (points ctx.room) Aₛ (hp ctx Aₛ hs).1
    (fun i h => (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans (hi i h))
  obtain ⟨l,hlt,hl⟩ := hl
  have h₂ : exp (b*t)^100 ≤ exp ((100*b)*(100000000*t)) := by
    rw [pow_scale,exp_le_exp]
    push_cast
    linarith [show 0 ≤ b*t from mul_nonneg (by linarith) ht]
  obtain ⟨B,hB,h₃,hc'⟩ := box_classes_cross (hw P.card hr.cap) hU h₂
    (fun i hi' => h₂.trans ((exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans (hi i hi')))
    hl hc (exp_pos _).le hr.toRegular (exp_pos _) he (lower_law hr ht₁)
  refine ⟨B,hB.trans hU.sub,?_,axes,l,hlt,fun i h => hB.trans (hU.bounded i h),hc'⟩
  have hi : P \ B ⊆ (P \ U) ∪ (U \ B) := by grind
  rw [show 0.001*(100000000*t) = 100000*t by ring] at h₁
  apply (Nat.cast_le.mpr ((card_le_card hi).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  apply (add_le_add h₁ ((lt_div_iff₀ (exp_pos _)).mpr h₃).le).trans
  exact le_of_eq (by ring)

end Orders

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev fee (t : ℝ) := 2*exp 13*exp (20*t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raised_upper :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (ctx : BiConditions P F t)
      {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      Small.PairUpper P (clean ctx S₀) (fee t*passingRate S₀) (highCost t) := by
  have he : ∀ᶠ t : ℝ in atTop, 3*exp (110*t) ≤ exp (120*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [scale_event,he,eventually_ge_atTop (0:ℝ)] with t sc ht hp P F ctx S₀ hh
  have h := sc P ctx.space
  refine lift_cutoff ctx.room h.ample h.high (half_range (swap_range _ _ _) hh)
    (clean_pass ..) (clean_off ..) (one_le_exp_iff.mpr
      (by positivity : 0 ≤ 20*t)) (big_pos' ..) ?_
  rw [highCost,big,exp_le_exp,← exp_add,show 20*t+100*t = 120*t by ring]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cost_raised (hu : ξ ≤ 1) :
    ∀ᶠ t : ℝ in atTop, ∀ n ω u : ℝ, 0 ≤ n → 0 ≤ ω → u ≤ 193*n/exp (100000*t) →
      2*(fee t*ω)*n*(u+n/highCost t)+exp (ξ*t)*(2*(fee t*ω)*n^2/widthZ t) ≤
        exp (-100*t)*ω*n^2 := by
  have hl : ∀ᶠ t : ℝ in atTop, 2*fee t*(193/exp (100000*t)+1/exp (100000*t))+
      exp (ξ*t)*(2*fee t/widthZ t) ≤ exp (-100*t) := by
    unfold widthZ fee
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hl,big_bound (by norm_num : (0:ℝ)<110) 100000] with t ht hh n ω u hn hw hv
  have h₁ : n/highCost t ≤ n/exp (100000*t) := div_le_div_of_nonneg_left hn (exp_pos _) hh
  have h₂ := add_le_add hv h₁
  apply (add_le_add_left (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 2*(fee t*ω)*n by unfold fee; positivity)) _).trans
  convert mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ω*n^2) using 1 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem power_quota (hg : 0 < ξ) (hb : 5*ξ < b) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp (ξ*t)^5 → exp (120*t)^n ≤ big b t := by
  simp_rw [pow_scale ξ]
  apply uniform_nat (by positivity)
  intro f hf
  ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem high_product (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, big 100 t ^ k ≤ highCost t ∧ big 100 t < highCost t := by
  filter_upwards [big_pow (by norm_num : (100:ℝ) < 110) k,eventually_gt_atTop (0:ℝ)]
    with t h ht
  exact ⟨h,exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith))⟩

end Orders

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_list (hb : 0 < b) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (ctx : BiConditions P F t) {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      ∀ Aₛ ⊆ floorPrimes F t, (∀ i ∈ Aₛ, exp (a*(100000000*t)) ≤ (prime i:ℝ)) →
      ∃ D ⊆ clean ctx S₀, (((clean ctx S₀) \ D).card:ℝ) ≤ exp (-100*t)*passingRate S₀*P.card^2 ∧
        PerLength D (listAt ctx.room Aₛ) (big b t) := by
  let ξ := min 1 (b/10)
  have hg : 0 < ξ := by unfold ξ; positivity
  have hu : ξ ≤ 1 := min_le_left _ _
  have hb' : 5*ξ < b := by linarith [show ξ ≤ b/10 from min_le_right _ _]
  obtain ⟨k,hk,hq⟩ := choose_moment hg hu
  obtain ⟨a,ha,hr⟩ := regular_axes hg (2*k) (by omega)
  refine ⟨a,ha,?_⟩
  filter_upwards [hr,hq,raised_upper,primes_cap,high_product k,
    read_limit,cost_raised hu,power_quota hg hb'] with t hr hq hup hprim hprod hread hc hpow
      P F ctx S₀ hh Aₛ hs hi
  obtain ⟨B,hB,hsize,axes,l,hlt,hin,hpass⟩ := hr ctx Aₛ hs hi
  obtain ⟨D,hD,hd,hcost,hits⟩ := sparse_residues (hq _ (by positivity) ctx.deg) hlt
    hpass hB (hup ctx hh) le_rfl (big_one 100 t) hprod.1 hprod.2
    (hprim ctx Aₛ hs).2 (Levels.multiplicity _)
  refine ⟨D,hD,hcost.trans (hc _ _ _ (Nat.cast_nonneg _) (omega_pos _).le hsize),
    fixed_length_list ctx.room (hD.trans (clean_off ..)) hd hin hits (exp_pos _).le
      (big_pos' ..).le ?_ hpow⟩
  intro i hi
  exact (Nat.cast_le.mpr (card_le_card ((image_mono _) hD))).trans (hread ctx S₀ _ (hs hi))

end Orders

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem merge_lists (rm : Room P F H) (h₁ : PerLength E (listAt rm Aₛ) a)
    (h₂ : ((D.image (listAt rm Bₛ)).card:ℝ) ≤ b)
    (hb : 0 ≤ b) (hs : S₀ ⊆ Aₛ ∪ Bₛ) :
    PerLength (E ∩ D) (listAt rm S₀) (a*b) := by
  intro U hu x hx
  have hg := h₁ U (hu.trans inter_subset_left) x hx
  refine image_by _ hg hb fun A ha he => ?_
  have hd := ha.trans (hu.trans inter_subset_right)
  refine determined_card ?_ ((Nat.cast_le.mpr (card_le_card ((image_mono _) hd))).trans h₂)
  intro s h z h' eq
  funext i
  rcases mem_union.mp (hs i.property) with hi|hi
  · exact congrFun (he _ h _ h') ⟨i.val,hi⟩
  exact congrFun eq ⟨i.val,hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_list (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (ctx : BiConditions P F t) {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      ∃ D ⊆ clean ctx S₀, (((clean ctx S₀) \ D).card:ℝ) ≤ exp (-d*t)*passingRate S₀*P.card^2 ∧
        PerLength D (listAt ctx.room (floorPrimes F t)) (big b t) := by
  have hb' : 0 < b/2 := by positivity
  obtain ⟨a,ha,hl⟩ := large_list hb'
  obtain ⟨e,he,hs⟩ := small_list ha hb'
  let d := min 10 (e/2)
  have h : ∀ᶠ t : ℝ in atTop, exp (-100*t)+exp (-e*t) ≤ exp (-d*t) := by
    have : d ≤ e/2 := min_le_right _ _
    have : d ≤ 10 := min_le_left _ _
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    constructor <;> linarith
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hl,hs,h,big_pow (by linarith : b/2 < b) 2]
    with t hl hs h hp P F ctx S₀ hh
  let B := (floorPrimes F t).filter fun i => (prime i:ℝ) ≤ exp (a*(100000000*t))
  let A := floorPrimes F t \ B
  obtain ⟨D,hD,hc,hd⟩ := hs ctx hh B (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨E,hE,hc',he⟩ := hl ctx hh A sdiff_subset (fun i hi =>
    le_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
  refine ⟨E ∩ D,inter_subset_left.trans hE,(Levels.loss_inter hc' hE hc).trans ?_,
    per_length_mono (merge_lists ctx.room he hd (big_pos' ..).le ?_) ?_⟩
  · linarith [mul_le_mul_of_nonneg_right h
      (show 0 ≤ passingRate S₀*P.card^2 by have := omega_pos S₀; positivity)]
  · intro i hi
    exact mem_union.mpr (or_iff_not_imp_right.mpr (fun h => mem_sdiff.mpr ⟨hi,h⟩))
  · rwa [← sq]

end Orders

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def unitPrice (F : StableField) (X : ℝ) :=
  (2*(X+2+3)+1)^F.degree * (2*exp 1+1)^F.degree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem units (h : ∀ s ∈ D, Good rm X Y Z s) (hx : 0 ≤ X)
    (he : ∀ s ∈ D, ∀ s' ∈ D, rates F (vec s) = rates F (vec s')) :
    ((D.image vec).card:ℝ) ≤ unitPrice F X := by
  have hl : ∀ u ∈ D.image vec, ∀ σ, |logs F u σ - log (radius F H (L P.card))| ≤ X+2 := by
    intro u hu σ
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := log_vec (h s hs) σ
    rw [abs_le]
    constructor <;> linarith
  refine count_by (fun x h => mem_image_of_mem (Rotation.flags F) h)
    (flags_card (by positivity) hl) (by positivity) ?_
  intro V hv hf
  refine order_flag_size ?_ ?_ hf
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (hv hx)
    exact ⟨vec_in rm (h _ hs).mem,(h _ hs).ne⟩
  · intro u hu v hv'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (hv hu)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hv hv')
    exact he _ hs _ hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem equal_rates (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (h : s ∈ chosen rm S₀ X Y Z) (h' : s' ∈ chosen rm S₀ X Y Z)
    (he : shade P F s = shade P F s')
    (hi : listAt rm (Terminal.below F.K Y) s = listAt rm (Terminal.below F.K Y) s') :
    rates F (vec s) = rates F (vec s') := by
  have h₁ := (chosen_iff.mp h).1
  have h₂ := (chosen_iff.mp h').1
  funext p
  rcases le_or_gt (log (primeSize p)) Y with hp|hp
  · rw [← reader_rate rm h₁.mem,← reader_rate rm h₂.mem]
    exact congrFun hi ⟨p,below_iff.mpr hp⟩
  exact (step_iff (vec_in rm h₁.mem) (vec_in rm h₂.mem) h₁.ne h₂.ne).mp
    (high_match sc hr ht h h' he hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mixed_shade_count (sc : Scale P H X Y Z) (hr : Nonreal F)
    (hd : ∀ s ∈ D, Good rm X Y Z s) (hed : D ⊆ Local.crossEdges A B) :
    ((D.image (shade P F)).card:ℝ) ≤ Cross661.count A B * shadeCost := by
  refine image_by _ (f:=lengthOf) ?_ shade_pos.le ?_
  · exact Nat.cast_le.mpr (Local.edge_count hed)
  intro B hb he
  obtain rfl|⟨s,hs⟩ := B.eq_empty_or_nonempty
  · simpa using shade_pos.le
  have hi : (B.image (shade P F)).card ≤ (B.image (tall P F)).card :=
    Classes.image_refine fun _ hx _ hy ht => Prod.ext (he _ hx _ hy) ht
  refine (Nat.cast_le.mpr hi).trans ?_
  apply count_words (primeList rm s) 2000000 4000000 (list_size sc.ample (hd _ (hb hs)))
  · exact fun _ h => tall_small sc (hd _ (hb h))
  exact fun _ h _ hn => tall_support sc hr (hd _ (hb h)) (hd _ (hb hs)) (he _ h _ hs) hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_vectors (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀) (hd : D ⊆ chosen rm S₀ X Y Z)
    (hed : D ⊆ Local.crossEdges A B)
    (hb : 0 ≤ b) (hl : Erdos89.Classes.PerLength D (listAt rm (Terminal.below F.K Y)) b) :
    ((D.image vec).card:ℝ) ≤ (Cross661.count A B:ℝ)*shadeCost*(b*unitPrice F X) := by
  have h : ∀ s ∈ D, Good rm X Y Z s := fun s hs => (chosen_iff.mp (hd hs)).1
  have hx := (by nlinarith [sc.enough] : 0 ≤ X)
  have hu : 0 ≤ unitPrice F X := by unfold unitPrice; positivity
  refine image_by vec (mixed_shade_count sc hr h hed) (by positivity) fun B hB he => ?_
  rcases B.eq_empty_or_nonempty with h' | ⟨r,hr'⟩
  · rw [h',image_empty,card_empty,Nat.cast_zero]
    positivity
  have hb' := hl B hB (lengthOf r) (fun s hs => congrArg Prod.fst (he s hs r hr'))
  refine image_by vec hb' hu fun E hE hi => units (fun _ hs => h _ (hB (hE hs))) hx ?_
  intro s hs s' hs'
  exact equal_rates sc hr ht (hd (hB (hE hs))) (hd (hB (hE hs')))
    (he _ (hE hs) _ (hE hs')) (hi _ hs _ hs')

end Orders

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem distance_factor (ctx : BiConditions P F θ) (ht : 1 ≤ θ)
    (sc : Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ)))
    (hh : Half F (Main P F θ) S₀) :
    (Cross661.count ctx.red ctx.blue:ℝ) ≤ passingRate S₀*P.card := by
  have hn := L_pos (by have := ctx.many; omega : 1 ≤ P.card)
  have hl : exp (100*θ) ≤ L P.card := sc.log_cap.trans (by unfold limit; linarith)
  have h := half_density (ctx.room.interval sc.high (swap_range F (L P.card) _)) hl hh
  rw [log_exp] at h
  have hw : 1 ≤ passingRate S₀ * √(L P.card) := (one_le_exp_iff.mpr (by linarith)).trans h
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hn)
  linarith [ctx.count,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem vectors_event (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ t^3 →
      shadeCost * (big (b/2) t*unitPrice F (exp (10*t))) ≤ big b t := by
  have hr : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (b/2*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp (b/2*t) →
      shadeCost * (big (b/2) t*((2*(exp (10*t)+2+3)+1)^n * (2*exp 1+1)^n)) ≤ big b t := by
    apply uniform_nat (by positivity)
    intro f hf
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [hr,hs] with t h ht F hd
  exact ht _ (hd.trans h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem edge_list (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (ctx : BiConditions P F t) {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      ∃ D ⊆ pass F S₀ P, ((pass F S₀ P \ D).card:ℝ) ≤ exp (-d*t)*passingRate S₀*P.card^2 ∧
        (((D ∩ ctx.edges).image vec).card:ℝ) ≤ passingRate S₀*P.card*big b t := by
  obtain ⟨e,he,hlist⟩ := low_list (show 0 < b/2 by positivity)
  let d := min 10 (e/2)
  have h : ∀ᶠ t : ℝ in atTop, exp (-100*t)+exp (-e*t) ≤ exp (-d*t) := by
    have : d ≤ e/2 := min_le_right _ _
    have : d ≤ 10 := min_le_left _ _
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    constructor <;> linarith
  have hne : ∀ᶠ t : ℝ in atTop, 500*t ≤ exp (10*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hlist,scale_event,h,hne,vectors_event hb,eventually_ge_atTop (1:ℝ)]
    with t hl sc h hne hv ht P F ctx S₀ hh
  have sc := sc P ctx.space
  obtain ⟨D,hD,h₁,h₂⟩ := hl ctx hh
  have hw := omega_pos S₀
  refine ⟨D,hD.trans (clean_pass ..),?_,?_⟩
  · have hc := cleanup ctx.room sc (half_range (swap_range _ _ _) hh)
    have he := Levels.loss_inter hc (Subset.refl _) h₁
    rw [inter_eq_right.mpr hD] at he
    have hr : exp (-exp (10*t)/5) ≤ exp (-100*t) := exp_le_exp.mpr (by linarith)
    refine he.trans ?_
    linarith [mul_le_mul_of_nonneg_right (hr.trans (show exp (-100*t) ≤ exp (-d*t)-exp (-e*t)
      by linarith)) (show 0 ≤ passingRate S₀*P.card^2 by positivity)]
  · have he := count_vectors sc ctx.nonreal hh (inter_subset_left.trans hD)
      (show D ∩ ctx.edges ⊆ Local.crossEdges ctx.red ctx.blue from inter_subset_right)
      (big_pos' ..).le (h₂.sub inter_subset_left)
    rw [mul_assoc (Cross661.count ctx.red ctx.blue:ℝ)] at he
    apply he.trans
    refine mul_le_mul (distance_factor ctx ht sc hh) (hv F ctx.deg)
      (mul_nonneg shade_pos.le ?_) (mul_nonneg hw.le (Nat.cast_nonneg _))
    unfold unitPrice big
    positivity

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end

import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxMotionBill

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: obtain the total energy lower bound from a full red-blue rectangle.
-/

/- GridAllowance -/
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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem patch_cross (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (σ : F.K →+* ℂ) (i : Key) :
    let U := patch P (embAt σ) (width P F H X) i
    ((cross U P).card:ℝ) ≤
      16*C*L P.card*P.card^2*exp (-X/4)*U.card := by
  intro U
  have hx : √((U.card:ℝ)*P.card) ≤ P.card*exp (-X/4) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h₁ : (U.card:ℝ) ≤ P.card * exp (-X/4 + -X/4) :=
      (thin_patch rm hp hl σ i).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))
    rw [exp_add] at h₁
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  have hL : 0 ≤ L P.card := by nlinarith
  refine (hC.cross_bound hc (show U ⊆ P from filter_subset _ _) (Subset.refl P)).trans ?_
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem close_pairs_at (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (σ : F.K →+* ℂ) (hs : S ⊆ all P) (hd : ∀ c ∈ S, ‖embAt σ (vec c.1)‖ ≤ width P F H X) :
    (S.card:ℝ) ≤ 144*C*Tilted.base P*exp (-X/4) := by
  let U := patch P (embAt σ) (width P F H X)
  let I := keys P (embAt σ) (width P F H X)
  have hh : ∀ c ∈ S, ∃ i ∈ I, c ∈ cross (U i) P := by
    intro c h
    obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp (hs h)
    have hx := hd _ h
    obtain ⟨hx₁,hx₂,hn⟩ := mem_offDiag.mp h₁
    rw [vec,embAt_sub _ (rm.field hx₂) (rm.field hx₁),norm_sub_rev] at hx
    obtain ⟨i,hi,hu⟩ := patch_cover (width_pos ..) (off_sub _ h₁) hx
    exact ⟨i,hi,mem_cross.mpr ⟨mem_offDiag.mpr ⟨(mem_product.mp hu).1,
      (mem_product.mp hu).2,hn⟩,h₂,h₃⟩⟩
  let m := 16*C*L P.card*P.card^2*exp (-X/4)
  have hL : 0 ≤ L P.card := by nlinarith
  have hm : 0 ≤ m := by unfold m; positivity
  refine (cover_sum (fun c i => c ∈ cross (U i) P) hh (fun i => m*(U i).card)
    (fun i _ _ _ h => (Nat.cast_le.mpr (card_le_card (fun _ ha => h _ ha))).trans
      (patch_cross hC hc rm hp hl hX σ i))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (patch_sum ..) hm).trans_eq ?_
  unfold m Tilted.base; ring

end Obstruction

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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem close_pairs (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (hs : S ⊆ all P) (hd : ∀ c ∈ S, Close F H X P c.1) :
    (S.card:ℝ) ≤ F.degree*(144*C*Tilted.base P*exp (-X/4)) := by
  have he : ∀ c ∈ S, ∃ σ ∈ (univ : Finset (F.K →+* ℂ)),
      ‖embAt σ (vec c.1)‖ ≤ width P F H X := by
    intro c h
    obtain ⟨σ,hσ⟩ := hd _ h
    exact ⟨σ,mem_univ _,hσ⟩
  refine (cover_sum _ he (fun _ => 144*C*Tilted.base P*exp (-X/4))
    (fun σ _ _ h hh => close_pairs_at hC hc rm hp hl hX σ (h.trans hs) hh)).trans_eq ?_
  rw [sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
  rfl

structure Calibrated (n : ℕ) (θ q C : ℝ) : Prop extends Large n q C where
  lower : 1000000*θ ≤ q
  upper : q ≤ 2000000*θ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ceiling_scale (ht : 1 ≤ θ) (hn : n = ⌈big 100000000 θ⌉₊) :
    1000000*θ ≤ W n/100 ∧ W n/100 ≤ 2000000*θ := by
  have h₁ : big 100000000 θ ≤ n := hn.symm ▸ (Nat.le_ceil _)
  have h₂ : (n:ℝ) ≤ big 100000000 θ + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one (exp_pos _).le).le
  have h₃ : 1 ≤ big 100000000 θ := one_le_exp_iff.mpr (exp_pos _).le
  have hp : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hl : 0 < L n := Real.log_pos (by linarith)
  have he : big 100000000 θ ≤ exp (exp (W n)) := by
    rw [exp_W hl,exp_length hp]
    linarith
  have he' : exp (exp (W n)) ≤ big 200000000 θ := by
    rw [exp_W hl,exp_length hp]
    have ha : (2:ℝ) ≤ exp (100000000*θ) := by linarith [add_one_le_exp (100000000*θ)]
    have hb : 4 ≤ big 100000000 θ := by
      unfold big
      linarith [add_one_le_exp (exp (100000000*θ)),add_one_le_exp (100000000*θ)]
    have hh : big 100000000 θ * big 100000000 θ ≤ big 200000000 θ := by
      rw [big,big,← exp_add,exp_le_exp,show 200000000*θ = 100000000*θ+100000000*θ by ring,exp_add]
      nlinarith
    nlinarith
  unfold big at he he'
  simp only [exp_le_exp] at he he'
  constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem calibrate (hc : 0 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∃ n q, Calibrated n t q C ∧ GapAt ℝ q ∧ GapAt ℂ q := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (eventually_large C hc)
  obtain ⟨K,hk⟩ := eventually_atTop.1 ((gap_eventually ℝ).and (gap_eventually ℂ))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop K,
    big_ge (by norm_num : (0:ℝ) < 100000000) (m:ℝ)] with t ht hk' hm'
  let n := ⌈big 100000000 t⌉₊
  obtain ⟨hl,hu⟩ := ceiling_scale ht (show n = _ from rfl)
  exact ⟨n,W n/100,⟨hm n (Nat.cast_le (α:=ℝ) |>.mp (hm'.trans (Nat.le_ceil _))),
    hl,hu⟩,hk _ (by linarith)⟩

end Obstruction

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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def allowance (P : Finset ℂ) (q : ℝ) := Tilted.base P * exp (-(100*q))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allowance_pos (ctx : BiConditions P F θ) (q : ℝ) : 0 < allowance P q :=
  mul_pos (Tilted.base_pos ctx) (exp_pos _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_allowance :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {n : ℕ} {q C : ℝ},
      BiConditions P F t → Calibrated n t q C →
      F.degree*(144*C*Tilted.base P*exp (-exp (10*t)/4)) ≤ allowance P q := by
  have h : ∀ᶠ t : ℝ in atTop, 4*(144*t^3+202000000*t) ≤ exp (10*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h] with t h P F n q C ctx H
  have hb := Tilted.base_pos ctx
  have he : (F.degree:ℝ)*144*C*exp (-exp (10*t)/4) ≤ exp (-(100*q)) := by
    have hl : (F.degree:ℝ)*144 ≤ exp (144*t^3) := by
      linarith [ctx.deg,add_one_le_exp (144*t^3)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hl H.const.le H.const.nonneg
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith [H.upper]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right he hb.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem middle_allowance (ctx : BiConditions P F θ) (H : Calibrated n θ q C) :
    64*C*P.card^3*log (middle q) ≤ allowance P q := by
  have he : 64*C*exp (8*q) ≤ L P.card * exp (-(100*q)) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    refine le_trans ?_ ctx.space
    have hh := H.const
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [H.upper,H.size]
  rw [middle,log_exp,allowance,Tilted.base]
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg ctx.npos.le 3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plenty (ctx : BiConditions P F θ) (H : Calibrated n θ q C) :
    10*allowance P q ≤ Tilted.base P * exp (-(60000000*θ)) := by
  have hh : 10 * exp (-(100*q)) ≤ exp (-(60000000*θ)) := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 10] : 10 ≤ exp 10) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [H.lower,H.size]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left hh (Tilted.base_pos ctx).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_energy :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {n : ℕ} {q C : ℝ},
      BiConditions P F t → Calibrated n t q C → 10*allowance P q < (all P).card := by
  filter_upwards [rectangle_bound,eventually_ge_atTop (4:ℝ)] with t h ht P F n q C ctx H
  have hd : LargeFamily P t (ctx.red ×ˢ ctx.blue) := by
    refine ⟨product_subset_product ctx.red_sub ctx.blue_sub,
      (Local.Tiled.rect _ _).mono (one_le_exp_iff.mpr (exp_pos _).le),?_⟩
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith))
      (sq_nonneg _)).trans (ctx.area ht)
  exact ((plenty ctx H).trans_lt (h ctx hd subset_union_left)).trans_le
    (Nat.cast_le.mpr (card_le_card (raw_sub _ _)))

end Obstruction

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- GridThick -/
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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}
variable {R : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def thick (P : Finset ℂ) (q : ℝ) (R : Finset Comparison) :=
  (P ×ˢ P).filter fun a => exp (850*q)*P.card*L P.card < ((R.filter (fun z => left z = a)).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thick_size (hr : Large n q C) (hC : SparseCount C) (ctx : BiConditions P F θ) (hR : R ⊆ all P) :
    ((thick P q R).card:ℝ) ≤ (exp (-200*q)^2 * P.card)^2 := by
  let T := thick P q R
  have hb : T.card * (exp (850*q)*P.card*L P.card) ≤ (R.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum fun a ha => (mem_filter.mp (show a ∈ thick P q R from ha)).2.le)
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  have hn : 0 < (P.card:ℝ) := ctx.npos
  have hL := ctx.Lpos
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hR)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (850*q)*P.card*L P.card)
  apply hb.trans
  apply (hu.trans (hC.energy_le hr.const.nonneg _)).trans
  have he : 16*C ≤ exp (-200*q)^4 * exp (850*q) := by
    rw [← exp_nat_mul,← exp_add]
    have hc := hr.const
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (mul_nonneg (pow_nonneg hn.le 3) hL.le) using 1 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thick_count (hr : Large n q C) (hC : SparseCount C) (ctx : BiConditions P F θ) (hR : R ⊆ all P)
    (hG : ∀ z ∈ R, Middle P (middle q) (ofPair z)) :
    ((R.filter (fun z => left z ∈ thick P q R)).card:ℝ) ≤ allowance P q := by
  let T := thick P q R
  have ht : T ⊆ P ×ˢ P := filter_subset ..
  have hc : T.card ≤ P.card^2 := by simpa [sq] using card_le_card ht
  let U := R.filter fun z => left z ∈ T
  have hu : U ⊆ R := filter_subset ..
  have hb := hC.marked hr.const.nonneg hr.middle_ge (hu.trans hR)
    (fun _ hz => hG _ (hu hz)) (I:={Unit.unit}) (fun _ => T)
    (fun _ _ => ht) (fun _ => ()) (fun _ hz => ⟨by simp,(mem_filter.mp hz).2⟩)
    (by simpa) hr.Hδ (exp_pos _).le (fun _ _ => thick_size hr hC ctx hR)
  apply hb.trans
  rw [allowance,Tilted.base]
  have he : 32 * exp (-200*q)*C ≤ exp (-(100*q)) := by
    have hc' := hr.const
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (mul_nonneg ctx.Lpos.le (pow_nonneg ctx.npos.le 3)) using 1 <;> ring

end Obstruction

end Terminal

end Wide

end Signal
end Erdos89.Rotation
end
end


/- CellExclude -/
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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

variable {R R' : Finset Comparison}

structure Batch (P : Finset ℂ) (q : ℝ) (R : Finset Comparison) : Prop where
  all_mem : R ⊆ all P
  mid : ∀ z ∈ R, Middle P (middle q) (ofPair z)
  large : allowance P q < R.card
  light : ∀ a, ((R.filter (fun z => left z = a)).card:ℝ) ≤ exp (850*q)*P.card*L P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trim_batch (hr : Large n q C) (hC : SparseCount C) (ctx : BiConditions P F θ)
    (hR : R ⊆ all P) (hm : ∀ z ∈ R, Middle P (middle q) (ofPair z))
    (hb : 2*allowance P q < R.card) : ∃ U ⊆ R, Batch P q U := by
  let U := R.filter (fun z => left z ∉ thick P q R)
  have hu : U ⊆ R := filter_subset ..
  refine ⟨U,hu,hu.trans hR,fun _ hz => hm _ (hu hz),?_,?_⟩
  · have hh := thick_count hr hC ctx hR hm
    have ht := congrArg (Nat.cast (R:=ℝ))
      (card_filter_add_card_filter_not (s:=R) (fun z => left z ∈ thick P q R))
    rw [Nat.cast_add] at ht
    unfold U
    linarith
  intro a
  by_cases h : ∃ z ∈ U, left z = a
  · obtain ⟨z,hz,rfl⟩ := h
    have hl := (mem_matchesOf.mp (left_mem (hR (hu hz)))).1
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (le_of_not_gt ?_)
    exact fun he => (mem_filter.mp hz).2 (mem_filter.mpr ⟨hl,he⟩)
  push Not at h
  rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
  have := ctx.Lpos
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem collect (hC : SparseCount C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {n : ℕ} {q : ℝ},
      BiConditions P F t → Calibrated n t q C →
      ∃ R ⊆ all P, (∀ c ∈ R, Middle P (middle q) (ofPair c)) ∧
        (∀ c ∈ R, ¬Close F (exp (3*t)) (exp (10*t)) P c.1) ∧
        6 * allowance P q < R.card := by
  filter_upwards [all_energy,short_allowance,bi_abundant] with t he hs ha P F n q ctx H
  obtain ⟨T,hT,hm,h₁⟩ := Local.retain (F:=all P) (fun c => Middle P (middle q) (ofPair c))
    (d:=allowance P q) fun _ h h' =>
      (hC.outside H.const.nonneg H.middle_ge h h').trans (middle_allowance ctx H)
  have hl := (ha ctx).scale
  have hp : 0 < P.card := lt_of_lt_of_le (by decide) ctx.many
  have hx : exp (10*t) ≤ L P.card := by linarith [hl.small,hl.width,ctx.Lpos,exp_pos (100*t)]
  obtain ⟨R,hR,hr,h₂⟩ := Local.retain (F:=T) (fun c => ¬Close F (exp (3*t)) (exp (10*t)) P c.1)
    (d:=allowance P q) fun _ h h' =>
      (close_pairs hC H.const.nonneg ctx.room hp hx (by linarith [hl.enough,sq_nonneg (exp (3*t))])
        (h.trans hT) (fun c hc => not_not.mp (h' c hc))).trans (hs ctx H)
  exact ⟨R,hR.trans hT,fun _ h => hm _ (hR h),hr,
    by linarith only [he ctx H,h₁,h₂,allowance_pos ctx q]⟩

end Obstruction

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
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {st' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

variable {R R' : Finset Comparison}

open Law

namespace Batch

open Erdos89.Scale.Sample

variable (st : Batch P q R)

include st in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem nonempty : R.Nonempty := by
  have hl : 0 ≤ L P.card := by
    by_cases h : P.card = 0
    · simp [L,h]
    exact (L_pos (by omega : 1 ≤ P.card)).le
  have hh : 0 ≤ allowance P q := by unfold allowance Tilted.base; positivity
  exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (hh.trans_lt st.large))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def law := Law.uniform R st.nonempty

include st in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem left_mem (hz : c ∈ R) : left c ∈ P ×ˢ P :=
  (mem_matchesOf.mp (Motion.left_mem (st.all_mem hz))).1

include st in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem full (ctx : BiConditions P F θ) :
    3 * log P.card + W P.card - 100*q ≤ log R.card := by
  apply le_trans _ (Real.log_le_log (allowance_pos ctx q) st.large.le)
  have hp := ctx.npos
  have hl := ctx.Lpos
  rw [allowance,Tilted.base,Real.log_mul (by positivity) (exp_pos _).ne',
    Real.log_mul hl.ne' (by positivity),log_exp,Real.log_pow,W]
  push_cast; linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair (ctx : BiConditions P F θ) (hr : Large n q C) :
    2 * log P.card - 1001*q ≤ st.law.ent left := by
  apply le_trans _ (from_fibers (r:=850*q+log P.card+W P.card) st.nonempty left ?_)
  · linarith [st.full ctx,hr.ge]
  intro a
  rw [exp_add,exp_add,exp_log ctx.npos,exp_W ctx.Lpos]
  exact adjust_filter (st.light a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dependence (ctx : BiConditions P F θ) (hr : Large n q C) :
    st.law.info source target ≤ 1001*q := by
  have h₁ : st.law.ent source ≤ log P.card :=
    st.law.ent_upper fun _ hz => (mem_product.mp (st.left_mem hz)).1
  have h₂ : st.law.ent target ≤ log P.card :=
    st.law.ent_upper fun _ hz => (mem_product.mp (st.left_mem hz)).2
  have h₃ : 2 * log P.card - 1001*q ≤ st.law.ent (joint source target) := st.pair ctx hr
  unfold Law.info
  linarith

variable {α : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem entropy_of_cells (ctx : BiConditions P F θ) (hr : Large n q C) (X : ℂ → α) {d : ℝ}
    (hb : ∀ a, ((P.filter fun x => X x = a).card:ℝ) ≤ exp (-d) * P.card) :
    2*d - 1001*q ≤ st.law.ent (joint (X ∘ source) (X ∘ target)) := by
  let Y := joint (X ∘ source) (X ∘ target)
  have hn : 0 < (P.card:ℝ) := ctx.npos
  have he : ∀ j ∈ st.law.values Y,
      ((st.law.after left Y j).card:ℝ) ≤ exp (2*(-d+log P.card)) := by
    rintro ⟨a,b⟩ _
    have hs : st.law.after left Y (a,b) ⊆
        (P.filter fun x => X x = a) ×ˢ (P.filter fun x => X x = b) := by
      intro m hm
      obtain ⟨z,hz,hy,rfl⟩ := st.law.mem_after.mp hm
      have hh := mem_product.mp (st.left_mem hz)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hh.1,(Prod.mk.inj hy).1⟩,
        mem_filter.mpr ⟨hh.2,(Prod.mk.inj hy).2⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [card_product,Nat.cast_mul,two_mul,exp_add,exp_add,exp_log hn]
    exact mul_le_mul (hb _) (hb _) (Nat.cast_nonneg _) (by positivity)
  have hh := (st.pair ctx hr).trans (st.law.ent_cost he)
  change _ ≤ st.law.ent Y
  linarith

end Batch

end Obstruction

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem charge (h : Large n q C) (ctx : BiConditions P F θ) {a : ℝ} (hc : 0 < C)
    (ha : 3*Real.log P.card+W P.card-100*q ≤ a) :
    loss P.card (binLimit q) C a ≤ 302*q := by
  have hn := ctx.npos
  have hl := ctx.Lpos
  have hb := h.binLimit_cap
  have he := h.const
  have hf : Motion.fee P.card (binLimit q) C ≤ exp (50*q+W P.card) := by
    rw [Motion.fee,exp_add,Weighted.exp_W hl]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.ge])]
    linarith [h.size]
  have hf' : 0 < Motion.fee P.card (binLimit q) C := by rw [Motion.fee]; positivity
  have hg : 16*C*P.card^3*L P.card ≤ exp (50*q+3*Real.log P.card+W P.card) := by
    rw [exp_add,Weighted.exp_W hl]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    have hb' : Cap P.card (Real.log P.card) := ⟨hn.le,(exp_log hn).symm.le⟩
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  have hg' : 0 < 16*C*P.card^3*L P.card := by positivity
  unfold loss
  linarith only [ha,log_le_log hf' hf,log_le_log hg' hg,log_exp (50*q+W P.card),
    log_exp (50*q+3*Real.log P.card+W P.card),h.ge]

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

omit [Fintype β] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Batch.impossible {L : ChartGrid K ι} {o : γ → ℕ}
    {f : ℂ → Pencil.Stream γ ι} {t : Motion → γ → K} {V : Comparison → β}
    (s : Batch P q R) (h : Large n q C) (hc : 0 < C)
    (ctx : BiConditions P F θ) (hC : SparseCount C)
    (hg : GapAt K q) (hb : (100*q)^2 ≤ (Fintype.card γ:ℝ))
    (hp : Trial L h.widths o s.law f t V)
    (hN : Trial.Capacity h.widths s.law f (binLimit q))
    {α : Type} (J : Comparison → α)
    (hJ : ∀ x ∈ s.law.space, ∀ z ∈ s.law.space, J x = J z →
      ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp (level q 30)+1)
    (hd : axesCount γ ι * level q 30 - 1 ≤ s.law.cond (fine f) (joint J V)) :
    False := by
  obtain ⟨B,hB,hg'⟩ := hg.get h
  have ht := hp.bound hg' hB hC hc h.middle_ge (le_trans (by decide : 1 ≤ 2) ctx.many)
    s.all_mem s.mid h.limit_middle hN J hJ hd
  rw [add_sub_cancel_right] at ht
  have hu := charge h ctx hc (a:=s.law.ent id)
    (by rw [Batch.law,Law.ent_uniform]; exact s.full ctx)
  have h₁ : 10000*q ≤ Fintype.card γ * (1/q) := by
    rw [← mul_div_assoc,le_div_iff₀ h.posq]
    linarith only [hb]
  linarith only [ht,hu,h₁,s.dependence ctx h,h.ge]

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def flat (z : ℂ → γ → Coord ι) (x : ℂ) : γ × ι → ℝ := fun i => z x i.1 i.2

structure CellGrid (P : Finset ℂ) (q T : ℝ) (z : ℂ → γ → Coord ι) : Prop where
  many : (100*q)^2 ≤ (Fintype.card γ:ℝ)
  size : (Fintype.card ((γ × ι) ⊕ (γ × ι)):ℝ) ≤ level q 2
  lo : level q 400 ≤ T
  hi : T ≤ level q 2300
  diameter : ∀ x ∈ P, ∀ y ∈ P, ∀ i, |flat z x i - flat z y i| ≤ exp (T / level q 100)
  population : ∀ a, ((P.filter (fun x => Mesh.bin T 0 (flat z x) = a)).card:ℝ) ≤
    exp (2*(T/level q 60) - Fintype.card (γ × ι) * T) * P.card

namespace CellGrid
variable {T : ℝ} {z : ℂ → γ → Coord ι} (D : CellGrid P q T z)

include D in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_entropy (h : Large n q C) (ctx : BiConditions P F θ) (s : Batch P q R) :
    Fintype.card ((γ × ι) ⊕ (γ × ι)) * T - 4*(T/level q 60) - 1001*q ≤
      s.law.ent (Mesh.bin T 0 ∘ joined (flat z)) := by
  let X := Mesh.bin T 0 ∘ flat z
  have hv := s.entropy_of_cells ctx h X
    (d:=Fintype.card (γ × ι) * T - 2*(T/level q 60))
    (fun a => by
      rw [neg_sub]
      exact adjust_filter (D.population a))
  refine le_trans ?_ (hv.trans (s.law.ent_mono ?_))
  · rw [Fintype.card_sum,Nat.cast_add]; linarith only
  intro x hx y hy he
  apply Prod.ext
  · ext1 i
    exact congrFun he (Sum.inl i)
  ext1 i
  exact congrFun he (Sum.inr i)

include D in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem endpoint_gap (s : Batch P q R)
    (x) (hx : x ∈ s.law.space) (y) (hy : y ∈ s.law.space) (i) :
    |joined (flat z) x i - joined (flat z) y i| ≤ exp (T/level q 100) := by
  have hx' := Finset.mem_product.mp (s.left_mem hx)
  have hy' := Finset.mem_product.mp (s.left_mem hy)
  cases i with
  | inl j => exact D.diameter _ hx'.1 _ hy'.1 j
  | inr j => exact D.diameter _ hx'.2 _ hy'.2 j

include D in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem room (h : Large n q C) {d : ℝ} (hd : d < T) :
    exp (d+level q 30) * exp (T/level q 100) ≤ exp (3*T) := by
  have ht := (level_pos ..).trans_le D.lo
  have h₁ := h.level_mono (show (30:ℝ) ≤ 400 by norm_num)
  have h₂ : T/level q 100 ≤ T := div_le_self ht.le
    (by linarith [h.tall (show (1:ℝ) ≤ 100 by norm_num)])
  rw [← exp_add,exp_le_exp]
  linarith [D.lo]

end CellGrid

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def endsAt (z : ℂ → γ → Coord ι) (x y : Comparison) (i : γ) : Pencil.Block ι :=
  (z (Sample.source x) i - z (Sample.source y) i,z (Sample.target x) i - z (Sample.target y) i)

structure ExactChart (R : Finset Comparison) (L : ChartGrid K ι) (D : Widths)
    (z : ℂ → γ → Coord ι) (t : Motion → γ → K) : Prop where
  regular : ∀ x ∈ R, ∀ i, L.Regular D (t (ofPair x) i)
  graph : ∀ x ∈ R, ∀ y ∈ R, ofPair x = ofPair y → ∀ i,
    normal (t (ofPair x) i) (L.frame (endsAt z x y i)) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exact_rounded {L : ChartGrid K ι} {D : Widths} {u : K}
    (hr : L.Regular D u) {Z : Pencil.Block ι} (he : normal u (L.frame Z) = 0)
    {r : ℝ} {v : Tile ι} (hv : ‖point v - r • Z‖ ≤ 1) :
    ‖normal u (L.center v)‖ ≤ exp (5*D.k) := by
  have hh : ‖normal u (L.frame (r • Z))‖ ≤ 1 := by
    have hx : (L.frame Z).2 = u • (L.frame Z).1 := sub_eq_zero.mp he
    rw [map_smul]
    change ‖r • (L.frame Z).2 - u • (r • (L.frame Z).1)‖ ≤ 1
    rw [hx,smul_comm r u,sub_self,norm_zero]
    norm_num
  have hg : ‖L.frame (r • Z) - L.center v‖ ≤ 100 := by
    rw [ChartGrid.center,norm_sub_rev,← map_sub]
    exact (L.fup _).trans (by linarith)
  apply (norm_le_insert (normal u (L.frame (r • Z))) _).trans
  rw [← map_sub]
  apply le_trans (add_le_add hh ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right hr.norm _) hg (norm_nonneg _)
      (by unfold Widths.L; positivity))))
  unfold Widths.L
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_eq_right D.kp.le]
  rw [max_eq_right (by linarith [D.kp])]
  linarith [D.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ExactChart.trial {z : ℂ → γ → Coord ι} {t : Motion → γ → K}
    {L : ChartGrid K ι} {o : γ → ℕ}
    (h : Large n q C) (s : Batch P q R) (ho : Function.Injective o)
    (hg : ExactChart R L h.widths z t) (d b : ℝ) :
    Trial L h.widths o s.law (tags (Equiv.refl _) (flat z) d b) t (slopeCode q t) := by
  refine ⟨ho,hg.regular,fun _ _ _ _ hc => code_approx h hc,?_⟩
  intro x hx y hy he i _
  exact exact_rounded (r:=exp d) (hg.regular x hx i) (hg.graph x hx y hy he i)
    (pair_round (Equiv.refl _) (flat z) d b x y i)

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CellGrid.exclude [Nonempty ι] {T : ℝ} {z : ℂ → γ → Coord ι}
    (D : CellGrid P q T z) (h : Large n q C) (ctx : BiConditions P F θ)
    (hC : SparseCount C) (hc : 0 < C) (g : GapAt K q)
    (s : Batch P q R) {t : Motion → γ → K} {L : ChartGrid K ι}
    (hg : ExactChart R L h.widths z t) : False := by
  let e := Equiv.refl (γ × ι)
  have he : axesCount γ ι = Fintype.card ((γ × ι) ⊕ (γ × ι)) := by
    rw [axesCount,Fintype.card_sum,Fintype.card_prod]; ring
  have hn : (Fintype.card γ : ℝ) ≤ level q 2 := by
    apply le_trans _ D.size
    rw [← he,axesCount]
    exact_mod_cast Nat.le_mul_of_pos_right _ (by have := Fintype.card_pos (α:=ι); omega)
  have hv := code_entropy h hn (p:=s.law) (t:=t) (fun x hx i => (hg.regular x hx i).norm)
  obtain ⟨d,a,b,_,hd,_,_,_,_,_,hk⟩ :=
    Mesh.choose_step h D.lo D.size (D.endpoint_gap s) hv (D.terminal_entropy h ctx s)
  let w := level q 30
  let f := tags e (flat z) (d+w) b
  let J := Mesh.bin d a ∘ joined (flat z)
  let o (i : γ) := ((Fintype.equivFin γ) i).val
  have ho : Function.Injective o := fun _ _ he => (Fintype.equivFin γ).injective (Fin.ext he)
  have hs := hg.trial h s ho (d+w) b
  have h₁ : Trial.Capacity h.widths s.law f (binLimit q) := by
    apply capacity_of_diameter (M:=3*T)
    · change level q 30 ≤ 3*T
      linarith [D.lo,h.level_mono (show (30:ℝ) ≤ 400 by norm_num),level_pos q 30]
    · intro x hx y hy i
      exact tags_gap e (exp_pos _).le (fun k =>
        (mul_le_mul_of_nonneg_left (D.endpoint_gap s x hx y hy k) (exp_pos _).le).trans
          (D.room h hd)) _
    apply h.limit_size D.hi
    rw [he]; exact D.size
  refine s.impossible h hc ctx hC g D.many hs h₁ J ?_ ?_
  · intro x _ y _ hxy i
    apply tags_gap e (exp_pos _).le _ i
    intro j
    rw [exp_add,mul_comm (exp d),mul_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le
      (Mesh.same_bin (t:=d) (a:=a) (u:=joined (flat z) x) (v:=joined (flat z) y) hxy j)
  rw [he]
  apply hk.trans_eq
  exact s.law.cond_congr (fun _ _ _ _ _ => (tags_eq e).symm)

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end
end


/- OrbitGrid -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Erdos89.Lattice Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def readout (r : ℝ) (σ : F.K →+* ℂ) (x : ℂ) := embAt σ x / (r:ℂ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readout_norm (hr : 0 < r) (σ : F.K →+* ℂ) (x y : ℂ) :
    ‖embAt σ x - embAt σ y‖ = r * ‖readout r σ x - readout r σ y‖ := by
  rw [readout,readout,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readout_le (rm : Room P F H) (hx : x ∈ P) (σ : F.K →+* ℂ) :
    ‖readout (radius F H (L P.card)) σ x‖ ≤ 1 := by
  have hr : 0 < radius F H (L P.card) := exp_pos _
  rw [readout,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_one hr]
  exact picked (rm.cap _ hx) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readout_post (σ : F.K →+* ℂ) (r : ℝ) (x : ℂ) :
    readout r (post σ) x = conj (readout r σ x) := by
  rw [readout,readout,map_div₀,Complex.conj_ofReal]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readout_real (h : post σ = σ) (r : ℝ) (x : ℂ) :
    ((readout r σ x).re:ℂ) = readout r σ x := by
  have hm := readout_post σ r x
  rw [h] at hm
  exact Complex.conj_eq_iff_re.mp hm.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem angle (ctx : BiConditions P F θ) (hc : c ∈ all P) :
    Weighted.Angle F (ofPair c).u := angle_of_move ctx.room ctx.nonreal hc false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readout_match (ctx : BiConditions P F θ) (hc : c ∈ all P) (hc' : c' ∈ all P)
    (he : ofPair c = ofPair c') (r : ℝ) (σ : F.K →+* ℂ) :
    readout r σ (Sample.target c) - readout r σ (Sample.target c') =
      multiplier σ (ofPair c) * (readout r σ (Sample.source c) - readout r σ (Sample.source c')) := by
  obtain ⟨hx,hg⟩ := mem_matchesOf.mp (Motion.left_mem hc)
  obtain ⟨hx',hg'⟩ := mem_matchesOf.mp (Motion.left_mem hc')
  rw [← he] at hg'
  have hi : Sample.target c - Sample.target c' =
      (ofPair c).u * (Sample.source c - Sample.source c') := by
    change (left c).2 - (left c').2 = (ofPair c).u * ((left c).1 - (left c').1)
    rw [← hg,← hg',Motion.act,Motion.act,add_sub_add_right_eq_sub,mul_sub]
  have h₁ : Sample.source c ∈ F.K := ctx.room.field (mem_product.mp hx).1
  have h₂ : Sample.target c ∈ F.K := ctx.room.field (mem_product.mp hx).2
  have h₁' : Sample.source c' ∈ F.K := ctx.room.field (mem_product.mp hx').1
  have h₂' : Sample.target c' ∈ F.K := ctx.room.field (mem_product.mp hx').2
  unfold readout
  rw [← sub_div,← sub_div,← embAt_sub σ h₂ h₂',← embAt_sub σ h₁ h₁',hi,
    embAt_mul σ (angle ctx hc).field (F.K.sub_mem h₁ h₁'),mul_div_assoc]
  rfl

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Erdos89.Lattice Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_slope (ctx : BiConditions P F θ) (hc : c ∈ all P)
    (hn : ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) (σ : F.K →+* ℂ) :
    ‖multiplier σ (ofPair c)‖ ≤ 2*exp (exp (10*θ)) := by
  let r := radius F (exp (3*θ)) (L P.card)
  obtain ⟨hc₁,hc₂,_⟩ := mem_comparisons.mp hc
  have h₁ : vec c.2 = (ofPair c).u * vec c.1 :=
    (div_mul_cancel₀ _ (vec_ne_zero hc₁)).symm
  have hx : embAt σ (vec c.2) = multiplier σ (ofPair c) * embAt σ (vec c.1) := by
    rw [h₁,embAt_mul σ (angle ctx hc).field (vec_in ctx.room (off_sub _ hc₁))]
    rfl
  have hu : ‖embAt σ (vec c.2)‖ ≤ 2*r := by
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hc₂
    rw [vec,embAt_sub _ (ctx.room.field hb) (ctx.room.field ha)]
    exact diff_bound ctx.room hb ha _
  rw [hx,norm_mul] at hu
  have hh : r * exp (-exp (10*θ)) ≤ ‖embAt σ (vec c.1)‖ :=
    le_of_not_ge fun h => hn ⟨σ,h⟩
  apply le_of_mul_le_mul_right _ (width_pos P F (exp (3*θ)) (exp (10*θ)))
  refine ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans hu).trans_eq ?_
  unfold Terminal.width r
  rw [exp_neg]
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem moderate (ctx : BiConditions P F θ) (H : Calibrated n θ q C)
    (hc : c ∈ all P) (hn : ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) (σ : F.K →+* ℂ) :
    Moderate q (multiplier σ (ofPair c)) := by
  have hh : 2*exp (exp (10*θ)) ≤ exp (level q 10/100) := by
    have hw : exp (10*θ) ≤ level q 1 := exp_le_exp.mpr (by linarith [H.lower,H.size])
    refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : 2 ≤ exp 1)
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [H.step (show (1:ℝ)+1 ≤ 10 by norm_num),H.tall (show (1:ℝ) ≤ 1 from le_rfl)]
  refine ⟨((short_slope ctx hc hn σ).trans hh).trans (exp_le_exp.mpr
    (by linarith [level_pos q 10])),?_⟩
  have ha := angle ctx hc
  have hu := (short_slope ctx hc hn (pre F.stable σ)).trans hh
  rw [pre_multiplier F.stable σ ha.unit,norm_inv] at hu
  have hne : multiplier σ (ofPair c) ≠ 0 := by
    intro he
    have he' := into_coe ha.field
    rw [show into F.K (ofPair c).u = 0 from σ.injective (he.trans (map_zero σ).symm)] at he'
    have ht := ha.unit
    simp [← he'] at ht
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hne)).mp hu

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shrink_mass (rm : Room P F H) (hp : 1 ≤ P.card)
    (ht : 0 ≤ T) (ht' : F.degree*T ≤ L P.card)
    {V : Finset ℂ} (hv : V ⊆ P)
    (hu : ∀ x ∈ V, ∀ y ∈ V, ∀ σ ∈ U,
      ‖readout (radius F H (L P.card)) σ x - readout (radius F H (L P.card)) σ y‖ ≤
        2*exp (-T)) :
    (V.card:ℝ) ≤ exp (10*H^2-U.card*T)*P.card := by
  let f := fun σ : F.K →+* ℂ => H+stretch F (L P.card)+2 - (if σ ∈ U then T else 0)
  have hh : Fits F f V := by
    intro x hx y hy σ
    unfold f
    split
    · rename_i hσ
      have hr : 0 < radius F H (L P.card) := exp_pos _
      rw [readout_norm hr,sub_eq_add_neg _ T,exp_add _ (-T)]
      refine (mul_le_mul_of_nonneg_left (hu x hx y hy σ hσ) hr.le).trans ?_
      rw [← mul_assoc,mul_comm _ 2]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 2) (exp_pos _).le
    rw [sub_zero]
    exact (diff_bound rm (hv hx) (hv hy) σ).trans (radius_weight P F H 2)
  have hsum : ∑ σ, f σ ≤ L P.card+3*H^2-U.card*T := by
    unfold f
    rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,Finset.univ_inter,
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  have hn : U.card ≤ F.degree := by
    have h := card_le_univ U
    rw [Embeddings.card] at h; exact h
  have hX : 0 ≤ L P.card + 3*H^2-U.card*T := by
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht]
  refine (occupancy rm hh hv hsum hX).trans ?_
  calc
    _ ≤ exp (10*H^2-U.card*T-1) * exp (L P.card) := by
      rw [← exp_add,exp_le_exp]; nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem grid_scales (ctx : BiConditions P F θ) (h : Calibrated n θ q C) :
    (F.degree:ℝ) ≤ level q 1 ∧
    F.degree * level q 450 ≤ L P.card ∧
    10*exp (3*θ)^2 ≤ 2*(level q 450/level q 60) := by
  have h₀ : (F.degree:ℝ) ≤ level q 1 := ctx.room.dim.trans
    (exp_le_exp.mpr (by linarith [h.lower,h.size]))
  refine ⟨h₀,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right h₀ (level_pos _ _).le).trans ?_
    refine le_trans ?_ ctx.space
    rw [level,level,← exp_add,exp_le_exp]
    linarith [h.upper,h.size]
  have he : 10*exp (3*θ)^2 ≤ level q 1 := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 10] : 10 ≤ exp 10) (sq_nonneg _)).trans ?_
    rw [sq,← exp_add,← exp_add,level,exp_le_exp]
    linarith [h.lower,h.size]
  refine he.trans ?_
  rw [level,level,level,← exp_sub]
  exact le_trans (exp_le_exp.mpr (by linarith [h.ge])) (le_mul_of_one_le_left
    (exp_pos _).le (by norm_num))

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

structure Selection (F : StableField) (n : ℕ) (U : Finset (F.K →+* ℂ)) : Prop where
  number : U.card = Places.count n
  separate : (U : Set _).PairwiseDisjoint (orbit F.stable)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Selection.small (_s : Selection F n U) : U.card ≤ F.degree := by
  have hh := card_le_univ U
  rw [Embeddings.card] at hh
  exact hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Selection.large (s : Selection F n U) (h : Large n q C) :
    (100*q)^2 ≤ (Fintype.card U:ℝ) := by
  have hw : W n = 100*q := by rw [W,h.log,log_exp]
  rw [Fintype.card_coe,s.number,← hw]
  exact Nat.le_ceil _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orbit_grid (ctx : BiConditions P F θ) (h : Calibrated n θ q C)
    (s : Selection F n U) (z : ℂ → U → Coord ι)
    (hd : ∀ i : U, Fintype.card ι ≤ (orbit F.stable i.val).card)
    (hb : ∀ x ∈ P, ∀ i : U, ‖z x i‖ ≤ 1)
    (hh : ∀ x y : ℂ, ∀ i : U, ∀ σ ∈ orbit F.stable i.val,
      ‖readout (radius F (exp (3*θ)) (L P.card)) σ x -
        readout (radius F (exp (3*θ)) (L P.card)) σ y‖ ≤ 2*‖z x i - z y i‖) :
    CellGrid P q (level q 450) z := by
  let V := U.biUnion (orbit F.stable)
  have hv : Fintype.card (U × ι) ≤ V.card := by
    rw [Fintype.card_prod,Fintype.card_coe,show V = _ from rfl,
      card_biUnion s.separate,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun σ hσ => hd ⟨σ,hσ⟩
  have hv' : V.card ≤ F.degree := by
    have hh := card_le_univ V
    rw [Embeddings.card] at hh
    exact hh
  obtain ⟨h₁,h₂,h₃⟩ := grid_scales ctx h
  refine ⟨s.large h.toLarge,?_,h.level_mono (by norm_num),h.level_mono (by norm_num),?_,?_⟩
  · rw [Fintype.card_sum,Nat.cast_add]
    have hf : (Fintype.card (U × ι):ℝ) ≤ F.degree := Nat.cast_le.mpr (hv.trans hv')
    linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),level_pos q 1]
  · rintro x hx y hy ⟨i,j⟩
    have h₄ : 1 ≤ level q 450 / level q 100 :=
      (one_le_div (level_pos ..)).mpr (h.level_mono (by norm_num))
    rw [← Real.norm_eq_abs]
    apply (norm_sub_le _ _).trans
    linarith only [show ‖flat z x (i,j)‖ ≤ 1 from (norm_le_pi_norm _ j).trans (hb _ hx i),
      show ‖flat z y (i,j)‖ ≤ 1 from (norm_le_pi_norm _ j).trans (hb _ hy i), add_one_le_exp (level q 450 / level q 100),h₄]
  intro a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (sub_le_sub h₃ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv)
      (level_pos q 450).le))) (Nat.cast_nonneg _))
  apply shrink_mass ctx.room (le_trans (by decide : 1 ≤ 2) ctx.many)
    (level_pos _ _).le h₂ (filter_subset _ _)
  intro x hx y hy σ hσ
  obtain ⟨τ,hτ,hσ⟩ := mem_biUnion.mp hσ
  let i : U := ⟨τ,hτ⟩
  refine (hh _ _ i _ hσ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro j
  rw [Pi.sub_apply,Real.norm_eq_abs,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact Mesh.same_bin ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (i,j)

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end
end

import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxExceptionalDomains
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxUniform

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: use only mixed pairs in the lower energy bound and the region law.
-/

/- MotionBill -/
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
variable {α : Type}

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
def motions (P : Finset ℂ) (D : Finset Segment) (o : Bool) := (raw P D).image (move o)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem motions_live (ctx : BiConditions P F θ) (hg : g ∈ motions P D o) :
    Live P F o g := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hg
  have h := raw_sub _ _ hc
  exact ⟨angle_of_move ctx.room ctx.nonreal h o,freq_two o h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem occ_le (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) :
    occurrences P D o g ≤ (Spin.freq o P g : ℝ)^2 := by
  have hs : (fiber o (raw P D) g).image Prod.fst ⊆ dom o P g ×ˢ dom o P g := by
    intro s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨hca,rfl⟩ := mem_fiber.mp hc
    exact drawn_sub (show D ∩ P.offDiag ⊆ P ×ˢ P from
      inter_subset_right.trans (off_sub _))
      (raw_drawn (P:=P) (D:=D ∩ P.offDiag) (by simpa [raw] using hca) _)
  have h := card_le_card hs
  rw [card_image_of_injOn (source_inj (raw_sub _ _) _ _),card_product,← sq] at h
  unfold occurrences Spin.freq
  exact_mod_cast h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_motions (P : Finset ℂ) (D : Finset Segment) (o : Bool) (w : Comparison → ℝ) :
    ∑ g ∈ motions P D o, ∑ c ∈ fiber o (raw P D) g, w c = ∑ c ∈ raw P D, w c :=
  sum_fiberwise_of_maps_to (fun _ hc => mem_image_of_mem (move o) hc) w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_motions (P : Finset ℂ) (D : Finset Segment) (o : Bool) (v : Motion → ℝ) :
    ∑ g ∈ motions P D o, v g * occurrences P D o g = ∑ c ∈ raw P D, v (move o c) := by
  refine Eq.trans ?_ (sum_motions P D o (fun c => v (move o c)))
  apply sum_congr rfl
  intro g hg
  rw [sum_congr rfl (show ∀ c ∈ fiber o (raw P D) g, v (move o c) = v g from
    fun c hc => congrArg v (mem_fiber.mp hc).2),sum_const,nsmul_eq_mul,mul_comm]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_occ (P : Finset ℂ) (D : Finset Segment) (o : Bool) :
    ∑ g ∈ motions P D o, occurrences P D o g = (raw P D).card := by
  simpa using count_motions P D o (fun _ => (1:ℝ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def demand (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) (o : Bool) (g : Motion) :=
  occurrences P D o g + dust 999 θ * (Spin.freq o P g : ℝ)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem demand_nn (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) (o : Bool) (g : Motion) :
    0 ≤ demand P D θ o g := add_nonneg (occ_nn ..) (mul_nonneg (exp_pos _).le (sq_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem demand_le (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) (o : Bool) (g : Motion) :
    demand P D θ o g ≤ 2*(Spin.freq o P g : ℝ)^2 := by
  rw [demand,two_mul]
  exact add_le_add (occ_le ..) (mul_le_of_le_one_left (sq_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)))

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
variable {α : Type}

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
def tax (P : Finset ℂ) (F : StableField) (D : Finset Segment) (θ a : ℝ) (o : Bool)
    (g : Motion) :=
  discount (tests P F θ) a g.u * EFactor F P θ g.u (Spin.freq o P g)^5 * demand P D θ o g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tax_bound (ha : 0 ≤ a) (D : Finset Segment) (P : Finset ℂ)
    (F : StableField) (θ : ℝ) (o : Bool) (g : Motion) :
    tax P F D θ a o g ≤ exp 10 * (discount (tests P F θ) a g.u * occurrences P D o g) +
      (if Exceptional P F θ o g then priceOf P F θ a o g else 0) +
      dust 999 θ * priceOf P F θ a o g := by
  let A := discount (tests P F θ) a g.u
  let B := EFactor F P θ g.u (Spin.freq o P g)
  have ha' : 0 ≤ A := pow_nonneg ha _
  have hb : 0 < B := exp_pos _
  have ho := occ_nn P D o g
  have he : tax P F D θ a o g = A*B^5*occurrences P D o g +
      dust 999 θ * priceOf P F θ a o g := by
    unfold tax demand priceOf A B
    ring
  rw [he]
  apply add_le_add_left
  split_ifs with h
  · refine le_add_of_nonneg_of_le (by change 0 ≤ exp 10 * (A * _); positivity) ?_
    refine (mul_le_mul_of_nonneg_left (occ_le ..) (by positivity : 0 ≤ A*B^5)).trans_eq ?_
    unfold A B priceOf; ring
  rw [add_zero]
  have he' : B ^ 5 ≤ exp 10 := by
    refine (pow_le_pow_left₀ hb.le (Tilted.ordinary h) 5).trans ?_
    rw [← exp_nat_mul,exp_le_exp]; norm_num
  change _ ≤ exp 10 * (A * _)
  linarith only [mul_le_mul_of_nonneg_right he' (mul_nonneg ha' ho)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tax_sum :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a : ℝ}
      {o : Bool} {Γ : Finset Motion},
      BiConditions P F t → 0 ≤ a → a ≤ 1 → (∀ g ∈ Γ, Live P F o g) → ∀ D : Finset Segment,
      ∑ g ∈ Γ, tax P F D t a o g ≤
        exp 10 * (∑ g ∈ Γ, discount (tests P F t) a g.u * occurrences P D o g) +
        Tilted.base P * model (1-a) (tests P F t) * exp (-(100000000*t)) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 100000000*t + 1 ≤ exp (9*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ t : ℝ in atTop, 100000000*t + exp (8*t)+1 ≤ exp (999*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁,h₂,exceptional_domains] with t h₁ h₂ h P F a o Γ ctx ha ha' hl D
  obtain ⟨hs,he⟩ := h ctx ha ha' hl
  have hw := model_pos (1-a) (tests P F t)
  have hb := base_pos ctx
  have hh : dust 9 t + dust 999 t * big 8 t ≤ exp (-(100000000*t)) := by
    unfold dust big
    rw [← exp_add]
    have h₃ : exp (-(100000000*t)) = exp (-(100000000*t)-1)*exp 1 := by
      rw [← exp_add,sub_add_cancel]
    rw [h₃]
    nlinarith only [exp_pos (-(100000000*t)-1), add_one_le_exp 1,
      exp_le_exp.mpr (show -exp (9*t) ≤ -(100000000*t)-1 by linarith),
      exp_le_exp.mpr (show -exp (999*t)+exp (8*t) ≤ -(100000000*t)-1 by linarith)]
  refine (sum_le_sum fun g _ => tax_bound ha D P F t o g).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,add_assoc]
  apply add_le_add_right
  linarith only [he,mul_le_mul_of_nonneg_left hs (by exact (exp_pos _).le : 0 ≤ dust 999 t),
    mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le hw.le)]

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
variable {α : Type}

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
theorem young_factor {e m : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m) (hk : m ≤ 2*(k:ℝ)^2)
    (X : ℝ) (n : ℕ) :
    qFactor n k * e * m ≤
      2*exp (-X) * (qPower n k*(k:ℝ)^2) + exp (4*X) * (e^5 * m) := by
  have hq := qFactor_pos n k
  have hp : 0 < qPower n k := exp_pos _
  rcases le_total e (exp (-X+0.1875*(W n-W k))) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hh : qFactor n k * exp (-X+0.1875*(W n-W k)) = exp (-X) * qPower n k := by
      rw [qPower,qFactor,← exp_add,← exp_add]; congr 1; ring
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h hq.le) hk hm (by positivity)).trans_eq ?_
    rw [hh]; ring
  apply le_add_of_nonneg_of_le (by positivity)
  have hh : qFactor n k ≤ exp (4*X) * e^4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h 4)
      (exp_pos _).le)
    rw [qFactor,← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast; linarith
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg he hm)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Scarce (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) :=
  ((raw P D).card:ℝ) ≤ Tilted.base P * exp (-(60000000*θ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tax_one :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → Scarce P D t → ∀ o : Bool,
      ∑ g ∈ motions P D o,
        EFactor F P t g.u (Spin.freq o P g)^5 * demand P D t o g ≤
        Tilted.base P * exp (-(59000000*t)) := by
  filter_upwards [tax_sum,eventually_ge_atTop (1:ℝ)] with t h ht P F D ctx hd o
  have hh := h ctx (by norm_num : (0:ℝ) ≤ 1) le_rfl
    (fun g hg => motions_live (D:=D) (o:=o) ctx hg) D
  simp only [tax,discount,one_pow,one_mul,sum_occ,sub_self,model,zero_mul,neg_zero,
    exp_zero,mul_one] at hh
  apply hh.trans
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hd (exp_pos _).le) _).trans ?_
  have hb := base_pos ctx
  have he : exp 10*exp (-(60000000*t)) + exp (-(100000000*t)) ≤ exp (-(59000000*t)) := by
    rw [← exp_add,show -(59000000*t) = -(59000000*t)-1+1 by ring,exp_add _ 1]
    nlinarith only [exp_pos (-(59000000*t)-1), add_one_le_exp 1,
      exp_le_exp.mpr (show 10 + -(60000000*t) ≤ -(59000000*t)-1 by linarith),
      exp_le_exp.mpr (show -(100000000*t) ≤ -(59000000*t)-1 by linarith)]
  linarith only [mul_le_mul_of_nonneg_left he hb.le]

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
variable {α : Type}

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
theorem sum_cost {C : ℝ} :
    ∀ᶠ t : ℝ in atTop, 2 * exp (-(9000000*t)) * C +
      exp (4*(9000000*t)) * exp (-(59000000*t)) ≤ exp (-(8000000*t)) := by
  have h : ∀ᶠ t : ℝ in atTop, 2*C + 1 ≤ exp (1000000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h ht
  have he : exp (4*(9000000*t)) * exp (-(59000000*t)) ≤ exp (-(9000000*t)) := by
    rw [← exp_add,exp_le_exp]; linarith
  rw [show -(8000000*t) = 1000000*t + -(9000000*t) by ring,exp_add]
  linarith only [he,mul_le_mul_of_nonneg_right h (exp_pos (-(9000000*t))).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem motion_bill :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → Scarce P D t → ∀ o : Bool,
      ∑ g ∈ motions P D o,
        qFactor P.card (Spin.freq o P g) * EFactor F P t g.u (Spin.freq o P g) *
          demand P D t o g ≤ Tilted.base P * exp (-(8000000*t)) := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [tax_one,sum_cost (C:=momentCost C)] with t h hs P F D ctx hd o
  have hh := h ctx hd o
  have hq := q_moment hC (by linarith) (le_trans (by decide) ctx.many)
    (fun g hg => motions_live (D:=D) (o:=o) ctx hg)
  have hb := base_pos ctx
  refine (sum_le_sum fun g _ => young_factor (e:=EFactor F P t g.u (Spin.freq o P g))
    (exp_pos _).le (demand_nn P D t o g) (demand_le ..) (9000000*t) P.card).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
    (mul_le_mul_of_nonneg_left hh (exp_pos _).le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs hb.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem single_orientation :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → LargeFamily P t D → Scarce P D t → ∀ o : Bool,
      ∑ c ∈ raw P D, crossWeight F (tests P F t) o c ≤
        Tilted.base P * model 0.75 (tests P F t) * exp (-(7000000*t)) := by
  filter_upwards [motion_bill,raw_bound,eventually_ge_atTop (1:ℝ)] with t hm hr ht P F D ctx hd hs o
  have hb := base_pos ctx
  have hw := model_pos 0.75 (tests P F t)
  have hh := hm ctx hs (!o)
  have hx : ∑ g ∈ motions P D (!o), rawTotal P F (tests P F t) D (!o) g =
      ∑ c ∈ raw P D, crossWeight F (tests P F t) o c := by
    simp only [rawTotal,Bool.not_not,sum_motions]
  rw [← hx]
  refine (sum_le_sum fun g hg => hr ctx hd (motions_live ctx hg).angle
    (motions_live ctx hg).freq).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  have he : exp 24 * exp (-(8000000*t)) ≤ exp (-(7000000*t)) := by
    rw [← exp_add,exp_le_exp]; linarith
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hb hw).le]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- HeavyCost -/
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
variable {α : Type}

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
theorem large_q (hn₀ : 0 < n) (hk : 2 ≤ k) (h : √(n:ℝ) ≤ k) : qFactor n k ≤ exp 2 := by
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < L k := Real.log_pos (by linarith)
  have he : L n ≤ 2*L k := by
    apply exp_le_exp.mp
    rw [two_mul,exp_add,exp_length (by omega : 0 < k)]
    rw [exp_length hn₀]
    nlinarith [sq_sqrt (Nat.cast_nonneg n),sqrt_nonneg (n:ℝ)]
  have hw : W n ≤ 2 + W k := by
    apply exp_le_exp.mp
    rw [W,W,exp_add,exp_log hl]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [exp_log (show 0 < L n from Real.log_pos (by linarith))]
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 2]) hl.le)
  exact exp_le_exp.mpr (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tax_quarter :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → LargeFamily P t D → Scarce P D t → ∀ o : Bool,
      ∑ g ∈ motions P D o, tax P F D t 0.25 o g ≤
        Tilted.base P * model 0.75 (tests P F t) * exp (-(6000000*t)) := by
  filter_upwards [tax_sum,single_orientation,eventually_ge_atTop (1:ℝ)]
    with t h hs ht P F D ctx hd hlow o
  have hh := h ctx (a:=0.25) (by norm_num) (by norm_num)
    (fun g hg => motions_live (D:=D) (o:=o) ctx hg) D
  rw [show (1:ℝ)-0.25 = 0.75 by norm_num] at hh
  have he := count_motions P D o (fun g => discount (tests P F t) 0.25 g.u)
  apply hh.trans
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (he.le.trans (hs ctx hd hlow o))
    (exp_pos _).le) _).trans ?_
  have hd' : exp 10 * exp (-(7000000*t)) + exp (-(100000000*t)) ≤ exp (-(6000000*t)) := by
    rw [← exp_add,show -(6000000*t) = -(6000000*t)-1+1 by ring,exp_add _ 1]
    nlinarith only [exp_pos (-(6000000*t)-1), add_one_le_exp 1,
      exp_le_exp.mpr (show 10 + -(7000000*t) ≤ -(6000000*t)-1 by linarith),
      exp_le_exp.mpr (show -(100000000*t) ≤ -(6000000*t)-1 by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hd'
    (mul_pos (base_pos ctx) (model_pos 0.75 (tests P F t))).le]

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
variable {α : Type}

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
def Heavy (P : Finset ℂ) (o : Bool) (c : Comparison) :=
  √(P.card:ℝ) ≤ Spin.freq o P (move o c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem family_fibers (hd : D ⊆ P ×ˢ P) (o : Bool) (w : Comparison → ℝ) :
    ∑ c ∈ family P F S₀ D with Heavy P o c, w c =
      ∑ g ∈ motions P D o, ∑ c ∈ fiber o (family P F S₀ D) g with Heavy P o c, w c := by
  simp only [sum_filter]
  symm
  exact sum_fiberwise_of_maps_to (fun c hc => mem_image_of_mem (move o) (family_sub hd hc)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem heavy_fiber (ctx : BiConditions P F θ) (ha : Abundant P F θ) (hd : D ⊆ P ×ˢ P)
    (hl : Live P F o g)
    (h : crossTotal P F (tests P F θ) D o g ≤
        model 0.75 (tests P F θ) * exp 23 *
          (qFactor P.card (Spin.freq o P g) * EFactor F P θ g.u (Spin.freq o P g) *
            demand P D θ o g)) :
    ∑ c ∈ fiber o (family P F (tests P F θ) D) g with Heavy P o c, amount F (tests P F θ) c ≤
      model 0.75 (tests P F θ) * exp 25 * tax P F D θ 0.25 o g := by
  let S₀ := tests P F θ
  let A := family P F S₀ D
  let k := Spin.freq o P g
  have hm := model_pos 0.75 S₀
  have hz : 0 < discount S₀ 0.25 g.u := zed_pos ..
  have he : 0 < EFactor F P θ g.u k := exp_pos _
  have hn := demand_nn P D θ o g
  by_cases hk : √(P.card:ℝ) ≤ k
  · have heq : ∑ c ∈ fiber o A g with Heavy P o c, amount F S₀ c =
        discount S₀ 0.25 g.u * crossTotal P F S₀ D o g := by
      rw [crossTotal,mul_sum,sum_filter]
      apply sum_congr rfl
      intro c hc
      obtain ⟨hc,hg⟩ := mem_fiber.mp hc
      obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
      have hh : Heavy P o c := by unfold Heavy; rw [hg]; exact hk
      rw [if_pos hh,allocation ctx.room (test_high ha) (test_range F P θ) (test_paired ..)
        ctx.nonreal (family_all hd hc) (usable_spec hd h₁).2.1 (usable_spec hd h₂).2.1 o,hg]
      rfl
    refine heq.le.trans ((mul_le_mul_of_nonneg_left h hz.le).trans ?_)
    have hq := large_q (le_trans (by decide) ctx.many : 0 < P.card) hl.freq hk
    have h₁ : EFactor F P θ g.u k ≤ EFactor F P θ g.u k ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀ (E_ge F P θ g.u k) (by decide : 1 ≤ 5)
    have hh := mul_le_mul hq h₁ he.le (exp_pos _).le
    rw [show (25:ℝ) = 23+2 by norm_num,exp_add]
    unfold tax
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ discount S₀ 0.25 g.u * model 0.75 S₀ * exp 23 * demand P D θ o g by positivity)]
  have heq : (fiber o A g).filter (Heavy P o) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hc,hh⟩ := mem_filter.mp hc
    unfold Heavy at hh
    rw [(mem_fiber.mp hc).2] at hh
    exact hk hh
  rw [heq,sum_empty]
  exact mul_nonneg (mul_nonneg hm.le (exp_pos _).le)
    (mul_nonneg (mul_nonneg hz.le (pow_nonneg he.le _)) hn)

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
variable {α : Type}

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
theorem heavy_cost :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → LargeFamily P t D → Scarce P D t → ∀ o : Bool,
      ∑ c ∈ family P F (tests P F t) D with Heavy P o c, amount F (tests P F t) c ≤
        Tilted.base P * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
  filter_upwards [tax_quarter,bi_abundant,domain_bound,eventually_ge_atTop (1:ℝ)]
    with t h ha hd ht P F D ctx hh hlow o
  have hb := base_pos ctx
  have hm := model_pos 0.75 (tests P F t)
  rw [family_fibers hh.sub]
  refine (sum_le_sum fun g hg => heavy_fiber ctx (ha ctx) hh.sub (motions_live ctx hg)
    (hd ctx hh (motions_live ctx hg).angle (motions_live ctx hg).freq)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h ctx hh hlow o) (by positivity)).trans ?_
  have he : exp 25 * exp (-(6000000*t)) ≤ exp (-(5000000*t)) := by
    rw [← exp_add,exp_le_exp]; linarith
  have he' : model 1.5 (tests P F t) = model 0.75 (tests P F t)^2 := by
    rw [model,model,sq,← exp_add]; congr 1; ring
  rw [he']
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ Tilted.base P * model 0.75 (tests P F t)^2 by positivity)]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- ManyRectangles -/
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
variable {α : Type}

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
theorem two_radii (rm : Room P F H) (hp : 0 < P.card) (hu : U ⊆ P)
    (hs : σ ≠ τ) (he : 2*X ≤ L P.card)
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ ι : F.K →+* ℂ, ι = σ ∨ ι = τ →
      ‖embAt ι x - embAt ι y‖ ≤ 2*width P F H X) :
    (U.card:ℝ) ≤ P.card*exp (10*H^2 - 2*X) := by
  let f : (F.K →+* ℂ) → ℝ :=
    fun ι => H+stretch F (L P.card)+2 - (if ι = σ then X else 0) - (if ι = τ then X else 0)
  have hf : Fits F f U := by
    intro x hx y hy ι
    by_cases hi : ι = σ ∨ ι = τ
    · refine (h x hx y hy ι hi).trans ?_
      have he' : f ι = H+stretch F (L P.card)+2-X := by
        rcases hi with rfl|rfl <;> simp [f,hs,Ne.symm hs]
      rw [he',width,← mul_assoc,sub_eq_add_neg,exp_add _ (-X)]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 2) (exp_pos _).le
    simp only [f,if_neg (not_or.mp hi).1,if_neg (not_or.mp hi).2,sub_zero]
    exact (diff_bound rm (hu hx) (hu hy) ι).trans (radius_weight P F H 2)
  have hsum : ∑ ι, f ι ≤ L P.card+3*H^2-2*X := by
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
      sum_ite_eq_of_mem' _ τ (fun _ => X) (mem_univ _),
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  apply (occupancy rm hf hu hsum (by nlinarith)).trans
  calc
    _ ≤ exp (L P.card) * exp (10*H^2-2*X-1) := by
      rw [← exp_add,exp_le_exp]
      nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def physical (F : StableField) := F.K.subtype
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def conjugated (F : StableField) := F.K.subtype.comp F.conjHom

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem physical_ne (hf : Nonreal F) : physical F ≠ conjugated F := by
  intro he
  apply hf
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun he x).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem physical_norm (hx : x ∈ F.K) (hy : y ∈ F.K) (h : σ = physical F ∨ σ = conjugated F) :
    ‖embAt σ x - embAt σ y‖ = ‖x-y‖ := by
  let a : F.K := ⟨x,hx⟩
  let b : F.K := ⟨y,hy⟩
  rw [embAt,embAt,pick_coe a,pick_coe b]
  rcases h with rfl|rfl
  · rfl
  change ‖conj x - conj y‖ = _
  rw [← map_sub,Complex.norm_conj]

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
variable {α : Type}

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
theorem disk_radius (rm : Room P F H) (hp : 0 < P.card) (hf : Nonreal F)
    (hu : (√(P.card:ℝ))⁻¹ ≤ a) (hU : U ⊆ P)
    (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ 2*radius F H (L P.card)*a) :
    (U.card:ℝ) ≤ P.card*exp (10*H^2) * a^2 := by
  have hp' : (0:ℝ) < P.card := by exact_mod_cast hp
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hu
  have he : 2*(-log a) ≤ L P.card := by
    have h := Real.log_le_log (by positivity) hu
    rw [Real.log_inv,Real.log_sqrt hp'.le] at h
    unfold L
    linarith [Real.log_le_log hp' (show (P.card:ℝ) ≤ 2*P.card by linarith)]
  have hx := two_radii rm hp hU (physical_ne hf) he
  rw [sub_eq_add_neg,mul_neg,neg_neg,exp_add _ (2*_),
    two_mul (log a),exp_add,exp_log ha,← sq,← mul_assoc] at hx
  apply hx
  intro x hx y hy ι hi
  rw [physical_norm (rm.field (hU hx)) (rm.field (hU hy)) hi,width,neg_neg,exp_log ha,
    ← mul_assoc]
  exact hd x hx y hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disk_spread (rm : Room P F H) (hp : 0 < P.card) (hf : Nonreal F)
    (hd : ‖x‖ = (radius F H (L P.card))⁻¹) (hb : exp (10*H^2) ≤ b) :
    Spread (P.image (direct x 0)) (P.card*b) (√(P.card:ℝ))⁻¹ 1.05 := by
  have hr : 0 < radius F H (L P.card) := exp_pos _
  have hp' : (0:ℝ) < P.card := by exact_mod_cast hp
  have hb' : 1 ≤ b := le_trans (one_le_exp_iff.mpr (by positivity)) hb
  intro z a ha
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  let U := P.filter fun y => ‖direct x 0 y - z‖ ≤ a
  have he : disk (P.image (direct x 0)) z a = U.image (direct x 0) := by
    rw [disk,filter_image]
  rw [he]
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rcases le_total 1 a with h|h
  · apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    rw [mul_assoc]
    exact le_mul_of_one_le_right hp'.le (one_le_mul_of_one_le_of_one_le hb'
      (Real.one_le_rpow h (by norm_num)))
  have hh : ∀ y ∈ U, ∀ w ∈ U, ‖y-w‖ ≤ 2*radius F H (L P.card)*a := by
    intro y hy w hw
    have hy' : ‖direct x 0 y-z‖ ≤ a := (mem_filter.mp hy).2
    have hw' : ‖direct x 0 w-z‖ ≤ a := (mem_filter.mp hw).2
    have h₁ := (norm_sub_le (direct x 0 y-z) (direct x 0 w-z)).trans (add_le_add hy' hw')
    rw [sub_sub_sub_cancel_right,direct,direct,add_zero,add_zero,← mul_sub,norm_mul,hd,
      inv_mul_le_iff₀ hr] at h₁
    linarith only [h₁]
  refine (disk_radius rm hp hf ha (filter_subset _ _) hh).trans ?_
  have hpow : a^2 ≤ a^(1.05:ℝ) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge ha' h (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb hp'.le) hpow (sq_nonneg _) (by positivity)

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
variable {α : Type}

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
theorem along_W {q : ℝ → Prop} (hq : ∀ᶠ w in atTop, q w) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BiConditions P F t → q (W P.card) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hq
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop m] with t ht hm' P F ctx
  exact hm _ (by linarith [ctx.large])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cheap_scale :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BiConditions P F t →
      LowScale (√(P.card:ℝ)) (big 0.002 (W P.card)) P.card ∧
      exp (10 * exp (3*t)^2) ≤ big 0.002 (W P.card) := by
  have h₁ : ∀ᶠ w : ℝ in atTop, w + 100 ≤ exp (0.002*w) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ w : ℝ in atTop, 800 * exp (0.002*w) + 1 ≤ exp (1*w) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₃ : ∀ᶠ t : ℝ in atTop, 10 * exp (3*t)^2 ≤ exp (10*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [along_W h₁,along_W h₂,h₃,eventually_ge_atTop (0:ℝ)]
    with t h₁ h₂ h₃ ht P F ctx
  have hp : 0 < P.card := lt_of_lt_of_le (by decide) ctx.many
  have hw := ctx.large
  have ha := h₁ ctx
  have hb := h₂ ctx
  rw [one_mul,exp_W ctx.Lpos] at hb
  refine ⟨⟨?_,?_,(sq_sqrt (Nat.cast_nonneg _)).le,?_⟩,exp_le_exp.mpr (h₃.trans
    (exp_le_exp.mpr (by linarith)))⟩
  · unfold big
    linarith [add_one_le_exp (exp (0.002*W P.card))]
  · apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,big,← exp_nat_mul]
    have he := exp_le_exp.mpr hb
    rw [exp_add,exp_length hp] at he
    norm_num
    nlinarith [add_one_le_exp 1,exp_pos (800 * exp (0.002*W P.card))]
  · calc
      L P.card = exp (W P.card) := (exp_W ctx.Lpos).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)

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
variable {α : Type}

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
def Rare (P : Finset ℂ) (c : Comparison) : Prop := ∀ o, ¬Heavy P o c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rare_count (hM : LowCost M₀) (ctx : BiConditions P F θ) {B : ℕ}
    (h : LowScale (√(P.card:ℝ)) b P.card)
    (hb : exp (10*exp (3*θ)^2) ≤ b)
    (hs : S ⊆ All P) (hc : ∀ c ∈ S, LineCap P B c.1) (hr : ∀ c ∈ S, Rare P c) :
    (S.card:ℝ) ≤ M₀*(B+1)*(1+log b)*P.card^3 := by
  let R := radius F (exp (3*θ)) (L P.card)
  let x : ℂ := R⁻¹
  have hp : 0 < P.card := lt_of_lt_of_le (by decide) ctx.many
  have hR : 0 < R := exp_pos _
  have hn : ‖x‖ = R⁻¹ := by simp [x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ (inv_pos.mpr hR).ne')
  let f := direct x 0
  have hf : Function.Injective f := direct_injective hx _
  have hi : Function.Injective (carry x 0) := (hf.prodMap hf).prodMap (hf.prodMap hf)
  have hu (z : ℂ) (hz : z ∈ P.image f) : ‖z‖ ≤ 1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [show f y = x*y+0 from rfl,add_zero,norm_mul,hn,inv_mul_le_iff₀ hR,mul_one]
    obtain ⟨z,hz,he⟩ := ctx.room.cap _ hy
    rw [← hz]
    exact he (physical F)
  rw [← card_image_of_injective S hi]
  apply hM h card_image_le hu (disk_spread ctx.room hp ctx.nonreal hn hb)
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    exact carry_mem hx _ (hs hc)
  · intro u hu
    obtain ⟨c,hg,rfl⟩ := mem_image.mp hu
    exact push_cap hx _ (hc c hg)
  intro u hu i
  obtain ⟨c,hg,rfl⟩ := mem_image.mp hu
  refine (Nat.cast_le.mpr (carry_freq hx _ (hs hg) i)).trans ?_
  have h₁ : (Spin.freq i P (move i c) : ℝ) < √(P.card:ℝ) := lt_of_not_ge (hr _ hg i)
  exact h₁.le.trans (le_mul_of_one_le_right (sqrt_nonneg _)
    (one_le_pow₀ (by linarith [h.big])))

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
variable {α : Type}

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
theorem rare_coefficient (hM : 1 ≤ M₀) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BiConditions P F t → Abundant P F t →
      M₀ * (↑(8*lineLimit P.card)+1) * (1+log (big 0.002 (W P.card))) *
          cutoff (tests P F t)^2 ≤
        L P.card * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
  have h : ∀ᶠ w : ℝ in atTop,
      M₀*(8*(2*exp (0.17*w))+1)*(1+exp (0.002*w)) ≤ exp (0.175*w) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [along_W h] with t h P F ctx ha
  have hw := ctx.large
  have ht := ha.at_least
  have hm : 0 ≤ M₀ := by linarith
  push_cast
  rw [big,log_exp]
  have he := lineLimit_le (show 0 ≤ W P.card by linarith)
  have hh := h ctx
  refine (mul_le_mul_of_nonneg_right (le_trans ?_ hh) (sq_nonneg _)).trans ?_
  · gcongr
  calc
    _ ≤ exp (W P.card) * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
      rw [cutoff,sq,model,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith [ha.upper]
    _ = _ := by rw [exp_W ctx.Lpos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rare_cost :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → LargeFamily P t D →
      ∑ c ∈ family P F (tests P F t) D with Rare P c, amount F (tests P F t) c ≤
        Tilted.base P * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
  obtain ⟨M,hM,h⟩ := low_cost
  filter_upwards [bi_abundant,cheap_scale,rare_coefficient hM] with t ha hsc hcf P F D ctx hd
  let S₀ := tests P F t
  let A := (family P F S₀ D).filter (Rare P)
  have hs : A ⊆ All P := (filter_subset ..).trans (family_all hd.sub)
  have hc : ∀ c ∈ A, LineCap P (8*lineLimit P.card) c.1 := by
    intro c h
    exact (usable_spec hd.sub (mem_comparisons.mp (mem_filter.mp h).1).1).2.2.2.2
  have hr := rare_count h ctx (hsc ctx).1 (hsc ctx).2 hs hc (fun _ h => (mem_filter.mp h).2)
  have hb : ∀ c ∈ A, amount F S₀ c ≤ cutoff S₀^2 := by
    intro c h
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (mem_filter.mp h).1
    rw [amount,sq]
    exact mul_le_mul (usable_spec hd.sub h₁).2.2.1 (usable_spec hd.sub h₂).2.2.1
      (val_nonneg _ (by norm_num) _ _) (exp_pos _).le
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans ?_
  unfold Tilted.base
  linarith only [mul_le_mul_of_nonneg_right (hcf ctx (ha ctx))
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) 3)]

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
variable {α : Type}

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
theorem cost_cases (P : Finset ℂ) (S : Finset Comparison) (F : StableField)
    (S₀ : Finset (Place F.K)) :
    ∑ c ∈ S, amount F S₀ c ≤
      (∑ c ∈ S with Heavy P false c, amount F S₀ c) +
      (∑ c ∈ S with Heavy P true c, amount F S₀ c) +
      (∑ c ∈ S with Rare P c, amount F S₀ c) := by
  simp only [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have hh : Rare P c ↔ ¬Heavy P false c ∧ ¬Heavy P true c := by simp [Rare,Bool.forall_bool]
  have ha := amount_nonneg F S₀ c
  by_cases h₀ : Heavy P false c <;> by_cases h₁ : Heavy P true c <;>
    simp [hh,h₀,h₁,ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rectangle_bound :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      ∀ ctx : BiConditions P F t, LargeFamily P t D → D ⊆ ctx.edges →
      Tilted.base P * exp (-(60000000*t)) < (raw P D).card := by
  filter_upwards [energy_floor,heavy_cost,rare_cost,eventually_ge_atTop (1:ℝ)]
    with t hf hh hr ht P F D ctx hd hed
  by_contra! hw
  have he := (hf ctx hd hed).trans ((cost_cases ..).trans
    (add_le_add (add_le_add (hh ctx hd hw false) (hh ctx hd hw true)) (hr ctx hd)))
  have hg : 3*exp (-(5000000*t)) < exp (-(3000000*t)) := by
    rw [show -(3000000*t) = 2000000*t + -(5000000*t) by ring,exp_add]
    exact mul_lt_mul_of_pos_right (by linarith [add_one_le_exp (2000000*t)]) (exp_pos _)
  have hj := mul_lt_mul_of_pos_left hg (mul_pos (base_pos ctx) (model_pos 1.5 (tests P F t)))
  unfold Tilted.base at he hj
  linarith only [he,hj]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- BoxRegion -/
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
variable {α : Type}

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
theorem room_scale :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, BiConditions P F t →
      2 ≤ big 150 t ∧ big 150 t ≤ P.card := by
  have h : ∀ᶠ t : ℝ in atTop, exp (150*t)+1 ≤ exp (1000000000000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h ht P F ctx
  have hp := one_le_exp_iff.mpr (show 0 ≤ 150*t by positivity)
  refine ⟨by unfold big; linarith [add_one_le_exp (exp (150*t))],?_⟩
  have hh := exp_le_exp.mpr (h.trans ctx.space)
  rw [exp_add,exp_length (le_trans (by decide : 1 ≤ 2) ctx.many)] at hh
  unfold big
  nlinarith [add_one_le_exp 1,exp_pos (exp (150*t))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_area (ht : 1 ≤ θ)
    (hh : (P.card:ℝ)^2 ≤ 2*exp (0.001*(100000000*θ))*exp (0.001*(100000000*θ))^2 * D.card) :
    exp (-(1000000*θ)) * (P.card:ℝ)^2 ≤ D.card := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [mul_assoc,sq,← exp_add,← exp_add]
  refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]; linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem middle_margin (_hc : 1 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, BiConditions P F t →
      Local.scale P C / exp (0.7*(100000000*t)) + 128*C*P.card^3*log (big 150 t) ≤
        Tilted.base P * exp (-(60000000*t)) := by
  have h : ∀ᶠ t : ℝ in atTop, 2*C ≤ exp (10000000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h' : ∀ᶠ t : ℝ in atTop, 256*C*exp (150*t)*exp (60000000*t) ≤
      exp (1000000000000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h,h'] with t h h' P F ctx
  have hh : 2*C*exp (60000000*t) ≤ exp (0.7*(100000000*t)) := by
    apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  rw [Local.scale,Tilted.base,big,log_exp,exp_neg,← div_eq_mul_inv]
  have h₁ : 2 * (C * L P.card * P.card^3 / exp (0.7*(100000000*t))) ≤
      L P.card * P.card^3 / exp (60000000*t) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hh
      (mul_nonneg ctx.Lpos.le (pow_nonneg ctx.npos.le 3))]
  have h₂ : 2 * (128*C*P.card^3*exp (150*t)) ≤ L P.card * P.card^3 / exp (60000000*t) := by
    rw [le_div_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right (h'.trans ctx.space) (pow_nonneg ctx.npos.le 3)]
  linarith only [h₁,h₂]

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
variable {α : Type}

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
theorem box_region (hC : SparseCount C) (hc : 1 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, BiConditions P F t →
      BiRegion P C (big 150 t) (big 200 t) 0.000001 (100000000*t) := by
  filter_upwards [room_scale,middle_margin hc,rectangle_bound,eventually_ge_atTop (1:ℝ)]
    with t h hm hr ht P F ctx
  obtain ⟨hl,hu⟩ := h ctx
  have reg : Local.Regular P C (big 150 t) :=
    ⟨hC,by linarith,le_trans (by decide : 1 ≤ 2) ctx.many,hl⟩
  refine ⟨reg,hc,hu,?_,?_,?_⟩
  · unfold big; rw [exp_le_exp,exp_le_exp]; linarith
  · unfold big; rw [exp_le_exp,exp_le_exp]; linarith
  refine ⟨ctx.red,ctx.blue,ctx.part,ctx.sep,ctx.eq,?_⟩
  intro D hs hT hD
  exact Local.many_of_bound reg ((hm ctx).trans_lt
    (hr ctx ⟨hs.trans ctx.all_edges,hT,large_area ht hD⟩ hs))

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end

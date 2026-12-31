import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxBalanceDomain

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: carry the bound on mixed distances through the original estimates.
-/

/- DomainBound -/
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem image_tiles {f : ℂ → ℂ} (hf : Function.Injective f) (hd : Local.Tiled D K) :
    Local.Tiled (D.image (Prod.map f f)) K := by
  induction hd with
  | rect U V =>
    have he : (U ×ˢ V).image (Prod.map f f) = U.image f ×ˢ V.image f := by
      ext s
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hx).1,
          mem_image_of_mem _ (mem_product.mp hx).2⟩
      intro h
      obtain ⟨x,hx,he⟩ := mem_image.mp (mem_product.mp h).1
      obtain ⟨y,hy,he'⟩ := mem_image.mp (mem_product.mp h).2
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,Prod.ext he he'⟩
    rw [he]
    exact .rect ..
  | empty => rw [image_empty]; exact .empty
  | join _ _ h ih₁ ih₂ =>
    rw [image_union]
    refine .join ih₁ ih₂ (disjoint_left.mpr ?_)
    intro s hs ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,he⟩ := mem_image.mp ht
    exact disjoint_left.mp h hx ((hf.prodMap hf he) ▸ hy)
  | mono _ h ih => exact ih.mono h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def overlapTiles (f : ℂ → ℂ) (D E : Finset Segment) :=
  D.filter fun s => Prod.map f f s ∈ E

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem overlap_rect (f : ℂ → ℂ) (U V : Finset ℂ) (he : Local.Tiled E K) :
    Local.Tiled (overlapTiles f (U ×ˢ V) E) K := by
  induction he with
  | rect A B =>
    have he : overlapTiles f (U ×ˢ V) (A ×ˢ B) =
        (U.filter (fun x => f x ∈ A)) ×ˢ (V.filter (fun x => f x ∈ B)) := by
      ext s
      simp only [overlapTiles,mem_filter,mem_product,Prod.map]
      tauto
    rw [he]; exact .rect ..
  | empty => rw [show overlapTiles f (U ×ˢ V) ∅ = ∅ by simp [overlapTiles]]; exact .empty
  | @join D E _ _ _ _ h ih₁ ih₂ =>
    have hx : overlapTiles f (U ×ˢ V) (D ∪ E) =
        overlapTiles f (U ×ˢ V) D ∪ overlapTiles f (U ×ˢ V) E := by
      simp only [overlapTiles,mem_union,filter_or]
    rw [hx]
    exact .join ih₁ ih₂ (disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp h (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  | mono _ h ih => exact ih.mono h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem overlap_tiles (f : ℂ → ℂ) (hd : Local.Tiled D H) (he : Local.Tiled E K) :
    Local.Tiled (overlapTiles f D E) (H*K) := by
  induction hd with
  | rect U V => rw [one_mul]; exact overlap_rect _ _ _ he
  | empty => simp [overlapTiles,Local.Tiled.empty]
  | join _ _ h ih₁ ih₂ =>
    rw [overlapTiles,filter_union,add_mul]
    exact .join ih₁ ih₂ (disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp h (mem_filter.mp ha).1 (mem_filter.mp hb).1)
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_right h (tiled_nonneg he))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def drawn (o : Bool) (g : Motion) (D : Finset Segment) := overlapTiles (send o g) D D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem drawn_sub (hd : D ⊆ P ×ˢ P) :
    drawn o g D ⊆ dom o P g ×ˢ dom o P g := by
  intro s hs
  obtain ⟨ha,hb⟩ := mem_filter.mp hs
  exact mem_product.mpr
    ⟨mem_filter.mpr ⟨(mem_product.mp (hd ha)).1,(mem_product.mp (hd hb)).1⟩,
      mem_filter.mpr ⟨(mem_product.mp (hd ha)).2,(mem_product.mp (hd hb)).2⟩⟩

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def raw (P : Finset ℂ) (D : Finset Segment) := comparisons (D ∩ P.offDiag) lengthOf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_sub (P : Finset ℂ) (D : Finset Segment) : raw P D ⊆ All P :=
  comparisons_mono inter_subset_right _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem family_sub (hd : D ⊆ P ×ˢ P) : family P F S₀ D ⊆ raw P D :=
  comparisons_mono (fun _ h => mem_inter.mpr ⟨(usable_spec hd h).1,weight_off hd h⟩) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_drawn (hc : c ∈ raw P D) (o : Bool) : c.1 ∈ drawn o (move o c) D := by
  have he : Prod.map (send o (move o c)) (send o (move o c)) c.1 = c.2 :=
    Prod.ext (send_fst o c) (send_snd o (raw_sub _ _ hc))
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  exact mem_filter.mpr ⟨(mem_inter.mp h₁).1,he.symm ▸ (mem_inter.mp h₂).1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem move_of_send (o : Bool) (g : Motion) (hs : vec s ≠ 0) :
    move o (s,Prod.map (send o g) (send o g) s) = g := by
  have h : (send o g s.2-send o g s.1)/(twist o s.2-twist o s.1) = g.u := by
    unfold vec at hs
    rw [send_sub,← twist_sub,mul_div_cancel_right₀ _ (twist_ne hs o)]
  change Motion.mk ((send o g s.2-send o g s.1)/(twist o s.2-twist o s.1))
    (send o g s.1-(send o g s.2-send o g s.1)/(twist o s.2-twist o s.1)*twist o s.1) = g
  rw [h,show send o g s.1 = g.u*twist o s.1+g.v by rfl,add_sub_cancel_left]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem drawn_size (hd : D ⊆ P ×ˢ P) (o : Bool) (hu : ‖g.u‖ = 1) :
    (drawn o g D).card ≤ (fiber o (raw P D) g).card + Spin.freq o P g := by
  have hs : drawn o g D ⊆ (fiber o (raw P D) g).image Prod.fst ∪ (dom o P g).diag := by
    intro s hs
    by_cases he : s.1 = s.2
    · exact mem_union_right _ (mem_diag.mpr ⟨(mem_product.mp (drawn_sub hd hs)).1,he⟩)
    apply mem_union_left
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    have hx := mem_product.mp (hd ha)
    have hy := mem_product.mp (hd hb)
    have h₁ := mem_offDiag.mpr (show s.1 ∈ P ∧ s.2 ∈ P ∧ s.1 ≠ s.2 from ⟨hx.1,hx.2,he⟩)
    let t := Prod.map (send o g) (send o g) s
    have hv : vec t = g.u * twist o (vec s) := send_sub ..
    have hn := vec_ne_zero (show s ∈ P.offDiag from h₁)
    have ht : t ∈ P.offDiag := by
      refine mem_offDiag.mpr ⟨hy.1,hy.2,fun h => ?_⟩
      have ha : vec t = 0 := sub_eq_zero.mpr h.symm
      exact mul_ne_zero (nz_of_unit hu) (twist_ne hn o) (hv.symm.trans ha)
    have hh : lengthOf s = lengthOf t := by
      rw [← norm_vec,← norm_vec t,hv,norm_mul,hu,one_mul,twist_norm]
    exact mem_image.mpr ⟨(s,t),mem_fiber.mpr ⟨mem_comparisons.mpr
      ⟨mem_inter.mpr ⟨ha,h₁⟩,mem_inter.mpr ⟨hb,ht⟩,hh⟩,move_of_send o g hn⟩,rfl⟩
  refine ((card_le_card hs).trans (card_union_le ..)).trans ?_
  rw [diag_card]
  exact Nat.add_le_add_right card_image_le _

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recenter_value (ha : Balanced F H g.u r₀) (hu : Angle F g.u)
    (ho : vec s ∈ F.K) (hn : vec s ≠ 0) (hp : Paired F T₀)
    (he : ∀ p ∈ T₀, 3*H < log (primeSize p) ∧ step F g.u p = 0) (z : ℂ) (o : Bool) :
    value F a T₀ (Prod.map (recenter o r₀ z) (recenter o r₀ z) s) = value F a T₀ s := by
  let t := Prod.map (recenter o r₀ z) (recenter o r₀ z) s
  have ht : vec t ≠ 0 := by
    rw [show vec t = r₀ * twist o (vec s) from recenter_vec ..]
    exact mul_ne_zero ha.ne (twist_ne hn _)
  rw [value_eq,value_eq,count_hits,count_hits,← reflect_sum hp o (score F s)]
  congr 1
  refine sum_congr rfl fun p h => ?_
  rw [score_step ht,score_step hn,recenter_step ha hu ho hn (he p h).1 (he p h).2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def crossWeight (F : StableField) (S₀ : Finset (Place F.K)) (o : Bool) (c : Comparison) :=
  Zed F S₀ (move o c).u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def crossTotal (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K))
    (D : Finset Segment) (o : Bool) (g : Motion) :=
  ∑ c ∈ fiber o (family P F S₀ D) g, crossWeight F S₀ (!o) c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first_bound (ctx : BiConditions P F θ) (h : Abundant P F θ) (hd : D ⊆ P ×ˢ P)
    (hu : Angle F g.u) (o : Bool) (k : ℕ) :
    crossTotal P F (tests P F θ) D o g ≤
      ∑ s ∈ drawn o g D, value F 0.75 (localTests F P θ g.u k) s := by
  let T := localTests F P θ g.u k
  let A := family P F (tests P F θ) D
  have ha : A ⊆ All P := family_all hd
  have hs : (fiber o A g).image Prod.fst ⊆ drawn o g D := by
    intro s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨hca,hcg⟩ := mem_fiber.mp hc
    rw [← hcg]
    exact raw_drawn (family_sub hd hca) _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => val_nonneg _ (by norm_num) _ _))
  rw [sum_image (source_inj ha _ _)]
  apply sum_le_sum
  intro c hc
  obtain ⟨hc,he⟩ := mem_fiber.mp hc
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  apply unpaid ctx.room (test_high h) (test_range _ _ _) (test_paired ..)
    ctx.nonreal (ha hc) (usable_spec hd h₁).2.1 (usable_spec hd h₂).2.1 o (filter_subset _ _)
  intro p hp
  have hi : reflectPlace F o p ∈ T := by
    cases o
    · exact hp
    exact (local_paired hu P θ k).stable _ hp
  rw [he]
  exact (window_iff.mp hi).2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem transfer_to_box (ctx : BiConditions P F θ) (h : Abundant P F θ) (hd : D ⊆ P ×ˢ P)
    (ha : Balanced F (exp (3*θ)) g.u r₀) (hu : Angle F g.u) (o : Bool) (k : ℕ) (z : ℂ) :
    crossTotal P F (tests P F θ) D o g ≤
      ∑ s ∈ (drawn o g D).image (Prod.map (recenter o r₀ z) (recenter o r₀ z)),
        value F 0.75 (localTests F P θ g.u k) s := by
  have hi := recenter_inj o ha.ne z
  rw [sum_image (hi.prodMap hi).injOn]
  refine (first_bound ctx h hd hu o k).trans (le_of_eq (sum_congr rfl ?_))
  intro s hs
  have hx := vec_in ctx.room (hd (mem_filter.mp hs).1)
  by_cases hn : vec s = 0
  · apply congrArg (survive _ _)
    funext p
    simp only [mark,Hit,recenter_vec,hn,show twist o 0 = 0 by cases o <;> simp [twist],
      mul_zero,true_or,if_true]
  symm
  apply recenter_value ha hu hx hn (local_paired hu P θ k)
  intro p hp
  obtain ⟨hp,_,_,he⟩ := window_iff.mp hp
  have h₁ := (test_range F P θ p hp).1
  have h₂ := test_high h
  unfold High at h₂
  have hm := ctx.room.min
  refine ⟨?_,he⟩
  nlinarith [sq_nonneg (exp (3*θ)^2-1)]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def occurrences (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) : ℝ :=
  (fiber o (raw P D) g).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem occ_nn (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) :
    0 ≤ occurrences P D o g := Nat.cast_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cross_le (hd : D ⊆ P ×ˢ P) (o : Bool) (g : Motion) :
    crossTotal P F S₀ D o g ≤ occurrences P D o g := by
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => zed_le _ _ _)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (family_sub hd)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem errors :
    ∀ᶠ t : ℝ in atTop, ∀ {k : ℕ} {Z C N : ℝ}, 0 < k → exp (1000*t)*1000000 ≤ L k →
      exp (1000*t) ≤ Z → 0 ≤ C → N ≤ C+k →
      1.05*N + big 200 t * big 200 t * (exp (-Z/3)*k^2) ≤
        4*(C+dust 999 t*(k:ℝ)^2) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 3*(2*exp (200*t)+exp (999*t)+1) ≤ exp (1000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁] with t h₁ k Z C N hk hl hz hc hn
  have h₂ : big 200 t * big 200 t * exp (-Z/3) ≤ dust 999 t := by
    rw [big,dust,← exp_add,← exp_add,exp_le_exp]
    linarith
  have h₃ : 1 ≤ dust 999 t*k := by
    have h : exp (exp (999*t)+1) ≤ exp (L k) :=
      exp_le_exp.mpr (by linarith [exp_pos (200*t),exp_pos (1000*t)])
    rw [exp_length hk,exp_add] at h
    rw [dust,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
    nlinarith [add_one_le_exp 1,exp_pos (exp (999*t))]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [h₄,hn,hc,Nat.cast_nonneg (α:=ℝ) k,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (k:ℝ))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem domain_sieve (ctx : BiConditions P F θ) (hd : LargeFamily P θ D)
    (h : Abundant P F θ) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g)
    (hl : lowerCut F P θ g.u (Spin.freq o P g) < limit (L (Spin.freq o P g))) :
    let k := Spin.freq o P g
    crossTotal P F (tests P F θ) D o g ≤ model 0.75 (localTests F P θ g.u k) *
      (1.05*(drawn o g D).card +
        big 200 θ * big 200 θ * (exp (-lowerCut F P θ g.u k/3) * k^2)) := by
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
  exact (transfer_to_box ctx h hd.sub ha hu o k z).trans hv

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem domain_bound :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      BiConditions P F t → LargeFamily P t D → ∀ {g : Motion}, Angle F g.u →
      ∀ {o : Bool}, 2 ≤ Spin.freq o P g →
      let k := Spin.freq o P g
      crossTotal P F (tests P F t) D o g ≤
        model 0.75 (tests P F t) * exp 23 *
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
  have h₁ : crossTotal P F (tests P F t) D o g ≤
      model 0.75 (localTests F P t g.u k) * (4*V) := by
    rcases le_or_gt (limit (L k)) (lowerCut F P t g.u k) with h|h
    · rw [small_local h,model,volume,sum_empty,mul_zero,neg_zero,exp_zero,one_mul]
      exact (cross_le hd.sub o g).trans (by change C ≤ _; linarith)
    refine (domain_sieve ctx hd (ha ctx) hu hf h).trans ?_
    refine mul_le_mul_of_nonneg_left (he hk (ready_local h).2 (inner_large _ _ _) hc ?_)
      (model_pos ..).le
    unfold C occurrences
    exact_mod_cast drawn_size hd.sub o hu.unit
  refine (h₁.trans (mul_le_mul_of_nonneg_right hh (by positivity))).trans ?_
  have hq₁ := qFactor_pos P.card k
  have hq₂ : 0 < EFactor F P t g.u k := exp_pos _
  have hq₃ := model_pos 0.75 (tests P F t)
  have h₂ : exp 21*4 ≤ exp 23 := by
    rw [show (23:ℝ) = 21+2 by norm_num,exp_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]) (exp_pos _).le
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


/- DenominatorSum -/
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
def coefficient (S₀ : Finset (Place F.K)) (a b : ℝ) (p : Place F.K) :=
  if p ∈ S₀ then a * exp (b*chance p) else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def term (S₀ : Finset (Place F.K)) (a b : ℝ) (p : Place F.K) (i : ℕ) :=
  (if i = 0 then 1 else coefficient S₀ a b p) * exp (-log (primeSize p)) ^ i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def selected (S₀ : Finset (Place F.K)) (I : Ideal (𝓞 F.K)) :=
  S₀.filter fun p => ord p I ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def weight (S₀ : Finset (Place F.K)) (a b : ℝ) (I : Ideal (𝓞 F.K)) :=
  a ^ (selected S₀ I).card * exp (b * volume (selected S₀ I)) * exp (-logN I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def factor (S₀ : Finset (Place F.K)) (a b : ℝ) (p : Place F.K) :=
  coefficient S₀ a b p * Counting.debt 1 p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_eq (hu : Angle F u) (S₀ : Finset (Place F.K)) :
    selected S₀ (denom F u).val = marked F S₀ u := by
  ext p
  rw [selected,marked,mem_filter,mem_filter,hu.denom_ord]
  exact and_congr_right fun _ => by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coefficient_nn (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (p : Place F.K) :
    0 ≤ coefficient S₀ a b p := by unfold coefficient; split_ifs <;> positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_nn (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (I : Ideal (𝓞 F.K)) :
    0 ≤ weight S₀ a b I := by unfold weight; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem geo_sum (hx : 1 < X) (n : ℕ) :
    ∑ i ∈ range n, X⁻¹^(i+1) ≤ 1 / (X-1) := by
  have hx' : 0 < X := zero_lt_one.trans hx
  rw [le_div_iff₀ (sub_pos.mpr hx),Finset.sum_mul]
  have hh (i : ℕ) : X⁻¹^(i+1)*(X-1) = X⁻¹^i-X⁻¹^(i+1) := by
    rw [mul_sub,mul_one,pow_succ,mul_assoc,inv_mul_cancel₀ hx'.ne',mul_one]
  simp only [hh,sum_range_sub',pow_zero]
  exact sub_le_self _ (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem factor_bound (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (p : Place F.K)
    (k : ℕ) : ∑ i ∈ range k, term S₀ a b p i ≤ exp (factor S₀ a b p) := by
  cases k with
  | zero => rw [range_zero,sum_empty]; positivity
  | succ k =>
    rw [sum_range_succ']
    simp only [term,Nat.succ_ne_zero,if_false,if_true,pow_zero,mul_one,
      exp_neg,exp_log (primeSize_pos _),← mul_sum]
    refine le_trans ?_ (add_one_le_exp _)
    rw [factor,Counting.debt,one_mul,exp_log (primeSize_pos _)]
    gcongr
    · exact coefficient_nn ha _ _ _
    exact geo_sum (one_lt_primeSize p) k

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
theorem product_rule (hi : Supported T₀ I) (hs : S₀ ⊆ T₀) (a b : ℝ) :
    weight S₀ a b I = ∏ p ∈ T₀, term S₀ a b p (ord p I) := by
  have hm : selected S₀ I ⊆ T₀ := (filter_subset _ _).trans hs
  have h₁ : ∏ p ∈ T₀, (if ord p I = 0 then 1 else coefficient S₀ a b p) =
      a ^ (selected S₀ I).card * exp (b * volume (selected S₀ I)) := by
    rw [volume,Finset.mul_sum,exp_sum,← prod_const,← prod_mul_distrib]
    symm
    refine prod_subset_one_on_sdiff hm ?_ ?_
    case refine_2 =>
      intro p hp
      have h := mem_filter.mp hp
      rw [if_neg h.2,coefficient,if_pos h.1]
    intro p hp
    have hn := (mem_sdiff.mp hp).2
    split_ifs with h
    · rfl
    rw [coefficient,if_neg (fun h' => hn (mem_filter.mpr ⟨h',h⟩))]
  simp only [term,prod_mul_distrib,h₁,weight,hi.cost,← sum_neg_distrib,exp_sum]
  congr 1
  exact prod_congr rfl fun p _ => by rw [← exp_nat_mul,mul_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weighted_euler (hi : ∀ I ∈ 𝒥, Supported T₀ I) (hs : S₀ ⊆ T₀) (ha : 0 ≤ a)
    (b : ℝ) :
    ∑ I ∈ 𝒥, weight S₀ a b I ≤ exp (∑ p ∈ T₀, factor S₀ a b p) := by
  rw [exp_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun I hI => product_rule (hi _ hI) hs a b)) ?_
  refine Counting.euler hi _ ?_ _ (fun p _ k => factor_bound ha _ _ _ k)
  intro p i
  unfold term
  refine mul_nonneg ?_ (by positivity)
  split_ifs
  · exact zero_le_one
  exact coefficient_nn ha _ _ _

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
theorem chance_half (p : Place F.K) : chance p ≤ 1/2 := by
  rw [chance,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (two_le_primeSize p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem debt_upper (p : Place F.K) :
    Counting.debt 1 p ≤ chance p + 2*chance p ^ 2 := by
  have h := two_le_primeSize p
  rw [Counting.debt,one_mul,exp_log (primeSize_pos _),chance]
  have h' : 0 < primeSize p - 1 := by linarith
  field_simp
  nlinarith [primeSize_pos p]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exp_linear (hx : 0 ≤ X) (hh : X ≤ 1/2) : exp X ≤ 1 + 2*X := by
  refine (exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-X)]
  nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tilted_factor (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (p : Place F.K)
    (hh : b*chance p ≤ 1/2) :
    factor S₀ a b p ≤ chance p - (if p ∈ S₀ then (1-a)*chance p else 0) +
        (2+4*b)*chance p^2 := by
  have hp := chance_pos p
  have hg := chance_half p
  have h₀ := Counting.debt_pos (L₀:=F.K) (by norm_num : (0:ℝ) < 1) p
  have h₁ : Counting.debt 1 p ≤ 2*chance p := (debt_upper _).trans (by nlinarith)
  unfold factor coefficient
  split_ifs
  · have he := exp_linear (mul_nonneg hb hp.le) hh
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) h₀.le
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*b*chance p by positivity)
    have h₄ := mul_le_mul_of_nonneg_left (debt_upper p) ha
    have h₅ := mul_le_mul_of_nonneg_right ha' (by positivity :
      0 ≤ 2*(chance p)^2 + 2*b*chance p*Counting.debt 1 p)
    linarith only [h₂,h₃,h₄,h₅]
  linarith [debt_upper p,mul_nonneg hb (sq_nonneg (chance p))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem factor_small (h : ∀ p ∈ T₀, log (primeSize p) ≤ Y) (hy : 0 ≤ Y)
    (hs : ∀ p ∈ S₀, Y < log (primeSize p)) :
    ∑ p ∈ T₀, factor S₀ a b p ≤ bonus F.K Y := by
  have hr : ∀ p ∈ T₀, log (prime p) ≤ Y :=
    fun p hp => (log_le_log (rat_pos p) (rat_size p)).trans (h p hp)
  calc
    _ ≤ ∑ p ∈ T₀, 2*(prime p:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hn : p ∉ S₀ := fun h' => (hs _ h').not_ge (h _ hp)
      rw [factor,coefficient,if_neg hn,one_mul]
      exact debt_one p
    _ ≤ _ := by rw [← mul_sum,bonus]; linarith only [prime_sum hy hr]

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
theorem factor_large (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hi : Interval T₀ X Y) (hx : 0 ≤ X) (hsub : S₀ ⊆ T₀)
    (h₁ : b*exp (-Y) ≤ 1/2) (h₂ : (2+4*b)*exp (15-Y) ≤ 1) :
    ∑ p ∈ T₀, factor S₀ a b p ≤ volume T₀ - (1-a)*volume S₀ + 1 := by
  have he : T₀.filter (fun p => p ∈ S₀) = S₀ := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  calc
    _ ≤ ∑ p ∈ T₀, (chance p - (if p ∈ S₀ then (1-a)*chance p else 0) +
        (2+4*b)*chance p^2) := sum_le_sum fun p hp =>
      tilted_factor ha ha' hb p ((mul_le_mul_of_nonneg_left (p_cost
        (hi.range p hp).1.le) hb).trans h₁)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_filter,he,← mul_sum,← mul_sum]
      exact add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left (chance_square hi hx) (by positivity)).trans h₂)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem factor_all (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ)
    (h₁ : b*exp (-Y) ≤ 1/2) (h₂ : (2+4*b)*exp (15-Y) ≤ 1) :
    ∑ p ∈ below F.K (2*Λ), factor S₀ a b p ≤
      bonus F.K Y + log Λ + 16 - (1-a)*volume S₀ := by
  have hy := hi.start
  have h₀ : 0 < Λ := by linarith
  let f (p : Place F.K) := log (primeSize p) ≤ Y
  let B := below F.K (2*Λ)
  let T := B.filter fun p => ¬f p
  have ht : Interval T (2000000*Λ) Y := by
    refine ⟨hy,hi.good,fun p h => ⟨lt_of_not_ge (mem_filter.mp h).2,?_⟩⟩
    have hx : log (primeSize p) ≤ 2*Λ := below_iff.mp (mem_filter.mp h).1
    unfold limit; linarith
  have hsub : S₀ ⊆ T := by
    intro p hp
    obtain ⟨h₃,h₄⟩ := hi.range p hp
    unfold limit at h₄
    exact mem_filter.mpr ⟨below_iff.mpr (by linarith),not_le.mpr h₃⟩
  have hv : volume T ≤ log Λ + 14 := by
    have h := vol_interval (S₀:=T) hi.good (by linarith) (by linarith : Y ≤ 2*Λ)
      fun p hp => ⟨(ht.range p hp).1.le,below_iff.mp (mem_filter.mp hp).1⟩
    rw [log_div (by positivity) (by linarith),log_mul (by norm_num) h₀.ne'] at h
    linarith [log_nonneg (by linarith : 1 ≤ Y),log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← sum_filter_add_sum_filter_not B f]
  have hc := factor_small (T₀:=B.filter f) (a:=a) (b:=b) (S₀:=S₀)
    (fun _ hp => (mem_filter.mp hp).2) (by linarith : 0 ≤ Y) (fun p h => (hi.range _ h).1)
  have hd := factor_large ha ha' hb ht (by positivity) hsub h₁ h₂
  change (∑ p ∈ B.filter f, factor S₀ a b p) + (∑ p ∈ T, factor S₀ a b p) ≤ _
  linarith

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
def parameter (t : ℝ) := 10+exp (10*t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem denom_supported (hi : I ≠ 0) (hl : logN I ≤ X) : Supported (below F.K X) I := by
  refine ⟨hi,fun p hp => below_iff.mpr ?_⟩
  have he : 1 ≤ ord p I := (ord_ge p hi).mpr (by simpa only [pow_one] using hp)
  have ht : log (primeSize p) ≤ (ord p I:ℝ)*log (primeSize p) :=
    le_mul_of_one_le_left (by linarith [log_prime p]) (by exact_mod_cast he)
  exact ht.trans ((ord_log_le ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩ p).trans hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_weights :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BiConditions P F t → ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 →
      ∀ {𝒥 : Finset (Ideal (𝓞 F.K))}, (∀ I ∈ 𝒥, I ≠ 0 ∧ logN I ≤ 2*L P.card) →
      ∑ I ∈ 𝒥, weight (tests P F t) a (parameter t) I ≤
        big 1 t * L P.card * model (1-a) (tests P F t) := by
  have hm : ∀ᶠ t : ℝ in atTop, 100*(10+exp (10*t))+20 ≤ exp (1000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hn : ∀ᶠ t : ℝ in atTop, (24+16*(1000*t+1))*t^3+16 ≤ exp (1*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hm,hn,bi_abundant] with t hm hn ha P F ctx a h₁ h₂ 𝒥 hJ
  have ht := (ha ctx).at_least
  have hx : 0 ≤ parameter t := by unfold parameter; positivity
  have hh : parameter t * exp (-exp (1000*t)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    unfold parameter
    linarith [add_one_le_exp (exp (1000*t)),exp_pos (10*t)]
  have hq : (2+4*parameter t)*exp (15-exp (1000*t)) ≤ 1 := by
    rw [← neg_sub,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    unfold parameter
    linarith [add_one_le_exp (exp (1000*t)-15),exp_pos (10*t)]
  have hr := ctx.room.interval (test_high (ha ctx)) (test_range F P t)
  have h₃ : exp (1000*t) ≤ L P.card := (exp_le_exp.mpr (by linarith)).trans ctx.space
  have hsub : tests P F t ⊆ below F.K (2*L P.card) := by
    intro p hp
    have hl := (hr.range _ hp).2
    unfold limit at hl
    exact below_iff.mpr (by linarith [ctx.Lpos])
  have hs : ∀ I ∈ 𝒥, Supported (below F.K (2*L P.card)) I :=
    fun _ hi => denom_supported (hJ _ hi).1 (hJ _ hi).2
  have hc := factor_all h₁ h₂ hx hr h₃ hh hq
  have hb : bonus F.K (exp (1000*t)) ≤ (24+16*(1000*t+1))*t^3 :=
    mul_le_mul (by linarith [log_plus (by linarith : 0 ≤ 1000*t)]) ctx.deg
      (Nat.cast_nonneg _) (by linarith)
  refine (weighted_euler hs hsub h₁ (parameter t)).trans ((exp_le_exp.mpr hc).trans ?_)
  rw [big,model,← exp_log ctx.Lpos,← exp_add,← exp_add,log_exp,exp_le_exp]
  linarith

end Tilted

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end

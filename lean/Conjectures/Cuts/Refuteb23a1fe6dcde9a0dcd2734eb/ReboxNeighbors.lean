import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxDisplacementList

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: choose common centers in the opposite class and keep both exceptional sets unrestricted.
-/

/- BoxDifference -/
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

variable {U₁ U₂ : Finset ℂ} {D₁ D₂ E₁ E₂ : Finset Segment} {B₀ : Finset (Segment × ℂ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def light (P : Finset ℂ) (E : Finset Segment) (ω : ℝ) :=
  P.filter fun z => freq E Prod.snd z ≤ 64*ω*P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem light_large (hw : 0 < ω) (hn : 0 < P.card)
    (he : (E.card:ℝ) ≤ 1.1*ω*P.card^2) :
    ((P \ light P E ω).card:ℝ) ≤ P.card/32 := by
  have hl (z) (hz : z ∈ P \ light P E ω) : 64*ω*P.card ≤ freq E Prod.snd z :=
    le_of_not_ge fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 64*ω*P.card)
  linarith [Levels.labels_lower hl,show 0 ≤ ω*P.card^2 by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem middle_size (hw : 0 < ω) (hn : 0 < P.card)
    (he : (E₁.card:ℝ) ≤ 1.1*ω*P.card^2) (he' : (E₂.card:ℝ) ≤ 1.1*ω*P.card^2)
    (hv : V ⊆ P) (hc : P.card = 2*V.card) :
    3*(P.card:ℝ)/8 ≤ (V ∩ (light P E₁ ω ∩ light P E₂ ω)).card := by
  have h := Levels.loss_inter (light_large hw hn he)
    (filter_subset _ _) (light_large hw hn he')
  let S := light P E₁ ω ∩ light P E₂ ω
  have hh := Levels.loss_inter (show ((V \ V).card:ℝ) ≤ 0 by simp) hv h
  have hs : ((V \ (V ∩ S)).card:ℝ) + (V ∩ S).card = V.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show V ∩ S ⊆ V from inter_subset_left)
  have hc' : (P.card:ℝ) = 2*V.card := by exact_mod_cast hc
  unfold S at hs
  linarith only [hh,hs,hc',Nat.cast_nonneg (α:=ℝ) P.card]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def joints (D : Finset Segment) (U : Finset ℂ) (F : StableField)
    (S₀ T₀ : Finset (Place F.K)) :=
  (D ×ˢ U).filter fun t => Pass F S₀ (t.1.1,t.2) ∧ Pass F T₀ (t.1.2,t.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joints_count :
    ((joints D U F S₀ T₀).card:ℝ) =
      ∑ s ∈ D, ((Room.centers F S₀ T₀ U s).card:ℝ) := by
  unfold joints Room.centers
  rw [← sum_boole,sum_product]
  exact sum_congr rfl fun _ _ => sum_boole _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_first (hB : B₀ ⊆ joints D U F S₀ T₀) (hd : D ⊆ P ×ˢ P) (hu : U ⊆ P)
    {v : Segment × ℂ} (hv : v ∈ B₀) :
    (v.1.1,v.2) ∈ pass F S₀ P ∧ (v.1.2,v.2) ∈ pass F T₀ P := by
  obtain ⟨h,hh,hh'⟩ := mem_filter.mp (hB hv)
  obtain ⟨hs,hz⟩ := mem_product.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp (hd hs)
  exact ⟨mem_pass.mpr ⟨mem_product.mpr ⟨hx,hu hz⟩,hh⟩,mem_pass.mpr ⟨mem_product.mpr ⟨hy,hu hz⟩,hh'⟩⟩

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

variable {U₁ U₂ : Finset ℂ} {D₁ D₂ E₁ E₂ : Finset Segment} {B₀ : Finset (Segment × ℂ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem discard_leg (f g : Segment × ℂ → Segment) (hw : 0 < ω)
    (he : (E₁.card:ℝ) ≤ K) (hf : ∀ x ∈ B₀, f x ∈ E₁)
    (hg : ∀ x ∈ B₀, g x ∈ E₂)
    (hl : ∀ x ∈ B₀, (g x).2 ∈ light P E₂ ω)
    (hi : ∀ x y, f x = f y → (g x).2 = (g y).2)
    (hin : ∀ x y, f x = f y → g x = g y → x = y) :
    (B₀.card:ℝ) ≤ K*(64*ω*P.card) := by
  refine count_by hf he (by positivity) fun A ha hA => ?_
  rcases A.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  apply le_trans _ (mem_filter.mp (hl _ (ha hz))).2
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn g (fun x hx =>
    mem_filter.mpr ⟨hg _ (ha hx),hi _ _ (hA _ hx _ hz)⟩)
    (fun x hx y hy h => hin _ _ (hA _ hx _ hy) h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem missed_triples (hw : 0 < ω) (hd : D ⊆ P ×ˢ P)
    (hu : U ⊆ light P (pass F S₀ P) ω ∩ light P (pass F T₀ P) ω)
    (h₁ : ((pass F S₀ P \ D₁).card:ℝ) ≤ K)
    (h₂ : ((pass F T₀ P \ D₂).card:ℝ) ≤ K)
    (hb : B₀ ⊆ joints D U F S₀ T₀)
    (hh : ∀ t ∈ B₀, (t.1.1,t.2) ∉ D₁ ∨ (t.1.2,t.2) ∉ D₂) :
    (B₀.card:ℝ) ≤ K*(64*ω*P.card)+K*(64*ω*P.card) := by
  let f (t : Segment × ℂ) := (t.1.1,t.2)
  let g (t : Segment × ℂ) := (t.1.2,t.2)
  have hU : U ⊆ P := hu.trans (inter_subset_left.trans (filter_subset _ _))
  have h (t : Segment × ℂ) (ht : t ∈ B₀) := joint_first hb hd hU ht
  have hl (t : Segment × ℂ) (ht : t ∈ B₀) :=
    mem_inter.mp (hu (mem_product.mp (mem_filter.mp (hb ht)).1).2)
  have hi (t u : Segment × ℂ) (hf : f t = f u) (hg : g t = g u) : t = u :=
    by simp only [f,g,Prod.mk.injEq] at hf hg; exact Prod.ext (Prod.ext hf.1 hg.1) hf.2
  refine Erdos89.Classes.card_or (fun t => f t ∉ D₁) (fun t => g t ∉ D₂) hh ?_ ?_
  · intro A ha hh
    exact discard_leg f g hw h₁ (fun t ht => mem_sdiff.mpr ⟨(h _ (ha ht)).1,hh _ ht⟩)
      (fun _ ht => (h _ (ha ht)).2) (fun _ ht => (hl _ (ha ht)).2)
      (fun _ _ h => by simpa only [f,g] using (Prod.mk.inj h).2) hi
  intro A ha hh
  exact discard_leg g f hw h₂ (fun t ht => mem_sdiff.mpr ⟨(h _ (ha ht)).2,hh _ ht⟩)
    (fun _ ht => (h _ (ha ht)).1) (fun _ ht => (hl _ (ha ht)).1)
    (fun _ _ h => by simpa only [f,g] using (Prod.mk.inj h).2) (fun t u hg hf => hi t u hf hg)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def forms (D₁ D₂ : Finset Segment) (s : Segment) :=
  freq (D₂.image vec ×ˢ D₁.image vec) vec (vec s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem retained_triples (h : ∀ s ∈ D, forms D₁ D₂ s ≤ X)
    (hb : B₀ ⊆ joints D U F S₀ T₀) (hx : 0 ≤ X)
    (hh : ∀ t ∈ B₀, (t.1.1,t.2) ∈ D₁ ∧ (t.1.2,t.2) ∈ D₂) :
    (B₀.card:ℝ) ≤ D.card*X := by
  have hD (t : Segment × ℂ) (ht : t ∈ B₀) : t.1 ∈ D :=
    (mem_product.mp (mem_filter.mp (hb ht)).1).1
  refine count_by hD le_rfl hx fun A ha hA => ?_
  rcases A.eq_empty_or_nonempty with hz|⟨r,hr⟩
  · simpa [hz] using hx
  apply le_trans _ (h _ (hD _ (ha hr)))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun t : Segment × ℂ => (t.2-t.1.2,t.2-t.1.1))
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hh _ (ha ht)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem vec h₂,mem_image_of_mem vec h₁⟩,
      by rw [← hA t ht r hr]; unfold vec; dsimp; ring⟩
  · intro t ht u hu h
    have he : t.1 = u.1 := hA _ ht _ hu
    have he' : t.2-t.1.2 = u.2-u.1.2 := congrArg Prod.fst h
    rw [he] at he'
    exact Prod.ext he (sub_left_inj.mp he')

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

variable {U₁ U₂ : Finset ℂ} {D₁ D₂ E₁ E₂ : Finset Segment} {B₀ : Finset (Segment × ℂ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem opposite_rate (h : Half F S₀ T₀) :
    passingRate (T₀.image F.mirror.act) = passingRate T₀ := by
  unfold passingRate
  rw [show volume (T₀.image F.mirror.act) = volume T₀ by
    linarith [half_volume h,half_volume (other h)]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem few_rare {Ω : Finset Segment} (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hf : Half F S₀ T₀)
    (h₁ : ((pass F T₀ P \ D₁).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (h₂ : ((pass F (T₀.image F.mirror.act) P \ D₂).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (he : exp (-Y/3) ≤ ε)
    (ha : A ⊆ P) (hv : V ⊆ P) (hc : P.card = 2*V.card)
    (hed : A ×ˢ V ⊆ Ω) (hd' : D ⊆ A ×ˢ A)
    (hD : ∀ s ∈ D, forms (D₁ ∩ Ω) (D₂ ∩ Ω) s ≤ passingRate T₀^2*P.card/4) :
    (D.card:ℝ) ≤ 2000*ε*P.card^2 := by
  have hd : D ⊆ P ×ˢ P := hd'.trans (product_subset_product ha ha)
  let B := T₀.image F.mirror.act
  let ω := passingRate T₀
  let U := V ∩ (light P (pass F T₀ P) ω ∩ light P (pass F B P) ω)
  have hU : U ⊆ P := inter_subset_left.trans hv
  have hw : 0 < ω := omega_pos _
  have hn : 0 < P.card := rm.populated hh
  have he' : 0 < ε := (exp_pos _).trans_le he
  have ht := (rm.total hh hy (half_range hr (other hf))).2
  rw [opposite_rate hf] at ht
  have hu : 3*(P.card:ℝ)/8 ≤ U.card :=
    middle_size hw hn (rm.total hh hy (half_range hr hf)).2 ht hv hc
  have hl := (rm.common_sum hh hy hr hf hd hU).lower
  rw [← joints_count] at hl
  let K := ε*ω*P.card^2
  have hu' : ((joints D U F T₀ B).card:ℝ) ≤
      (K*(64*ω*P.card)+K*(64*ω*P.card)) + D.card*(ω^2*P.card/4) := by
    refine Erdos89.Classes.card_or
      (fun t => (t.1.1,t.2) ∉ D₁ ∨ (t.1.2,t.2) ∉ D₂)
      (fun t => (t.1.1,t.2) ∈ D₁ ∧ (t.1.2,t.2) ∈ D₂) ?_ ?_ ?_
    · intro t _
      exact or_iff_not_imp_right.mpr not_and_or.mp
    · exact fun _ hb h => missed_triples hw hd inter_subset_right h₁ h₂ hb h
    · intro W hW h
      apply retained_triples hD hW (by positivity)
      intro t ht
      obtain ⟨hs,hz⟩ := mem_product.mp (mem_filter.mp (hW ht)).1
      obtain ⟨hx,hy⟩ := mem_product.mp (hd' hs)
      have hz' := (mem_inter.mp hz).1
      exact ⟨mem_inter.mpr ⟨(h t ht).1,hed (mem_product.mpr ⟨hx,hz'⟩)⟩,
        mem_inter.mpr ⟨(h t ht).2,hed (mem_product.mpr ⟨hy,hz'⟩)⟩⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ω^2*P.card)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ ω^2*D.card by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he (show 0 ≤ ω^2*P.card^3 by positivity)
  have h₅ : 0 ≤ ε*ω^2*P.card^3 := by positivity
  unfold K at hu'
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frequent_count (hn : 0 < P.card) (hw : 0 < ω)
    (h₁ : ((D₁.image vec).card:ℝ) ≤ ω*P.card*X)
    (h₂ : ((D₂.image vec).card:ℝ) ≤ ω*P.card*X)
    (hD : ∀ s ∈ D, ω^2*P.card/4 ≤ forms D₁ D₂ s) :
    ((D.image vec).card:ℝ) ≤ 4*P.card*X^2 := by
  have hl (x) (hx : x ∈ D.image vec) :
      ω^2*P.card/4 ≤ freq (D₂.image vec ×ˢ D₁.image vec) vec x := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact hD s hs
  have h := Levels.labels_lower hl
  rw [card_product,Nat.cast_mul] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ω^2*P.card)
  linarith [mul_le_mul h₂ h₁ (by positivity) ((Nat.cast_nonneg _).trans h₂)]

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end

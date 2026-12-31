import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Basic
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossGraphCoverage

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: bound the comparison energy on the mixed part of the sieve. The last lemma adapts NormCost.
-/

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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def CrossControl (P : Finset ℂ) (S : Finset Comparison) (E : Finset Segment) (ω X : ℝ) (Δ : ℕ) :=
  ∀ A ⊆ E, (A.card:ℝ)^2 ≤ (Δ:ℝ) * exp (0.04*X) *
    (((S ∩ (A ×ˢ A)).card:ℝ) + ω*exp (0.22*X)*(P.card:ℝ)^3)

variable {Δ : ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_dist_budget (hp : (Δ:ℝ)*√(L P.card) ≤ P.card) (hω : 0 ≤ ω)
    (hw : exp (0.4*X) ≤ ω*√(L P.card)) :
    (Δ:ℝ)*exp (0.4*X) ≤ P.card*ω := by
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm, mul_comm ω]
  exact mul_le_mul_of_nonneg_right hp hω

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_mass_cs (hd : (Δ:ℝ)*exp (0.4*X) ≤ P.card*ω) (hω : 0 ≤ ω)
    (hc : (E.card:ℝ)^2 ≤ (Δ:ℝ)*exp (0.04*X)*Y)
    (hy : Y ≤ ω*exp (0.24*X)*(P.card:ℝ)^3) :
    (E.card:ℝ) ≤ ω*exp (-0.06*X)*(P.card:ℝ)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (Δ:ℝ)*exp (0.04*X)*(ω*exp (0.24*X)*(P.card:ℝ)^3) :=
      hc.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = (Δ:ℝ)*exp (0.4*X)*(ω*exp (-0.06*X)^2*(P.card:ℝ)^3) := by
      have hh : exp (0.04*X)*exp (0.24*X) = exp (0.4*X)*exp (-0.06*X)^2 := by
        rw [← exp_nat_mul,← exp_add,← exp_add]; congr 1; ring
      linear_combination (Δ:ℝ)*ω*(P.card:ℝ)^3 * hh
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (le_of_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_loss (term : Terms C C₀ X) (info : Information P S G X)
    (q : Grouping P (significant P S X) F ι X) (hf : (F.degree:ℝ) ≤ exp (0.001*X))
    (hh : SparseCount C₀) (hc₀ : 0 ≤ C₀) (hn : 2 ≤ P.card)
    (hu : coarse P D ω C X) (hv : fine P D ω X) (hω : 0 ≤ ω) (hc : 0 ≤ C)
    (hE : E ⊆ D) (hp : (Δ:ℝ)*√(L P.card) ≤ P.card) (hw : exp (0.4*X) ≤ ω*√(L P.card))
    (he : CrossControl P S E ω X Δ) :
    hits E q.holes ≤ ω*exp (-0.06*X)*(P.card:ℝ)^2 := by
  refine cross_mass_cs (cross_dist_budget hp hω hw) hω (he (E ∩ q.holes) inter_subset_left) ?_
  apply combined_cost term info q hf hh hc₀ hn hu hv hω hc inter_subset_left
  · intro c h
    exact hE (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).1
  intro c h
  exact (q.mem_holes.mp (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).2).2

structure BiData (P A B : Finset ℂ) (G : StableField) (X ω C : ℝ) (D E : Finset Segment)
    (S : Finset Comparison) : Prop where
  n : 2 ≤ P.card
  few : (Cross661.count A B:ℝ)*√(L P.card) ≤ P.card
  large : big 9 X < P.card
  layout : ∃ Y, Y ≤ exp (0.11*X) ∧ Nonempty (Layout P Y)
  pos : 0 < ω
  passing : exp (0.4*X) ≤ ω*√(L P.card)
  pairs : D ⊆ P ×ˢ P
  retain : E ⊆ D
  basic : coarse P D ω C X
  soft : fine P D ω X
  orders : Information P S G X
  colors : CrossControl P S (E ∩ (A ×ˢ B)) ω X (Cross661.count A B)

def CrossYields (A B : Finset ℂ) (G : StableField) (X ρ : ℝ) : Prop :=
  ∃ Q ⊆ A, ∃ R ⊆ B, ρ*A.card ≤ (Q.card:ℝ) ∧ ρ*B.card ≤ (R.card:ℝ) ∧
    ∃ F : StableField, F.K ≤ G.K ∧ F.degree ≤ G.degree ∧ Nonempty (BoxData (Q ∪ R) F (exp (20*X)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem cross_transfer (hc : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (P A B : Finset ℂ) (G : StableField) (ω : ℝ)
      (D E : Finset Segment) (S : Finset Comparison), BiData P A B G x ω C D E S →
      ∃ r : ℕ, ∃ F : StableField, ∃ q : Grouping P (significant P S x) F (Fin r) x,
        F.K ≤ G.K ∧ F.degree ≤ G.degree ∧ (F.degree:ℝ) ≤ exp (0.001*x) ∧
        Source P (significant P S x) F (exp (2*x)) (exp (4*x)) ∧
        hits (E ∩ (A ×ˢ B)) q.holes ≤ ω*exp (-0.06*x)*(P.card:ℝ)^2 := by
  obtain ⟨C₀,hc₀,hh⟩ := Motion.sparse_count
  filter_upwards [build_setup,terms hc C₀] with x h₂ h₃ P A B G ω D E S data
  obtain ⟨Y,hY,⟨l⟩⟩ := data.layout
  obtain ⟨F,hf,hd,hs,⟨q⟩⟩ := h₂ P S G Y data.orders hY data.large l
  have he := (Nat.cast_le.mpr hd).trans data.orders.degree
  exact ⟨l.r,F,q,hf,hd,he,hs,cross_loss h₃ data.orders q he hh (by linarith) data.n data.basic
    data.soft data.pos.le hc (inter_subset_left.trans data.retain) data.few data.passing data.colors⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem cross_first_transfer (hc : 0 < C) (hd : 0 < c₀) :
    ∀ᶠ x : ℝ in atTop, ∀ (P A B : Finset ℂ) (G : StableField) (ω : ℝ)
      (D E : Finset Segment) (S : Finset Comparison), BiData P A B G x ω C D E S →
      A.Nonempty → B.Nonempty → Disjoint A B → P = A ∪ B →
      ω*c₀*(P.card:ℝ)^2 ≤ hits E (A ×ˢ B) →
      CrossYields A B G x (c₀/C) := by
  filter_upwards [cross_transfer hc.le,cross_first hc hd]
    with x ht h P A B G ω D E S data ha hb hsep heq hn
  obtain ⟨r,F,q,hf,hdeg,he,hs,hl⟩ := ht P A B G ω D E S data
  obtain ⟨Q,hQ,R,hR,h₁,h₂,hbox⟩ := h P _ A B F (Fin r) q he hs ha hb hsep heq ω D E
    data.pos data.retain data.basic hn hl
  exact ⟨Q,hQ,R,hR,h₁,h₂,F,hf,hdeg,hbox⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem cross_improve_transfer (hc : 0 < C) (hd : 0 < c₀) :
    ∀ᶠ x : ℝ in atTop, ∀ (P A B : Finset ℂ) (G : StableField) (ω : ℝ)
      (D E : Finset Segment) (S : Finset Comparison), BiData P A B G x ω C D E S →
      A.Nonempty → Disjoint A B → P = A ∪ B → A.card = B.card →
      Lower P D ω c₀ (error x*error x) →
      (D.card:ℝ) ≤ E.card + ω*exp (-0.04*x)*(P.card:ℝ)^2 →
      CrossYields A B G x (1-exp (-0.03*x)) := by
  filter_upwards [cross_transfer hc.le,cross_improve hc hd]
    with x ht h P A B G ω D E S data ha hsep heq he' hv hn
  obtain ⟨r,F,q,hf,hdeg,he,hs,hl⟩ := ht P A B G ω D E S data
  obtain ⟨Q,hQ,R,hR,h₁,h₂,hbox⟩ := h P _ A B F (Fin r) q he hs ha hsep heq he' ω D E
    data.pos data.retain data.basic hv hn hl
  exact ⟨Q,hQ,R,hR,h₁,h₂,F,hf,hdeg,hbox⟩

end Bounds
end Erdos89.Rotation
end


noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Rotation.Signal.Initial

variable {P : Finset ℂ} {E : Finset Segment} {S : Finset Comparison}
    {X ω : ℝ} {α : Type}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem by_cross_colors {Δ : ℕ} [DecidableEq α] (col : Segment → α)
    (hm : ((E.image col).card:ℝ) ≤ (Δ:ℝ) * exp (0.04*X))
    (hc : ((comparisons E col \ S).card:ℝ) ≤ ω * exp (0.22*X) * (P.card:ℝ)^3)
    (_hw : 0 ≤ ω) : Bounds.CrossControl P S E ω X Δ := by
  intro A ha
  have hh := comparisons_cs (S := A) (f := col) (fun _ h => mem_image_of_mem col (ha h))
  have hr := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_mul,Nat.cast_pow] at hr
  refine hr.trans ?_
  · refine mul_le_mul hm ?_ (Nat.cast_nonneg _) (by positivity)
    have hs : comparisons A col \ S ⊆ comparisons E col \ S :=
      sdiff_subset_sdiff (comparisons_mono ha col) Subset.rfl
    have ht : comparisons A col ∩ S ⊆ S ∩ A ×ˢ A := by
      intro c h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      obtain ⟨hl,hr,_⟩ := mem_comparisons.mp h₁
      exact mem_inter.mpr ⟨h₂,mem_product.mpr ⟨hl,hr⟩⟩
    rw [← card_sdiff_add_card_inter (comparisons A col) S,Nat.cast_add,add_comm]
    exact add_le_add (Nat.cast_le.mpr (card_le_card ht))
      ((Nat.cast_le.mpr (card_le_card hs)).trans hc)

end Erdos89.Rotation.Signal.Initial
end

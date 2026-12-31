import Mathlib
import Conjectures.Erdos.P89.Geometry

/- SPDX-License-Identifier: Apache-2.0
Based on Liam Price's Erdős problem 89, as adapted to 4.36.0 by Goldbach.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Adapts Geometry's box monotonicity to a restriction of controlled size.
This also gives equal cardinals for a pair of monochromatic subsets.
-/

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

variable {A B P Q R V : Finset ℂ} {ρ c T d h : ℝ}

theorem balance_subsets (ha : h ≤ (A.card:ℝ)) (hb : h ≤ (B.card:ℝ)) :
    ∃ Q ⊆ A, ∃ R ⊆ B, Q.card = R.card ∧ h ≤ (Q.card:ℝ) := by
  rcases le_total A.card B.card with he|he
  · obtain ⟨R,hr,heq⟩ := Finset.exists_subset_card_eq he
    exact ⟨A,Subset.rfl,R,hr,heq.symm,ha⟩
  obtain ⟨Q,hq,heq⟩ := Finset.exists_subset_card_eq he
  exact ⟨Q,hq,B,Subset.rfl,heq,by rwa [heq]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem restrict_box (hv : V ⊆ P) (hc : 0 ≤ c)
    (hsize : (P.card:ℝ) ≤ V.card * exp c) (hb : InBox P T d) :
    InBox V (T+c) d := by
  obtain ⟨F,hd,⟨b⟩⟩ := hb
  let r : Realization V F := ⟨b.u,b.v,b.hu,fun z hz => b.image z (hv hz)⟩
  have ht : T ≤ T+c := by linarith
  refine ⟨F,hd,⟨⟨r,b.lattice,b.nonzero,b.R,b.pos,b.paired,b.discr.trans ht,?_,?_,?_⟩⟩⟩
  · have hn : 0 ≤ (FractionalIdeal.absNorm b.lattice : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg b.lattice
    apply b.volume.trans
    apply mul_le_mul_of_nonneg_right _ hn
    rw [exp_add]
    exact (mul_le_mul_of_nonneg_right hsize (exp_pos T).le).trans_eq (by ring)
  · exact fun z hz σ => b.bounded z (hv hz) σ
  intro z hz
  obtain ⟨m,hm,hmt,hm'⟩ := b.clears z (hv hz)
  exact ⟨m,hm,hmt.trans (exp_le_exp.mpr ht),hm'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem balance_in_box (hd : Disjoint A B) (he : A.card = B.card)
    (hq : Q ⊆ A) (hr : R ⊆ B) (h₁ : ρ*A.card ≤ (Q.card:ℝ)) (h₂ : ρ*B.card ≤ (R.card:ℝ))
    (hc : 0 ≤ c) (hρ : 1 ≤ ρ*exp c) (hb : InBox (Q ∪ R) T d) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.card = Y.card ∧ ρ*A.card ≤ (X.card:ℝ) ∧
      InBox (X ∪ Y) (T+c) d := by
  rw [← he] at h₂
  obtain ⟨X,hx,Y,hy,hxy,hs⟩ := balance_subsets h₁ h₂
  have hx' := hx.trans hq
  have hy' := hy.trans hr
  refine ⟨X,hx',Y,hy',hxy,hs,restrict_box (union_subset_union hx hy) hc ?_ hb⟩
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (union_subset_union hq hr))
  rw [card_union_of_disjoint hd,Nat.cast_add,← he] at hu
  rw [card_union_of_disjoint (hd.mono hx' hy'),Nat.cast_add,← hxy]
  linarith only [hu,mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg A.card),
    mul_le_mul_of_nonneg_right hs (exp_pos c).le]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end

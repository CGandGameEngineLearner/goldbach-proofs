import Conjectures.TriangleLogSaving.Mbr10.PeakBound

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

variable {d ι : Type} [Fintype d]

theorem convex_zero {s : Set (V d)} (hc : Convex ℝ s) (hk : IsCompact s)
    (hp : ∀ w : V d, ∃ x ∈ s, 0 ≤ ⟪w,x⟫) : 0 ∈ s := by
  obtain ⟨u,hu,_⟩ := hp 0
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex ⟨u,hu⟩ hk.isComplete hc 0
  obtain ⟨x,hx,h⟩ := hp (-v)
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he x hx
  rw [zero_sub,inner_sub_right,inner_neg_left v v,real_inner_self_eq_norm_sq] at hh
  have hv' : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  rwa [←hv']

def tokens (s : Finset ι) (A : ℝ) :=
  Set.Icc (0 : ι → ℝ) 1 ∩ {u : ι → ℝ | A ≤ ∑ i ∈ s, u i}

theorem tokens_convex (s : Finset ι) (A : ℝ) : Convex ℝ (tokens s A) := by
  apply (convex_Icc _ _).inter
  intro u hu v hv a b ha hb h
  change A ≤ ∑ i ∈ s, (a • u + b • v) i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum]
  change A ≤ ∑ i ∈ s, u i at hu
  change A ≤ ∑ i ∈ s, v i at hv
  linarith [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb, congrArg (fun r : ℝ => r*A) h]

theorem tokens_compact (s : Finset ι) (A : ℝ) : IsCompact (tokens s A) := by
  exact isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_finsetSum _ fun i _ => continuous_apply i))

def mix (s : Finset ι) (v : ι → V d) (u : ι → ℝ) := ∑ i ∈ s, u i • v i

omit [Fintype d] in
theorem mix_convex (s : Finset ι) (v : ι → V d) (A : ℝ) :
    Convex ℝ (mix s v '' tokens s A) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨t,ht,rfl⟩ a b ha hb h
  refine ⟨_,tokens_convex s A hu ht ha hb h,?_⟩
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,
    sum_add_distrib,Finset.smul_sum,smul_smul]

theorem mix_zero (s : Finset ι) (v : ι → V d) {A : ℝ}
    (h : ∀ w : V d, A ≤ ((s.filter fun i => 0 ≤ ⟪w,v i⟫).card:ℝ)) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ A ≤ ∑ i ∈ s, u i ∧
      (∑ i ∈ s, u i • v i) = 0 := by
  have hc : Continuous (mix s v) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hz : 0 ∈ mix s v '' tokens s A := by
    apply convex_zero (mix_convex s v A) ((tokens_compact s A).image hc)
    intro w
    let u (i : ι) := if 0 ≤ ⟪w,v i⟫ then (1:ℝ) else 0
    have hu : u ∈ tokens s A := by
      refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
      · change 0 ≤ u i
        unfold u; split <;> norm_num
      · change u i ≤ 1
        unfold u; split <;> norm_num
      · change A ≤ ∑ i ∈ s, u i
        unfold u
        rw [sum_boole]
        exact h w
    refine ⟨mix s v u,⟨u,hu,rfl⟩,?_⟩
    rw [mix,inner_sum]
    apply sum_nonneg
    intro i _
    rw [real_inner_smul_right]
    unfold u
    split
    next h => simpa using h
    next => simp
  obtain ⟨u,hu,he⟩ := hz
  exact ⟨u,fun i => ⟨hu.1.1 i,hu.1.2 i⟩,hu.2,he⟩

theorem split_mix (s : Finset ι) (v : ι → Bool → V d) {A : ℝ}
    (h : ∀ w : V d, ((s.filter fun i => ∀ b, ⟪w,v i b⟫ < 0).card:ℝ) ≤ s.card - A) :
    ∃ u : ι → Bool → ℝ, (∀ i b, 0 ≤ u i b ∧ u i b ≤ 1) ∧
      A ≤ ∑ i ∈ s, ∑ b, u i b ∧ (∑ i ∈ s, ∑ b, u i b • v i b) = 0 := by
  let f (p : ι × Bool) := v p.1 p.2
  have hs (w : V d) : A ≤ (((s ×ˢ univ).filter fun p => 0 ≤ ⟪w,f p⟫).card:ℝ) := by
    let P (i : ι) := ∀ b, ⟪w,v i b⟫ < 0
    let t := s.filter fun i => ¬P i
    have he : ((s.filter P).card:ℝ) + t.card = s.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s:=s) P)
    have h' : ((s.filter P).card:ℝ) ≤ s.card - A := h w
    have ht : A ≤ t.card := by linarith
    have hex (i : ι) (hi : i ∈ t) : ∃ b, 0 ≤ ⟪w,v i b⟫ := by
      have hh := (mem_filter.mp hi).2
      unfold P at hh
      push Not at hh
      exact hh
    choose! b hb using hex
    refine ht.trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun i => (i,b i)) ?_ ?_))
    · intro i hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hi).1,mem_univ _⟩,hb i hi⟩
    · intro i _ j _ h
      exact congrArg Prod.fst h
  obtain ⟨u,hu,hA,he⟩ := mix_zero _ f hs
  rw [sum_product] at hA he
  exact ⟨fun i b => u (i,b),fun i b => hu (i,b),hA,he⟩

end MBR
end

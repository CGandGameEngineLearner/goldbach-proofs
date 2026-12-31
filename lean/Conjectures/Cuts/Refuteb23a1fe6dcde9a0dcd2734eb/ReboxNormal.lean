import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxHeavy

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: the partners for a forbidden class lie in the other color.
-/

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

namespace Pair

variable {X : Pair P F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.bi_fixed_partner (g : SplitGraph P Ω) (h : Balanced X p) (hu : U ⊆ common X p P)
    (hl : 7*P.card ≤ 8*U.card) (hv : V ⊆ U) (b : Bool) (i : Res p)
    (hc : ∀ x ∈ V, (X b).residue p x = i) :
    ∃ S ⊆ V, ∃ T ⊆ U, V.card ≤ 4*S.card ∧ P.card ≤ 16*T.card ∧ S ×ˢ T ⊆ Ω ∧
      (X b).Normal p S T ∧ ∀ s ∈ S ×ˢ T, product X p s = 1 := by
  have huP : U ⊆ P := hu.trans (filter_subset ..)
  obtain ⟨V',hv',U',hu',hv₁,hu₁,hed⟩ := g.away (hv.trans huP) huP hl
  let D := U'.filter fun y => ¬ (X b).residue p y = i
  have hd' : D ⊆ U' := filter_subset _ _
  have hd : D ⊆ U := hd'.trans hu'
  have hh : P.card ≤ 4*D.card := by
    have := h.shrink (hu'.trans hu) b i
    have := card_filter_add_card_filter_not (s := U') (fun x => (X b).residue p x = i)
    unfold D
    omega
  obtain ⟨S,hS,T,ht,he,hm,hn⟩ := h.partner (hd.trans hu) hh (!b) V'
  have hs := hS.trans hv'
  have hl' := union_subset (hs.trans hv) (ht.trans hd)
  have hs' : S ×ˢ T ⊆ U ×ˢ U := product_subset_product (hs.trans hv) (ht.trans hd)
  have hu'' := within hu b
  have ha : (X b).units p (S ×ˢ T) := by
    intro s hst
    obtain ⟨hx,hy⟩ := mem_product.mp hst
    exact hu''.unit (hv (hs hx)) (hd (ht hy)) (fun h =>
      (mem_filter.mp (ht hy)).2 (h.symm.trans (hc _ (hs hx))))
  refine ⟨S,hs,T,ht.trans hd,by omega,by omega,
    (product_subset_product hS (ht.trans hd')).trans hed,⟨within (hl'.trans hu) b,ha⟩,?_⟩
  intro s hst
  rw [both X p b,ha s hst,one_mul]
  exact le_antisymm (bound hu _ (hs' hst))
    (hn _ (mem_product.mp hst).1 _ (mem_product.mp hst).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_clean (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hu : U ⊆ P) (hl : 7*P.card ≤ 8*U.card)
    (hs : ∀ i ∈ I, U ⊆ common (axes i) (ps i) P) :
    ∃ S ⊆ U, R*((U \ S).card:ℝ) < 384*P.card ∧
      ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card := by
  let q := fun D : Finset ℂ => (P.card:ℝ) ≤ J*D.card ∧
    ∃ i ∈ I, ∃ b t, ∀ x ∈ D, (axes i b).residue (ps i) x = t
  obtain ⟨L,hL,ho,hd,he⟩ := pack_forbidden a.nonempty hu a.jp.le q (fun _ _ h => h.1)
  have hc : ∀ D ∈ L, ∃ S ⊆ D, ∃ T ⊆ U, D.card ≤ 4*S.card ∧ P.card ≤ 16*T.card ∧ S ×ˢ T ⊆ Ω ∧
      ∃ (p : Place F.K) (b : Bool) (A : Axis P F b), M^50 ≤ (prime p:ℝ) ∧ A.Normal p S T ∧
      (∀ x ∈ S, ∀ y ∈ S, A.residue p x = A.residue p y) ∧
      ∀ z ∈ all P, z.1 ∈ S ×ˢ T → z.2 ∈ U ×ˢ U → val p (A.delta z.2) = 1 := by
    intro D h
    obtain ⟨hD,_,i,hi,b,t,ht⟩ := hd D h
    obtain ⟨S,hs',T,ht',hx,hy,hed,hn,hp'⟩ :=
      (hh i hi).bi_fixed_partner a.graph (hs i hi) hl hD b t ht
    refine ⟨S,hs',T,ht',hx,hy,hed,ps i,b,axes i b,hp i hi,hn,
      fun _ hu _ hv => (ht _ (hs' hu)).trans (ht _ (hs' hv)).symm,?_⟩
    exact fun _ hz h₁ h₂ => is_unit b hz (product_subset_product (hs i hi) (hs i hi) h₂)
      (hp' _ h₁)
  choose! S h₁ T h₂ h₃ h₄ hed h₅ using hc
  have hu' : ∀ i ∈ L, S i ⊆ U := fun i hi => (h₁ i hi).trans (hd _ hi).1
  have hb : R * ∑ i ∈ L, (((S i).card:ℝ)*(T i).card) < (P.card:ℝ)^2 := by
    apply bi_small_family (F := F) a r hL
    · intro i hi j hj hne
      exact disjoint_product.mpr (Or.inl ((ho hi hj hne).mono (h₁ i hi) (h₁ j hj)))
    · exact fun i hi => (hu' i hi).trans hu
    · exact fun i hi => (h₂ i hi).trans hu
    · exact hed
    · intro i hi
      obtain ⟨p,b,A,hp,hn,ht,hg⟩ := h₅ i hi
      exact ⟨p,b,A,hp,hn,ht,fun j hj => ⟨A,fun z hz hsrc htgt =>
        hg z hz hsrc (product_subset_product (hu' j hj) (h₂ j hj) htgt)⟩⟩
  have hc' := bi_area_charge (D := id) (U := S) a
    (fun D h => (h₃ D h).trans (Nat.mul_le_mul_right _ (by decide))) h₄
    (hb.trans_le (by nlinarith [sq_nonneg (P.card:ℝ)]))
  refine ⟨U \ L.biUnion id,sdiff_subset,?_,?_⟩
  · apply lt_of_le_of_lt _ hc'
    apply mul_le_mul_of_nonneg_left _ a.rp.le
    apply Nat.cast_le.mpr
    exact card_le_card (fun _ hx => of_not_not fun h => (mem_sdiff.mp hx).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · intro i hi b t
    by_contra! h
    rw [mul_comm] at h
    exact he _ (filter_subset ..) ⟨h,i,hi,b,t,fun _ hx => (mem_filter.mp hx).2⟩

end Pair

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {Ω : Finset Segment}
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_normalize_places (a : BiStage P Ω C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 16384 ≤ R) (h : Realization P F) (hi : (I.card:ℝ) ≤ N)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ)) :
    ∃ (S : Finset ℂ) (axes : α → Pair P F),
      R*((P \ S).card:ℝ) < 768*P.card ∧ Normalized P S I ps axes J := by
  have hn : 16 < (P.card:ℝ) := by linarith [r.ble,r.top,a.cap]
  let _ : Nonempty (Pair P F) := ⟨Axis.original h⟩
  choose! X hx using fun i hi => Pair.bi_balance a r hR hn h (hp i hi)
  obtain ⟨U,hu,h₁,_,h₂⟩ := Pair.bi_integral a r hR hi hp hx
  have hl : 7*P.card ≤ 8*U.card := by
    have ht : 8*(P \ U).card ≤ P.card := by
      have : (8:ℝ)*(P \ U).card ≤ P.card := by
        linarith only [h₁,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (P \ U).card)]
      exact_mod_cast this
    have := card_sdiff_add_card_eq_card hu
    omega
  obtain ⟨S,hs,h₃,h₄⟩ := Pair.bi_clean a r hp hx hu hl h₂
  refine ⟨S,X,?_,hs.trans hu,fun _ hm => hs.trans (h₂ _ hm),h₄⟩
  have he : (P \ S).card = (P \ U).card + (U \ S).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hs
    have := card_sdiff_add_card_eq_card (hs.trans hu)
    omega
  rw [he,Nat.cast_add,mul_add]
  linarith only [h₁,h₃]

end Erdos89.FinitePlace

end

import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxNeighbors

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: combine monochromatic difference sets using many red-blue bridges.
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
set_option maxHeartbeats 1500000 in
theorem side_set {Ω : Finset Segment} (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hf : Half F S₀ T₀)
    (h₁ : ((pass F T₀ P \ D₁).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (h₂ : ((pass F (T₀.image F.mirror.act) P \ D₂).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (he : exp (-Y/3) ≤ ε)
    (hd₁ : (((D₁ ∩ Ω).image vec).card:ℝ) ≤ passingRate T₀*P.card*X)
    (hd₂ : (((D₂ ∩ Ω).image vec).card:ℝ) ≤ passingRate T₀*P.card*X)
    (ha : A ⊆ P) (hb : B ⊆ P) (hca : P.card = 2*A.card) (hcb : P.card = 2*B.card)
    (hed : A ×ˢ B ⊆ Ω) :
    ∃ V ⊆ A, ((A \ V).card:ℝ) ≤ 16000*ε*P.card ∧ ((V-V).card:ℝ) ≤ 64*P.card*X^4 := by
  let D := (A ×ˢ A).filter fun s =>
    passingRate T₀^2*P.card/4 ≤ forms (D₁ ∩ Ω) (D₂ ∩ Ω) s
  have hn := rm.populated hh
  have hm : ((A ×ˢ A \ D).card:ℝ) ≤ 2000*ε*P.card^2 :=
    few_rare rm hh hy hr hf h₁ h₂ he ha hb hcb hed sdiff_subset (fun s hs => le_of_not_ge
      (fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)))
  have hu : ((D.image vec).card:ℝ) ≤ 4*P.card*X^2 :=
    frequent_count hn (omega_pos _) hd₁ hd₂ (fun _ h => (mem_filter.mp h).2)
  obtain ⟨V,hV,hv,hD⟩ := Levels.neighbor_subset A D
  have hh' : (P.card:ℝ) = 2*A.card := by exact_mod_cast hca
  refine ⟨V,hV,le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hn),le_of_mul_le_mul_right ?_
    (Nat.cast_pos.mpr hn)⟩
  · linarith only [hm,hv,congrArg (((A \ V).card:ℝ) * ·) hh']
  · linarith only [hD,pow_le_pow_left₀ (by positivity) hu 2,congrArg (((V-V).card:ℝ) * ·) hh']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem bridge_size (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y)
    (hc : ((pass F S₀ P \ D).card:ℝ) ≤ ε*passingRate S₀*P.card^2)
    (he : exp (-Y/3) ≤ ε) (he' : 100000*ε ≤ 1)
    (ha : A ⊆ P) (hb : B ⊆ P) (ha' : (P.card:ℝ) ≤ 4*A.card)
    (hb' : (P.card:ℝ) ≤ 4*B.card) :
    passingRate S₀*(P.card:ℝ)^2/32 ≤ ((D ∩ (A ×ˢ B)).card:ℝ) := by
  have hs : kept F S₀ (A ×ˢ B) ⊆ (pass F S₀ P \ D) ∪ (D ∩ (A ×ˢ B)) := by
    intro s h
    obtain ⟨he,hp⟩ := mem_kept.mp h
    by_cases hd : s ∈ D
    · exact mem_union_right _ (mem_inter.mpr ⟨hd,he⟩)
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_pass.mpr ⟨product_subset_product ha hb he,hp⟩,hd⟩)
  have hk : ((kept F S₀ (A ×ˢ B)).card:ℝ) ≤
      ((pass F S₀ P \ D).card:ℝ) + ((D ∩ (A ×ˢ B)).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le ..)
  have hlow := (rm.rectangle hh hy hr ha hb).lower
  have hw := omega_pos S₀
  have hε := (exp_pos _).trans_le he
  have hs₁ : √(A.card:ℝ)*√(B.card:ℝ) ≤ P.card := by
    exact (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card ha)))
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card hb))) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))
  have hs₂ : exp (-Y/3)*P.card*(√(A.card:ℝ)*√(B.card:ℝ)) ≤ ε*P.card^2 := by
    rw [sq,mul_assoc]
    exact mul_le_mul he (mul_le_mul_of_nonneg_left hs₁ (by positivity)) (by positivity) hε.le
  have harea : (P.card:ℝ)^2 ≤ (4*A.card:ℝ)*(4*B.card:ℝ) := by
    rw [sq]
    exact mul_le_mul ha' hb' (by positivity) (by positivity)
  linarith only [hlow,hk,hc,mul_le_mul_of_nonneg_left hs₂ hw.le,
    mul_le_mul_of_nonneg_left harea hw.le,mul_le_mul_of_nonneg_right he'
      (show 0 ≤ passingRate S₀*P.card^2 by positivity),
    show 0 ≤ passingRate S₀*P.card^2 by positivity]

/- For a fixed mixed difference b - a, each bridge (x,y) supplies the triple
   (b - y, y - x, x - a). Its first and third entries recover the bridge. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem bridge_count (hd : D ⊆ A ×ˢ B) :
    ((B-A).card:ℝ)*D.card ≤ ((B-B).card:ℝ)*(((D.image vec).card:ℝ)*(A-A).card) := by
  let T := (B-B) ×ˢ ((D.image vec) ×ˢ (A-A))
  let f : ℂ × ℂ × ℂ → ℂ := fun t => t.1 + t.2.1 + t.2.2
  have hm (w) (hw : w ∈ B-A) : (D.card:ℝ) ≤ freq T f w := by
    obtain ⟨b,hb,a,ha,rfl⟩ := mem_sub.mp hw
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun s : Segment => (b-s.2,vec s,s.1-a))
    · intro s hs
      obtain ⟨hx,hy⟩ := mem_product.mp (hd hs)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sub.mpr ⟨b,hb,s.2,hy,rfl⟩,
        mem_product.mpr ⟨mem_image_of_mem vec hs,mem_sub.mpr ⟨s.1,hx,a,ha,rfl⟩⟩⟩,
        by simp only [f,vec]; ring⟩
    · intro s _ t _ h
      exact Prod.ext (sub_left_inj.mp (congrArg (fun z : ℂ × ℂ × ℂ => z.2.2) h))
        (sub_right_inj.mp (congrArg Prod.fst h))
  simpa only [T,card_product,Nat.cast_mul] using Levels.labels_lower hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem bridge_union (hd : D ⊆ A ×ˢ B) (hw : 0 < ω) (hn : 0 < P.card) (hx : 1 ≤ X)
    (hs : ω*(P.card:ℝ)^2/32 ≤ D.card)
    (hm : ((D.image vec).card:ℝ) ≤ ω*P.card*X)
    (ha : ((A-A).card:ℝ) ≤ 64*P.card*X^4) (hb : ((B-B).card:ℝ) ≤ 64*P.card*X^4) :
    (((A ∪ B)-(A ∪ B)).card:ℝ) ≤ P.card*(300000*X^9) := by
  have hx' : 0 < X := by linarith
  have hmix : ((B-A).card:ℝ) ≤ 131072*P.card*X^9 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ω*(P.card:ℝ)^2/32)
    refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ((bridge_count hd).trans ?_)
    exact (mul_le_mul hb (mul_le_mul hm ha (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hflip : ((A-B).card:ℝ) ≤ ((B-A).card:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z : ℂ => -z)
    · intro z hz
      obtain ⟨a,h₁,b,h₂,rfl⟩ := mem_sub.mp hz
      exact mem_sub.mpr ⟨b,h₂,a,h₁,(neg_sub _ _).symm⟩
    exact fun _ _ _ _ h => neg_injective h
  have hu : (A ∪ B)-(A ∪ B) ⊆ ((A-A) ∪ (B-B)) ∪ ((B-A) ∪ (A-B)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    rcases mem_union.mp hx with h₁|h₁ <;> rcases mem_union.mp hy with h₂|h₂
    · exact mem_union_left _ (mem_union_left _ (mem_sub.mpr ⟨_,h₁,_,h₂,rfl⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_sub.mpr ⟨_,h₁,_,h₂,rfl⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sub.mpr ⟨_,h₁,_,h₂,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sub.mpr ⟨_,h₁,_,h₂,rfl⟩))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card hu).trans (card_union_le ..)).trans
    (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  push_cast at ht
  linarith only [ht,ha,hb,hmix,hflip,mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 4 ≤ 9)) (Nat.cast_nonneg P.card),
    show 0 ≤ (P.card:ℝ)*X^9 by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extract_set (ctx : BiConditions P F θ)
    (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hf : Half F S₀ T₀)
    (h₁ : ((pass F T₀ P \ D₁).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (h₂ : ((pass F (T₀.image F.mirror.act) P \ D₂).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (he : exp (-Y/3) ≤ ε) (he' : 100000*ε ≤ 1) (hx : 1 ≤ X)
    (hd₁ : (((D₁ ∩ ctx.edges).image vec).card:ℝ) ≤ passingRate T₀*P.card*X)
    (hd₂ : (((D₂ ∩ ctx.edges).image vec).card:ℝ) ≤ passingRate T₀*P.card*X) :
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 100000*ε*P.card ∧
      ((V-V).card:ℝ) ≤ P.card*(300000*X^9) := by
  have ha : P.card = 2*ctx.red.card := by have := ctx.full; have := ctx.eq; omega
  have hb : P.card = 2*ctx.blue.card := by have := ctx.full; have := ctx.eq; omega
  obtain ⟨A,hA,hₐ,hA'⟩ := side_set rm hh hy hr hf h₁ h₂ he hd₁ hd₂
    ctx.red_sub ctx.blue_sub ha hb subset_union_left
  obtain ⟨B,hB,h_b,hB'⟩ := side_set rm hh hy hr hf h₁ h₂ he hd₁ hd₂
    ctx.blue_sub ctx.red_sub hb ha subset_union_right
  have ha' := hA.trans ctx.red_sub
  have hb' := hB.trans ctx.blue_sub
  refine ⟨A ∪ B,union_subset ha' hb',?_,?_⟩
  · have h : P \ (A ∪ B) ⊆ (ctx.red \ A) ∪ (ctx.blue \ B) := by
      intro x hx
      obtain ⟨h,h'⟩ := mem_sdiff.mp hx
      rw [ctx.part] at h
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun e => h' (mem_union_left _ e)⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun e => h' (mem_union_right _ e)⟩)
    apply (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le ..))).trans
    rw [Nat.cast_add]
    have hε := (exp_pos _).trans_le he
    linarith only [hₐ,h_b,show 0 ≤ ε*P.card by positivity]
  · have large {U V : Finset ℂ} (hU : U ⊆ V) (hV : P.card = 2*V.card)
        (hl : ((V \ U).card:ℝ) ≤ 16000*ε*P.card) : (P.card:ℝ) ≤ 4*U.card := by
      have h₃ : ((V \ U).card:ℝ) + U.card = V.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hU
      have h₄ : (P.card:ℝ) = 2*V.card := by exact_mod_cast hV
      linarith only [h₃,h₄,hl,mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg P.card),
        Nat.cast_nonneg (α:=ℝ) P.card]
    have hs := bridge_size rm hh hy (half_range hr hf) h₁ he he' ha' hb'
      (large hA ha hₐ) (large hB hb h_b)
    have hs' : D₁ ∩ (A ×ˢ B) ⊆ D₁ ∩ ctx.edges := inter_subset_inter Subset.rfl
      ((product_subset_product hA hB).trans subset_union_left)
    exact bridge_union inter_subset_right (omega_pos _) (rm.populated hh) hx hs
      ((Nat.cast_le.mpr (card_le_card (image_mono vec hs'))).trans hd₁) hA' hB'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem difference_set (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (_ctx : BiConditions P F t),
      ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ exp (-d*t)*P.card ∧
        ((V-V).card:ℝ) ≤ P.card*big b t := by
  obtain ⟨d,hd,hedge⟩ := edge_list (show 0 < b/2 by positivity)
  have hl : ∀ᶠ t : ℝ in atTop, 3*d*t ≤ exp (100*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have he : ∀ᶠ t : ℝ in atTop, 100000*exp (-d*t) ≤ exp (-(d/2)*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hB : ∀ᶠ t : ℝ in atTop, 300000*big (b/2) t^9 ≤ big b t := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [hedge,scale_event,hl,he,hB,eventually_ge_atTop (0:ℝ)] with t hedge sc hl he hb' ht P F ctx
  have sc := sc P ctx.space
  obtain ⟨T₀,hf⟩ := Terminal.select F (L P.card) (exp (100*t))
  obtain ⟨D₁,_,h₁,h₁'⟩ := hedge ctx hf
  obtain ⟨D₂,_,h₂,h₂'⟩ := hedge ctx (other hf)
  rw [opposite_rate hf] at h₂ h₂'
  obtain ⟨V,hV,hv,hv'⟩ := extract_set ctx ctx.room sc.ample sc.high (swap_range _ _ _) hf
    h₁ h₂ (exp_le_exp.mpr (by linarith))
    (he.trans (exp_le_one_iff.mpr (by nlinarith))) (big_one _ _) h₁' h₂'
  exact ⟨V,hV,hv.trans (mul_le_mul_of_nonneg_right he (by positivity)),
    hv'.trans (mul_le_mul_of_nonneg_left hb' (by positivity))⟩

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

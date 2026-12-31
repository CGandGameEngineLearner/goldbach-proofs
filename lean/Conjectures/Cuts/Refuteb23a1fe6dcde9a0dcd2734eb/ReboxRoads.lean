import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxPartners

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: order all exceptional points before taking a mixed rectangle.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def BiSortedPair (L : ℂ → Finset ι) (f : ℂ → ℝ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (M : ℝ) (U : Finset ℂ) (s : Segment) :=
  s.1 ∈ U ∧ s.2 ∈ P ∧ f s.1 ≤ f s.2 ∧ s.2 ∈ partner axes ps (L s.1) M s.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def BiOrdered (L : ℂ → Finset ι) (f : ℂ → ℝ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (M : ℝ) (U : Finset ℂ) (z : Comparison) :=
  BiSortedPair L f axes ps M U z.1 ∧ BiSortedPair L f axes ps M U z.2 ∧ f z.1.1 ≤ f z.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma BiOrdered.overlap (h : BiOrdered L f axes ps M U z)
    (hfill : ∀ x ∈ P, ∀ i ∈ I, x ∈ (axes i).bad (ps i) P →
      (prime (ps i):ℝ) ≤ f x → i ∈ L x)
    (hl : ∀ x ∈ U, Ranked axes ps I k x (L x) (f x))
    (hz : z ∈ all P) (hi : i ∈ L z.1.1) :
    i ∈ L z.2.1 ∨ i ∈ L z.2.2 := by
  have h₁ := hl _ h.1.1
  have h₂ := hl _ h.2.1.1
  have h₃ := hfill _ h.2.1.2.1
  have he := large_product (s:=z.1) (h₁.out i hi) h.1.2.2.2 hi
  rw [Pair.product_eq _ _ hz] at he
  have hf := (h₁.low _ hi).trans h.2.2
  obtain ⟨ha,hb,-⟩ := mem_offDiag.mp (mem_comparisons.mp hz).2.1
  by_contra! hh
  exact he.not_ge (Pair.product_le (mem_product.mpr
    ⟨Classical.byContradiction fun h' => hh.1 (h₂.fill _ (h₁.sub hi) (mem_sdiff.mpr ⟨ha,h'⟩) hf),
      Classical.byContradiction fun h' => hh.2 (h₃ _ (h₁.sub hi) (mem_sdiff.mpr ⟨hb,h'⟩)
        (hf.trans h.2.1.2.2.1))⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma BiOrdered.one_inside (h : BiOrdered L f axes ps M U z)
    (hl : ∀ x ∈ U, Ranked axes ps I k x (L x) (f x))
    (hz : z ∈ all P) (hi : i ∈ L z.1.1) :
    z.2.1 ∈ (axes i).common (ps i) P ∨ z.2.2 ∈ (axes i).common (ps i) P := by
  refine or_iff_not_imp_left.mpr fun he => ?_
  have hx := (mem_offDiag.mp (mem_comparisons.mp hz).2.1).1
  have h₁ := hl _ h.1.1
  have hi' := (hl _ h.2.1.1).fill i (h₁.sub hi) (mem_sdiff.mpr ⟨hx,he⟩)
    ((h₁.low _ hi).trans h.2.2)
  exact (mem_filter.mp (safe_inside (partner_safe h.2.1.2.2.2))).2 _ hi'
end Erdos89.Small

end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N)
include q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_area : 128*v^2 ≤ R := by
  have h : 1 ≤ u := by linarith [q.save,q.ample]
  have := q.vp
  have ht := pow_le_pow_left₀ (by positivity) q.ample 2
  exact (show 128*v^2 ≤ u^2 by nlinarith).trans
    ((pow_le_pow_right₀ h (by decide)).trans q.gain)

variable (c : BiCampaign P Ω I ps C H R Y J N K Q Z B M k m n)
include c

local instance bi_resCount (p : Place F.K) : Fintype (Res p) := Fintype.ofFinite _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_label_bound (ho : O ⊆ I) (hn : O.card ≤ n) :
    (Fintype.card (∀ i : O × Bool, Res (ps i.1)):ℝ) ≤ B^(2*n) := by
  have := q.bp
  rw [Fintype.card_pi,Nat.cast_prod]
  apply (Finset.prod_le_prod₀ (g:=fun _ => B) (fun _ _ => Nat.cast_nonneg _) ?_).trans
  · rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact pow_le_pow_right₀ q.b1 (by omega)
  intro i hi
  rw [← Nat.card_eq_fintype_card,FinitePlace.card_res]
  exact c.norm _ (ho i.1.property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_partner_count (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    ((U.image (fun x => partner axes ps (L x) M x)).card:ℝ) ≤ N := by
  have := q.bp
  apply (Spatial.image_by _ (q.range_bound h) (by positivity : 0 ≤ B^(2*n)) ?_).trans q.count
  intro W hw he
  obtain rfl|⟨x,hx⟩ := eq_empty_or_nonempty W
  · rw [image_empty,card_empty,Nat.cast_zero]; positivity
  let O := L x
  let g (x : ℂ) (i : O × Bool) := (axes i.1 (i.2)).residue (ps i.1) x
  have hg := (Nat.cast_le.mpr (card_le_univ (W.image g))).trans
    (q.bi_label_bound c (h _ (hw hx)).1 (h _ (hw hx)).2)
  apply (Spatial.image_by _ hg (by norm_num : (0:ℝ) ≤ 1) ?_).trans_eq (mul_one _)
  intro S hs hf
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  intro p hp p' hp'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
  rw [he y (hs hy) x hx,he z (hs hz) x hx]
  have hm (i) (hi : i ∈ O) (b) :
      (axes i b).residue (ps i) y = (axes i b).residue (ps i) z :=
    congrFun (hf y hy z hz) (⟨i,hi⟩,b)
  ext w
  simp only [partner,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun b => ?_
  rw [hm i hi b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_tiles (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    Tiled (roads axes ps L M U V) N := by
  convert (Tiled.by_first (V:=V) (fun x => partner axes ps (L x) M x) (fun E y => y ∈ E)).mono
    (q.bi_partner_count c h) using 1
  ext
  simp [roads]

end Budget
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : BiCampaign P Ω I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_missing (hv : V ⊆ P) (hv' : (P.card:ℝ) ≤ 8*v*V.card)
    (ho : O ⊆ I) (hn : O.card ≤ n) (x : ℂ) :
    ((V \ partner axes ps O M x).card:ℝ) ≤ V.card/2 := by
  have hu := d.up
  have hf := c.partner_loss d ho hn q.gain x
  have hm : V \ partner axes ps O M x ⊆ P \ partner axes ps O M x :=
    sdiff_subset_sdiff hv (Subset.refl _)
  apply (Nat.cast_le.mpr (card_le_card hm)).trans (hf.trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ hu]
  have hh : 0 ≤ overhead n := by linarith [overhead_one n]
  calc
    _ ≤ 5*overhead n*(8*v*V.card) := by gcongr
    _ = V.card/2*(80*overhead n*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [q.vp,q.slack]) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_many (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω) (hu' : (P.card:ℝ) ≤ 8*v*U.card)
    (hv' : (P.card:ℝ) ≤ 8*v*V.card) (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    Many P H (Local.scale P C/Y) (roads axes ps L M U V) (roads axes ps L M U V) := by
  let D := roads axes ps L M U V
  have hd : D ⊆ U ×ˢ V := filter_subset ..
  have he : (((U ×ˢ V) \ D).card:ℝ) ≤ U.card*((V.card:ℝ)/2) := by
    apply Spatial.count_by (f:=Prod.fst) (I:=U) (fun _ hs =>
      (mem_product.mp (mem_sdiff.mp hs).1).1) le_rfl (by positivity)
    intro W hw hf
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty W
    · rw [card_empty,Nat.cast_zero]; positivity
    have hx := (mem_product.mp (mem_sdiff.mp (hw hs)).1).1
    apply le_trans _ (q.bi_missing c d hv hv' (h _ hx).1 (h _ hx).2 s.1)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro y hy
      obtain ⟨hy',hne⟩ := mem_sdiff.mp (hw hy)
      apply mem_sdiff.mpr
      refine ⟨(mem_product.mp hy').2,?_⟩
      rw [← hf _ hy _ hs]
      exact fun h' => hne (mem_filter.mpr ⟨hy',h'⟩)
    exact fun _ ha _ hb h => Prod.ext (hf _ ha _ hb) h
  have ht : (((U ×ˢ V) \ D).card:ℝ) + D.card = (U.card:ℝ)*V.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card hd).trans (card_product ..)
  have hl : (U.card:ℝ)*V.card ≤ 2*D.card := by linarith
  apply c.stage.compare (q.bi_tiles c h) (hd.trans hed)
  have hv₀ := q.vp
  calc
    _ ≤ 8*v*U.card*(8*v*V.card) := by rw [sq]; gcongr
    _ = 64*v^2*((U.card:ℝ)*V.card) := by ring
    _ ≤ 64*v^2*(2*D.card) := by gcongr
    _ = 128*v^2*D.card := by ring
    _ ≤ R*D.card := mul_le_mul_of_nonneg_right q.bi_area (by positivity)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_ordered (hu : U ⊆ P) (hv : V ⊆ P) (hed : U ×ˢ V ⊆ Ω)
    (hu' : (P.card:ℝ) ≤ 8*v*U.card) (hv' : (P.card:ℝ) ≤ 8*v*V.card)
    (hord : ∀ x ∈ U, ∀ y ∈ V, f x ≤ f y)
    (hl : ∀ x ∈ U, Ranked axes ps I a x (L x) (f x)) (hn : a ≤ n) :
    ∃ A, Both P H A ∧ (∀ z ∈ A, BiOrdered L f axes ps M U z) ∧
      Local.scale P C/Y < 2*(A.card:ℝ) := by
  have h (x) (hx : x ∈ U) : L x ⊆ I ∧ (L x).card ≤ n :=
    ⟨(hl _ hx).sub,(hl _ hx).size.le.trans hn⟩
  have he (s) (h : s ∈ roads axes ps L M U V) : BiSortedPair L f axes ps M U s := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact ⟨ha,hv hb,hord _ ha _ hb,h'⟩
  obtain ⟨A,ha,hA,hc⟩ := ordered_compare (q.bi_many c d hu hv hed hu' hv' h) f
  exact ⟨A,ha,fun z hz => ⟨he _ (hA z hz).1,he _ (hA z hz).2.1,(hA z hz).2.2⟩,hc⟩

end Budget
end Erdos89.Small

end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_shares_bound (hu : U ⊆ V) (hv : V ⊆ P)
    (hl : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n)
    (hn : ∀ x ∈ U, ¬noted (records P V L I l Y) L x) (hy : overhead n ≤ Y) :
    (((U ×ˢ V).filter (shares L l)).card:ℝ)*(Y^2)^8 ≤ (P.card:ℝ)^2 := by
  have hy₁ : 1 ≤ Y := (overhead_one n).trans hy
  have hy' := zero_lt_one.trans_le hy₁
  have hb : (((U ×ˢ V).filter (shares L l)).card:ℝ) ≤ P.card*(Y*(P.card/Y^40)) := by
    apply Spatial.count_by (f:=Prod.fst) (I:=P)
      (fun _ hs => hv (hu (mem_product.mp (mem_filter.mp hs).1).1)) le_rfl (by positivity)
    intro B hb hf
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
    · rw [card_empty,Nat.cast_zero]; positivity
    have hx := (mem_product.mp (mem_filter.mp (hb hs)).1).1
    have he := hl _ hx
    apply (Classes.by_options (I:=(L s.1).powersetCard l) (D:=B)
      (X:=P.card/Y^40) (fun t D => D ⊆ L t.2) ?_ ?_).trans
    · exact mul_le_mul_of_nonneg_right ((sublists_card he.2 l).trans
        (two_overhead n |>.trans hy)) (by positivity)
    · intro t ht
      rw [← hf _ ht _ hs]
      exact (mem_filter.mp (hb ht)).2
    intro D hd W hw h
    obtain ⟨hd₁,hd₂⟩ := mem_powersetCard.mp hd
    have hc : ((V.filter fun x => D ⊆ L x).card:ℝ) ≤ P.card/Y^40 :=
      le_of_not_ge fun h' => hn s.1 hx ⟨D,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hd₁.trans he.1,hd₂⟩,h'⟩,hd₁⟩
    apply le_trans _ hc
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · exact fun t ht => mem_filter.mpr
        ⟨(mem_product.mp (mem_filter.mp (hb (hw ht))).1).2,h t ht⟩
    exact fun _ h₁ _ h₂ h => Prod.ext (hf _ (hw h₁) _ (hw h₂)) h
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  calc
    _ = (P.card:ℝ)^2 * (Y^17/Y^40) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hy₁ (by decide)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_rare_records (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, BiOrdered L f axes ps M U z)
    (hu : U ⊆ P) (hn : 8*a ≤ n)
    (hfill : ∀ x ∈ P, ∀ i ∈ I, x ∈ (axes i).bad (ps i) P →
      (prime (ps i):ℝ) ≤ f x → i ∈ L x)
    (hf : ∀ x ∈ U, ¬noted (records P P L I (4*a) Y) L x)
    (hl₀ : overhead n ≤ Y) (hy : 1024 ≤ Y) (hh : (Y^2)^4 ≤ H) :
    (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2) := by
  let D := (U ×ˢ P).filter (shares L (4*a))
  have hs : D ⊆ P ×ˢ P :=
    (filter_subset ..).trans (product_subset_product hu Subset.rfl)
  have hD := bi_shares_bound hu (Subset.refl P) (fun x hx => ⟨(hl x hx).sub,(hl x hx).size.le.trans hn⟩) hf hl₀
  have hY : 1024 ≤ Y^2 := hy.trans (le_self_pow₀ (by linarith) (by decide))
  have he (z) (hz : z ∈ A) : left z ∈ D ∨ left (opposite z) ∈ D := by
    have h := ho _ hz
    have h' : 2*(4*a) ≤ (L z.1.1).card := by rw [(hl _ h.1.1).size]; omega
    obtain ⟨O,hd,hO|hO⟩ := dichotomy h' _ _ (fun i hi => h.overlap hfill hl (ha.direct.all hz) hi)
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,hu h.2.1.1⟩,O,hd,fun i hi => hO i hi⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,h.2.1.2.1⟩,O,hd,fun i hi => hO i hi⟩)
  rw [two_mul]
  apply Classes.card_or _ _ he
  · exact fun _ hb h => single_part r (ha.direct.mono hb) hs h hY hh hD
  intro B hb h
  rw [← card_image_of_injective _ opposite_injective]
  apply single_part r (ha.mono hb).other hs _ hY hh hD
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  exact h z hz'
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Cutoffs

variable (t : Cutoffs I ps M Y H n a)
include t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_on_record (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, BiOrdered L f axes ps M U z)
    (hs : O ⊆ I) (hn : O.card = 4*a) (hx : ∀ z ∈ A, O ⊆ L z.1.1) :
    (A.card:ℝ) ≤ Y*(2*(Y*(4*(Local.scale P C/Y^64)))) := by
  apply (Classes.by_options (D:=A) (I:=O.powersetCard (2*a))
    (X:=2*(Y*(4*(Local.scale P C/Y^64))))
    (fun z D => Ends axes ps D M z ∨ Ends axes ps D M (opposite z)) ?_ ?_).trans
  · have h := t.length
    have hy := t.yp
    have he := scale_nn P r.pos
    exact mul_le_mul_of_nonneg_right ((sublists_card (n:=n) (O:=O) (by omega) _).trans
      ((two_overhead n).trans t.factor)) (by positivity)
  · intro z hz
    have h := ho z hz
    have hp : 2*(2*a) ≤ O.card := by omega
    have he (D : Finset ι) (hD : D ∈ O.powersetCard (2*a)) :=
      safe_anti ((mem_powersetCard.mp hD).1.trans (hx z hz)) (partner_safe h.1.2.2.2)
    obtain ⟨D,hd,hD|hD⟩ := dichotomy hp _ _
      (fun i hi => h.one_inside hl (ha.direct.all hz) (hx z hz hi))
    · have hy := (mem_offDiag.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).1
      exact ⟨D,hd,Or.inr ⟨he D hd,mem_filter.mpr ⟨hy,hD⟩⟩⟩
    · have hy := (mem_offDiag.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).2.1
      exact ⟨D,hd,Or.inl ⟨he D hd,mem_filter.mpr ⟨hy,hD⟩⟩⟩
  intro D hd B hb he
  obtain ⟨hd',hn'⟩ := mem_powersetCard.mp hd
  apply t.either r (ha.mono hb) (hd'.trans hs) hn' he
  exact fun z hz => (hl _ (ho z (hb hz)).1.1).out.sub (hd'.trans (hx z (hb hz)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_popular (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, BiOrdered L f axes ps M U z)
    (hs : (T₀.card:ℝ) ≤ Y^41) (hn : T₀ ⊆ I.powersetCard (4*a))
    (hx : ∀ x ∈ U, noted T₀ L x) :
    (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2) := by
  have hy := t.yp
  have he := scale_nn P r.pos
  apply (Classes.by_options (D:=A) (I:=T₀)
    (X:=Y*(2*(Y*(4*(Local.scale P C/Y^64)))))
    (fun z D => D ⊆ L z.1.1) (fun z hz => hx _ (ho z hz).1.1) ?_).trans
  · apply (mul_le_mul_of_nonneg_right hs (by positivity)).trans
    have hh : 4 ≤ Y^19 := (show 4 ≤ Y by linarith [t.base]).trans
      (le_self_pow₀ t.y1 (by decide))
    calc
      _ = 2*(Local.scale P C/Y^2)*(4/Y^19) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hh)
  intro D hd B hb h'
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (hn hd)
  exact t.bi_on_record r (ha.mono hb) hl (fun z hz => ho _ (hb hz)) h₁ h₂ h'

end Cutoffs
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {Ω : Finset Segment}
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : BiCampaign P Ω I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

variable (t : Cutoffs I ps M Y H n a)
include t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_few (hu : U ⊆ P) (hv' : V ⊆ P) (hed : U ×ˢ V ⊆ Ω)
    (hv₀ : (P.card:ℝ) ≤ 4*V.card) (hord : ∀ x ∈ U, ∀ y ∈ V, f x ≤ f y)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (hc : ∀ A, Both P H A → (∀ z ∈ A, BiOrdered L f axes ps M U z) →
      (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2)) :
    (U.card:ℝ) ≤ P.card/(8*v) := by
  have hv := q.vp
  have hy := t.yp
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_contra! hh
  obtain ⟨A,hA,he,hgt⟩ := q.bi_ordered c d hu hv' hed hh.le
    (hv₀.trans (mul_le_mul_of_nonneg_right (by linarith [q.save]) (Nat.cast_nonneg _)))
    hord hl t.length
  have hl' := scale_nn P c.stage.pos
  have hY : 4 ≤ Y := by linarith [t.base]
  apply hgt.not_ge
  calc
    _ ≤ 2*(2*(Local.scale P C/Y^2)) := by gcongr; exact hc A hA he
    _ = (Local.scale P C/Y)*(4/Y) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr hY)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma bi_few_total (hv : V ⊆ P) (hne : V.Nonempty)
    (hl : ∀ x ∈ V, Ranked axes ps I (8*a) x (L x) (f x))
    (hcount : ∀ x ∈ P, (L x).card ≤ 8*a)
    (hfill : ∀ x ∈ P, ∀ i ∈ I, x ∈ (axes i).bad (ps i) P →
      (prime (ps i):ℝ) ≤ f x → i ∈ L x)
    (hmax : ∀ x ∈ V, ∀ y ∈ P, y ∉ V → f x ≤ f y) : (V.card:ℝ) ≤ P.card/v := by
  obtain ⟨r,hr⟩ := exists_median hne f
  let X := V.filter (fun x => f x ≤ r)
  let W := V.filter (fun x => ¬r ≤ f x)
  have hx : X ⊆ V := filter_subset ..
  have hw : W ⊆ X := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(lt_of_not_ge (mem_filter.mp h).2).le⟩
  have hX : V.card ≤ 2*X.card := by unfold X; exact_mod_cast hr.below
  have hW : 2*W.card ≤ V.card := by
    have h₁ : V.card ≤ 2*(V.filter (fun x => r ≤ f x)).card := by exact_mod_cast hr.above
    have h₂ := card_filter_add_card_filter_not (s:=V) (fun x => r ≤ f x)
    unfold W
    omega
  obtain ⟨S,hS,T,hT,hS',hT',hed⟩ := c.stage.graph.ordered hv hx hw hX hW
  have hs := hS.trans hx
  have ht : T ⊆ P := hT.trans sdiff_subset
  have hT₁ : (P.card:ℝ) ≤ 4*T.card := by exact_mod_cast hT'
  have hord : ∀ x ∈ S, ∀ y ∈ T, f x ≤ f y := by
    intro x hx' y hy
    by_cases hy' : y ∈ V
    · exact (mem_filter.mp (hS hx')).2.trans (le_of_not_gt fun h =>
        (mem_sdiff.mp (hT hy)).2 (mem_filter.mpr ⟨hy',not_le.mpr h⟩))
    exact hmax x (hs hx') y (ht hy) hy'
  let R₀ := records P P L I (4*a) Y
  have hc : (R₀.card:ℝ) ≤ Y^41 := record_count c.stage.nonempty (Subset.refl P)
    (fun x hx => (hcount x hx).trans t.length) t.factor I (4*a)
  have hr₀ : R₀ ⊆ I.powersetCard (4*a) := filter_subset ..
  have he : (S.card:ℝ) ≤ P.card/(8*v) + P.card/(8*v) := by
    apply Classes.card_or (fun x => noted R₀ L x) (fun x => ¬noted R₀ L x)
      (fun x _ => Classical.em _)
    · intro U hu h
      have hl' := fun x hx => hl x (hs (hu hx))
      apply q.bi_few c d t ((hu.trans hs).trans hv) ht
        ((product_subset_product hu Subset.rfl).trans hed) hT₁
        (fun x hx => hord x (hu hx)) hl'
      exact fun A ha ho => t.bi_popular c.stage.toRegular ha hl' ho hc hr₀ h
    intro U hu h
    have hl' := fun x hx => hl x (hs (hu hx))
    apply q.bi_few c d t ((hu.trans hs).trans hv) ht
      ((product_subset_product hu Subset.rfl).trans hed) hT₁
      (fun x hx => hord x (hu hx)) hl'
    exact fun A ha ho => bi_rare_records c.stage.toRegular ha hl' ho
      ((hu.trans hs).trans hv) t.length hfill h t.factor t.base t.small_height
  have hS₁ : (V.card:ℝ) ≤ 4*S.card := by exact_mod_cast hS'
  exact hS₁.trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_bounded_outliers :
    ∃ S ⊆ P, ((P \ S).card:ℝ) ≤ P.card/v ∧
      ∀ x ∈ S, (outliers axes ps I x).card ≤ 8*a := by
  let S := P.filter fun x => (outliers axes ps I x).card ≤ 8*a
  refine ⟨S,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hx (x) (h : x ∈ P \ S) : 8*a ≤ (outliers axes ps I x).card := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp h
    exact le_of_not_ge fun he => hx' (mem_filter.mpr ⟨hx,he⟩)
  rcases (P \ S).eq_empty_or_nonempty with h0|hne
  · rw [h0,card_empty,Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) q.vp.le
  obtain ⟨L,f,hl⟩ := first_lists c.ip (Nat.mul_pos (by decide) t.pos) hx
  obtain ⟨b,hb,hmax⟩ := exists_max_image (P \ S) f hne
  let L' (x : ℂ) := if x ∈ P \ S then L x else outliers axes ps I x
  let f' (x : ℂ) := if x ∈ P \ S then f x else f b
  have hl' (x) (h : x ∈ P \ S) : Ranked axes ps I (8*a) x (L' x) (f' x) := by
    simpa only [L',f',if_pos h] using hl x h
  refine q.bi_few_total c d t sdiff_subset hne hl' ?_ ?_ ?_
  · intro x hp
    by_cases h : x ∈ P \ S
    · exact (hl' x h).size.le
    have hs : x ∈ S := of_not_not fun h' => h (mem_sdiff.mpr ⟨hp,h'⟩)
    simp only [L',if_neg h]
    exact (mem_filter.mp hs).2
  · intro x hp i hi hi' hle
    by_cases h : x ∈ P \ S
    · exact (hl' x h).fill i hi hi' hle
    simp only [L',if_neg h]
    exact mem_filter.mpr ⟨hi,hi'⟩
  · intro x h y _ hy
    simpa only [f',if_pos h,if_neg hy] using hmax x h

end Budget
end Erdos89.Small

end

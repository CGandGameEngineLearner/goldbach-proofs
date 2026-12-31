import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap

/-!
# Small nonprime parameters

The cyclic models from PaleyCliqueGap give concrete incidence tests.
The kernel verifies the finite exclusions at 25, 27 and 49. The tests
cover the absence of rich sublines, without using any published census.
-/

/-! Occupancy of projective sublines under changes of coordinates. -/

noncomputable section
namespace PaleyFinite.Edge

open Finset PaleyChart SquareFields

variable {E : Type*} [Field E] {S T : Finset E} {q r : ℕ}

def Thin (q r : ℕ) (S : Finset E) : Prop :=
  ∀ T ⊆ S, Fractional T q → T.card < r

lemma fractional_of_eq {a b c d : E} (hd : a*d-b*c ≠ 0)
    (he : ∀ t ∈ T, t^q * (c*t+d) = a*t+b) : Fractional T q := by
  refine ⟨a,b,c,d,hd,?_,he⟩
  intro t ht h
  apply hd
  have hz := he t ht
  rw [h,mul_zero] at hz
  linear_combination a*h + c*hz

lemma Thin.transfer [DecidableEq E] {f : E → E} (h : Thin q r S)
    (hm : ∀ T, Fractional (T.image f) q → Fractional T q) : Thin q r (S.image f) := by
  intro U hu he
  let T := S.filter fun z => f z ∈ U
  have heq : T.image f = U := by
    ext z
    refine ⟨fun hz => ?_,fun hz => ?_⟩
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hu hz)
    exact mem_image_of_mem f (mem_filter.mpr ⟨hw,hz⟩)
  rw [← heq] at he ⊢
  exact lt_of_le_of_lt card_image_le (h _ (filter_subset _ _) (hm T he))

variable (σ : E →+* E) (hσ : ∀ t, σ t = t^q)

include hσ in
lemma Thin.affine [DecidableEq E] (h : Thin q r S) (u v : E) (hu : u ≠ 0) :
    Thin q r (S.image fun z => u*z+v) := by
  apply h.transfer
  rintro T ⟨a,b,c,d,hd,_,he⟩
  refine fractional_of_eq (a := (a-σ v*c)*u) (b := a*v+b-σ v*(c*v+d))
    (c := σ u*c*u) (d := σ u*(c*v+d)) ?_ ?_
  · have hn := (map_ne_zero_iff σ σ.injective).mpr hu
    convert mul_ne_zero (mul_ne_zero hn hu) hd using 1
    ring
  intro t ht
  have hh := he _ (mem_image_of_mem _ ht)
  rw [← hσ,map_add,map_mul,hσ t] at hh
  linear_combination hh

lemma Thin.power [DecidableEq E] (h : Thin q r S) (φ : E ≃+* E) :
    Thin q r (S.image φ) := by
  apply h.transfer
  rintro T ⟨a,b,c,d,hd,_,he⟩
  refine fractional_of_eq (a := φ.symm a) (b := φ.symm b)
    (c := φ.symm c) (d := φ.symm d) ?_ ?_
  · rwa [← map_mul,← map_mul,← map_sub,map_ne_zero_iff _ φ.symm.injective]
  intro t ht
  have hh := congrArg φ.symm (he _ (mem_image_of_mem _ ht))
  simpa only [map_mul,map_pow,map_add,RingEquiv.symm_apply_apply] using hh

include hσ in
lemma Fractional.turn [DecidableEq E] {δ : E} (hd : δ ∉ S) (h : Fractional S q) :
    Fractional (S.image (chartCoord δ)) q := by
  obtain ⟨a,b,c,d,hdet,_,he⟩ := h
  refine fractional_of_eq (a := c*δ+d) (b := c)
    (c := a*δ+b-σ δ*(c*δ+d)) (d := a-σ δ*c) ?_ ?_
  · convert hdet using 1
    ring
  intro t ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  have hn : s ≠ δ := by rintro rfl; contradiction
  have hs₁ := sub_ne_zero.mpr hn
  have hs₂ := sub_ne_zero.mpr (σ.injective.ne hn)
  have hh := he s hs
  rw [← hσ] at hh
  rw [← hσ,chartCoord,map_inv₀,map_sub]
  field_simp
  linear_combination -hh

end PaleyFinite.Edge

end

/-! Normalized triples subject to a subline occupancy limit.
Keep the cyclic model and its bit operations from the gap proof. -/

namespace PaleyFinite.Edge

open Finset Cyclic Search

variable {E : Type*} [Field E] {g : E}
  {n p b z m v need i j q r : ℕ}

structure Eligible (q r : ℕ) (S : Finset E) : Prop where
  square : Compatible S
  thin : Thin q r S
  action : ∃ σ : E →+* E, ∀ t, σ t = t^q

def Possible (q r need : ℕ) (x : E) : Prop :=
  ∃ S : Finset E, Eligible q r S ∧ 0 ∈ S ∧ 1 ∈ S ∧ need+3 ≤ S.card ∧ x ∈ S

theorem rebase {S : Finset E} (hs : Eligible q r S) {a b : E}
    (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a) :
    ∃ T : Finset E, Eligible q r T ∧ 0 ∈ T ∧ 1 ∈ T ∧ S.card = T.card ∧
      ∀ x ∈ S, (x-a)/(b-a) ∈ T := by
  classical
  let f : E → E := fun x => (x-a)/(b-a)
  have hd := sub_ne_zero.mpr hne
  have hi : Function.Injective f := fun _ _ h => sub_left_inj.mp ((div_left_inj₀ hd).mp h)
  refine ⟨S.image f, ?_, mem_image.mpr ⟨a,ha,by simp [f]⟩,
    mem_image.mpr ⟨b,hb,div_self hd⟩, (card_image_of_injective _ hi).symm,
    fun x hx => mem_image.mpr ⟨x,hx,rfl⟩⟩
  refine ⟨?_,?_,hs.action⟩
  · intro x hx y hy hxy
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hys,rfl⟩ := mem_image.mp hy
    have he : x ≠ y := fun hc => hxy (congrArg f hc)
    dsimp only [f]
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact (hs.square x hxs y hys he).div (hs.square b hb a ha hne)
  obtain ⟨σ,hσ⟩ := hs.action
  have he : f = fun x => (b-a)⁻¹ * x + (-(b-a)⁻¹ * a) := by
    funext x
    unfold f
    rw [div_eq_inv_mul]
    ring
  rw [he]
  exact hs.thin.affine σ hσ _ _ (inv_ne_zero hd)

theorem ratio_possible {S : Finset E} (hs : Eligible q r S) (h0 : 0 ∈ S)
    (hc : need+3 ≤ S.card) {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ 0) :
    Possible q r need (y/x) := by
  obtain ⟨T,hT,h0',h1',ht,hmem⟩ := rebase hs h0 hx hne
  exact ⟨T,hT,h0',h1',hc.trans_eq ht,by simpa using hmem y hy⟩

theorem Possible.complement {x : E} (hx : Possible q r need x) : Possible q r need (1-x) := by
  obtain ⟨S,hs,h0,h1,hc,hx⟩ := hx
  obtain ⟨T,hT,h0',h1',ht,hmem⟩ := rebase hs h1 h0 zero_ne_one
  refine ⟨T,hT,h0',h1',hc.trans_eq ht,?_⟩
  rw [show 1-x = (x-1)/(0-1) by ring]
  exact hmem x hx

theorem Possible.power [Fintype E] [Fact p.Prime] [CharP E p] {x : E}
    (hx : Possible q r need x) : Possible q r need (x^p) := by
  classical
  obtain ⟨S,hs,h0,h1,hc,hx⟩ := hx
  let f := frobenius E p
  refine ⟨S.image f, ?_, mem_image.mpr ⟨0,h0,map_zero _⟩,
    mem_image.mpr ⟨1,h1,map_one _⟩, by rwa [card_image_of_injective S f.injective],
    mem_image.mpr ⟨x,hx,frobenius_def _ _⟩⟩
  refine ⟨?_,hs.thin.power (frobeniusEquiv E p),hs.action⟩
  intro a ha b hb hab
  obtain ⟨a,has',rfl⟩ := mem_image.mp ha
  obtain ⟨b,hbs,rfl⟩ := mem_image.mp hb
  rw [← map_sub]
  exact IsSquare.map f (hs.square a has' b hbs (fun e => hab (congrArg f e)))

def Covers (g : E) (q r n need v : ℕ) : Prop :=
  ∀ i, 0 < i → i < n → Possible q r need (pt g i) → v.testBit i = true

variable [Fintype E]

theorem initial (h : Model n b z m g) (hc : Fintype.card E = 2*n+1) :
    Covers g q r n need m := by
  intro i hi hin hpos
  obtain ⟨S,hs,_,h1,_,hxi⟩ := hpos
  exact h.edge hc hi hin (hs.square _ hxi _ h1 (h.ne_one hi hin))

omit [Fintype E] in
lemma link_bit (h : Model n b z m g) (hcov : Covers g q r n need v)
    {S : Finset E} (hs : Eligible q r S) (h0 : 0 ∈ S) (hsize : need+3 ≤ S.card)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) (hxi : pt g i ∈ S) (hxj : pt g j ∈ S) :
    v.testBit ((n-i+j) % n) = true := by
  have hne : pt g i ≠ 0 := pow_ne_zero _ h.nonzero
  apply hcov _ _ (Nat.mod_lt _ h.size)
  · rw [h.diff hi]
    exact ratio_possible hs h0 hsize hxi hxj hne
  · by_contra! hzero
    have he := h.diff hi j
    rw [Nat.eq_zero_of_le_zero hzero, show pt g 0 = 1 by simp [pt]] at he
    exact hij (h.inj (mem_range.mpr hi) (mem_range.mpr hj) ((div_eq_one_iff_eq hne).mp he.symm).symm)

omit [Fintype E] in
lemma linked (h : Model n b z m g) (hcov : Covers g q r n need v)
    {S : Finset E} (hs : Eligible q r S) (h0 : 0 ∈ S) (hsize : need+3 ≤ S.card)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) (hxi : pt g i ∈ S) (hxj : pt g j ∈ S) :
    (neighbors n (doubled n v) i).testBit j = true :=
  neighbor_of_bit hi hj (link_bit h hcov hs h0 hsize hi hj hij hxi hxj)

theorem indices (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hi : 0 < i) (hin : i < n)
    (hpos : Possible q r need (pt g i)) :
    ∃ (S : Finset E) (A : Finset ℕ), Eligible q r S ∧ 0 ∈ S ∧ 1 ∈ S ∧
      need+3 ≤ S.card ∧ pt g i ∈ S ∧ need ≤ A.card ∧
      ∀ j ∈ A, j < n ∧ pt g j ≠ pt g i ∧ pt g j ≠ 1 ∧ pt g j ∈ S := by
  classical
  obtain ⟨S,hs,h0,h1,hsize,hxi⟩ := hpos
  let T := ((S.erase 0).erase 1).erase (pt g i)
  have ht (x : E) (hx : x ∈ T) : x ≠ pt g i ∧ x ≠ 1 ∧ x ≠ 0 ∧ x ∈ S := by
    simpa only [T, mem_erase] using hx
  have hT : need ≤ T.card := by
    have hne : pt g i ≠ 0 := pow_ne_zero _ h.nonzero
    have ha : 1 ∈ S.erase 0 := mem_erase.mpr ⟨one_ne_zero,h1⟩
    have hb : pt g i ∈ (S.erase 0).erase 1 :=
      mem_erase.mpr ⟨h.ne_one hi hin, mem_erase.mpr ⟨hne,hxi⟩⟩
    unfold T
    rw [card_erase_of_mem hb, card_erase_of_mem ha, card_erase_of_mem h0]
    omega
  let A := (range n).filter (fun j => pt g j ∈ T)
  have ha {j : ℕ} (hj : j ∈ A) : j < n ∧ pt g j ∈ T := by
    simpa only [A, mem_filter, mem_range] using hj
  have hcard : need ≤ A.card := by
    have hsub : T ⊆ A.image (pt g) := by
      intro x hx
      obtain ⟨_,_,hne,hxs⟩ := ht x hx
      obtain ⟨j,hj,rfl⟩ := h.lift hc hne (by simpa using hs.square x hxs 0 h0 hne)
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj,hx⟩,rfl⟩
    exact hT.trans ((card_le_card hsub).trans card_image_le)
  refine ⟨S,A,hs,h0,h1,hsize,hxi,hcard,?_⟩
  intro j hj
  obtain ⟨hji,hj1,_,hjs⟩ := ht _ (ha hj).2
  exact ⟨(ha hj).1,hji,hj1,hjs⟩

omit [Fintype E] in
lemma permit (h : Model n b z m g) (hc : Covers g q r n need v)
    (hi : Possible q r need (pt g i)) : allowed n v i = true := by
  unfold allowed
  by_cases he : i % n = 0
  · simp [he]
  · rw [← h.period i] at hi
    simp [hc _ (Nat.pos_of_ne_zero he) (Nat.mod_lt _ h.size) hi]

variable [Fact p.Prime] [CharP E p]

lemma transform_ok (h : Model n b z m g) (hc : Covers g q r n need v)
    (hi : 0 < i) (hin : i < n) (ha : Possible q r need (pt g i)) :
    transforms p n b z v i = true := by
  dsimp only [transforms]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨permit h hc ?_, permit h hc ?_⟩, ?_⟩
  · have hr : pt g (n-i) = 1 / pt g i := by
      have he := h.diff hin 0
      rw [h.period, add_zero, show pt g 0 = 1 by simp [pt]] at he
      exact he
    obtain ⟨S,hS,h0,h1,hn,hxi⟩ := ha
    rw [hr]
    exact ratio_possible hS h0 hn hxi h1 (pow_ne_zero _ h.nonzero)
  · rw [pt, ← mul_assoc, pow_mul]
    exact ha.power
  · by_cases he : (n + atIndex b z i) % 2 = 1
    · exact Or.inl he
    right
    apply permit h hc
    rw [pt, show 2*((n + atIndex b z i)/2) = n + atIndex b z i by omega,
      pow_add, h.half, ← (h.minus i hi hin).1, neg_one_mul, neg_sub]
    exact ha.complement

end PaleyFinite.Edge

/-! Direction certificates. Integer exponent residues recognize lines
through zero, lines through one, and circles through both. -/

namespace PaleyFinite.Edge
open Finset Cyclic PaleyChart

variable {E : Type*} [Field E] {g : E} {q r n b z m i l : ℕ} {S : Finset E}

def lane (q b z t c i : ℕ) : Bool :=
  let j := atIndex b z i
  (if t = 0 then 2*i else j) % (q+1) ==
    (c+(if t < 2 then 0 else 2*i)) % (q+1)

def tags : List ℕ → ℕ
  | [] => 0
  | i::w => (1 <<< i) ||| tags w

lemma tags_mem {w : List ℕ} (h : i ∈ w) : (tags w).testBit i = true := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    rw [tags,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · left; simp [Nat.one_shiftLeft]
    exact Or.inr (ih h)

def Banned (q r b z w : ℕ) : Prop :=
  ∃ (t c : ℕ) (L : List ℕ), L.Nodup ∧ r ≤ L.length ∧ tags L = w ∧ L.all (lane q b z t c) = true

lemma direction (h : Model n b z m g) (hq : 0 < q) (ho : (q-1)*(q+1) = 2*n)
    {a b' c : ℕ} (he : a % (q+1) = (c+b') % (q+1)) :
    (g^a)^q * g^b' = (g^(q-1))^c * g^a * (g^b')^q := by
  have hu : (g^(q-1))^(q+1) = 1 := by rw [← pow_mul,ho,h.unit]
  have hmod (i : ℕ) : (g^(q-1))^i = (g^(q-1))^(i % (q+1)) := by
    conv_lhs => rw [← Nat.mod_add_div i (q+1),pow_add,pow_mul,hu,one_pow,mul_one]
  have hh : (g^(q-1))^a = (g^(q-1))^c * (g^(q-1))^b' := by
    rw [← pow_add,hmod a,he,← hmod]
  have hs (i : ℕ) : (g^i)^q = (g^(q-1))^i * g^i := by
    rw [← pow_mul,← pow_mul,← pow_add,← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel hq,Nat.mul_comm]
  rw [hs,hs b',hh]
  ring

lemma seen [DecidableEq E] (h : Model n b z m g) (hq : 0 < q)
    (ho : (q-1)*(q+1) = 2*n) (σ : E →+* E) (hσ : ∀ t, σ t = t^q)
    {A : Finset ℕ} (ha : ∀ i ∈ A, 0 < i ∧ i < n)
    {t c : ℕ} (he : ∀ i ∈ A, lane q b z t c i = true) :
    Fractional (A.image (pt g)) q := by
  let k := (g^(q-1))^c
  have hk : k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ h.nonzero)
  have ht (i) (hi : i ∈ A) :
      (g^(if t=0 then 2*i else atIndex b z i))^q * g^(if t<2 then 0 else 2*i) =
      k * g^(if t=0 then 2*i else atIndex b z i) * (g^(if t<2 then 0 else 2*i))^q :=
    direction h hq ho (beq_iff_eq.mp (he i hi))
  by_cases h0 : t = 0
  · refine fractional_of_eq (a := k) (b := 0) (c := 0) (d := 1) (by simpa using hk) ?_
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    simpa [h0,pt] using ht i hi
  have hh (i) (hi : i ∈ A) : (g^(atIndex b z i))^q = (pt g i)^q - 1 := by
    rw [← (h.minus i (ha i hi).1 (ha i hi).2).1,← hσ,map_sub,map_one,hσ]
  by_cases h1 : t < 2
  · refine fractional_of_eq (a := k) (b := 1-k) (c := 0) (d := 1) (by simpa using hk) ?_
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hd := ht i hi
    rw [ite_eq_right h0,ite_eq_left h1,hh i hi,← (h.minus i (ha i hi).1 (ha i hi).2).1,
      pow_zero,one_pow] at hd
    linear_combination hd
  refine fractional_of_eq (a := 1) (b := 0) (c := 1-k) (d := k) (by simpa using hk) ?_
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hd := ht i hi
  rw [ite_eq_right h0,ite_eq_right h1,hh i hi,← (h.minus i (ha i hi).1 (ha i hi).2).1] at hd
  change ((pt g i)^q-1)*pt g i = k * (pt g i-1) * (pt g i)^q at hd
  linear_combination hd

lemma Banned.excludes {w : ℕ} (hw : Banned q r b z w)
    (h : Model n b z m g) (hq : 0 < q) (ho : (q-1)*(q+1) = 2*n)
    (hs : Eligible q r S) (hfit : ∀ i, w.testBit i = true → 0 < i ∧ i < n ∧ pt g i ∈ S) :
    False := by
  classical
  obtain ⟨t,c,L,hn,hL,rfl,hl⟩ := hw
  obtain ⟨σ,hσ⟩ := hs.action
  have hf (i) (hi : i ∈ L.toFinset) := hfit i (tags_mem (List.mem_toFinset.mp hi))
  have hh := seen (A := L.toFinset) (t := t) (c := c) h hq ho σ hσ
    (fun i hi => ⟨(hf i hi).1,(hf i hi).2.1⟩)
    (fun i hi => List.all_eq_true.mp hl _ (List.mem_toFinset.mp hi))
  have hc := hs.thin _ (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (hf i hi).2.2) hh
  rw [card_image_of_injOn (h.inj.mono (fun i hi => mem_range.mpr (hf i hi).2.1)),
    List.toFinset_card_of_nodup hn] at hc
  omega

end PaleyFinite.Edge

/-! A color search with exceptional terminal masks. Each terminal needs
an independently checked subline certificate in the downstream application. -/

namespace PaleyFinite.Edge

open Finset Cyclic Search

def marked (W : List ℕ) (a : ℕ) (s : Finset ℕ) : Prop :=
  ∃ w ∈ W, ∀ j, Nat.testBit w j = true → a.testBit j = true ∨ j ∈ s

def split (n d : ℕ) (f : ℕ → ℕ → Bool) (a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => r == 0
  | k+1, p, r =>
    if r = 0 then true else
    let c := leaf r
    let u := p ^^^ c
    f (a ||| c) (u &&& adjacent n d c) && split n d f a k u (r ^^^ c)

def visit (n d : ℕ) (W : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => W.any (fun w => (a &&& w) == w)
  | b+1, a, p => split n d (visit n d W b) a n p (colors n d b p)

variable {s : Finset ℕ} {W : List ℕ} {n d b a p t r i : ℕ}

def Detects (n d b : ℕ) (W : List ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ a p, f a p = true → ∀ s, Joined n d s → Fits s p → b ≤ s.card → marked W a s

lemma pieces {f : ℕ → ℕ → Bool} (hf : Detects n d b W f)
    (hc : split n d f a t p r = true) (hj : Joined n d s)
    (hp : Fits s p) (hb : b < s.card) (hi : i ∈ s) (hr : r.testBit i = true) :
    marked W a s := by
  induction t generalizing p r with
  | zero =>
    have : r = 0 := by simpa [split] using hc
    simp [this] at hr
  | succ t ih =>
    have hn : r ≠ 0 := by rintro rfl; simp at hr
    obtain ⟨l,hl,_⟩ := leaf_spec hn
    simp only [split,hn,↓reduceIte,hl,Bool.and_eq_true] at hc
    change f (a ||| (1 <<< l)) (flip p l &&& neighbors n d l) = true ∧
      split n d f a t (flip p l) (flip r l) = true at hc
    by_cases hx : l ∈ s
    · have hfit : Fits (s.erase l) (flip p l &&& neighbors n d l) := by
        intro j hje
        obtain ⟨hne,hjs⟩ := mem_erase.mp hje
        rw [Nat.testBit_and,other hne.symm,hp j hjs,hj _ hx _ hjs hne.symm]
        rfl
      obtain ⟨w,hw,h⟩ := hf _ _ hc.1 (s.erase l)
        (fun a ha c he => hj a (mem_of_mem_erase ha) c (mem_of_mem_erase he)) hfit
        (by rw [card_erase_of_mem hx]; omega)
      refine ⟨w,hw,fun j he => ?_⟩
      rcases h j he with hh|hh
      · by_cases hl : l=j
        · exact Or.inr (hl ▸ hx)
        exact Or.inl (by simpa [Nat.testBit_or,Nat.one_shiftLeft,hl] using hh)
      · exact Or.inr (mem_of_mem_erase hh)
    have hdiff (j : ℕ) (hj' : j ∈ s) : l ≠ j := fun e => hx (e.symm ▸ hj')
    apply ih hc.2
    · intro j hjs
      rw [other (hdiff _ hjs),hp _ hjs]
    · rwa [other (hdiff _ hi)]

theorem found (n d : ℕ) (W : List ℕ) (b : ℕ) : Detects n d b W (visit n d W b) := by
  induction b with
  | zero =>
    intro a p hc s _ _ _
    obtain ⟨w,hw,he⟩ := List.any_eq_true.mp (show W.any (fun w => (a &&& w) == w) = true from hc)
    have h := beq_iff_eq.mp he
    refine ⟨w,hw,fun j hj => Or.inl ?_⟩
    have hh := congrArg (fun u => Nat.testBit u j) h
    simpa [Nat.testBit_and,hj] using hh
  | succ b ih =>
    intro a p hc s hj hp hb
    obtain ⟨i,hi,hr⟩ := survives hj hp (show b < s.card from hb)
    exact pieces ih hc hj hp hb hi hr

end PaleyFinite.Edge

namespace PaleyFinite.Edge.Q49
open PaleyFinite.Case49 Search

def w0 : List ℕ := [0x200040000000000000000c00000000080000000000000000000000000000000000000000000000008000088000200000000000000000000000000102400000000000000100000000000000000000000000000000000000000000000000010000000800000000000400002000000000000000000, 0x400000200000100000000000040000000000010000000000000000000000000000000800000400000000000000000080000000000020000000000008000004000000000001000000000000400000200000000000080000000000020000000000000000004000000000000000, 0x2000000000000800000400000000000100000000000040000000000000000008000004000000000000000000000000000000200000000000080000000000020000010000008000000000000000000000000800000400000200000000000080000000000020000000000000000000000000000000, 0x902000000000000000000000000001000044000040000000000000000000000000000000000000000000000004000000000c000000000000000080010000000000000000000001000082000000200000008000000000000000000000000000000000000]

lemma pin0_0 : Banned 49 17 12 logs 0x200040000000000000000c00000000080000000000000000000000000000000000000000000000008000088000200000000000000000000000000102400000000000000100000000000000000000000000000000000000000000000000010000000800000000000400002000000000000000000 :=
  ⟨2, 18, [73, 94, 143, 172, 380, 442, 445, 452, 561, 579, 583, 603, 799, 838, 839, 906, 921], by decide +kernel⟩

lemma pin0_1 : Banned 49 17 12 logs 0x400000200000100000000000040000000000010000000000000000000000000000000800000400000000000000000080000000000020000000000008000004000000000001000000000000400000200000000000080000000000020000000000000000004000000000000000 :=
  ⟨0, 24, [62, 137, 187, 237, 262, 312, 362, 387, 437, 487, 562, 587, 712, 762, 812, 837, 862], by decide +kernel⟩

lemma pin0_2 : Banned 49 17 12 logs 0x2000000000000800000400000000000100000000000040000000000000000008000004000000000000000000000000000000200000000000080000000000020000010000008000000000000000000000000800000400000200000000000080000000000020000000000000000000000000000000 :=
  ⟨0, 0, [125, 175, 225, 250, 275, 375, 400, 425, 475, 525, 650, 675, 750, 800, 850, 875, 925], by decide +kernel⟩

lemma pin0_3 : Banned 49 17 12 logs 0x902000000000000000000000000001000044000040000000000000000000000000000000000000000000000004000000000c000000000000000080010000000000000000000001000082000000200000008000000000000000000000000000000000000 :=
  ⟨1, 42, [147, 177, 205, 211, 228, 316, 331, 398, 399, 438, 634, 654, 658, 676, 785, 792, 795], by decide +kernel⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check0 : visit 1200 (doubled 1200 m0) w0 22 0 (candidates 1200 m0 37) = true := by decide +kernel

end PaleyFinite.Edge.Q49

/-! Eliminate one normalized orbit at a time. The witness masks are
verified for each concrete input index. -/

namespace PaleyFinite.Edge
open Finset Cyclic Search

variable {E : Type*} [Field E] [Fintype E] {g : E}
  {p q n b z m need r i v w k order : ℕ}

theorem reduce_indices (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hcov : Covers g q r n need v) (hi : 0 < i) (hin : i < n)
    (hpos : Possible q r need (pt g i)) :
    ∃ S : Finset E, ∃ A : Finset ℕ, Eligible q r S ∧
      (∀ j ∈ A, 0 < j ∧ j < n ∧ pt g j ∈ S) ∧
      Joined n (doubled n v) A ∧ Fits A (candidates n v i) ∧ need ≤ A.card := by
  obtain ⟨S,A,hs,h0,h1,hsize,hxi,hcard,ha⟩ := indices h hc hi hin hpos
  have hpos' (j) (hj : j ∈ A) : 0 < j := by
    by_contra! hz
    exact (ha j hj).2.2.1 (by simp [pt,Nat.eq_zero_of_le_zero hz])
  refine ⟨S,A,hs,fun j hj => ⟨hpos' j hj,(ha j hj).1,(ha j hj).2.2.2⟩,?_,?_,hcard⟩
  · intro j hj l hl hjl
    exact linked h hcov hs h0 hsize (ha j hj).1 (ha l hl).1 hjl
      (ha j hj).2.2.2 (ha l hl).2.2.2
  · intro j hj
    obtain ⟨hjn,hneq,hn1,hjs⟩ := ha j hj
    rw [candidates,Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hcov j (hpos' j hj) hjn ⟨S,hs,h0,h1,hsize,hjs⟩,
      linked h hcov hs h0 hsize hin hjn (fun e => hneq (congrArg (pt g) e.symm)) hxi hjs⟩

theorem removed (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hcov : Covers g q r n need v) (hi : 0 < i) (hin : i < n)
    (hpos : Possible q r need (pt g i)) (he : test n need v i = true) : False := by
  obtain ⟨_,A,_,_,hj,hp,hc'⟩ := reduce_indices h hc hcov hi hin hpos
  exact sound n (doubled n v) need _ he A hj hp hc'

variable [Fact p.Prime] [CharP E p]

theorem holds (h : Model n b z m g) (hcard : Fintype.card E = 2*n+1)
    (hc : Covers g q r n need v) (he : exhaust p q n b z need order k v = true) :
    ∀ i, 0 < i → i < n → Possible q r need (pt g i) → i*q % n = i := by
  induction k generalizing v with
  | zero =>
    intro i hi hin ha
    have hf := allFrom_spec he i hin
    simpa [hc i hi hin ha] using hf
  | succ k ih =>
    rw [exhaust] at he
    obtain ⟨hfirst,hnext⟩ := Bool.and_eq_true_iff.mp he
    apply ih _ hnext
    intro i hi hin ha
    by_cases hei : atIndex b order k = i
    · rw [hei, transform_ok h hc hi hin ha] at hfirst
      exact (removed h hcard hc hi hin ha hfirst).elim
    · rw [other hei]
      exact hc i hi hin ha

theorem shrink_valid (h : Model n b z m g) (hc : Covers g q r n need v)
    (he : shrink p n b z order w k v = true) : Covers g q r n need w := by
  induction k generalizing v with
  | zero =>
    have hv : v = w := eq_of_beq he
    rwa [← hv]
  | succ k ih =>
    obtain ⟨hfirst,hrest⟩ := Bool.and_eq_true_iff.mp he
    apply ih _ hrest
    intro i hi hin hpos
    by_cases h' : atIndex b order k = i
    · change (!transforms p n b z v (atIndex b order k)) = true at hfirst
      rw [h',transform_ok h hc hi hin hpos] at hfirst
      contradiction
    · rw [other h']
      exact hc i hi hin hpos

theorem advance (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hq : 0 < q) (ho : (q-1)*(q+1) = 2*n) (hcov : Covers g q r n need v)
    {W : List ℕ} (hs : visit n (doubled n v) W need 0 (candidates n v i) = true)
    (hb : ∀ u ∈ W, Banned q r b z u)
    (he : shrink p n b z order w k (flip v i) = true) : Covers g q r n need w := by
  apply shrink_valid h _ he
  intro j hj hjn hpos
  by_cases h' : i = j
  · subst j
    obtain ⟨S,A,hS,ha,hj',hp,hcard⟩ := reduce_indices h hc hcov hj hjn hpos
    obtain ⟨u,hu,hm⟩ := found n _ W need _ _ hs A hj' hp hcard
    exact ((hb u hu).excludes h hq ho hS fun t ht => ha _ (by simpa using hm t ht)).elim
  rw [other h']
  exact hcov j hj hjn hpos

def Excluded (E : Type*) [Field E] (q r need : ℕ) : Prop :=
  ∀ S : Finset E, Eligible q r S → need+3 ≤ S.card → False

theorem complete (hq : 0 < q) (hg : Model n b z m g) (hr : r ≤ need+3)
    (hcard : Fintype.card E = 2*n+1) (hcov : Covers g q r n need v)
    {count : ℕ} (he : exhaust p q n b z need order count v = true) :
    Excluded E q r need := by
  intro S hS hsize
  obtain ⟨v,hv,u,hu,hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨T,hs,h0,h1,hc',_⟩ := rebase hS hu hv hne
  have hc := hsize.trans_eq hc'
  have hh : PaleyChart.Fractional T q := by
    refine fractional_of_eq (a:=1) (b:=0) (c:=0) (d:=1) (by simp) ?_
    intro x hx
    simp only [zero_mul,zero_add,mul_one,one_mul,add_zero]
    by_cases hz : x = 0
    · simp [hz,zero_pow hq.ne']
    by_cases hx1 : x = 1
    · simp [hx1]
    obtain ⟨i, hi, rfl⟩ := hg.lift hcard hz (by simpa using hs.square _ hx _ h0 hz)
    have hpos : 0 < i := by
      by_contra! hle
      exact hx1 (by simp [pt,Nat.eq_zero_of_le_zero hle])
    have ht' := holds hg hcard hcov he i hpos hi ⟨T,hs,h0,h1,hc,hx⟩
    calc
      _ = pt g (i*q) := by rw [pt, pt, ← pow_mul, mul_assoc]
      _ = _ := by rw [← hg.period (i*q), ht']
  exact (hs.thin T (Subset.refl _) hh).not_ge (hr.trans hc)

end PaleyFinite.Edge

namespace PaleyFinite.Edge.Q25
open PaleyFinite.Case25 Search

def w0 : List ℕ := [0x1000000400200100000000000000000004002000000800400000000000000000010008000000, 0x202000000000000000000000800800000082000004080000001000000000000200000000, 0x20000000000004000000081000002080000008008000000000000000000002020000000000, 0x800400000000000000000010008000002001000000000000000000040020010000004000000]

lemma pin0_0 : Banned 25 10 10 logs 0x1000000400200100000000000000000004002000000800400000000000000000010008000000 :=
  ⟨0, 2, [27, 40, 118, 131, 157, 170, 248, 261, 274, 300], by decide +kernel⟩

lemma pin0_1 : Banned 25 10 10 logs 0x202000000000000000000000800800000082000004080000001000000000000200000000 :=
  ⟨2, 20, [33, 84, 115, 122, 145, 151, 179, 191, 277, 285], by decide +kernel⟩

lemma pin0_2 : Banned 25 10 10 logs 0x20000000000004000000081000002080000008008000000000000000000002020000000000 :=
  ⟨1, 22, [41, 49, 135, 147, 175, 181, 204, 211, 242, 293], by decide +kernel⟩

lemma pin0_3 : Banned 25 10 10 logs 0x800400000000000000000010008000002001000000000000000000040020010000004000000 :=
  ⟨0, 0, [26, 52, 65, 78, 156, 169, 195, 208, 286, 299], by decide +kernel⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check0 : visit 312 (doubled 312 mask) w0 10 0 (candidates 312 mask 14) = true := by decide +kernel

def m1 : ℕ := 0x7182076f3843099981454a641730c847e966e7cecd2fc42619d04ca5450333218439edc0831c0

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem peel0 : shrink 5 312 10 logs 0xbe09846074651e843244a70c4c11dcc51cc1734cf23d5074491b4852a m1 23 (flip mask 14) = true :=
  by decide +kernel

def rest : ℕ := 0x2040320281c08e28896078060887e2a8ba30876158e23e1104591a4c13206cf41104c2301c01c232b03321caf224392c4ec3ec3d3fd054551c47531178ce1a8921bc932689e254a317c1308445294a61e4bf324d9368f345d25030fc0f0522c862218d60b8e64292c1506b3306c33429164852ccdf3910f090842749b07c8325ca12d0b545119

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem last : exhaust 5 25 312 10 logs 10 rest 108 m1 = true :=
  by decide +kernel

theorem excludes {E : Type*} [Field E] [Fintype E] [CharP E 5]
    (hc : Fintype.card E = 25^2) : Excluded E 25 10 10 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := Cyclic.exists_model (by decide) (by decide) hc table
  have h0 : Covers g 25 10 312 10 mask := initial hg hc
  have h1 := advance hg hc (by decide) (by decide) h0 check0 (by
    intro u hu
    simp only [w0,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact pin0_0
    · exact pin0_1
    · exact pin0_2
    · exact pin0_3
  ) peel0
  exact complete (by decide) hg (by decide) hc h1 last

end PaleyFinite.Edge.Q25

namespace PaleyFinite.Edge.Q27
open PaleyFinite.Case27 Search

def w0 : List ℕ := [0x200000000000000200000080000800000000010000000001000000000002000010000000810000, 0x10004000000400100000000000001000400100000000000001000400000040000, 0x400100000000000001000400100000000000001000400000040010000000000000100000000000000, 0x200000010000080000000000100000000010000000000200002000000800000000000000800000000000040]

lemma pin0_0 : Banned 27 10 10 logs 0x200000000000000200000080000800000000010000000001000000000002000010000000810000 :=
  ⟨1, 10, [16, 23, 52, 73, 120, 160, 203, 223, 249, 309], by decide +kernel⟩

lemma pin0_1 : Banned 27 10 10 logs 0x10004000000400100000000000001000400100000000000001000400000040000 :=
  ⟨0, 8, [18, 46, 60, 116, 130, 144, 200, 214, 242, 256], by decide +kernel⟩

lemma pin0_2 : Banned 27 10 10 logs 0x400100000000000001000400100000000000001000400000040010000000000000100000000000000 :=
  ⟨0, 0, [56, 112, 126, 154, 168, 224, 238, 252, 308, 322], by decide +kernel⟩

lemma pin0_3 : Banned 27 10 10 logs 0x200000010000080000000000100000000010000000000200002000000800000000000000800000000000040 :=
  ⟨2, 2, [6, 59, 119, 145, 165, 208, 248, 295, 316, 345], by decide +kernel⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check0 : visit 364 (doubled 364 mask) w0 12 0 (candidates 364 mask 4) = true := by decide +kernel

def m1 : ℕ := 0x46055ad000675d321ea41480c1619245c0f9865bd3039538197b4c33e0744930d0602504af09975cc0016b540c4

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem peel0 : shrink 3 364 10 logs 0xd7254ab0e413304c7294280dce920c783d0f914c671cc24031001b10515c1d455194cd355114853d5958168 m1 35 (flip mask 4) = true :=
  by decide +kernel

def rest : ℕ := 0x11c74244a033044240300402f0ec89234a72c4bb124c536cdc184df16497354e33e10b44d23495284c53c4f55c064bd0fc1501caf048060087a288361dca13288b32c4b3349f0d4e13c8f53ec714852d4d93754d57569655996a05c810ac4533c9d1a09c0d0d03ad011ad0449d38505550501a20082290b02d03c138b82f0c83a8ec47930549580b9021586a228960c8d6389164e93e

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem last : exhaust 3 27 364 10 logs 12 rest 120 m1 = true :=
  by decide +kernel

theorem excludes {E : Type*} [Field E] [Fintype E] [CharP E 3]
    (hc : Fintype.card E = 27^2) : Excluded E 27 10 12 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := Cyclic.exists_model (by decide) (by decide) hc table
  have h0 : Covers g 27 10 364 12 mask := initial hg hc
  have h1 := advance hg hc (by decide) (by decide) h0 check0 (by
    intro u hu
    simp only [w0,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact pin0_0
    · exact pin0_1
    · exact pin0_2
    · exact pin0_3
  ) peel0
  exact complete (by decide) hg (by decide) hc h1 last

end PaleyFinite.Edge.Q27

namespace PaleyFinite.Edge.Q49
open PaleyFinite.Case49 Search

def w1 : List ℕ := []

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check1 : visit 1200 (doubled 1200 m1) w1 22 0 (candidates 1200 m1 22) = true := by decide +kernel

def w2 : List ℕ := []

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check2 : visit 1200 (doubled 1200 m2) w2 22 0 (candidates 1200 m2 138) = true := by decide +kernel

def w3 : List ℕ := []

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check3 : visit 1200 (doubled 1200 m3) w3 22 0 (candidates 1200 m3 216) = true := by decide +kernel

def w4 : List ℕ := [0x400000200000100000000000000000000000010000008000000000000000001000000000000000000200000100000000000000000000000010000008000004000002000001000000800000000000200000000000080000000000000000000000000000000000002000000000000000000, 0x400000200000100000080000000000000000000000008000004000000000000000000800000000000000000100000080000000000000000000000008000004000002000001000000800000400000000000100000000000040000000000000000000000000000000000000]

lemma pin4_0 : Banned 49 17 12 logs 0x400000200000100000000000000000000000010000008000000000000000001000000000000000000200000100000000000000000000000010000008000004000002000001000000800000000000200000000000080000000000000000000000000000000000002000000000000000000 :=
  ⟨0, 46, [73, 223, 273, 323, 348, 373, 398, 423, 448, 548, 573, 648, 723, 748, 848, 873, 898], by decide +kernel⟩

lemma pin4_1 : Banned 49 17 12 logs 0x400000200000100000080000000000000000000000008000004000000000000000000800000000000000000100000080000000000000000000000008000004000002000001000000800000400000000000100000000000040000000000000000000000000000000000000 :=
  ⟨0, 0, [150, 200, 250, 275, 300, 325, 350, 375, 475, 500, 575, 650, 675, 775, 800, 825, 850], by decide +kernel⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check4 : visit 1200 (doubled 1200 m4) w4 22 0 (candidates 1200 m4 23) = true := by decide +kernel

def w5 : List ℕ := []

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check5 : visit 1200 (doubled 1200 m5) w5 22 0 (candidates 1200 m5 127) = true := by decide +kernel

def w6 : List ℕ := []

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check6 : visit 1200 (doubled 1200 m6) w6 22 0 (candidates 1200 m6 261) = true := by decide +kernel

def w7 : List ℕ := []

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem check7 : visit 1200 (doubled 1200 m7) w7 22 0 (candidates 1200 m7 109) = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem last : exhaust 7 49 1200 12 logs 22 rest 372 m8 = true :=
  by decide +kernel

theorem excludes {E : Type*} [Field E] [Fintype E] [CharP E 7]
    (hc : Fintype.card E = 49^2) : Excluded E 49 17 22 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := Cyclic.exists_model (by decide) (by decide) hc table
  have h0 : Covers g 49 17 1200 22 m0 := initial hg hc
  have h1 := advance hg hc (by decide) (by decide) h0 check0 (by
    intro u hu
    simp only [w0,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact pin0_0
    · exact pin0_1
    · exact pin0_2
    · exact pin0_3
  ) peel0
  have h2 := advance hg hc (by decide) (by decide) h1 check1 (by
    simp [w1]
  ) peel1
  have h3 := advance hg hc (by decide) (by decide) h2 check2 (by
    simp [w2]
  ) peel2
  have h4 := advance hg hc (by decide) (by decide) h3 check3 (by
    simp [w3]
  ) peel3
  have h5 := advance hg hc (by decide) (by decide) h4 check4 (by
    intro u hu
    simp only [w4,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact pin4_0
    · exact pin4_1
  ) peel4
  have h6 := advance hg hc (by decide) (by decide) h5 check5 (by
    simp [w5]
  ) peel5
  have h7 := advance hg hc (by decide) (by decide) h6 check6 (by
    simp [w6]
  ) peel6
  have h8 := advance hg hc (by decide) (by decide) h7 check7 (by
    simp [w7]
  ) peel7
  exact complete (by decide) hg (by decide) hc h8 last

end PaleyFinite.Edge.Q49

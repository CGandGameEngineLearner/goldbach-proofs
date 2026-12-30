import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion

/- W6-G10c. Finite-tag adaptation of G9i by dimweaker, sub_4605921a4ec562752e064e2e9965390e.
Uses G5 by sesame7 via G9i. Generalize the palette index with a budget of 2k bits. -/
/- GVPaletteDefs.lean -/
section
namespace SCG10cV.High

abbrev len (k : ℕ) := 128*k + 2*k
abbrev big (k : ℕ) := 2*len k + 2*k
abbrev Key (k n : ℕ) := {J : Finset (Fin n) // J.card ≤ k}
abbrev Col (I : Type) (k n : ℕ) := I × Key k n
abbrev Trace (I : Type) (k n : ℕ) := Col I k n → Fin n → Bool
abbrev Event (I : Type) (k : ℕ) := Trace I k (big k) × Col I k (len k) × Key k (big k)

end SCG10cV.High
end

/- GVHighTrace.lean -/
section
namespace SCG10cV.High

variable {I : Type} [Fintype I] [Inhabited I]

open Finset
variable {k n m : ℕ} {P : Type} [LinearOrder P]

/-- Restrict an ordered table to a smaller set of positions. -/
def pull (q : Trace I k n) (f : Fin m ↪o Fin n) : Trace I k m :=
  fun c i => q (c.1, ⟨c.2.val.image f, card_image_le.trans c.2.property⟩) (f i)

/-- A message sees the responses of the indexed tables on every small submessage. -/
def view (D : I → Finset P → P → Bool) (e : Fin n ↪o P) : Trace I k n :=
  fun c i => D c.1 (c.2.val.image e) (e i)

omit [Fintype I] [Inhabited I] in
lemma view_comp (D : I → Finset P → P → Bool)
    (e : Fin n ↪o P) (f : Fin m ↪o Fin n) :
    pull (k := k) (view D e) f = view D (f.trans e) := by
  funext c i
  change D c.1 ((c.2.val.image f).image e) (e (f i)) =
    D c.1 (c.2.val.image (e ∘ f)) (e (f i))
  rw [image_image]

noncomputable def options (x : Event I k) : Finset (Trace I k (len k)) := by
  classical
  exact univ.filter fun a => ∃ f : Fin (len k) ↪o Fin (big k),
    x.2.1.2.val.image f = x.2.2.val ∧ pull x.1 f = a

omit [Inhabited I] in
lemma mem_options (x : Event I k) (a : Trace I k (len k)) :
    a ∈ options x ↔ ∃ f : Fin (len k) ↪o Fin (big k),
      x.2.1.2.val.image f = x.2.2.val ∧ pull x.1 f = a := by
  classical
  simp [options]

def readKey (D : I → Finset P → P → Bool)
    (c : Trace I k (len k) → Col I k (len k)) (f : Fin (len k) ↪o P) : I × Finset P :=
  let a := c (view D f)
  (a.1, a.2.val.image f)

def pick (D : I → Finset P → P → Bool)
    (c : Trace I k (len k) → Col I k (len k)) (U : Finset P) : I × Finset P :=
  if hu : U.card = len k then readKey D c (U.orderEmbOfFin hu) else (default, ∅)

omit [Fintype I] in
lemma pick_eq (D : I → Finset P → P → Bool)
    (c : Trace I k (len k) → Col I k (len k)) (f : Fin (len k) ↪o P) :
    pick D c (univ.image f) = readKey D c f := by
  have h : (univ.image f).card = len k := by
    rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
  simp only [pick, h, ↓reduceDIte]
  have hf : f = (univ.image f).orderEmbOfFin h := by
    have hz := orderEmbOfFin_unique h (f := f)
      (fun i => mem_image_of_mem _ (mem_univ i)) f.strictMono
    ext i
    exact congrFun hz i
  exact congrArg _ hf.symm

end SCG10cV.High
end

/- GVPaletteCard.lean -/
section
namespace SCG10cV.High

variable {I : Type} [Fintype I]

private theorem colBound {k n : ℕ} (hiCard : Fintype.card I ≤ 2^(2*k)) (hn : n ≤ 300*k) :
    Fintype.card (Col I k n) ≤ 2^(22*k) := by
  unfold Col
  rw [Fintype.card_prod]
  calc
    _ ≤ 2^(2*k) * 2^(20*k) := Nat.mul_le_mul hiCard (GV.Palette.sparse hn)
    _ = _ := by rw [← pow_add, show 2*k+20*k = 22*k by omega]

theorem col_card {k : ℕ} (hiCard : Fintype.card I ≤ 2^(2*k)) :
    Fintype.card (Col I k (len k)) ≤ 2^(22*k) :=
  colBound hiCard (by unfold len; omega)

open scoped Classical in
theorem event_card {k : ℕ} (hk : 1 ≤ k) (hiCard : Fintype.card I ≤ 2^(2*k)) :
    Fintype.card (Event I k) ≤ 2^(2^(48*k)) := by
  have hn : big k ≤ 300*k := by unfold big len; omega
  have hsmall : 300*k ≤ 2^(10*k) := calc
    _ ≤ 2^9 * 2^k := Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n := k)).le
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmain : big k * Fintype.card (Col I k (big k)) ≤ 2^(32*k) := calc
    _ ≤ 2^(10*k) * 2^(22*k) := Nat.mul_le_mul (hn.trans hsmall) (colBound hiCard hn)
    _ = _ := by rw [← pow_add, show 10*k + 22*k = 32*k by omega]
  have htail : 22*k + 20*k ≤ 2^(32*k) :=
    le_trans (by omega : 22*k + 20*k ≤ 300*k) (hsmall.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold Event Trace
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  calc
    _ ≤ 2^(2^(32*k)) * (2^(22*k) * 2^(20*k)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hmain)
        (Nat.mul_le_mul (col_card hiCard) (GV.Palette.sparse hn))
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ 2^(32*k) + 2^(32*k) := Nat.add_le_add_left htail _
        _ = 2^(32*k+1) := by rw [pow_succ, Nat.mul_two]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end SCG10cV.High
end

/- GVHighHit.lean -/
section
namespace SCG10cV.High

variable {I : Type} [Fintype I] [Inhabited I]

open Finset
variable {k : ℕ}

/-- One choice of colors meets all large sets of candidate local views. -/
theorem palette (hk : 1 ≤ k) (hiCard : Fintype.card I ≤ 2^(2*k)) :
    ∃ c : Trace I k (len k) → Col I k (len k), ∀ x : Event I k,
      2^(128*k) ≤ (options x).card → ∃ a ∈ options x, c a = x.2.1 := by
  classical
  let : Nonempty (Col I k (len k)) := ⟨default, ⟨∅, by simp⟩⟩
  let E := univ.filter fun x : Event I k => 2^(128*k) ≤ (options x).card
  have hE : E.card ≤ 2^(2^(48*k)) := (card_le_univ E).trans (event_card hk hiCard)
  obtain ⟨c,hc⟩ := GV.Palette.color E options (fun x _ => x.2.1)
    hk (col_card hiCard) hE (fun _ hx => (mem_filter.mp hx).2)
  exact ⟨c,fun x hx => hc x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

omit [Inhabited I] in
/-- A rapidly varying row supplies one independent choice at every retained pair. -/
theorem many_views (q : Trace I k (big k)) (T : Key k (big k)) (i : I)
    (r : Col I k (big k)) (h : GV.Pairs.Many univ (q r) (len k)) :
    ∃ J : Key k (len k), 2^(128*k) ≤ (options (k := k) (q, (i,J), T)).card := by
  classical
  obtain ⟨f,J,L,hf,hi⟩ := GV.Pairs.extract (m := 128*k) (k := k)
    (subset_univ T.val) (subset_univ r.2.val) T.property r.2.property h
  let v₀ : Fin (128*k) → Bool := fun _ => false
  have hJ : J.card ≤ k := by
    rw [← card_image_of_injective _ (f v₀).injective, (hf v₀).2.1]
    exact T.property
  have hL : L.card ≤ k := by
    rw [← card_image_of_injective _ (f v₀).injective, (hf v₀).2.2]
    exact r.2.property
  let x : Event I k := (q,(i,⟨J,hJ⟩),T)
  let g : (Fin (128*k) → Bool) → Trace I k (len k) := fun v => pull q (f v)
  have hm (v) : g v ∈ options x :=
    (mem_options x _).mpr ⟨f v, (hf v).2.1, rfl⟩
  have hl (v) (p) : g v (r.1,⟨L,hL⟩) p = q r (f v p) := by
    have he : (⟨L.image (f v), card_image_le.trans hL⟩ : Key k (big k)) = r.2 :=
      Subtype.ext (hf v).2.2
    exact congrArg (fun a : Key k (big k) => q (r.1, a) (f v p)) he
  have hg : Function.Injective g := by
    intro v w he
    apply hi v w
    intro p
    rw [← hl, ← hl, he]
  have hc := card_le_card_of_injOn (s := univ) (t := options x) g
    (fun v _ => hm v) hg.injOn
  refine ⟨⟨J,hJ⟩, ?_⟩
  simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hc

end SCG10cV.High
end

/- GVHighSelect.lean -/
section
namespace SCG10cV.High

variable {I : Type} [Fintype I] [Inhabited I]

open Finset

/-- A single table for all samples with a row displaying many separated changes. -/
theorem select {P : Type} [LinearOrder P] {k : ℕ} (hk : 1 ≤ k) (hiCard : Fintype.card I ≤ 2^(2*k))
    (D : I → Finset P → P → Bool) :
    ∃ s : Finset P → I × Finset P,
      ∀ (S T R : Finset P) (i j : I), big k ≤ S.card →
        T ⊆ S → R ⊆ S → T.card ≤ k → R.card ≤ k →
        GV.Pairs.Many S (D j R) (len k) →
          ∃ U ⊆ S, U.card = len k ∧ T ⊆ U ∧ s U = (i,T) := by
  classical
  obtain ⟨c,hc⟩ := palette hk hiCard
  refine ⟨pick D c, ?_⟩
  intro S T R i j hs ht hr ht' hr' hm
  obtain ⟨e,he,B,A,hB,hA,hq⟩ := GV.Pairs.reduce ht hr ht' hr' hm hs
  have hb : B.card ≤ k := by
    rw [← card_image_of_injective _ e.injective,hB]
    exact ht'
  have ha : A.card ≤ k := by
    rw [← card_image_of_injective _ e.injective,hA]
    exact hr'
  let q : Trace I k (big k) := view D e
  let r : Col I k (big k) := (j,⟨A,ha⟩)
  have hqr : GV.Pairs.Many univ (q r) (len k) := by
    change GV.Pairs.Many univ (fun z => D j (A.image e) (e z)) (len k)
    rw [hA]
    exact hq
  obtain ⟨J,hJ⟩ := many_views q ⟨B,hb⟩ i r hqr
  obtain ⟨a,hmem,hcolor⟩ := hc (q,(i,J),⟨B,hb⟩) hJ
  obtain ⟨f,hf,hpull⟩ := (mem_options _ _).mp hmem
  change J.val.image f = B at hf
  change pull (view D e) f = a at hpull
  change c a = (i,J) at hcolor
  let g := f.trans e
  refine ⟨univ.image g, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact he (mem_image_of_mem e (mem_univ (f p)))
  · rw [card_image_of_injective _ g.injective, card_univ, Fintype.card_fin]
  · rw [← hB, ← hf, image_image]
    exact image_mono g (subset_univ J.val)
  · have hv : c (view D g) = (i,J) := by
      rw [view_comp] at hpull
      exact (congrArg c hpull).trans hcolor
    rw [pick_eq,readKey,hv]
    change (i,J.val.image (e ∘ f)) = (i,T)
    rw [← image_image,hf,hB]

end SCG10cV.High
end

namespace SCG10cVProof
open Finset
variable {X I : Type}

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Learner (X : Type) := Sample X → X → Bool
def Fits (f : X → Bool) (S : Sample X) : Prop := ∀ p ∈ S, f p.1 = p.2
def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop := ∃ f ∈ H, Fits f S
def Proper (H : Set (X → Bool)) (L : Learner X) : Prop :=
  ∀ S, Realizable H S → L S ∈ H ∧ Fits (L S) S
end SCG10cVProof

namespace SCG10cVProof
open Finset GV
variable {X I J : Type}

def correct (f : X → Bool) (p : X × Bool) := decide (f p.1 = p.2)
def predRow (D : I → Learner X) (x : I × Sample X) := D x.1 x.2

/-- The row being sent must be correct only on its own encoding region P. -/
def Readable [LinearOrder (X × Bool)] (D : I → Learner X) (k : ℕ)
    (K : Sample X) (x : I × Sample X) : Prop :=
  ∃ P ⊆ K, ∃ j : I, ∃ R ⊆ P, R.card ≤ k ∧ SCG10cV.High.big k ≤ P.card ∧
    x.2 ⊆ P ∧ x.2.card ≤ k ∧ Fits (predRow D x) P ∧
    Pairs.Many P (correct (D j R)) (SCG10cV.High.len k)

theorem readRows [Fintype I] [Nonempty I] [LinearOrder (X × Bool)]
    {k : ℕ} (hk : 1 ≤ k) (hq : Fintype.card I ≤ 2^(2*k))
    (H : Set (X → Bool)) (D : I → Learner X) :
    ∃ L : Learner X, Proper H L ∧
      ∀ K x, predRow D x ∈ H → Readable D k K x →
        ∃ U ⊆ K, L U = predRow D x := by
  classical
  let : Inhabited I := Classical.inhabited_of_nonempty'
  obtain ⟨s,hs⟩ := SCG10cV.High.select hk hq (fun i T => correct (D i T))
  let F (U : Sample X) := predRow D (s U)
  let L : Learner X := fun U =>
    if F U ∈ H ∧ Fits (F U) U then F U
    else if hr : Realizable H U then Classical.choose hr else F U
  refine ⟨L,?_,?_⟩
  · intro U hu
    by_cases hf : F U ∈ H ∧ Fits (F U) U
    · simpa only [L,ite_eq_left hf] using hf
    · simpa only [L,ite_eq_right hf,dite_eq_left hu] using Classical.choose_spec hu
  · rintro K x hx ⟨P,hP,j,R,hr,hc,hb,ht,hk',hfit,hm⟩
    obtain ⟨U,hu,_,_,he⟩ := hs P x.2 R x.1 j hb ht hr hk' hc hm
    have eq : F U = predRow D x := by dsimp [F]; rw [he]
    have good : F U ∈ H ∧ Fits (F U) U := by
      rw [eq]
      exact ⟨hx, fun p hp => hfit p (hu hp)⟩
    exact ⟨U,hu.trans hP,by unfold L; rw [ite_eq_left good,eq]⟩

/-- Push a positive amount of surviving weight through an arbitrary many-to-one
    message map. The allowed mass of errors is relative to the remaining mass. -/
theorem pushVote (L : Learner X) (S K : Sample X) (hK : K ⊆ S)
    (F : Finset J) (w : J → ℝ) (v : J → X → Bool)
    (hn : ∀ x ∈ F, 0 ≤ w x) (ht : 0 < ∑ x ∈ F, w x)
    (hb : ∀ p ∈ S, (∑ x ∈ F, if v x p.1 = p.2 then 0 else w x) ≤
      (∑ x ∈ F, w x)/4)
    (he : ∀ x ∈ F, ∃ U ⊆ K, L U = v x) :
    GV.Votes (fun U => correct (L U)) S K.card := by
  classical
  have hex (x : J) : ∃ U : Sample X, x ∈ F → U ⊆ K ∧ L U = v x := by
    by_cases h : x ∈ F
    · obtain ⟨U,hU,hv⟩ := he x h
      exact ⟨U, fun _ => ⟨hU,hv⟩⟩
    exact ⟨∅, fun h' => (h h').elim⟩
  choose u hu using hex
  have hm : ∀ x ∈ F, u x ∈ K.powerset := fun x hx => mem_powerset.mpr (hu x hx).1
  let a (U : Sample X) := ∑ x ∈ F.filter (fun x => u x = U), w x
  let z := ∑ x ∈ F, w x
  refine ⟨K,hK,le_rfl,fun U => a U / z,?_,?_,?_⟩
  · intro U _
    exact div_nonneg (sum_nonneg fun x hx => hn x (mem_filter.mp hx).1) ht.le
  · rw [← sum_div, show (∑ U ∈ K.powerset, a U) = z from sum_fiberwise_of_maps_to hm w]
    exact div_self ht.ne'
  · intro p hp
    have ha : (∑ U ∈ K.powerset, if correct (L U) p = true then a U / z else 0) =
        (∑ x ∈ F, if v x p.1 = p.2 then w x else 0) / z := by
      rw [← sum_fiberwise_of_maps_to hm (fun x => if v x p.1 = p.2 then w x else 0),sum_div]
      apply sum_congr rfl
      intro U _
      trans (∑ x ∈ F.filter (fun x => u x = U), if L U p.1 = p.2 then w x else 0) / z
      · by_cases h : L U p.1 = p.2 <;> simp [a,correct,h]
      apply congrArg (fun t => t / z)
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx',heq⟩ := mem_filter.mp hx
      have eq : L U = v x := by rw [← heq]; exact (hu x hx').2
      simp [eq]
    rw [ha, le_div_iff₀ ht]
    have hsum : (∑ x ∈ F, if v x p.1 = p.2 then w x else 0) +
        (∑ x ∈ F, if v x p.1 = p.2 then 0 else w x) = z := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x _ => by split <;> simp)
    change (3:ℝ)/4*z ≤ _
    have hbp : (∑ x ∈ F, if v x p.1 = p.2 then 0 else w x) ≤ z/4 := hb p hp
    linarith

end SCG10cVProof


namespace SCG10cVProof
open Finset
variable {J : Type}

theorem pairMass {n : ℕ} (hn : 0 < n) (F : Finset J) (w : J → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : ∑ x ∈ F, w x = 1)
    (C : J → Fin (2*n) → Prop) [∀ x i, Decidable (C x i)]
    (hb : ∀ i, (∑ x ∈ F, if C x i then 0 else w x) ≤ 1/4) :
    (1:ℝ)/2 ≤ ∑ x ∈ F.filter (fun x => n ≤ (univ.filter (C x)).card), w x := by
  classical
  let bad (x : J) (i : Fin (2*n)) : ℝ := if C x i then 0 else w x
  let keep (x : J) := n ≤ (univ.filter (C x)).card
  have lower (x : J) (hx : x ∈ F) :
      (if keep x then (0:ℝ) else w x) * (n:ℝ) ≤ ∑ i, bad x i := by
    have hp := hw x hx
    by_cases hg : keep x
    · simp only [hg, ↓reduceIte,zero_mul]
      apply sum_nonneg
      intro i _
      unfold bad
      split <;> simp [hp]
    · have c := card_filter_add_card_filter_not (s := univ) (C x)
      rw [card_univ,Fintype.card_fin] at c
      have hle : n ≤ (univ.filter fun i => ¬ C x i).card := by
        unfold keep at hg
        omega
      have eq : (∑ i, bad x i) = ∑ _i ∈ univ.filter (fun i => ¬ C x i), w x := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : C x i <;> simp [bad,h]
      rw [eq,sum_const,nsmul_eq_mul,ite_eq_right hg,mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hp
  have full : (∑ x ∈ F, if keep x then (0:ℝ) else w x) * (n:ℝ) ≤ (2*(n:ℝ))*(1/4) := by
    rw [sum_mul]
    refine (sum_le_sum lower).trans ?_
    rw [sum_comm]
    have hu : (∑ i : Fin (2*n), ∑ x ∈ F, bad x i) ≤ ∑ _i : Fin (2*n), (1:ℝ)/4 :=
      sum_le_sum (fun i _ => hb i)
    simpa [nsmul_eq_mul] using hu
  have hbad : (∑ x ∈ F, if keep x then (0:ℝ) else w x) ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : (0:ℝ) < n)
    linarith
  have hsum : (∑ x ∈ F.filter keep, w x) +
      (∑ x ∈ F, if keep x then (0:ℝ) else w x) = 1 := by
    rw [sum_filter,← sum_add_distrib,← ht]
    apply sum_congr rfl
    intro x _
    split <;> simp
  change (1:ℝ)/2 ≤ ∑ x ∈ F.filter keep, w x
  linarith
end SCG10cVProof


namespace SCG10cVProof
open Finset GV
variable {X I : Type} [Fintype I] [Nonempty I] [LinearOrder (X × Bool)]

/-- Remove the tags of a vote in the presence of a common oscillating probe.
    C holds the messages and R is the probe's seed. Every voter must fit R.
    The sets C and R may overlap. The probe itself need not be a voter. -/
theorem weakHigh {k : ℕ} (hk : 1 ≤ k) (hq : Fintype.card I ≤ 2^(2*k))
    (H : Set (X → Bool)) (D : I → Learner X) :
    ∃ L : Learner X, Proper H L ∧
      ∀ (S C R : Sample X) (j : I),
        C ⊆ S → C.card ≤ k → R ⊆ S → R.card ≤ k →
        Pairs.Many S (correct (D j R)) (2*SCG10cV.High.big k) →
        ∀ (F : Finset (I × Sample X)) (w : I × Sample X → ℝ),
          (∀ x ∈ F, x.2 ⊆ C ∧ predRow D x ∈ H ∧
            Fits (predRow D x) x.2 ∧ Fits (predRow D x) R) →
          (∀ x ∈ F, 0 ≤ w x) → (∑ x ∈ F, w x) = 1 →
          (∀ p ∈ S, (∑ x ∈ F, if predRow D x p.1 = p.2 then 0 else w x) ≤ 1/8) →
          Votes (fun U => correct (L U)) S (1050*k) := by
  classical
  obtain ⟨L,hL,hread⟩ := readRows hk hq H D
  refine ⟨L,hL,?_⟩
  rintro S C R j hC hc hR hr ⟨l,u,hpair,hsep⟩ F w hv hwn hwt herr
  let n := SCG10cV.High.big k
  have hn : 0 < n := by unfold n SCG10cV.High.big SCG10cV.High.len; omega
  let both (x : I × Sample X) (i : Fin (2*n)) :=
    predRow D x (l i).1 = (l i).2 ∧ predRow D x (u i).1 = (u i).2
  have hmass : (1:ℝ)/2 ≤ ∑ x ∈ F.filter (fun x => n ≤ (univ.filter (both x)).card), w x := by
    apply pairMass hn F w hwn hwt both
    intro i
    have b := add_le_add (herr _ (hpair i).1) (herr _ (hpair i).2.1)
    rw [← sum_add_distrib] at b
    refine le_trans ?_ (b.trans (by norm_num : (1:ℝ)/8 + 1/8 ≤ 1/4))
    apply sum_le_sum
    intro x hx
    by_cases hl : predRow D x (l i).1 = (l i).2 <;>
      by_cases hu : predRow D x (u i).1 = (u i).2 <;> simp [both,hl,hu,hwn x hx]
  let good := F.filter fun x => n ≤ (univ.filter (both x)).card
  let K := (C ∪ R) ∪ (univ.image l ∪ univ.image u)
  have hKS : K ⊆ S := by
    refine union_subset (union_subset hC hR) (union_subset ?_ ?_)
    · exact image_subset_iff.mpr (fun i _ => (hpair i).1)
    · exact image_subset_iff.mpr (fun i _ => (hpair i).2.1)
  have hsize : K.card ≤ 1050*k := by
    have bound (f : Fin (2*n) → X × Bool) : (univ.image f).card ≤ 2*n := by
      simpa only [card_univ,Fintype.card_fin] using card_image_le (s := univ) (f := f)
    have bd := (card_union_le (C ∪ R) (univ.image l ∪ univ.image u)).trans
      (Nat.add_le_add ((card_union_le C R).trans (Nat.add_le_add hc hr))
        ((card_union_le _ _).trans (Nat.add_le_add (bound l) (bound u))))
    exact bd.trans (by unfold n SCG10cV.High.big SCG10cV.High.len; omega)
  have hrecover (x) (hx : x ∈ good) : ∃ U ⊆ K, L U = predRow D x := by
    obtain ⟨hxf,hcount⟩ := mem_filter.mp hx
    obtain ⟨hxC,hH,hT,hRf⟩ := hv x hxf
    apply hread K x hH
    let P := K.filter (fun p => predRow D x p.1 = p.2)
    have hRP : R ⊆ P := fun p hp => mem_filter.mpr
      ⟨mem_union_left _ (mem_union_right _ hp), hRf p hp⟩
    have hTP : x.2 ⊆ P := fun p hp => mem_filter.mpr
      ⟨mem_union_left _ (mem_union_left _ (hxC hp)), hT p hp⟩
    have inside (i) (hi : i ∈ univ.filter (both x)) : l i ∈ P ∧ u i ∈ P := by
      have he := (mem_filter.mp hi).2
      exact ⟨mem_filter.mpr ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem l (mem_univ i))),he.1⟩,
        mem_filter.mpr ⟨mem_union_right _ (mem_union_right _ (mem_image_of_mem u (mem_univ i))),he.2⟩⟩
    have varying (m : ℕ) (hm : m ≤ n) : Pairs.Many P (correct (D j R)) m := by
      have he := hm.trans hcount
      let e := (univ.filter (both x)).orderEmbOfCardLe he
      refine ⟨fun i => l (e i),fun i => u (e i),?_,fun i z hiz => hsep _ _ (e.strictMono hiz)⟩
      intro i
      obtain ⟨hl,hu⟩ := inside (e i) (orderEmbOfCardLe_mem _ he i)
      exact ⟨hl,hu,(hpair (e i)).2.2⟩
    exact ⟨P,filter_subset _ _,j,R,hRP,hr,Pairs.many_card (varying n le_rfl),
      hTP,(card_le_card hxC).trans hc,fun _ hp => (mem_filter.mp hp).2,
      varying _ (by unfold n SCG10cV.High.big; omega)⟩
  have hg : good ⊆ F := filter_subset _ _
  have ht : (1:ℝ)/2 ≤ ∑ x ∈ good, w x := hmass
  have hb (p) (hp : p ∈ S) :
      (∑ x ∈ good, if predRow D x p.1 = p.2 then 0 else w x) ≤ (∑ x ∈ good, w x)/4 := by
    have hit := herr p hp
    apply le_trans _ (hit.trans (by linarith only [ht] : (1:ℝ)/8 ≤ (∑ x ∈ good, w x)/4))
    apply sum_le_sum_of_subset_of_nonneg hg
    intro x hx _
    split
    · exact le_rfl
    · exact hwn x hx
  obtain ⟨K',hK',hc',a,ha⟩ := pushVote L S K hKS good w (predRow D)
    (fun x hx => hwn x (hg hx)) (lt_of_lt_of_le (by norm_num) ht) hb hrecover
  exact ⟨K',hK',hc'.trans hsize,a,ha⟩

end SCG10cVProof

theorem Conjectures.SampleCompression.OscillatingWeakVotes : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let many {X : Type} [LinearOrder (X × Bool)] (P : Finset (X × Bool))
      (f : X → Bool) (n : ℕ) : Prop :=
    ∃ l u : Fin n → X × Bool,
      (∀ i, l i ∈ P ∧ u i ∈ P ∧ l i < u i ∧
        decide (f (l i).1 = (l i).2) ≠ decide (f (u i).1 = (u i).2)) ∧
      ∀ i j, i < j → u i < l j
  let votes {X : Type} (L : Finset (X × Bool) → X → Bool)
      (S : Finset (X × Bool)) (m : ℕ) : Prop :=
    ∃ K ⊆ S, K.card ≤ m ∧ ∃ v : Finset (X × Bool) → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ v U) ∧ (∑ U ∈ K.powerset, v U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset,
        if decide (L U p.1 = p.2) = true then v U else 0
  exact ∀ (X I : Type) [Fintype I] [Nonempty I] [LinearOrder (X × Bool)] (k : ℕ),
    1 ≤ k → Fintype.card I ≤ 2^(2*k) →
    ∀ (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool),
      ∃ L : Finset (X × Bool) → X → Bool, proper H L ∧
        ∀ (S C R : Finset (X × Bool)) (j : I),
          C ⊆ S → C.card ≤ k → R ⊆ S → R.card ≤ k →
          many S (D j R) (2*(2*(128*k+2*k)+2*k)) →
          ∀ (F : Finset (I × Finset (X × Bool))) (w : I × Finset (X × Bool) → ℝ),
            (∀ x ∈ F, x.2 ⊆ C ∧ D x.1 x.2 ∈ H ∧ fits (D x.1 x.2) x.2 ∧ fits (D x.1 x.2) R) →
            (∀ x ∈ F, 0 ≤ w x) → (∑ x ∈ F, w x) = 1 →
            (∀ p ∈ S, (∑ x ∈ F, if D x.1 x.2 p.1 = p.2 then 0 else w x) ≤ 1/8) →
            votes L S (1050*k)) := by
  dsimp only
  intro X I _ _ _ k hk hq H D
  exact SCG10cVProof.weakHigh hk hq H D

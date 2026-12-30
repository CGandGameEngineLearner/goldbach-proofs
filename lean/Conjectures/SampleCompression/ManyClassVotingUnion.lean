import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion

/- W6-G9j. Finite-tag adaptation of G9i by dimweaker, sub_4605921a4ec562752e064e2e9965390e.
Uses G5 by sesame7 via G9i. Generalize the palette index with a budget of 2k bits. -/
/- GVPaletteDefs.lean -/
section
namespace SCG9jV.High

abbrev len (k : ℕ) := 128*k + 2*k
abbrev big (k : ℕ) := 2*len k + 2*k
abbrev Key (k n : ℕ) := {J : Finset (Fin n) // J.card ≤ k}
abbrev Col (I : Type) (k n : ℕ) := I × Key k n
abbrev Trace (I : Type) (k n : ℕ) := Col I k n → Fin n → Bool
abbrev Event (I : Type) (k : ℕ) := Trace I k (big k) × Col I k (len k) × Key k (big k)

end SCG9jV.High
end

/- GVHighTrace.lean -/
section
namespace SCG9jV.High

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

end SCG9jV.High
end

/- GVPaletteCard.lean -/
section
namespace SCG9jV.High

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

end SCG9jV.High
end

/- GVHighHit.lean -/
section
namespace SCG9jV.High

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

end SCG9jV.High
end

/- GVHighSelect.lean -/
section
namespace SCG9jV.High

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

end SCG9jV.High
end

/- GVCombine.lean -/
section
namespace SCG9jV

variable {I : Type} [Fintype I] [Inhabited I]

open Finset

variable {P : Type}

def Good (D : I → Finset P → P → Bool) (ok : I → Finset P → Prop) (k : ℕ)
    (U : Finset P) (x : I × Finset P) : Prop :=
  x.2 ⊆ U ∧ x.2.card ≤ k ∧ ok x.1 x.2 ∧ ∀ p ∈ U, D x.1 x.2 p = true

def Votes (L : Finset P → P → Bool) (S : Finset P) (m : ℕ) : Prop :=
  ∃ K ⊆ S, K.card ≤ m ∧ ∃ w : Finset P → ℝ,
    (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
    ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p = true then w U else 0

lemma point_mass {L : Finset P → P → Bool} {S U : Finset P} {m : ℕ}
    (hs : U ⊆ S) (hm : U.card ≤ m) (h : ∀ p ∈ S, L U p = true) :
    Votes L S m := by
  classical
  refine ⟨U, hs, hm, (fun V => if V = U then 1 else 0), ?_, ?_, ?_⟩
  · intro V _
    by_cases hv : V = U <;> simp [hv]
  · simp
  · intro p hp
    rw [sum_eq_single U]
    · rw [h p hp]
      norm_num
    · intro V _ hv
      simp [hv]
    · simp

/-- Use the color when it is legal. Otherwise choose a legal entry
for this message. No knowledge of the sample enters this choice. -/
theorem combine [LinearOrder P] {k : ℕ} (hk : 1 ≤ k) (hiCard : Fintype.card I ≤ 2^(2*k))
    (D : I → Finset P → P → Bool) (ok : I → Finset P → Prop) :
    ∃ s : Finset P → I × Finset P,
      (∀ U, (∃ x, Good D ok k U x) → Good D ok k U (s U)) ∧
      ∀ S, (∀ U ⊆ S, ∃ x, Good D ok k U x) →
        Votes (fun U => D (s U).1 (s U).2) S (4178*k) := by
  classical
  obtain ⟨t,ht⟩ := High.select hk hiCard D
  let G := Good D ok k
  have hf (U : Finset P) : ∃ x, ((∃ y, G U y) → G U x) ∧ (G U (t U) → x = t U) := by
    by_cases h : G U (t U)
    · exact ⟨t U, fun _ => h, fun _ => rfl⟩
    by_cases hy : ∃ y, G U y
    · exact ⟨hy.choose, fun _ => hy.choose_spec, fun he => (h he).elim⟩
    exact ⟨t U, fun he => (hy he).elim, fun _ => rfl⟩
  choose s hs hkeep using hf
  refine ⟨s,hs,?_⟩
  intro S hS
  let L : Finset P → P → Bool := fun U => D (s U).1 (s U).2
  have hu (U : Finset P) (hU : U ⊆ S) : Good D ok k U (s U) := hs _ (hS U hU)
  have hL : ∀ U ⊆ S, ∀ p ∈ U, L U p = true := fun U hU => (hu U hU).2.2.2
  by_cases hsize : High.big k ≤ S.card
  · obtain ⟨⟨i,T⟩,hT,htc,ho,hall⟩ := hS S (Subset.refl _)
    by_cases hm : ∃ j R, R ⊆ S ∧ R.card ≤ k ∧ GV.Pairs.Many S (D j R) (High.len k)
    · obtain ⟨j,R,hR,hr,hm'⟩ := hm
      obtain ⟨U,hU,hc,htU,he⟩ := ht S T R i j hsize hT hR htc hr hm'
      have hg : G U (t U) := by
        rw [he]
        exact ⟨htU,htc,ho,fun p hp => hall p (hU hp)⟩
      apply point_mass hU (by unfold High.len at hc; omega)
      rw [hkeep U hg,he]
      exact hall
    · have hr (U : Finset P) (hU : U ⊆ S) : ¬ GV.Pairs.Many S (L U) (High.len k) := by
        intro h
        exact hm ⟨(s U).1,(s U).2,(hu U hU).1.trans hU,(hu U hU).2.1,h⟩
      obtain ⟨K,hK,hc,w,hw⟩ := GV.Grid.low S L (2*High.len k) hL
        (fun U hU => GV.Pairs.rank (hr U hU)) GV.cube
      exact ⟨K,hK,by unfold High.len at hc; omega,w,hw⟩
  · exact point_mass (Subset.refl S) (by unfold High.big High.len at hsize; omega)
      (hL S (Subset.refl _))

end SCG9jV
end

namespace SCG9jVProof
open Finset
variable {X I : Type}

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Learner (X : Type) := Sample X → X → Bool
def Fits (f : X → Bool) (S : Sample X) : Prop := ∀ p ∈ S, f p.1 = p.2
def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop := ∃ f ∈ H, Fits f S
def Proper (H : Set (X → Bool)) (L : Learner X) : Prop :=
  ∀ S, Realizable H S → L S ∈ H ∧ Fits (L S) S
def Exact (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ D : Learner X, Proper H D ∧
    ∀ S, Realizable H S → ∃ T ⊆ S, T.card ≤ k ∧ Fits (D T) S

/-- Off the chosen messages, a table may output anything. -/
def Menu (H : Set (X → Bool)) (k : ℕ) (D : I → Learner X) : Prop :=
  ∀ S, Realizable H S → ∃ i : I, ∃ T ⊆ S, T.card ≤ k ∧ D i T ∈ H ∧ Fits (D i T) S

def Pointwise (H : Set (X → Bool)) (m : ℕ) : Prop :=
  ∃ L : Learner X, Proper H L ∧
    ∀ S, Realizable H S → ∃ K ⊆ S, K.card ≤ m ∧ ∃ w : Sample X → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0

theorem coverMenu {A : I → Set (X → Bool)} {k : ℕ} (h : ∀ i, Exact (A i) k) :
    ∃ D : I → Learner X, Menu (⋃ i, A i) k D := by
  classical
  unfold Exact at h
  choose D hD using h
  refine ⟨D, ?_⟩
  rintro S ⟨f,hf,hS⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
  obtain ⟨T,hT,hc,ht⟩ := (hD i).2 S ⟨f,hi,hS⟩
  have hp := ((hD i).1 T ⟨f,hi,fun p hx => hS p (hT hx)⟩).1
  exact ⟨i,T,hT,hc,Set.mem_iUnion.mpr ⟨i,hp⟩,ht⟩

theorem menuVotes [Finite X] [Fintype I] [Nonempty I]
    {k r : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (hq : Fintype.card I ≤ 2^(2*r))
    {H : Set (X → Bool)} {D : I → Learner X} (h : Menu H k D) :
    Pointwise H (4178*r) := by
  classical
  let : Inhabited I := Classical.inhabited_of_nonempty'
  let : Fintype (X × Bool) := Fintype.ofFinite _
  let e := Fintype.equivFin (X × Bool)
  let : LinearOrder (X × Bool) := LinearOrder.lift' e e.injective
  let ok (i : I) (T : Sample X) := D i T ∈ H
  let test (i : I) (T : Sample X) (p : X × Bool) := decide (D i T p.1 = p.2)
  have avail (U : Sample X) (hu : Realizable H U) : ∃ x, SCG9jV.Good test ok r U x := by
    obtain ⟨i,T,ht,hc,hp,hf⟩ := h U hu
    exact ⟨(i,T),ht,hc.trans hk,hp,fun p hx => decide_eq_true (hf p hx)⟩
  obtain ⟨s,hs,hv⟩ := SCG9jV.combine hr hq test ok
  let L : Learner X := fun U => D (s U).1 (s U).2
  refine ⟨L,?_,?_⟩
  · intro U hU
    have hu := hs U (avail U hU)
    exact ⟨hu.2.2.1,fun p hp => of_decide_eq_true (hu.2.2.2 p hp)⟩
  · rintro S ⟨f,hf,hS⟩
    obtain ⟨K,hK,hc,w,hw,ht,hvote⟩ := hv S
      (fun U hU => avail U ⟨f,hf,fun p hp => hS p (hU hp)⟩)
    refine ⟨K,hK,hc,w,hw,ht,?_⟩
    intro p hp
    simpa only [test, L, decide_eq_true_eq] using hvote p hp

theorem unionVotes [Finite X] [Fintype I] [Nonempty I] {k r : ℕ}
    (hr : 1 ≤ r) (hk : k ≤ r) (hq : Fintype.card I ≤ 2^(2*r))
    {A : I → Set (X → Bool)} (h : ∀ i, Exact (A i) k) :
    Pointwise (⋃ i, A i) (4178*r) := by
  obtain ⟨D,hD⟩ := coverMenu h
  exact menuVotes hr hk hq hD

end SCG9jVProof

theorem Conjectures.SampleCompression.ManyClassVotingUnion : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let scheme {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
  let has {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
  let pointwise {X : Type} (H : Set (X → Bool)) (m : ℕ) : Prop :=
    ∃ L : Finset (X × Bool) → X → Bool, proper H L ∧
      ∀ S, real H S → ∃ K ⊆ S, K.card ≤ m ∧ ∃ w : Finset (X × Bool) → ℝ,
        (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
        ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  exact ∀ (X : Type) [Finite X] (I : Type) [Fintype I] [Nonempty I]
    (k r : ℕ), 1 ≤ r → k ≤ r → Fintype.card I ≤ 2^(2*r) →
    ∀ A : I → Set (X → Bool), (∀ i, has (A i) k) → pointwise (⋃ i, A i) (4178*r)) := by
  dsimp only
  intro X _ I _ _ k r hr hk hq A h
  exact SCG9jVProof.unionVotes (X := X) (I := I) (A := A) hr hk hq h

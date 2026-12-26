import Mathlib
import Conjectures.Bsd.FlatsIndstepDiagCloseV1.M08ScaleCodeLoadTag

/-!
Diag Clauses, Net, Slide, Compile, and Program for `FlatsIndstepDiagCloseV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Diag/{Clauses,Net,Slide,Compile,Program}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1

namespace Diag

/-! ### Clauses (`Diag/Clauses.lean`) -/

def slideMoves (σ G : Type) [AddMonoid G] : Moves (σ × G) :=
  Set.range (fun d : G => fun p : σ × G => (p.1, p.2 + d))

structure Rule (G V : Type) where
  fst : V
  snd : V
  d : G
  e : G
  op : Bool → Bool → Bool

def Rule.rhs {G V : Type} [AddMonoid G] (q : Rule G V) (b : V → G → Bool) : G → Bool :=
  fun l => q.op (b q.fst (l + q.d)) (b q.snd (l + q.e))

def Obey {G V : Type} [AddMonoid G] (q : V → Rule G V) (b : V → G → Bool) : Prop :=
  ∀ v, b v = (q v).rhs b

private def Fits {G V σ : Type} (u : Set V) (x : V → σ × G → Bool)
    (s : σ) (b : V → G → Bool) : Prop :=
  ∀ v ∈ u, b v = fun l => x v (s, l)

section ClausesSec
variable {G V σ : Type} [AddMonoid G]
variable {u : Set V} {x : V → σ × G → Bool} {S T : Signals (σ × G)}

omit [AddMonoid G] in
private lemma reader {z : σ × G → Bool} (hz : z ∈ Signals.free (x '' u))
    (v : V) :
    ∃ i : V, ∃ f : Bool → Bool, ∀ s b, Fits u x s b → ∀ l, f (b i l) = z (s, l) := by
  rcases hz with ⟨i, hi, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨i, id, fun _ _ h l => congrFun (h i hi) l⟩
  · exact ⟨v, fun _ => k, by intros; rfl⟩

private lemma opReader {z : σ × G → Bool} (hz : Op (slideMoves σ G) S z)
    (hS : S ⊆ x '' u) (v : V) :
    ∃ q : Rule G V, ∀ s b, Fits u x s b → q.rhs b = fun l => z (s, l) := by
  have h := Signals.free_mono (hS.trans Set.subset_union_left)
  cases hz with
  | compute f hx hy =>
    obtain ⟨i, fi, hi⟩ := reader (h hx) v
    obtain ⟨j, fj, hj⟩ := reader (h hy) v
    exact ⟨⟨i, j, 0, 0, fun a b => f (fi a) (fj b)⟩,
      fun _ _ m => funext fun l => by simp [Rule.rhs, hi _ _ m, hj _ _ m]⟩
  | shift hf hx =>
    obtain ⟨d, rfl⟩ := hf
    obtain ⟨i, fi, hi⟩ := reader (h hx) v
    exact ⟨⟨i, i, d, d, fun a _ => fi a⟩,
      fun _ _ m => funext fun l => hi _ _ m (l + d)⟩

private lemma aux {o : Set V} {y : V → σ × G → Bool} {k : ℕ}
    (h : Makes (slideMoves σ G) S T k)
    (hS : S ⊆ x '' u)
    (hT : y '' o ⊆ T)
    (disj : Disjoint u o)
    (gap : Fin k ↪ V) (spare : ∀ i, gap i ∉ u ∧ gap i ∉ o) :
    ∃ (q : V → Rule G V) (b : σ → V → G → Bool),
      (∀ s a, Fits u x s a ∧ (∀ v ∉ u, a v = (q v).rhs a) ↔ a = b s) ∧
      (∀ s, Fits o y s (b s)) := by
  induction h generalizing x u with
  | free ht =>
    let z (v : V) := if v ∈ u then x v else if v ∈ o then y v else fun _ => false
    have hz (v : V) : z v ∈ Signals.free (x '' u) := by
      unfold z; split
      · exact .inl ⟨v, by assumption, rfl⟩
      split
      · exact Signals.free_mono (hS.trans Set.subset_union_left) (ht (hT ⟨v, by assumption, rfl⟩))
      exact .inr ⟨false, rfl⟩
    choose i f hj using fun v => reader (hz v) v
    let q (v : V) : Rule G V := ⟨i v, v, 0, 0, fun a _ => f v a⟩
    let b (s : σ) (v : V) (l : G) := z v (s, l)
    have hu s : Fits u x s (b s) := fun v hv => by simp [b, z, hv]
    have hq s a (ha : Fits u x s a) v : (q v).rhs a = b s v := by
      funext; simp [Rule.rhs, q, b, hj _ _ _ ha]
    refine ⟨q, b, fun s a => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨ha, hr⟩
      funext v
      by_cases hv : v ∈ u
      · exact (ha v hv).trans (hu s v hv).symm
      · exact (hr v hv).trans (hq _ _ ha v)
    · rintro rfl
      exact ⟨hu s, fun v _ => (hq _ _ (hu s) v).symm⟩
    · intro s v hv
      have hun : v ∉ u := fun h => Set.disjoint_left.mp disj h hv
      simp [b, z, hun, hv]
  | @step S T k z hz _ ih =>
    let w := gap 0
    have wu : w ∉ u := (spare 0).1
    let x' (v : V) := if v = w then z else x v
    have xw : x' w = z := by simp [x']
    have xu v (h : v ∈ u) : x' v = x v := ite_eq_right (by rintro rfl; contradiction)
    have hS' : insert z S ⊆ x' '' insert w u := by
      refine Set.insert_subset ⟨w, .inl rfl, xw⟩ ?_
      intro s hs
      obtain ⟨v, hv, rfl⟩ := hS hs
      exact ⟨v, .inr hv, xu v hv⟩
    obtain ⟨q, b, hq, hb⟩ := ih hS' hT (Set.disjoint_insert_left.mpr ⟨(spare 0).2, disj⟩)
      ((Function.Embedding.mk Fin.succ (Fin.succ_injective _)).trans gap)
      (fun i => ⟨by
        rintro (h | h)
        · exact i.succ_ne_zero (gap.injective h)
        · exact (spare i.succ).1 h, (spare i.succ).2⟩)
    obtain ⟨r, hr⟩ := opReader hz hS w
    refine ⟨fun v => if v = w then r else q v, b, fun s a => ?_, hb⟩
    rw [← hq]
    constructor
    · rintro ⟨ha, hp⟩
      constructor
      · rintro v (h | h)
        · subst v
          simpa only [ite_eq_left, hr _ _ ha, xw] using hp w wu
        rw [xu v h]; exact ha v h
      · intro v hv
        simp at hv
        simpa [hv.1] using hp v hv.2
    · rintro ⟨ha, hp⟩
      have h : Fits u x s a := fun v hv => by rw [← xu v hv]; exact ha v (.inr hv)
      refine ⟨h, fun v hv => ?_⟩
      dsimp only
      split
      · subst v
        rw [hr _ _ h, ← xw]
        exact ha w (.inl rfl)
      · exact hp v (by simpa [hv])

end ClausesSec

lemma clauses {G V σ I O : Type} [AddMonoid G] {k : ℕ}
    {x : I → σ × G → Bool} {y : O → σ × G → Bool}
    (h : Makes (slideMoves σ G) (Set.range x) (Set.range y) k)
    (pos : (O ⊕ I ⊕ Fin k) ↪ V) :
    ∃ (q : V → Rule G V) (b : σ → V → G → Bool),
      (∀ s a, (∀ i l, a (pos (.inr (.inl i))) l = x i (s, l)) ∧ Obey q a ↔ a = b s) ∧
      ∀ s o l, b s (pos (.inl o)) l = y o (s, l) := by
  let inp (i : I) := pos (.inr (.inl i))
  let out (o : O) := pos (.inl o)
  let gap (k' : Fin k) := pos (.inr (.inr k'))
  have ii : Function.Injective inp := by intro i j; simp [inp, pos.injective.eq_iff]
  have io : Function.Injective out := by intro i j; simp [out, pos.injective.eq_iff]
  have ig : Function.Injective gap := by intro i j; simp [gap, pos.injective.eq_iff]
  let x' := Function.extend inp x (fun _ _ => false)
  let y' := Function.extend out y (fun _ _ => false)
  have hx i : x' (inp i) = x i := ii.extend_apply _ _ _
  have hy o : y' (out o) = y o := io.extend_apply _ _ _
  obtain ⟨q, b, hq, hb⟩ := aux (x := x') (y := y')
    (u := Set.range inp) (o := Set.range out) h
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, hx _⟩)
    (by rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩; exact ⟨o, (hy _).symm⟩)
    (Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨o, e⟩; cases pos.injective e))
    ⟨gap, ig⟩
    (by intro k; constructor <;> rintro ⟨i, e⟩ <;> cases pos.injective e)
  let q' (v : V) : Rule G V :=
    if v ∈ Set.range inp then ⟨v, v, 0, 0, fun a _ => a⟩ else q v
  refine ⟨q', b, ?_, ?_⟩
  · intro s a
    rw [← hq]
    apply and_congr
    · constructor
      · rintro ha v ⟨i, rfl⟩
        rw [hx]; exact funext (ha i)
      · intro ha i l
        rw [← hx]; exact congrFun (ha _ ⟨i, rfl⟩) l
    · constructor
      · intro ha v hv; simpa only [q', ite_eq_right hv] using ha v
      · intro ha v; by_cases hv : v ∈ Set.range inp
        · funext; simp only [q', ite_eq_left hv, Rule.rhs, add_zero]
        · simpa only [q', ite_eq_right hv] using ha v hv
  · intro s o l
    rw [← hy]; exact congrFun (hb s _ ⟨o, rfl⟩) l

/-! ### Net (`Diag/Net.lean`) -/

lemma sum_cert {α β : Type} [Fintype α] [Fintype β]
    {f : α → ℚ} {g : β → ℚ}
    (put : β → α) (read : α → β)
    (hp : ∀ b, read (put b) = b)
    (h : ∀ b, f (put b) = g b)
    (hf : ∀ a, f a ≠ 0 → a = put (read a)) :
    ∑ a, f a = ∑ b, g b :=
  (Fintype.sum_of_injective put (Function.LeftInverse.injective hp) g f
    (fun a ha => by_contra fun ne => ha ⟨_, (hf a ne).symm⟩) (fun b => (h b).symm)).symm

private lemma rotate {n : ℕ} (f : Fin n → Bool)
    (h : ∀ x, f (finRotate n x) = f x) (x y : Fin n) : f x = f y := by
  cases n
  · exact Fin.elim0 x
  rename_i n
  have hu (x : Fin (n + 1)) : f x = f 0 := by
    induction x using Fin.induction with
    | zero => rfl
    | succ i ih => exact (show f i.succ = f i.castSucc by simpa using h i.castSucc).trans ih
  exact (hu x).trans (hu y).symm

lemma copyCycles {α β : Type} [Finite α] (p : α → β) :
    ∃ e : Equiv.Perm α, (∀ x, p (e x) = p x) ∧
      ∀ f : α → Bool, (∀ x, f (e x) = f x) → ∀ x y, p x = p y → f x = f y := by
  let _ := Fintype.ofFinite α
  let n z := Fintype.card {x // p x = z}
  let s : (Σ z, Fin (n z)) ≃ α :=
    (Equiv.sigmaCongrRight (fun _ => (Fintype.equivFin _).symm)).trans (Equiv.sigmaFiberEquiv p)
  have ps z i : p (s ⟨z, i⟩) = z := ((Fintype.equivFin {x // p x = z}).symm i).property
  let e := (s.symm.trans (Equiv.sigmaCongrRight (fun _ => finRotate _))).trans s
  have es z i : e (s ⟨z, i⟩) = s ⟨z, finRotate _ i⟩ := by simp [e]
  refine ⟨e, ?_, ?_⟩
  · rintro x
    obtain ⟨⟨z, i⟩, rfl⟩ := s.surjective x
    rw [es, ps, ps]
  · intro f h x y
    obtain ⟨⟨z, i⟩, rfl⟩ := s.surjective x
    obtain ⟨⟨z', j⟩, rfl⟩ := s.surjective y
    rw [ps, ps]; rintro rfl
    exact rotate (fun i => f (s ⟨z, i⟩)) (fun i => by rw [← es, h]) i j

def widen {c : Scale} {V W : Type} (p : c.Outer ↪ V × c.Slice) (e : V ↪ W) :
    c.Outer ↪ W × c.Slice :=
  p.trans (e.prodMap (.refl _))

def pick {c : Scale} {V : Type} (p : c.Outer ↪ V × c.Slice) (u : c.Unlane)
    (x : c.Exterior) (v : V) (l : c.Lane) : Bool :=
  Function.extend p x (fun _ _ => false) (v, (u l).1) (u l).2

lemma pick_widen {c : Scale} {V W : Type} (p : c.Outer ↪ V × c.Slice) (e : V ↪ W)
    (u : c.Unlane) (x : c.Exterior) (v : V) (l : c.Lane) :
    pick (widen p e) u x (e v) l = pick p u x v l := by
  let f := e.prodMap (Function.Embedding.refl c.Slice)
  change Function.extend (f ∘ p) x _ (f (v, (u l).1)) _ = _
  rw [p.injective.extend_comp f.injective, f.injective.extend_apply]
  rfl

structure Net (c : Scale) (V : Type) where
  small : 3 * Nat.card V ≤ c.graphSize
  pin : c.Outer ↪ V × c.Slice
  q : V → Rule c.Lane V
  coord : V → Fin c.dH
  flag : V → c.GraphIndex → Bool
  gates : ∀ v, Gates (flag v) (c.h ^ 2)
  sign : V → Bool → Bool → Bool → ZMod 2 → Bool → SignType

namespace Net

def factor {c : Scale} {V : Type} (g : Net c V) (u : c.Unlane) (x : c.Exterior) (j : c.GraphIndex)
    (b : V → c.Lane → Bool) (v : V) (l : c.Lane) : SignType :=
  g.sign v (b v l) ((g.q v).rhs b l) (pick g.pin u x v l) (l (g.coord v)) (g.flag v j)

def contraction {c : Scale} {V : Type} [Fintype V] (g : Net c V) (u : c.Unlane)
    (x : c.Exterior) (j : c.GraphIndex) : ℚ :=
  ∑ b, ∏ v, ∏ l, (g.factor u x j b v l : ℚ)

lemma compile {c : Scale} {V : Type} [Fintype V] (g : Net c V) :
    ∃ p : c.Prepared, ∀ u x j, p.coeff u x j = g.contraction u x j := by
  let n := Fintype.card (Fin 3 × V)
  let enc : (Fin 3 × V) ≃ Fin n := Fintype.equivFin _
  let port (r : Fin n) := (enc.symm r).1
  let v (r : Fin n) := (enc.symm r).2
  have pe i k : port (enc (i, k)) = i := by simp [port]
  have ve i k : v (enc (i, k)) = k := by simp [v]
  let base : V ↪ Fin n := ⟨fun k => enc (0, k), by intro _ _; simp⟩
  let signal (r : Fin n) :=
    if port r = 0 then v r else if port r = 1 then (g.q (v r)).fst else (g.q (v r)).snd
  have sb k : signal (base k) = k := by
    have h1 : base k = enc (0, k) := rfl
    rw [h1]; simp [signal, pe, ve]
  obtain ⟨e, he, copy⟩ := copyCycles signal
  let sw (i : Fin 3) :=
    (enc.symm.trans (Equiv.prodCongr (Equiv.swap 0 i) (.refl V))).trans enc
  have swap i k : sw i (base k) = enc (i, k) := by
    have h1 : base k = enc (0, k) := rfl
    rw [h1]; simp [sw]
  let p : c.Prepared := {
    n := n
    small := by simpa [n, Nat.card_eq_fintype_card] using g.small
    pin := widen g.pin base
    step := fun d => (if d = 0 then e else if d = 1 then sw 1 else sw 2).symm
    shift := fun d r => if d = 0 then 0 else if d = 1 then (g.q (v r)).d else (g.q (v r)).e
    coord := fun r => g.coord (v r)
    flag := fun r => g.flag (v r)
    gates := fun r => g.gates _
    sign := fun r a b xv bit jv =>
      if (∀ d, b d = a 0) then
        if port r = 0 then g.sign (v r) (b 0) ((g.q (v r)).op (a 1) (a 2)) xv bit jv
        else 1
      else 0
  }
  refine ⟨p, fun u x j => ?_⟩
  have ic0 (a : p.Cables) (r : Fin n) l : p.incoming a r l 0 = a (e r) l 0 := by
    change a (e r) (l + 0) 0 = _; rw [add_zero]
  have cell (a : p.Cables) (r : Fin n) l :
      p.atCell u x j a r l =
        if (∀ d, a r l d = a (e r) l 0) then
          if port r = 0 then
            g.sign (v r) (a r l 0) ((g.q (v r)).op (p.incoming a r l 1) (p.incoming a r l 2))
              (p.input u x r l) (l (g.coord (v r))) (g.flag (v r) j)
          else 1
        else 0 := by simp only [← ic0 a r]; rfl
  let put (b : V → c.Lane → Bool) : p.Cables := fun r l _ => b (signal r) l
  unfold Scale.Prepared.coeff contraction
  apply sum_cert put (fun a k l => a (base k) l 0)
  · intro b; funext; simp [put, sb]
  · intro b
    have reg (r : Fin n) l : ∀ d, put b r l d = put b (e r) l 0 := by simp [put, he]
    symm
    refine Fintype.prod_of_injective _ base.injective _ _ ?_ ?_
    · intro r hr
      obtain ⟨⟨i, k⟩, rfl⟩ := enc.surjective r
      have hi : i ≠ 0 := by rintro rfl; exact hr ⟨k, rfl⟩
      apply Finset.prod_eq_one
      intro l _; rw [cell, ite_eq_left (reg _ _)]; simp [pe, hi]
    · intro k
      apply Finset.prod_congr rfl
      intro l _
      have a1 : p.incoming (put b) (base k) l 1 = b (g.q k).fst (l + (g.q k).d) := by
        change b (signal (sw 1 (base k))) (l + (g.q (v (sw 1 (base k)))).d) = _
        simp [swap, signal, pe, ve]
      have a2 : p.incoming (put b) (base k) l 2 = b (g.q k).snd (l + (g.q k).e) := by
        change b (signal (sw 2 (base k))) (l + (g.q (v (sw 2 (base k)))).e) = _
        simp [swap, signal, pe, ve]
      have inb : p.input u x (base k) l = pick g.pin u x k l := pick_widen _ base ..
      have vb : v (base k) = k := ve _ _
      have putb : put b (base k) l 0 = b k l := by simp [put, sb]
      rw [cell, ite_eq_left (reg _ _), ite_eq_left (show port (base k) = 0 from pe _ _),
        vb, a1, a2, inb, putb]
      rfl
  · intro a ne
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ne
    have reg (r : Fin n) l : ∀ d, a r l d = a (e r) l 0 := by
      by_contra h; apply ne r l
      rw [cell, ite_eq_right h]; simp
    funext r l d
    change a r l d = a (base (signal r)) l 0
    rw [reg r l d]
    exact copy (fun r => a r l 0) (fun r => (reg r l 0).symm) _ _ (by rw [he, sb])

end Net

/-! ### Slide (`Diag/Slide.lean`) -/

def zbit : ZMod 2 ≃ Bool where
  toFun x := decide (x ≠ 0)
  invFun x := if x then 1 else 0
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

lemma zbit_add (x y : ZMod 2) : zbit (x + y) = xor (zbit x) (zbit y) := by
  revert x y; decide

def laneCode (c : Scale) : c.Lane ≃ Fin c.H :=
  ((Equiv.arrowCongr (.refl _) zbit).trans (bitsEquiv c.dH).symm).trans
    (finCongr c.H_eq.symm)

lemma card_lane (c : Scale) : Nat.card c.Lane = c.H := by
  rw [Nat.card_congr (laneCode c), Nat.card_fin]

lemma laneBit {c : Scale} (l : c.Lane) (i : Fin c.dH) :
    (laneCode c l).val.testBit i.val = zbit (l i) := by
  have := (bitsEquiv c.dH).apply_symm_apply (fun i => zbit (l i))
  exact congrFun this i

lemma laneAdd {c : Scale} (l d : c.Lane) :
    (laneCode c (l + d)).val = (laneCode c l).val ^^^ (laneCode c d).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases h : i < c.dH
  · let j : Fin c.dH := ⟨i, h⟩
    rw [show i = j.val from rfl, laneBit, laneBit, laneBit]
    exact zbit_add _ _
  · have hi : Nat.clog 2 c.H ≤ i := by rw [c.H_eq, Nat.clog_pow 2 _ (by decide)]; omega
    simp [high_fin _ _ hi]

def pid {c : Scale} {σ : Type} (s : σ × c.Lane) : Fin c.H := laneCode c s.2

class Slides {c : Scale} {σ : Type} (D : Deck (σ × c.Lane)) : Prop where
  moves : slideMoves σ c.Lane ⊆ D.moves
  pid_cost : Cost D pid 0

instance slidesAdd {c : Scale} {σ α : Type} [Bus α] {D : Deck (σ × c.Lane)} [Slides D]
    (x : σ × c.Lane → α) : Slides (deckAdd D x) where
  moves := Slides.moves (D := D)
  pid_cost := CostAux.weaken Slides.pid_cost x

def slide {c : Scale} {σ α : Type} (d : c.Lane) (x : σ × c.Lane → α) (s : σ × c.Lane) : α :=
  x (s.1, s.2 + d)

lemma slide_cost {c : Scale} {σ α : Type} [Bus α] [Finite (Bus.Pin α)]
    {D : Deck (σ × c.Lane)} [Slides D] (d : c.Lane) {x : σ × c.Lane → α} {k : ℕ}
    (h : Cost D x k) : Cost D (slide d x) (k + width α) :=
  CostAux.shift (n := fun s : σ × c.Lane => (s.1, s.2 + d)) h (Slides.moves (D := D) ⟨d, rfl⟩)

/-! ### Compile (`Diag/Compile.lean`) -/

abbrev Scene (c : Scale) (G : Type) :=
  c.Exterior × c.GraphIndex × (c.Lane → G → Bool)

abbrev View (c : Scale) (G : Type) := Scene c G × c.Lane

abbrev Feed (c : Scale) (R G : Type) :=
  R ⊕ Fin c.dH ⊕ Bus.Pin c.GraphIndex ⊕ G

def outside {c : Scale} {R G : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice)
    (s : View c G) (r : R) : Bool := pick e u s.1.1 r s.2

def phase {c : Scale} {G : Type} (s : View c G) : c.GraphIndex := s.1.2.1

def advice {c : Scale} {G : Type} (s : View c G) : G → Bool := s.1.2.2 s.2

def feed {c : Scale} {R G : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice) :
    Feed c R G → View c G → Bool
  | .inl r, s => outside u e s r
  | .inr (.inl i), s => zbit (s.2 i)
  | .inr (.inr (.inl p)), s => Bus.send (phase s) p
  | .inr (.inr (.inr g)), s => advice s g

def start {c : Scale} {R : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice) (G : Type) :
    Deck (View c G) :=
  ⟨Set.range (feed u e), slideMoves _ _⟩

lemma outside_free {c : Scale} {R G : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice) :
    Cost (start u e G) (outside u e) 0 :=
  MakesAux.sub (by rintro _ ⟨⟨r, _⟩, rfl⟩; exact ⟨.inl r, rfl⟩)

lemma phase_free {c : Scale} {R G : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice) :
    Cost (start u e G) (phase (c := c) (G := G)) 0 :=
  MakesAux.sub (by rintro _ ⟨p, rfl⟩; exact ⟨.inr (.inr (.inl p)), rfl⟩)

lemma advice_free {c : Scale} {R G : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice) :
    Cost (start u e G) (advice (c := c) (G := G)) 0 :=
  MakesAux.sub (by rintro _ ⟨⟨g, _⟩, rfl⟩; exact ⟨.inr (.inr (.inr g)), rfl⟩)

instance slidesStart {c : Scale} {R G : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice) :
    Slides (start u e G) where
  moves := Set.Subset.refl _
  pid_cost := MakesAux.sub (by
    rintro _ ⟨i, rfl⟩
    change Fin (Nat.clog 2 c.H) at i
    have hi : i.val < c.dH := by
      simpa [c.H_eq, Nat.clog_pow 2 _ (by decide)] using i.isLt
    let j : Fin c.dH := ⟨i, hi⟩
    exact ⟨.inr (.inl j), funext fun s => (laneBit s.2 j).symm⟩)

private def unary (p : Bus.Pin SignType) (b : Bool) : SignType :=
  Option.elim p (if b then 1 else 0) (fun _ => if b then -1 else 1)

private lemma unary_prod (s : SignType) :
    let _ : Fintype (Bus.Pin SignType) := inferInstanceAs (Fintype (Option Unit))
    ∏ p, (unary p (Bus.send s p) : ℚ) = (s : ℚ) := by
  let _ : Fintype (Bus.Pin SignType) := inferInstanceAs (Fintype (Option Unit))
  change ∏ p : Option Unit, (unary p (Bus.send s p) : ℚ) = _
  rw [Fintype.prod_option, Fintype.prod_unique]
  cases s <;> simp [unary, Bus.send, signEquiv]

def budget (c : Scale) := c.E / c.H * c.s ^ shield 360

lemma E_div_H_pow2 (c : Scale) :
    c.E / c.H = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [ScaleAux.E_pow2 c, c.H_eq, Nat.pow_div (by omega) (by decide)]

lemma budget_pow2 (c : Scale) :
    budget c = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 360 * c.S) := by
  unfold budget
  rw [shield_eq, E_div_H_pow2 c, c.s_eq, ← pow_mul, mul_comm c.S 360, ← pow_add]

lemma graphSize_pow2 (c : Scale) :
    c.graphSize = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S - c.dH) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  unfold Scale.graphSize Scale.graphExp
  rw [shield_eq, ScaleAux.E_pow2 c, c.s_eq, ← pow_mul, mul_comm c.S 400, ← pow_add,
    c.H_eq, Nat.pow_div (by omega) (by decide)]

lemma compile {c : Scale} {R G : Type} (u : c.Unlane) (e : c.Outer ↪ R × c.Slice)
    [Finite R] [Fintype G] (r : Nat.card R ≤ budget c)
    (g : Nat.card G ≤ budget c) (f : View c G → SignType)
    (cost : Cost (start u e G) f (budget c)) :
    ∃ p : c.Prepared, ∀ x j,
      p.coeff u x j = ∑ a, ∏ l, (f ((x, j, a), l) : ℚ) := by
  let _ : Fintype (Bus.Pin SignType) := inferInstanceAs (Fintype (Option Unit))
  let _ := Fintype.ofFinite (Feed c R G)
  let V := Bus.Pin SignType ⊕ Feed c R G ⊕ Fin (budget c)
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have small : 3 * Nat.card V ≤ c.graphSize := by
    have h1 : Nat.card (Bus.Pin SignType) = 2 := by
      change width SignType = 2
      change width (Option Bool) = 2
      rw [width_option, width_bool]
    have h2 : Nat.card (Bus.Pin c.GraphIndex) ≤ budget c := by
      change width c.GraphIndex ≤ budget c
      rw [SignedAux.width_eq]
      have hclog : Nat.clog 2 (2 * c.graphExp + 1) ≤ 2 * c.h := by
        apply ScaleAux.clog_le_of_le_pow
        unfold Scale.graphExp
        rw [shield_eq, ScaleAux.E_pow2 c, c.s_eq, ← pow_mul, mul_comm c.S 400, ← pow_add]
        have hp : 1 ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S) :=
          pow_pos (by decide : 0 < 2) _
        calc 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S) + 1
            ≤ 4 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S) := by omega
          _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S)) := by rw [pow_add]; ring
          _ ≤ 2 ^ (2 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)
      rw [budget_pow2 c]
      calc Nat.clog 2 (2 * c.graphExp + 1) ≤ 2 * c.h := hclog
        _ = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h3 : c.dH ≤ budget c := by
      rw [budget_pow2 c]
      have hlt := Nat.lt_two_pow_self (n := c.dH)
      exact hlt.le.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
    have h2le : 2 ≤ budget c := by
      rw [budget_pow2 c]
      exact (by decide : 2 ≤ 2 ^ 1).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
    have hV : Nat.card V ≤ 6 * budget c := by
      simp only [V, Feed, Nat.card_sum, Nat.card_fin, h1]
      omega
    rw [graphSize_pow2 c]
    calc 3 * Nat.card V ≤ 18 * budget c := by omega
      _ ≤ 2 ^ 5 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 360 * c.S) := by
          rw [budget_pow2 c]; exact Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (5 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 360 * c.S)) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  obtain ⟨q, b, hq, hb⟩ := clauses (x := feed u e)
    (y := fun p s => Bus.send (f s) p) cost (.refl V)
  let inp (i : Feed c R G) : V := .inr (.inl i)
  let atR : R ↪ V := ⟨fun r => inp (.inl r), by intro _ _ h; cases h; rfl⟩
  let coord : V → Fin c.dH
    | .inr (.inl (.inr (.inl i))) => i
    | _ => ⟨0, by omega⟩
  let flag : V → c.GraphIndex → Bool
    | .inr (.inl (.inr (.inr (.inl p)))) => fun j => Bus.send j p
    | _ => fun _ => false
  have gates (v) : Gates (flag v) (c.h ^ 2) := by
    unfold flag
    split
    · rename_i p
      have h0 : Gates (fun j : c.GraphIndex => Bus.send j p) 0 :=
        CostAux.zero_bool.mpr (.inl ⟨p, rfl⟩)
      exact CostAux.le h0 (Nat.zero_le _)
    · exact CostAux.le (CostAux.const (Deck.own c.GraphIndex) false) (Nat.zero_le _)
  let suggested (v : V) (own xv : Bool) (z : ZMod 2) (jv : Bool) : Bool :=
    match v with
    | .inr (.inl (.inl _)) => xv
    | .inr (.inl (.inr (.inl _))) => zbit z
    | .inr (.inl (.inr (.inr (.inl _)))) => jv
    | _ => own
  let grade : V → Bool → SignType := Sum.elim unary (fun _ _ => 1)
  let N : Net c V := {
    q := q
    small := small
    coord := coord
    flag := flag
    gates := gates
    pin := widen e atR
    sign := fun v own rhs xv z jv =>
      if own = rhs ∧ own = suggested v own xv z jv then grade v own else 0
  }
  obtain ⟨p, hp⟩ := N.compile
  refine ⟨p, fun x j => ?_⟩
  let put a := b (x, j, a)
  let read (d : V → c.Lane → Bool) l g := d (inp (.inr (.inr (.inr g)))) l
  have left a : read (put a) = a := by
    funext l g
    exact ((hq _ _).mpr rfl).1 (.inr (.inr (.inr g))) l
  let req (d : V → c.Lane → Bool) v l :=
    suggested v (d v l) (pick (widen e atR) u x v l) (l (coord v)) (flag v j)
  have req_in d i l : req d (inp i) l = feed u e i ((x, j, read d), l) := by
    rcases i with r | i | p | g
    · exact pick_widen _ _ _ _ r l
    all_goals rfl
  have factor d v l :
      N.factor u x j d v l =
        if d v l = (q v).rhs d l ∧ d v l = req d v l then grade v (d v l) else 0 := rfl
  rw [hp, Net.contraction]
  refine @sum_cert _ _ ?_ _ _ _ put read left ?_ ?_
  · intro a
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro l _
    obtain ⟨hfeed, hobey⟩ := (hq _ (put a)).mpr rfl
    have ok (v) : N.factor u x j (put a) v l = grade v (put a v l) := by
      rw [factor, ite_eq_left]
      refine ⟨congrFun (hobey v) l, ?_⟩
      rcases v with p | i | w
      · rfl
      · change put a (inp i) l = req (put a) (inp i) l
        rw [req_in, left]
        exact hfeed i l
      · rfl
    simp_rw [ok]
    unfold V
    rw [Fintype.prod_sum_type]
    have bv p : put a (.inl p) l = Bus.send (f ((x, j, a), l)) p := hb _ p l
    simpa [grade, bv] using unary_prod (f ((x, j, a), l))
  · intro d h
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at h
    have ok v l : d v l = (q v).rhs d l ∧ d v l = req d v l := by
      by_contra bad
      apply h v l
      rw [factor, ite_eq_right bad]; simp
    apply (hq _ d).mp
    exact ⟨fun i l => (ok _ _).2.trans (req_in d i l),
      fun v => funext fun l => (ok v l).1⟩

/-! ### Program (`Diag/Program.lean`) -/

abbrev Eqn (V : Type) := (V × V) × (Bool → Bool → Bool)

def Sat {V : Type} (p : V → Eqn V) (d : V → Bool) : Prop :=
  ∀ v, d v = (p v).2 (d (p v).1.1) (d (p v).1.2)

def embed {A B : Type} [Finite A] [Finite B] (h : Nat.card A ≤ Nat.card B) : A ↪ B :=
  ((Finite.equivFin A).toEmbedding.trans (Fin.castLEEmb h)).trans
    (Finite.equivFin B).symm.toEmbedding

lemma extend_pos {A B V : Type} [Finite A] [Finite B] [Finite V] (i : A ↪ V)
    (h : Nat.card A + Nat.card B ≤ Nat.card V) :
    ∃ j : A ⊕ B ↪ V, ∀ a, j (.inl a) = i a := by
  let s := Set.range i
  let e : A ⊕ ↥(sᶜ) ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (.refl _)).trans
      (Equiv.Set.sumCompl s)
  have hc := Nat.card_congr e
  rw [Nat.card_sum] at hc
  let j : B ↪ ↥(sᶜ) := embed (by omega)
  exact ⟨((Function.Embedding.refl A).sumMap j).trans e.toEmbedding, fun _ => rfl⟩

lemma program {V α : Type} [Fintype V] [DecidableEq V] [Bus α] [Finite (Bus.Pin α)]
    {n k : ℕ} {f : Bits n → α} (cost : Gates f k)
    (room : width α + (n + k) ≤ Nat.card V)
    (loc : Bus.Pin α ↪ V)
    (D : (V → Bool) → α)
    (get : ∀ d a, (∀ p, d (loc p) = Bus.send a p) → D d = a) :
    ∃ p : V → Eqn V, ∀ w : α → ℚ,
      (∑ d, if Sat p d then w (D d) else 0) = ∑ x, w (f x) := by
  obtain ⟨pos, atOut⟩ := extend_pos (B := Fin n ⊕ Fin k) loc
    (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; exact room)
  have h := MakesAux.pull cost (fun s : Bits n × Unit => s.1)
    (N := slideMoves _ _) (fun _ hx => hx.elim)
  change Makes _ (Signals.pull (signals id) _) _ _ at h
  rw [signals_pull, signals_pull] at h
  obtain ⟨q, b, hq, hb⟩ := clauses (σ := Bits n) (x := fun i s => s.1 i)
    (y := fun p s => Bus.send (f s.1) p)
    (MakesAux.weaken h (by rintro _ ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩)) pos
  let p (v : V) : Eqn V := (((q v).fst, (q v).snd), (q v).op)
  let put x v := b x v ()
  let read (d : V → Bool) i := d (pos (.inr (.inl i)))
  refine ⟨p, fun w => sum_cert put read ?_ ?_ ?_⟩
  · intro x
    exact funext fun i => ((hq x _).mpr rfl).1 i ()
  · intro x
    have ok : Sat p (put x) := fun v => congrFun (((hq x _).mpr rfl).2 v) ()
    have out : D (put x) = f x := get _ _ fun i => by rw [← atOut]; exact hb x i ()
    rw [ite_eq_left ok, out]
  · intro d hd
    have ok : Sat p d := by by_contra h; exact hd (ite_eq_right h)
    have he := (hq (read d) (fun v _ => d v)).mp
      ⟨fun _ _ => rfl, fun v => funext fun _ => ok v⟩
    exact funext fun v => congrFun (congrFun he v) ()

end Diag
end Conjectures.Bsd.FlatsIndstepDiagCloseV1

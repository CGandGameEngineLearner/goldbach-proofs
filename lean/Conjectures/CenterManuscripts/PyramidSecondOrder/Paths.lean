import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Image
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Original formalization. Community results from goldbach-proofs are used
under Apache-2.0. -/

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Directed segments indexed by their sets of sources. -/
namespace PyramidCount
open Finset

variable {I : Type} [DecidableEq I] {E D : I → I → Prop}
  {S T U : Finset I} {x y z : I}

inductive Route (E : I → I → Prop) : Finset I → I → I → Prop
| nil (x : I) : Route E ∅ x x
| cons {x y z : I} {S : Finset I} : x ∉ S → E x y → Route E S y z → Route E (insert x S) x z

lemma Route.start (p : Route E S x y) : x = y ∨ x ∈ S := by
  cases p <;> simp

lemma Route.single (h : E x y) : Route E {x} x y :=
  .cons (notMem_empty _) h (.nil _)

lemma Route.join (p : Route E S x y) (q : Route E T y z) (h : Disjoint S T) :
    Route E (S ∪ T) x z := by
  induction p with
  | nil => simpa
  | cons ha he _ ih =>
    rw [insert_union]
    rw [disjoint_insert_left] at h
    exact .cons (by simp [ha,h.1]) he (ih q h.2)

lemma Route.change (p : Route E S x y) (h : ∀ i ∈ S, ∀ j, E i j → D i j) :
    Route D S x y := by
  induction p with
  | nil => exact .nil _
  | cons ha he _ ih =>
    exact .cons ha (h _ (mem_insert_self ..) _ he)
      (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Route.split (p : Route E S x y) (h : z ∈ S) :
    ∃ T U, S = T ∪ U ∧ Disjoint T U ∧ Route E T x z ∧ Route E U z y := by
  induction p with
  | nil => simp at h
  | @cons a b c V ha he p ih =>
    rcases mem_insert.mp h with rfl|h
    · exact ⟨∅,_,by simp,by simp,.nil _,.cons ha he p⟩
    obtain ⟨T,U,rfl,hd,ht,hu⟩ := ih h
    simp only [mem_union,not_or] at ha
    exact ⟨insert a T,U,by rw [insert_union],disjoint_insert_left.mpr ⟨ha.2,hd⟩,
      .cons ha.1 he ht,hu⟩

lemma Route.rotate (p : Route E S x x) (h : y ∈ S) : Route E S y y := by
  obtain ⟨T,U,rfl,hd,ht,hu⟩ := p.split h
  rw [union_comm]
  exact hu.join ht hd.symm

def Switch (E : I → I → Prop) (S : Finset I) (x y z : I) : Prop :=
  x ∈ S ∧ y ∈ insert z S ∧ z ∉ S ∧ Route E S x z ∧
    ∀ (D : I → I → Prop), (∀ i ∈ S, ∀ j, E i j → D i j) →
      ∀ P : Finset I, Disjoint P S → Route D (insert x P) x y →
        Route D (S ∪ P) x z

lemma switch_one (h : E x y) (hne : x ≠ y) : Switch E {x} x y y := by
  refine ⟨by simp,by simp,by simp [Ne.symm hne],.single h,?_⟩
  intro D _ P _ hp
  simpa using hp

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Simple paths with prescribed edge orientations counted from the end. -/
namespace PyramidCount
open Finset
variable {I : Type} [DecidableEq I] {E : I → I → Prop}
  {S T U : Finset I} {x y z : I} {l : ℕ}

def Pattern (D : ℕ → I → I → Prop) : ℕ → I → I → Finset I → Prop
  | 0, x, y, S => x = y ∧ S = {y}
  | l+1, x, y, S => ∃ a T, x ∉ T ∧ S = insert x T ∧ D l x a ∧ Pattern D l a y T

variable {D : ℕ → I → I → Prop}

lemma Pattern.ends (p : Pattern D l x y S) :
    x ∈ S ∧ y ∈ S ∧ S.card = l+1 ∧ (0 < l → x ≠ y) := by
  induction l generalizing x S with
  | zero => simp [Pattern] at p; simp [p.1,p.2]
  | succ l ih =>
    obtain ⟨a,T,h,rfl,_,hp⟩ := p
    obtain ⟨_,hy,hc,_⟩ := ih hp
    exact ⟨mem_insert_self ..,mem_insert_of_mem hy,by rw [card_insert_of_notMem h,hc],
      fun _ he => h (he.symm ▸ hy)⟩

lemma Pattern.direct (p : Pattern (fun _ => E) l x y S) :
    ∃ T, S = insert y T ∧ y ∉ T ∧ Route E T x y := by
  induction l generalizing x S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨∅,rfl,notMem_empty _,.nil _⟩
  | succ l ih =>
    obtain ⟨a,T,h,rfl,he,hp⟩ := p
    obtain ⟨U,rfl,hy,q⟩ := ih hp
    simp only [mem_insert,not_or] at h
    exact ⟨insert x U,insert_comm ..,by simp [hy,Ne.symm h.1],.cons h.2 he q⟩

def zig (E : I → I → Prop) : ℕ → I → I → Prop
  | 0 => E
  | 1 => fun x y => E y x
  | k+2 => zig E k

omit [DecidableEq I] in
lemma zig_even (l : ℕ) : zig E (2*l) = E := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.mul_succ,zig,ih]

omit [DecidableEq I] in
lemma zig_cases (l : ℕ) : zig E l = E ∨ zig E l = fun x y => E y x := by
  induction l using Nat.twoStepInduction with
  | zero => exact .inl rfl
  | one => exact .inr rfl
  | more l ih _ => exact ih

lemma Pattern.last (p : Pattern (zig E) (l+2) x y S) :
    ∃ b w T, Pattern (zig E) l x b T ∧ S = insert y (insert w T) ∧
      y ∉ insert w T ∧ w ∉ T ∧ E w b ∧ E w y := by
  induction l generalizing x S with
  | zero =>
    obtain ⟨w,_,hx,rfl,hb,_,_,hw,rfl,hy,rfl,rfl⟩ := p
    refine ⟨x,w,{x},⟨rfl,rfl⟩,?_,?_,?_,hb,hy⟩
    · ext; simp; grind
    · simp at *; grind
    · simp at *; grind
  | succ l ih =>
    obtain ⟨a,T,hx,rfl,ha,hp⟩ := p
    obtain ⟨b,w,U,hu,rfl,hy,hw,hb,he⟩ := ih hp
    simp only [mem_insert,not_or] at hx hy
    refine ⟨b,w,insert x U,⟨a,U,hx.2.2,rfl,ha,hu⟩,?_,?_,?_,hb,he⟩
    · ext; simp; grind
    · simp; grind
    · simp; grind

lemma Switch.extend {v a b : I}
    (q : Switch E T a b z) (hv : E x v) (ha : E a v)
    (p : Route E U v y) (p' : Route E U v b) (r : Route E S y a)
    (h : x ∉ U ∪ S ∪ T) (hd : Disjoint U (S ∪ T)) (hs : Disjoint S T)
    (hz : z ∉ insert x (U ∪ S)) (hy : y ∈ S) :
    Switch E (insert x (U ∪ (S ∪ T))) x y z := by
  obtain ⟨haT,_,hzT,t,sw⟩ := q
  refine ⟨by simp, by simp [hy], by simp only [mem_insert,mem_union] at *; grind,
    .cons (by rwa [← union_assoc]) hv (p.join (r.join t hs) hd),?_⟩
  intro D hD P hp hP
  have pu := p'.change (D := D) (fun i hi => hD i (by simp [hi]))
  have ps := r.change (D := D) (fun i hi => hD i (by simp [hi]))
  have pt := sw D (fun i hi => hD i (by simp [hi])) U (disjoint_union_right.mp hd).2
    (.cons (disjoint_left.mp (disjoint_union_right.mp hd).2.symm haT) (hD a (by simp [haT]) _ ha) pu)
  have pd := ps.join pt (disjoint_union_right.mpr ⟨hs,(disjoint_union_right.mp hd).1.symm⟩)
  have pf := hP.join pd (by
    simp only [disjoint_left,mem_insert,mem_union] at h hp ⊢
    grind)
  convert pf using 1
  ext; simp only [mem_insert,mem_union]; grind

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Two nested changes of traversal implement the insertion of a segment. -/
namespace PyramidCount
open Finset
variable {I : Type} [DecidableEq I] {E : I → I → Prop}
  {S T U F : Finset I} {x y z : I} {s k f l : ℕ}

def Links (E : I → I → Prop) (k f : ℕ) : Prop :=
  ∀ (x y : I), x ≠ y → ∀ F : Finset I, F.card ≤ f →
    ∃ S, S.card ≤ k ∧ x ∉ S ∧ y ∉ S ∧ Disjoint S F ∧ Route E (insert x S) x y

def price (k l : ℕ) := 1+l*(2*k+4)

lemma Pattern.peel (p : Pattern (zig E) (4*(l+1)+1) x y S) :
    ∃ v a b w T, Pattern (zig E) (4*l+1) a b T ∧
    S = insert x (insert v (insert y (insert w T))) ∧
    x ∉ insert v (insert y (insert w T)) ∧ v ∉ insert y (insert w T) ∧
    y ∉ insert w T ∧ w ∉ T ∧ E x v ∧ E a v ∧ E w b ∧ E w y := by
  rw [show 4*(l+1)+1 = 4*l+1+2+1+1 by omega] at p
  obtain ⟨v,_,hx,rfl,hv,a,_,hv',rfl,ha,hp⟩ := p
  obtain ⟨b,w,T,ht,rfl,hy,hw,hb,he⟩ := hp.last
  rw [show 4*l+1+2+1 = 2*(2*l+2) by omega,zig_even] at hv
  have hb' (r : ℕ) : zig E (2*r+1) = fun i j => E j i := by
    induction r with
    | zero => rfl
    | succ r ih => rw [show 2*(r+1)+1 = 2*r+1+2 by omega,zig,ih]
  rw [show 4*l+1+2 = 2*(2*l+1)+1 by omega,hb'] at ha
  exact ⟨v,a,b,w,T,ht,rfl,hx,hv',hy,hw,hv,ha,hb,he⟩

lemma link_tail (p : Route E S x y) (hy : y ∉ S) (h : E y z) :
    Route E (insert y S) x z := by
  simpa [union_comm] using p.join (.single h) (by simp [hy])

lemma card_four (a b c d : I) (S : Finset I) :
    (insert a (insert b (insert c (insert d S)))).card ≤ S.card+4 := by
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (Nat.add_le_add_right ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_insert_le ..) 1)) 1)) 1)

set_option maxHeartbeats 800000 in
lemma make_switch (link : Links E k f)
    (p : Pattern (zig E) (4*l+1) x y S)
    (hd : Disjoint S F) (hf : F.card + price k l + 1 ≤ f) :
    ∃ T z, Switch E T x y z ∧ T.card ≤ price k l ∧ Disjoint (insert z T) F := by
  induction l generalizing x y S F with
  | zero =>
    obtain ⟨_,_,hx,rfl,he,heq,rfl⟩ := p
    subst_vars
    refine ⟨{x},_,switch_one he (by simpa using hx),by simp [price],?_⟩
    simpa [disjoint_insert_left,and_comm] using hd
  | succ l ih =>
    obtain ⟨v,a,b,w,V,hp,rfl,hx,hv,hy,hw,ex,ea,eb,ey⟩ := p.peel
    let G := insert x (insert v (insert y (insert w F)))
    have hg : G.card ≤ F.card+4 := card_four ..
    have cg : price k (l+1) = price k l + 2*k+4 := by
      unfold price; rw [Nat.succ_mul]; omega
    have dg : Disjoint V G := by
      simp only [G,disjoint_left,mem_insert] at *
      grind
    obtain ⟨T,z,hq,ht,dt⟩ := ih hp dg (by omega)
    let A := insert z T ∪ G
    have ac : A.card ≤ T.card+1+G.card := (card_union_le ..).trans
      (Nat.add_le_add_right (card_insert_le ..) _)
    have ha := hq.1
    have hya : y ≠ a := by
      simp only [G,disjoint_left,mem_insert] at dt
      grind
    obtain ⟨P,cp,_,hwP,dp,rp⟩ := link v w (by simp at hv; grind) A (by omega)
    obtain ⟨Q,cq,_,_,dq,rq⟩ := link y a hya (P ∪ A) ((card_union_le ..).trans (by omega))
    let U := insert w (insert v P)
    let W := insert y Q
    have hu : U.card ≤ P.card+2 :=
      (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)
    have cw : W.card ≤ Q.card+1 := card_insert_le ..
    have hw' : w ∉ insert v P := by simp at hv; simp [hwP]; grind
    have hpn : Route E U v y := link_tail rp hw' ey
    have hps : Route E U v b := link_tail rp hw' eb
    have size : (insert x (U ∪ (W ∪ T))).card ≤ price k (l+1) := by
      have h1 := card_union_le W T
      have h2 := card_union_le U (W ∪ T)
      have h3 := card_insert_le x (U ∪ (W ∪ T))
      omega
    refine ⟨insert x (U ∪ (W ∪ T)),z,hq.extend ex ea hpn hps rq ?_ ?_ ?_ ?_
      (mem_insert_self ..),size,?_⟩
    all_goals
      simp only [A,G,U,W,disjoint_left,mem_insert,mem_union] at hd dt dp dq hx hv hy hw ⊢
      grind

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Expansion with a separate forbidden set for each path witness. -/
namespace PyramidCount
open Finset
open scoped Classical
noncomputable section

variable {m l g d k f : ℕ} {E : Fin m → Fin m → Prop}
  {D : ℕ → Fin m → Fin m → Prop} {x y : Fin m} {F : Finset (Fin m)}

def Growth (E : Fin m → Fin m → Prop) (g d : ℕ) : Prop :=
  (∀ i, d < (univ.filter (E i)).card) ∧
  ∀ X Y : Finset (Fin m), 0 < X.card → X.card + d ≤ m → m ≤ X.card + Y.card →
    ∃ j ∈ X, 2*g < (Y.filter (fun i => E i j)).card

def layer (D : ℕ → Fin m → Fin m → Prop) (y : Fin m) (F : Finset (Fin m)) (l : ℕ) :=
  univ.filter fun i => ∃ S, Pattern D l i y S ∧ ∀ v ∈ S, v ∈ F → v = y

lemma layer_step (h : Growth (D l) g d) (hf : F.card + l + 1 ≤ g)
    (X : Finset (Fin m)) (hs : X ⊆ layer D y F l) (hx : 0 < X.card)
    (hd : X.card+d ≤ m) :
    X.card + g ≤ (layer D y F (l+1)).card := by
  let A := layer D y F (l+1)
  by_contra! hl
  change A.card < _ at hl
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (min_le_left A.card X.card)
  have hbc : m ≤ X.card + Bᶜ.card := by
    rw [card_compl,Fintype.card_fin,hc]; omega
  obtain ⟨j,hj,hj'⟩ := h.2 X Bᶜ hx hd hbc
  obtain ⟨S,hp,ha⟩ := (mem_filter.mp (hs hj)).2
  have hsub : Bᶜ.filter (fun i => D l i j) ⊆ (A \ B) ∪ (F ∪ S) := by
    intro i hi
    obtain ⟨hb,he⟩ := mem_filter.mp hi
    by_cases hi : i ∈ F ∪ S
    · exact mem_union_right _ hi
    simp only [mem_union,not_or] at hi
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      insert i S,⟨j,S,hi.2,rfl,he,hp⟩,?_⟩,mem_compl.mp hb⟩)
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact fun h => False.elim (hi.1 h)
    exact ha v hv
  have hu := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  rw [card_sdiff_of_subset hB,hc,hp.ends.2.2.1] at hu
  omega

lemma layer_size (h : ∀ l, Growth (D l) g d) (hf : F.card + k + 1 ≤ g)
    (hd : d < m) (hl : l ≤ k) :
    min (1+l*g) (m-d) ≤ (layer D y F l).card := by
  induction l with
  | zero =>
    refine (min_le_left ..).trans ?_
    simp only [Nat.zero_mul,Nat.add_zero]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,{y},⟨rfl,rfl⟩,by simp⟩⟩
  | succ l ih =>
    obtain ⟨X,hs,hx⟩ := exists_subset_card_eq (ih (by omega))
    have hh := layer_step (h l) (by omega : F.card+l+1 ≤ g) X hs (by omega) (by omega)
    rw [Nat.succ_mul]
    omega

lemma patterned_path (h : ∀ l, Growth (D l) g d)
    (hf : F.card + k + 2 ≤ g) (hd : d < m) (hk : m ≤ k*g) (hne : x ≠ y) :
    ∃ S, Pattern D (k+1) x y S ∧ ∀ v ∈ S, v ∈ F → v = x ∨ v = y := by
  let A := layer D y (insert x F) k
  have hA : m-d ≤ A.card := by
    have h' := layer_size (y := y) h
      (show (insert x F).card + k + 1 ≤ g by have := card_insert_le x F; omega) hd le_rfl
    rwa [min_eq_right (by omega)] at h'
  have hz : ∃ j ∈ A, D k x j := by
    by_contra! hn
    have hs : univ.filter (D k x) ⊆ Aᶜ := by
      intro j hj
      exact mem_compl.mpr fun hj' => hn j hj' (mem_filter.mp hj).2
    have hc := (h k).1 x |>.trans_le (card_le_card hs)
    rw [card_compl,Fintype.card_fin] at hc
    omega
  obtain ⟨j,hj,he⟩ := hz
  obtain ⟨S,hp,ha⟩ := (mem_filter.mp hj).2
  refine ⟨insert x S,⟨j,S,fun hx => hne (ha x hx (mem_insert_self ..)),rfl,he,hp⟩,?_⟩
  intro v hv hv'
  exact (mem_insert.mp hv).imp_right fun hv => ha v hv (mem_insert_of_mem hv')

lemma get_links (h : Growth E g d) (hf : f+k+2 ≤ g) (hd : d < m) (hk : m ≤ k*g) :
    Links E k f := by
  intro x y hne F hF
  obtain ⟨S,hp,ha⟩ := patterned_path (D := fun _ => E) (fun _ => h)
    (show F.card+k+2 ≤ g by omega) hd hk hne
  have hc := hp.ends.2.2.1
  obtain ⟨T,rfl,hy,p⟩ := hp.direct
  cases p with
  | nil => contradiction
  | @cons x a y T hx he q =>
    rw [card_insert_of_notMem hy,card_insert_of_notMem hx] at hc
    refine ⟨T,by omega,hx,fun h => hy (mem_insert_of_mem h),?_,.cons hx he q⟩
    simp only [disjoint_left,mem_insert] at ha hy ⊢
    grind

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
A sequence of switches can offer a choice of entry and exit labels. -/
namespace PyramidCount
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] {E D : I → I → Prop}
  {S T U F : Finset I} {x y z w v c : I} {W : Finset (I × I)}

def Free (E D : I → I → Prop) (S : Finset I) :=
  ∀ i ∈ S, ∀ j, E i j → D i j

omit [DecidableEq I] in
lemma Free.sub (h : Free E D S) (hs : T ⊆ S) : Free E D T :=
  fun i hi => h i (hs hi)

def missed (E : I → I → Prop) (W : Finset (I × I)) (x y : I) :=
  W.filter fun p => ¬(E x p.1 ∧ E p.2 y)

def Slot (E : I → I → Prop) (S : Finset I) (c z : I) (W : Finset (I × I)) : Prop :=
  z ∉ S ∧ Route E S c z ∧
    ∀ (D : I → I → Prop), Free E D S →
      ∀ (a b : I), (a,b) ∉ W → (∀ j, E b j → D b j) →
        ∀ P, b ∉ P → Disjoint (insert b P) S → Route D P a b →
          Route D (S ∪ insert b P) c z

lemma Slot.blank [Fintype I] (c : I) : Slot E ∅ c c univ :=
  ⟨notMem_empty _,.nil _,fun _ _ _ _ h => False.elim (h (mem_univ _))⟩

lemma Slot.concat (h : Slot E S c z W) (p : Route E U z x)
    (hd : Disjoint S U) (hx : x ∉ S ∪ U) : Slot E (S ∪ U) c x W := by
  refine ⟨hx,h.2.1.join p hd,?_⟩
  intro D hf a b hw hb P hp hs q
  rw [disjoint_union_right] at hs
  have r := h.2.2 D (hf.sub subset_union_left) a b hw hb P hp hs.1 q
  rw [union_right_comm]
  exact r.join (p.change (hf.sub subset_union_right)) (disjoint_union_left.mpr ⟨hd,hs.2⟩)

set_option maxHeartbeats 400000 in
lemma Slot.add (h : Slot E S c x W) (t : Switch E T x y w)
    (hd : Disjoint (insert w T) S) : Slot E (S ∪ T) c w (missed E W x y) := by
  obtain ⟨hx,_,hw,r,sw⟩ := t
  rw [disjoint_insert_left] at hd
  refine ⟨by simp [hw,hd.1],h.2.1.join r hd.2.symm,?_⟩
  intro D hf a b ha hb P hp hs q
  rw [disjoint_union_right] at hs
  by_cases hm : (a,b) ∈ W
  · have he : E x a ∧ E b y := by
      by_contra hn
      exact ha (mem_filter.mpr ⟨hm,hn⟩)
    have p := h.2.1.change (hf.sub subset_union_left)
    have ht := sw D (hf.sub subset_union_right) (insert b P) hs.2
      (.cons (disjoint_left.mp hs.2.symm hx) (hf _ (mem_union_right _ hx) a he.1)
        (link_tail q hp (hb _ he.2)))
    rw [union_assoc]
    exact p.join ht (disjoint_union_right.mpr ⟨hd.2.symm,hs.1.symm⟩)
  · have p := h.2.2 D (hf.sub subset_union_left) a b hm hb P hp hs.1 q
    rw [union_right_comm]
    exact p.join (r.change (hf.sub subset_union_right)) (disjoint_union_left.mpr ⟨hd.2.symm,hs.2⟩)

def supply (k l : ℕ) := k + 1 + price k l

variable {k l f : ℕ}

set_option maxHeartbeats 600000 in
lemma extend_slot (link : Links E k f)
    (h : Slot E S c z W) (ds : Disjoint (insert z S) F)
    (pat : ∀ G : Finset I, G.card + price k l + 1 ≤ f → x ∉ G → y ∉ G →
      ∃ V, Pattern (zig E) (4*l+1) x y V ∧ Disjoint V G)
    (hx : x ∉ insert z S ∪ F) (hy : y ∉ insert z S ∪ F)
    (size : S.card + F.card + supply k l + 1 ≤ f) :
    ∃ T w, Slot E T c w (missed E W x y) ∧ Disjoint (insert w T) F ∧
      T.card ≤ S.card + supply k l ∧ insert z S ⊆ T := by
  let G := insert z S ∪ F
  have hg : G.card ≤ S.card + 1 + F.card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_insert_le ..) _)
  unfold supply at *
  obtain ⟨V,p,dv⟩ := pat G (by omega) hx hy
  obtain ⟨T,w,t,ct,dt⟩ := make_switch link p dv (by omega)
  have hw := t.2.2.1
  have ht := t.1
  have hzx : z ≠ x := by simp at hx; grind
  have hc := card_union_le (insert w T) G
  rw [card_insert_of_notMem hw] at hc
  obtain ⟨U,cu,hz,hxu,du,q⟩ := link z x hzx (insert w T ∪ G) (by omega)
  have h1 := card_insert_le z U
  have h2 := card_union_le S (insert z U)
  have h3 := card_union_le (S ∪ insert z U) T
  have hzs := h.1
  refine ⟨_,w,(h.concat q ?_ ?_).add t ?_,?_,by omega,by intro i hi; simp at hi ⊢; grind⟩
  all_goals
    simp only [G,disjoint_left,mem_insert,mem_union] at ds du dt hx ⊢
    grind

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Selecting the ends of the switches by two successive averages. -/
namespace PyramidCount
open Finset Real
open scoped Classical
noncomputable section
variable {m f d g k l t r : ℕ} {E : Fin m → Fin m → Prop} {p : ℝ}

lemma choose_end {J : Type} (A : Finset (Fin m)) (W : Finset J)
    (B : Fin m → J → Prop) (hp : 0 < p) (hm : 0 < m) (ha : A.Nonempty)
    (h : ∀ j, (m:ℝ) ≤ p * (A.filter (fun i => B i j)).card) :
    ∃ i ∈ A, (W.card:ℝ) ≤ p * (W.filter (B i)).card := by
  obtain ⟨i,hi,hmx⟩ := exists_max_image A (fun i => (W.filter (B i)).card) ha
  refine ⟨i,hi,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ))
  calc
    (W.card:ℝ)*m = ∑ _j ∈ W, (m:ℝ) := by simp
    _ ≤ ∑ j ∈ W, p * (A.filter (fun u => B u j)).card := sum_le_sum fun j _ => h j
    _ = p * ∑ u ∈ A, ((W.filter (B u)).card:ℝ) := by
      rw [← mul_sum]
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      rw [sum_comm]
    _ ≤ p * ∑ _u ∈ A, ((W.filter (B i)).card:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => by exact_mod_cast hmx u hu) hp.le
    _ ≤ p * (W.filter (B i)).card * m := by
      rw [sum_const,nsmul_eq_mul,mul_left_comm, mul_comm (A.card:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_finset_fin_le A) (by positivity)

structure Network (E : Fin m → Fin m → Prop) (f k l : ℕ) (p : ℝ) : Prop where
  pos : 0 < p
  large : f+2 < m
  reach : Links E k f
  alt : ∀ x y, x ≠ y → ∀ G : Finset (Fin m), G.card + price k l + 1 ≤ f →
    x ∉ G → y ∉ G → ∃ V, Pattern (zig E) (4*l+1) x y V ∧ Disjoint V G
  many : ∀ A : Finset (Fin m), A.card ≤ f+1 → ∀ i,
    (m:ℝ) ≤ p * (Aᶜ.filter (E i)).card ∧
    (m:ℝ) ≤ p * (Aᶜ.filter (fun j => E j i)).card

lemma Network.pick (h : Network E f k l p)
    (A : Finset (Fin m)) (ha : A.card ≤ f) (W : Finset (Fin m × Fin m)) :
    ∃ x y, x ∉ A ∧ y ∉ A ∧ x ≠ y ∧
      ((missed E W x y).card : ℝ) ≤ W.card * exp (-(1/p^2)) := by
  have hm := h.large
  have hp := h.pos
  have he (S : Finset (Fin m)) (hs : S.card ≤ f+1) : Sᶜ.Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin]; omega
  obtain ⟨x,hx,hh⟩ := choose_end Aᶜ W (fun i j => E i j.1) hp (by omega)
    (he A (by omega)) (fun j => (h.many A (by omega) j.1).2)
  have hax : (insert x A).card ≤ f+1 := (card_insert_le ..).trans (by omega)
  obtain ⟨y,hy,hh'⟩ := choose_end (insert x A)ᶜ (W.filter fun j => E x j.1)
    (fun i j => E j.2 i) hp (by omega) (he _ hax) (fun j => (h.many _ hax j.2).1)
  simp only [mem_compl,mem_insert,not_or] at hy
  refine ⟨x,y,mem_compl.mp hx,hy.2,Ne.symm hy.1,?_⟩
  rw [filter_filter] at hh'
  have hc := card_filter_add_card_filter_not (s := W) (fun j => E x j.1 ∧ E j.2 y)
  have hb : (W.card:ℝ)/p^2 ≤ (W.filter (fun j => E x j.1 ∧ E j.2 y)).card := by
    rw [div_le_iff₀ (by positivity),sq,mul_comm,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hh' hp.le)
  have hc' := congrArg Nat.cast (α := ℕ) (β := ℝ) hc
  rw [Nat.cast_add] at hc'
  unfold missed
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  rw [mul_add,mul_one,mul_neg,← mul_div_assoc,mul_one]
  linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
A reserved chain with room for an ordered sequence of insertions. -/
namespace PyramidCount
open Finset Real
open scoped Classical
noncomputable section

variable {m f k l t r : ℕ} {E : Fin m → Fin m → Prop} {p : ℝ}
  {F S : Finset (Fin m)} {x y : Fin m}

def Bank (E : Fin m → Fin m → Prop) :
    ℕ → Finset (Fin m) → Fin m → Fin m → Prop
  | 0,S,x,y => S = ∅ ∧ x = y
  | r+1,S,x,y => ∃ T U z, S = T ∪ U ∧ Disjoint T U ∧ Slot E T x z ∅ ∧ Bank E r U z y

lemma Bank.normal (h : Bank E r S x y) : Route E S x y := by
  induction r generalizing S x with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact .nil _
  | succ r ih =>
    obtain ⟨T,U,z,rfl,hd,ht,hu⟩ := h
    exact ht.2.1.join (ih hu) hd

lemma Network.loop (h : Network E f k l p) (hx : x ∉ F)
    (hf : F.card + t * supply k l + 1 ≤ f) :
    ∃ S z W, Slot E S x z W ∧ Disjoint (insert z S) F ∧
      S.card ≤ t * supply k l ∧ (0 < t → x ∈ S) ∧
      (W.card:ℝ) ≤ (m:ℝ)^2 * exp (t * (-(1/p^2))) := by
  induction t with
  | zero =>
    exact ⟨∅,x,univ,.blank x,by simp [hx],by simp,by simp,
      by simp [Fintype.card_prod,sq]⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hf ⊢
    obtain ⟨S,z,W,hs,ds,cs,hsx,hw⟩ := ih (by omega)
    have hc := card_union_le (insert z S) F
    rw [card_insert_of_notMem hs.1] at hc
    obtain ⟨a,b,ha,hb,hab,hw'⟩ := h.pick (insert z S ∪ F) (by omega) W
    obtain ⟨T,w,ht,dt,ct,hsub⟩ := extend_slot h.reach hs ds (h.alt a b hab) ha hb (by omega)
    refine ⟨T,w,_,ht,dt,by omega,?_,?_⟩
    · intro _
      exact hsub (mem_insert.mpr hs.2.1.start)
    · rw [Nat.cast_succ,add_mul,one_mul,exp_add,← mul_assoc]
      exact hw'.trans (mul_le_mul_of_nonneg_right hw (exp_pos _).le)

lemma Network.bank (h : Network E f k l p) (hx : x ∉ F)
    (ht : 0 < t) (hc : (m:ℝ)^2 * exp (t * (-(1/p^2))) < 1)
    (hf : F.card + r * (t * supply k l) + 1 ≤ f) :
    ∃ S z, Bank E r S x z ∧ Disjoint (insert z S) F ∧ z ∉ S ∧
      S.card ≤ r * (t * supply k l) ∧ (0 < r → x ∈ S) := by
  induction r generalizing x F with
  | zero => exact ⟨∅,x,⟨rfl,rfl⟩,by simp [hx],by simp,by simp,by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hf ⊢
    obtain ⟨T,y,W,hs,ds,cs,hsx,hw⟩ := h.loop hx (t := t) (by omega)
    have h0 : W = ∅ := by
      apply card_eq_zero.mp
      have he : W.card < 1 := by exact_mod_cast hw.trans_lt hc
      omega
    subst W
    rw [disjoint_insert_left] at ds
    obtain ⟨U,z,hu,du,hz,cu,_⟩ := ih (x := y) (F := T ∪ F)
      (by simp [hs.1,ds.1]) (by have := card_union_le T F; omega)
    rw [disjoint_union_right,disjoint_insert_left,disjoint_insert_left] at du
    refine ⟨T ∪ U,z,⟨T,U,y,rfl,du.1.2.symm,hs,hu⟩,?_,by simp [hz,du.1.1],
      (card_union_le ..).trans (by omega),fun _ => mem_union_left _ (hsx ht)⟩
    exact disjoint_insert_left.mpr ⟨du.2.1,disjoint_union_left.mpr ⟨ds.2,du.2.2⟩⟩

def Reserve (E : Fin m → Fin m → Prop) (r : ℕ) (S : Finset (Fin m)) :=
  ∃ x y T U, S = T ∪ U ∧ Disjoint T U ∧ Bank E r T x y ∧ Route E U y x

theorem Network.reserve (h : Network E f k l p)
    (ht : 0 < t) (hc : (m:ℝ)^2 * exp (t * (-(1/p^2))) < 1)
    (hr : 0 < r) (hf : r * (t * supply k l) + k + 1 ≤ f) :
    ∃ S, Reserve E r S ∧ S.card ≤ f := by
  have hm := h.large
  let x : Fin m := ⟨0,by omega⟩
  obtain ⟨T,y,ht',_,hy,ct,hm⟩ := h.bank (notMem_empty x) ht hc
    (r := r) (by rw [card_empty]; omega)
  obtain ⟨U,cu,_,_,du,q⟩ := h.reach y x (fun he => hy (he.symm ▸ hm hr)) T (by omega)
  have := card_insert_le y U
  exact ⟨_,⟨x,y,T,insert y U,rfl,(disjoint_insert_left.mpr ⟨hy,du⟩).symm,ht',q⟩,
    (card_union_le ..).trans (by omega)⟩

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Cut a single permutation orbit at its return edge. -/
namespace PyramidCount
open Finset

variable {I J : Type} [DecidableEq I] [DecidableEq J] {σ : Equiv.Perm I}
  {a b : I} {P X : Finset I} {E : I → I → Prop} {D : J → J → Prop}

def step (σ : Equiv.Perm I) (a b : I) := σ a = b

lemma Route.map (p : Route E P a b) (u : I ↪ J) (h : ∀ i ∈ P, ∀ j, E i j → D (u i) (u j)) :
    Route D (P.map u) (u a) (u b) := by
  induction p with
  | nil => rw [map_empty]; exact .nil _
  | cons hx he _ ih =>
    rw [map_insert]
    exact .cons (by simpa using hx) (h _ (mem_insert_self ..) _ he)
      (ih fun i hi => h _ (mem_insert_of_mem hi))

lemma Route.trace (p : Route (step σ) P a b) :
    insert a (P.map σ.toEmbedding) = insert b P := by
  induction p with
  | nil => simp
  | @cons x y z S _ he _ ih =>
    change σ x = y at he
    subst y
    rw [map_insert, Equiv.coe_toEmbedding, ih,insert_comm]

lemma grow_orbit {b : I} {P : Finset I} (h : ∀ i ∈ X, σ i ∈ X)
    (p : Route (step σ) P a b) (hb : b ∉ P) (hs : insert b P ⊆ X) :
    ∃ Q z, Route (step σ) Q a z ∧ z ∉ Q ∧ σ z = a ∧ insert z Q ⊆ X := by
  by_cases he : σ b = a
  · exact ⟨P,b,p,hb,he,hs⟩
  have hn : σ b ∉ insert b P := by
    rw [← p.trace]
    simpa [he] using hb
  have q : Route (step σ) (insert b P) a (σ b) := by
    simpa [union_comm] using p.join (.single (show step σ b (σ b) from rfl)) (by simp [hb])
  exact grow_orbit h q hn (insert_subset (h b (hs (mem_insert_self ..))) hs)
termination_by X.card - P.card
decreasing_by
  have := card_le_card hs
  rw [card_insert_of_notMem hb] at *
  omega

lemma orbit_split (h : ∀ i ∈ X, σ i ∈ X) (hx : X.Nonempty) :
    ∃ P Y a b, X = insert b P ∪ Y ∧ Disjoint (insert b P) Y ∧ b ∉ P ∧
      Route (step σ) P a b ∧ σ b = a ∧ ∀ i ∈ Y, σ i ∈ Y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨P,b,hp,hb,he,hs⟩ := grow_orbit h (.nil a) (notMem_empty _) (by simpa)
  refine ⟨P,X \ insert b P,a,b,(union_sdiff_of_subset hs).symm,by simp [disjoint_left]; grind,
    hb,hp,he,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨h i hi,?_⟩
  have heq : (insert b P).map σ.toEmbedding = insert b P := by
    rw [map_insert,Equiv.coe_toEmbedding,he,hp.trace]
  rw [← heq]
  simpa using hn

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
A cut lower bound supplies all the short directed and alternating paths. -/
namespace PyramidCount
open Finset
open scoped Classical
noncomputable section
variable {m d g f l : ℕ} {H : ℝ} {E : Fin m → Fin m → Prop}

def DenseArcs (E : Fin m → Fin m → Prop) (H : ℝ) :=
  ∀ X Y : Finset (Fin m), m ≤ X.card + Y.card →
    (X.card:ℝ)*Y.card/4 ≤ H * ∑ i ∈ X, ∑ j ∈ Y, if E i j then (1:ℝ) else 0

lemma DenseArcs.rev (h : DenseArcs E H) : DenseArcs (fun i j => E j i) H := by
  intro X Y hc
  rw [sum_comm,mul_comm (X.card:ℝ)]
  exact h Y X (by omega)

lemma DenseArcs.out (h : DenseArcs E H) (hp : 0 < H) (hd : 8*(d:ℝ)*H ≤ m)
    (i : Fin m) : 2*d ≤ (univ.filter (E i)).card := by
  have hb := h {i} univ (by simp)
  simp only [card_singleton,Nat.cast_one,one_mul,card_univ,Fintype.card_fin,
    sum_singleton,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hb
  suffices 2*(d:ℝ) ≤ (univ.filter (E i)).card by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hp
  linarith

lemma DenseArcs.expand (h : DenseArcs E H) (hp : 0 < H) (hd : 8*(d:ℝ)*H ≤ m)
    (hd' : 0 < d) (hg : 8*(g:ℝ)*H < d) : Growth E g d := by
  refine ⟨fun i => lt_of_lt_of_le (by omega : d < 2*d) (h.out hp hd i),?_⟩
  intro X Y hx hx' hy
  by_contra! hn
  have hu : (∑ j ∈ X, ∑ i ∈ Y, if E i j then (1:ℝ) else 0) ≤ X.card * (2*(g:ℝ)) := by
    convert sum_le_sum (s := X) (f := fun j => ∑ i ∈ Y, if E i j then (1:ℝ) else 0)
      (g := fun _ => 2*(g:ℝ)) ?_ using 1
    · rw [sum_const,nsmul_eq_mul]
    intro j hj
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hn j hj
  have hl := h.rev X Y hy
  have hc : (d:ℝ) ≤ Y.card := by exact_mod_cast (by omega : d ≤ Y.card)
  have hb := mul_lt_mul_of_pos_left (hg.trans_le hc) (by positivity : 0 < (X.card:ℝ))
  linarith [mul_le_mul_of_nonneg_left hu hp.le]

lemma DenseArcs.many (h : DenseArcs E H) (hp : 0 < H) (hd : 8*(d:ℝ)*H ≤ m)
    (hd' : (m:ℝ) ≤ 16*d*H) (A : Finset (Fin m)) (ha : A.card ≤ d) (i : Fin m) :
    (m:ℝ) ≤ 16*H*(Aᶜ.filter (E i)).card := by
  have hs : univ.filter (E i) ⊆ A ∪ Aᶜ.filter (E i) := by
    intro j hj
    simp only [mem_filter,mem_union,mem_compl] at hj ⊢
    grind
  have hc := (h.out hp hd i).trans ((card_le_card hs).trans (card_union_le ..))
  have hd'' : (d:ℝ) ≤ (Aᶜ.filter (E i)).card := by
    exact_mod_cast (by omega : d ≤ (Aᶜ.filter (E i)).card)
  linarith [mul_le_mul_of_nonneg_right hd'' hp.le]

lemma DenseArcs.network (h : DenseArcs E H) (hp : 0 < H) (hd : 8*(d:ℝ)*H ≤ m)
    (hd' : (m:ℝ) ≤ 16*d*H) (hf : f+1 ≤ d) (hm : d+1 < m)
    (hg : 8*(g:ℝ)*H < d) (hs : f+4*l+2 ≤ g) (hk : m ≤ 4*l*g) :
    Network E f (4*l) l (16*H) := by
  have he := h.expand hp hd (by omega : 0 < d) hg
  refine ⟨by positivity, by omega,get_links he hs (by omega) hk,?_,
    fun A ha i => ⟨h.many hp hd hd' A (ha.trans hf) i,h.rev.many hp hd hd' A (ha.trans hf) i⟩⟩
  intro x y hne G hc hx hy
  have hz (j : ℕ) : Growth (zig E j) g d := by
    rcases zig_cases (E := E) j with hh|hh <;> rw [hh]
    · exact he
    exact h.rev.expand hp hd (by omega : 0 < d) hg
  obtain ⟨V,p,hv⟩ := patterned_path hz (F := G) (by omega) (by omega) hk hne
  exact ⟨V,p,disjoint_left.mpr fun i hi hi' => by
    rcases hv i hi hi' with rfl|rfl <;> contradiction⟩

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Explicit choices for the number of switches, path lengths and reserve. -/
namespace PyramidCount
open Real
noncomputable section

variable {m f d l t r b : ℕ} {H : ℝ}

lemma ceil_pair {a : ℝ} (ha : 1 ≤ a) :
    a ≤ (⌈a⌉₊:ℝ) ∧ (⌈a⌉₊:ℝ) ≤ 2*a :=
  ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (show 0 ≤ a by linarith)]⟩

lemma layer_numbers (hh : 200000 ≤ H) (hd : 8*(d:ℝ)*H ≤ m)
    (hd' : (m:ℝ) ≤ 16*d*H)
    (hf : (f:ℝ)*H^3 ≤ m) (hf' : (m:ℝ) ≤ 2*f*H^3)
    (hf0 : 100*H^3 ≤ f)
    (hl : H^3 ≤ l) (hl' : (l:ℝ) ≤ 2*H^3) :
    f+1 ≤ d ∧ d+1 < m ∧ 8*((4*f:ℕ):ℝ)*H < d ∧ f+4*l+2 ≤ 4*f ∧ m ≤ 4*l*(4*f) := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H^3 := one_le_pow₀ (by linarith)
  have fp : 0 < (f:ℝ) := by linarith
  have ha : 8*(4*(f:ℝ))*H < d := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 16*H)
    linarith [mul_lt_mul_of_pos_left (show 512 < H by linarith)
      (show 0 < (f:ℝ)*H^2 by positivity)]
  have hb : (f:ℝ) + 1 ≤ d := by nlinarith
  have hc : (d:ℝ) + 1 < m := by nlinarith
  refine ⟨by exact_mod_cast hb,by exact_mod_cast hc,by push_cast; assumption,?_,?_⟩
  · exact_mod_cast (show (f:ℝ) + 4*l + 2 ≤ 4*f by linarith)
  exact_mod_cast (show (m:ℝ) ≤ 4*l*(4*f) by nlinarith [mul_le_mul_of_nonneg_left hl fp.le])

lemma slot_numbers (hh : 200000 ≤ H) (hf' : (m:ℝ) ≤ 2*f*H^3)
    (hf0 : 100*H^3 ≤ f) (hl' : (l:ℝ) ≤ 2*H^3)
    (ht : (t:ℝ) ≤ 2*H^4) (hr : (r:ℝ)*H^15 ≤ 2*m) :
    r*(t*supply (4*l) l) + 4*l + 1 ≤ f := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H^3 := one_le_pow₀ (by linarith)
  have h2 : H^3 ≤ H^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have h3 : (l:ℝ)^2 ≤ 4*H^6 := by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2]
  have hs : (supply (4*l) l : ℝ) ≤ 100*H^6 := by
    unfold supply price
    push_cast
    linarith
  have hu : (t:ℝ)*supply (4*l) l ≤ 200*H^10 := by
    refine (mul_le_mul ht hs (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hv : (r:ℝ)*200*H^10 ≤ (f:ℝ)/2 := by
    apply le_of_mul_le_mul_right _ (show 0 < H^5 by positivity)
    have hh' : 1600 ≤ H^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh' (show 0 ≤ (f:ℝ)*H^3 by positivity)]
  exact_mod_cast (show (r:ℝ)*(t*supply (4*l) l)+4*l+1 ≤ f by
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) r)])

lemma slot_decay (hm : 0 < m) (hh : 200000 ≤ H) (hl : log m ≤ H)
    (ht : H^4 ≤ (t:ℝ)) :
    (m:ℝ)^2 * exp (t * (-(1/(16*H)^2))) < 1 := by
  have hp : 0 < H := by linarith
  rw [← exp_log (by positivity : 0 < (m:ℝ)^2),← exp_add,← exp_zero,exp_lt_exp,log_pow]
  push_cast
  rw [mul_neg,← mul_div_assoc,exp_zero,mul_one]
  have h : 2*H < (t:ℝ)/(16*H)^2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right (show 512 < H by linarith) (pow_pos hp 3)]
  linarith


lemma orbit_budget (hh : 200000 ≤ H) (ht : 64*H^65 ≤ m)
    (hb : H^16 ≤ (b:ℝ)) (hb' : (b:ℝ) ≤ 2*H^16)
    (hr : (m:ℝ) ≤ r*H^15) :
    m + (b*b+b*b)*b ≤ r*b := by
  have hp : 0 < H := by linarith
  have h1 : (b:ℝ)^3 ≤ 8*H^48 := by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hb' 3]
  have h2 : H^48 ≤ H^65 := pow_le_pow_right₀ (by linarith) (by decide)
  have h3 : 2*(m:ℝ) ≤ r*b := by
    linarith [mul_le_mul_of_nonneg_right hr hp.le, mul_le_mul_of_nonneg_left hb
      (Nat.cast_nonneg (α := ℝ) r),mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]
  exact_mod_cast (show (m:ℝ) + (b*b+b*b)*b ≤ r*b by linarith)

set_option maxRecDepth 4096 in
lemma reserve_size (hh : 200000 ≤ H) (ht : 64*H^65 ≤ m) :
    ∃ f r : ℕ, (f:ℝ)*H^3 ≤ m ∧ (m:ℝ) ≤ 2*f*H^3 ∧ 100*H^3 ≤ f ∧
    (m:ℝ) ≤ r*H^15 ∧ (r:ℝ)*H^15 ≤ 2*m ∧ r ≤ f ∧ 0 < r := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have h2 : 200*H^6 ≤ m := by
    linarith [mul_le_mul_of_nonneg_right hh (pow_pos hp 6).le,
      pow_le_pow_right₀ h1 (by decide : 7 ≤ 65),pow_pos hp 6]
  let f := ⌊(m:ℝ)/H^3⌋₊
  let r := ⌈(m:ℝ)/H^15⌉₊
  have hf : (f:ℝ)*H^3 ≤ m := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hm : (m:ℝ) < (f+1)*H^3 := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hf' : 100*H^3 ≤ f := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 3)
    linarith [pow_le_pow_right₀ h1 (by decide : 3 ≤ 6),pow_pos hp 6]
  have hx : H^15 ≤ m := by
    linarith only [ht,pow_le_pow_right₀ h1 (by decide : 15 ≤ 65),pow_pos hp 65]
  obtain ⟨hr,hr'⟩ := ceil_pair (show 1 ≤ (m:ℝ)/H^15 by rw [le_div_iff₀ (by positivity),one_mul]; exact hx)
  have hr0 : (m:ℝ) ≤ r*H^15 := (div_le_iff₀ (by positivity)).mp hr
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hr'
  change (r:ℝ)*H^15 ≤ 2*m at hr'
  have hf0 : (m:ℝ) ≤ 2*f*H^3 := by
    linarith [mul_le_mul_of_nonneg_right hf' (pow_pos hp 3).le,
      pow_le_pow_right₀ h1 (by decide : 3 ≤ 6),pow_pos hp 6]
  have hrf : (r:ℝ) ≤ f := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 15)
    have he : 4*H^3 ≤ H^15 := by
      linarith [mul_le_mul_of_nonneg_right hh (pow_pos hp 3).le,
        pow_le_pow_right₀ h1 (by decide : 4 ≤ 15),pow_pos hp 3]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) f)]
  refine ⟨f,r,hf,hf0,hf',hr0,hr',by exact_mod_cast hrf,?_⟩
  by_contra! he
  rw [show r = 0 by omega,Nat.cast_zero,zero_mul] at hr0
  linarith [pow_pos hp 15]

end
end PyramidCount

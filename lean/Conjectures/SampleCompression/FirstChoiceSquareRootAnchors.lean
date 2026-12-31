import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Prod

section
namespace AnchorSet
open Finset
noncomputable section

structure Pool (X A : Type*) where
  S : Finset X
  deck : Finset A
  bad : X → A → Prop
  cut : X → A → Prop
  seen : Finset X → A → Prop
  mono : ∀ {K T : Finset X}, K ⊆ T → ∀ {a}, seen K a → seen T a

namespace Pool
variable {X A : Type*} (P : Pool X A)
  {K T : Finset X} {V U : Finset A} {x : X} {a : A} {k n b : ℕ}

def live (K : Finset X) : Finset A := by
  classical
  exact P.deck.filter (fun a => ∀ x ∈ K, ¬P.cut x a)

def errors (V : Finset A) (x : X) : Finset A := by
  classical
  exact V.filter (P.bad x)

def paid (V : Finset A) (x : X) : Finset A := by
  classical
  exact (P.errors V x).filter (P.cut x)

def debt (V : Finset A) (x : X) : Finset A := by
  classical
  exact (P.errors V x).filter fun a => ¬P.cut x a

@[simp] lemma mem_live : a ∈ P.live K ↔ a ∈ P.deck ∧ ∀ x ∈ K, ¬P.cut x a := by
  classical
  exact mem_filter

@[simp] lemma mem_errors : a ∈ P.errors V x ↔ a ∈ V ∧ P.bad x a := by
  classical
  exact mem_filter

@[simp] lemma mem_paid : a ∈ P.paid V x ↔ (a ∈ V ∧ P.bad x a) ∧ P.cut x a := by
  classical
  simp only [paid,mem_filter,mem_errors]

@[simp] lemma mem_debt : a ∈ P.debt V x ↔ (a ∈ V ∧ P.bad x a) ∧ ¬P.cut x a := by
  classical
  simp only [debt,mem_filter,mem_errors]

lemma split_cost (V : Finset A) (x : X) :
    (P.paid V x).card + (P.debt V x).card = (P.errors V x).card := by
  classical
  exact card_filter_add_card_filter_not (P.cut x)

lemma debt_mono (sub : V ⊆ U) (x : X) : P.debt V x ⊆ P.debt U x := by
  intro a ha
  obtain ⟨⟨m,h⟩,ne⟩ := P.mem_debt.mp ha
  exact P.mem_debt.mpr ⟨⟨sub m,h⟩,ne⟩

lemma debt_union [DecidableEq A] (V U : Finset A) (x : X) :
    (P.debt (V ∪ U) x).card ≤ (P.debt V x).card + (P.debt U x).card := by
  have eq : P.debt (V ∪ U) x = P.debt V x ∪ P.debt U x := by
    ext
    simp only [mem_union,mem_debt]
    tauto
  rw [eq]
  exact card_union_le _ _

lemma live_mono (sub : K ⊆ T) : P.live T ⊆ P.live K := by
  intro a ha
  obtain ⟨m,h⟩ := P.mem_live.mp ha
  exact P.mem_live.mpr ⟨m,fun x hx => h x (sub hx)⟩

lemma paid_sub (V : Finset A) (x : X) : P.paid V x ⊆ V :=
  fun _ h => (P.mem_paid.mp h).1.1

lemma paid_disjoint (V : Finset A) (mem : x ∈ T) :
    Disjoint (P.paid V x) (P.live T) :=
  disjoint_left.mpr fun _ h g => (P.mem_live.mp g).2 x mem (P.mem_paid.mp h).2

def wins (K : Finset X) (V : Finset A) : Prop :=
  V ⊆ P.deck ∧ V.Nonempty ∧ (∀ a ∈ V, P.seen K a) ∧
    ∀ x ∈ P.S, 4*(P.errors V x).card ≤ V.card

def achieves (b : ℕ) := ∃ K ⊆ P.S, K.card ≤ b ∧ ∃ V, P.wins K V

def supply (n k : ℕ) := ∀ K ⊆ P.S, ∃ V ⊆ P.live K,
  n ≤ V.card ∧ (∀ a ∈ V, P.seen K a) ∧ ∀ x ∈ P.S, (P.debt V x).card ≤ k

lemma refute (no : ¬P.achieves b) (sub : K ⊆ P.S) (size : K.card ≤ b)
    (v : V ⊆ P.deck) (ne : V.Nonempty) (ok : ∀ a ∈ V, P.seen K a) :
    ∃ x ∈ P.S, V.card < 4*(P.errors V x).card := by
  by_contra! bad
  exact no ⟨K,sub,size,V,v,ne,ok,bad⟩

end Pool
end
end AnchorSet
end

section
namespace AnchorSet.Pool
open Finset
variable {X A : Type*} (P : Pool X A)
    {B K : Finset X} {n k t b p q : ℕ}

lemma in_deck (K : Finset X) : P.live K ⊆ P.deck := fun _ h => (P.mem_live.mp h).1

theorem temporary (stock : P.supply n k) (lo : 0 < p) (quota : 4*(p+k) ≤ n)
    (no : ¬P.achieves b) (sub : B ⊆ P.S) (room : B.card+t ≤ b) :
    ∃ T ⊆ P.S, B ⊆ T ∧ T.card ≤ B.card+t ∧
      ∃ D ⊆ P.live B, Disjoint D (P.live T) ∧ t*p ≤ D.card ∧
        (∀ a ∈ D, P.seen T a) ∧ ∀ x ∈ P.S, (P.debt D x).card ≤ t*k := by
  classical
  induction t with
  | zero =>
    refine ⟨B,sub,Subset.rfl,le_rfl,∅,empty_subset _,by simp,by simp,by simp,?_⟩
    intro x _
    simp [debt,errors]
  | succ t ih =>
    obtain ⟨T,st,bt,size,D,sd,apart,count,read,cost⟩ := ih (by omega)
    obtain ⟨V,hv,vn,ok,waste⟩ := stock T st
    obtain ⟨x,hx,gain⟩ := P.refute no st (by omega) (hv.trans (P.in_deck T))
      (card_pos.mp (by omega)) ok
    let E := P.paid V x
    let U := insert x T
    have enough : p ≤ E.card := by
      unfold E
      have := P.split_cost V x
      have := waste x hx
      omega
    have es : E ⊆ P.live T := (P.paid_sub _ _).trans hv
    have tu : T ⊆ U := subset_insert _ _
    have countU : U.card ≤ T.card+1 := card_insert_le _ _
    refine ⟨U,insert_subset hx st,bt.trans tu,by omega,D ∪ E,
      union_subset sd (es.trans (P.live_mono bt)),?_,?_,?_,?_⟩
    · exact disjoint_union_left.mpr ⟨apart.mono_right (P.live_mono tu),
        P.paid_disjoint _ (mem_insert_self _ _)⟩
    · rw [card_union_of_disjoint (apart.mono_right es),Nat.succ_mul]
      omega
    · intro a ha
      exact P.mono tu ((mem_union.mp ha).elim (read a) (fun h => ok a (P.paid_sub _ _ h)))
    · intro y hy
      apply (P.debt_union D E y).trans
      rw [Nat.succ_mul]
      exact Nat.add_le_add (cost y hy)
        ((card_le_card (P.debt_mono (P.paid_sub V x) y)).trans (waste y hy))

theorem permanent (stock : P.supply n k) (lo : 0 < p) (quota : 4*(p+k) ≤ n)
    (ht : 0 < t) (price : 4*(q+t*k) ≤ t*p)
    (no : ¬P.achieves b) (sub : B ⊆ P.S) (room : B.card+t ≤ b) :
    ∃ U ⊆ P.S, U.card ≤ B.card+1 ∧ (P.live U).card + q ≤ (P.live B).card := by
  classical
  obtain ⟨T,st,bt,size,D,sd,_,count,read,cost⟩ := P.temporary stock lo quota no sub room
  have pos := (Nat.mul_pos ht lo).trans_le count
  obtain ⟨x,hx,gain⟩ := P.refute no st (size.trans room) (sd.trans (P.in_deck B))
    (card_pos.mp pos) read
  have enough : q ≤ (P.paid D x).card := by
    have := P.split_cost D x
    have := cost x hx
    omega
  let U := insert x B
  have ub := P.live_mono (subset_insert x B)
  refine ⟨U,insert_subset hx sub,card_insert_le _ B,?_⟩
  have eq := card_union_of_disjoint (P.paid_disjoint D (mem_insert_self x B))
  have le := card_le_card (union_subset ((P.paid_sub D x).trans sd) ub)
  rw [eq] at le
  change (P.live (insert x B)).card + q ≤ _
  omega

end AnchorSet.Pool
end

section
namespace AnchorSet.Pool
open Finset
variable {X A : Type*} (P : Pool X A)
    {n k t b p q a : ℕ}

lemma iterate (stock : P.supply n k) (lo : 0 < p) (quota : 4*(p+k) ≤ n)
    (ht : 0 < t) (price : 4*(q+t*k) ≤ t*p)
    (no : ¬P.achieves b) (room : a+t ≤ b) :
    ∃ U ⊆ P.S, U.card ≤ a ∧ (P.live U).card + a*q ≤ P.deck.card := by
  induction a with
  | zero =>
    refine ⟨∅,empty_subset _,le_rfl,?_⟩
    simp only [zero_mul,add_zero]
    exact card_le_card (P.in_deck ∅)
  | succ a ih =>
    obtain ⟨U,us,size,cap⟩ := ih (by omega)
    obtain ⟨V,vs,bound,again⟩ := P.permanent stock lo quota ht price no us
      (show U.card+t ≤ b by omega)
    exact ⟨V,vs,by omega,by rw [Nat.succ_mul]; omega⟩

theorem product (stock : P.supply n k) (lo : 0 < p) (quota : 4*(p+k) ≤ n)
    (ht : 0 < t) (price : 4*(q+t*k) ≤ t*p)
    (total : P.deck.card ≤ a*q) : P.achieves (a+t) := by
  by_contra no
  obtain ⟨U,sub,_,cap⟩ := P.iterate stock lo quota ht price no (show a+t ≤ a+t from le_rfl)
  obtain ⟨V,vs,vn,_⟩ := stock U sub
  have := card_le_card vs
  omega

theorem square {s : ℕ} (hk : 0 < k) (hs : k ≤ s*s)
    (stock : P.supply (40*k) k) (size : P.deck.card ≤ (40*k)*(40*k)) :
    P.achieves (80*s) := by
  have pos : 0 < s := by by_contra! neg; rw [show s=0 by omega] at hs; simp at hs; omega
  have le : P.deck.card ≤ (40*s)*((40*s)*k) := by
    calc
      _ ≤ _ := size
      _ = 1600*k*k := by ring
      _ ≤ 1600*(s*s)*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring
  rw [show 80*s=40*s+40*s by omega]
  apply P.product stock (p := 9*k) (by omega) (by omega) (by omega) _ le
  nlinarith [Nat.zero_le (s*k)]

theorem root_bound (hk : 0 < k) (stock : P.supply (40*k) k)
    (size : P.deck.card ≤ (40*k)*(40*k)) : P.achieves (80*(k.sqrt+1)) := by
  exact P.square hk (Nat.lt_succ_sqrt k).le stock size

end AnchorSet.Pool
end

section
namespace AnchorSet
open Finset
noncomputable section
variable {X A : Type*} {S : Finset X} {k b : ℕ}

def failures {I : Type*} [Fintype I] (wrong : Finset X → X → Prop)
    (U : I → Finset X) (x : X) : Finset I := by
  classical
  exact univ.filter (fun i => wrong (U i) x)

def ballot (S : Finset X) (wrong : Finset X → X → Prop) (b : ℕ) : Prop :=
  ∃ K ⊆ S, K.card ≤ b ∧ ∃ m : ℕ, 0 < m ∧ ∃ U : Fin m → Finset X,
    (∀ i, U i ⊆ K) ∧ ∀ x ∈ S, 4*(failures wrong U x).card ≤ m

def explains (P : Pool X A) (wrong : Finset X → X → Prop) :=
  ∀ K ⊆ P.S, ∀ a ∈ P.deck, P.seen K a →
    ∃ U ⊆ K, ∀ x ∈ P.S, P.bad x a ↔ wrong U x

lemma Pool.realize (P : Pool X A) {wrong : Finset X → X → Prop}
    (generate : explains P wrong) (win : P.achieves b) :
    ballot P.S wrong b := by
  classical
  obtain ⟨K,hk,cb,V,sub,ne,ok,err⟩ := win
  let e := (Fintype.equivFin ↥V).symm
  let a := fun i => (e i).val
  have inj : Function.Injective a := fun _ _ eq => e.injective (Subtype.ext eq)
  choose U small matchx using fun i => generate K hk (a i) (sub (e i).property)
    (ok _ (e i).property)
  refine ⟨K,hk,cb,Fintype.card ↥V,by rw [Fintype.card_coe]; exact card_pos.mpr ne,
    U,small,fun x hx => ?_⟩
  have le : (failures wrong U x).card ≤ (P.errors V x).card := by
    apply card_le_card_of_injOn a _ inj.injOn
    intro i hi
    exact P.mem_errors.mpr ⟨(e i).property,(matchx i x hx).mpr (mem_filter.mp hi).2⟩
  exact ((Nat.mul_le_mul_left _ le).trans (err x hx)).trans_eq (Fintype.card_coe V).symm

variable {I J : Type*} [Fintype I] [Fintype J]
structure Test (X I J : Type*) where
  sample : Finset X
  wrong : Finset X → X → Prop
  miss : I → X → Prop
  err : J → X → Prop

namespace Test

variable (D : Test X I J)

def rarity (x : X) : Finset I := by
  classical
  exact univ.filter fun i => D.miss i x

def game : Pool X (I × J) where
  S := D.sample
  deck := univ
  bad x a := D.err a.2 x
  cut x a := D.err a.2 x ∧ ¬ D.miss a.1 x
  seen K a := ∃ U ⊆ K, ∀ x ∈ D.sample, D.err a.2 x ↔ D.wrong U x
  mono hk := fun ⟨U,sub,good⟩ => ⟨U,sub.trans hk,good⟩

def accessible : Prop :=
  ∀ K ⊆ D.sample, ∀ i, ∃ j : J,
    (∀ x ∈ K, D.err j x → D.miss i x) ∧
    ∃ U ⊆ K, ∀ x ∈ D.sample, D.err j x ↔ D.wrong U x

theorem supply (h : D.accessible) (cap : ∀ x ∈ D.sample, (D.rarity x).card ≤ k) :
    D.game.supply (Fintype.card I) k := by
  classical
  intro K sub
  choose f no real using h K sub
  let V := univ.image (fun i => (i,f i))
  have someI (p : I × J) (hp : p ∈ V) : p.2 = f p.1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rfl
  refine ⟨V,?_,?_,?_,?_⟩
  · intro p hp
    refine D.game.mem_live.mpr ⟨mem_univ _,fun x hx hx' => ?_⟩
    exact hx'.2 (no p.1 x hx (by rw [← someI p hp]; exact hx'.1))
  · apply le_trans (card_univ (α := I)).symm.le
    exact card_le_card_of_surjOn Prod.fst
      fun i _ => ⟨(i,f i),mem_image_of_mem _ (mem_univ i),rfl⟩
  · intro p hp
    change ∃ U ⊆ K, ∀ x ∈ D.sample, D.err p.2 x ↔ D.wrong U x
    rw [someI p hp]
    exact real p.1
  · intro x hx
    apply le_trans _ (cap x hx)
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨⟨_,err⟩,safe⟩ := D.game.mem_debt.mp ha
      exact mem_filter.mpr ⟨mem_univ _,Classical.byContradiction fun no => safe ⟨err,no⟩⟩
    · intro a ha b hb eq
      exact Prod.ext eq ((someI a (D.game.mem_debt.mp ha).1.1).trans
        ((congrArg f eq).trans (someI b (D.game.mem_debt.mp hb).1.1).symm))

theorem votes (h : D.accessible) (hk : 0 < k)
    (num : Fintype.card I = 40*k) (lim : Fintype.card J ≤ 40*k)
    (cap : ∀ x ∈ D.sample, (D.rarity x).card ≤ k) :
    ballot D.sample D.wrong (80*(k.sqrt+1)) := by
  have stock := D.supply h cap
  rw [num] at stock
  have size : D.game.deck.card ≤ 40*k*(40*k) := by
    change (univ : Finset (I × J)).card ≤ _
    rw [card_univ,Fintype.card_prod,num]
    exact Nat.mul_le_mul_left _ lim
  exact D.game.realize (fun _ _ _ _ h => h) (D.game.root_bound hk stock size)

end Test
end
end AnchorSet
end

section
namespace AnchorSet
open Finset
noncomputable section

structure Rule (X H : Type*) where
  bad : H → X → Prop
  read : Finset X → H

namespace Rule
variable {X H : Type*} (D : Rule X H) {S U : Finset X} {k n : ℕ} {h g : H}

def wrong (U : Finset X) := D.bad (D.read U)

def respond (S : Finset X) : Finset H := by
  classical
  exact S.powerset.image D.read

@[simp] lemma mem_respond :
    h ∈ D.respond S ↔ ∃ U ⊆ S, D.read U = h := by
  classical
  simp only [respond,mem_image,mem_powerset]

lemma issued (sub : U ⊆ S) : D.read U ∈ D.respond S :=
  D.mem_respond.mpr ⟨U,sub,rfl⟩

def misses (S : Finset X) (x : X) : Finset H := by
  classical
  exact (D.respond S).filter (fun h => D.bad h x)

@[simp] lemma mem_misses {x : X} :
    h ∈ D.misses S x ↔ h ∈ D.respond S ∧ D.bad h x := by
  classical
  exact mem_filter

variable [LinearOrder H]

def first (S : Finset X) :=
  ∀ U ⊆ S, (∀ x ∈ U, ¬D.wrong U x) ∧
    ∀ h ∈ D.respond S, (∀ x ∈ U, ¬D.bad h x) → D.read U ≤ h

lemma precedes (ok : D.first S) (hr : h ∈ D.respond S) (gr : g ∈ D.respond S)
    (agree : ∀ x ∈ S, D.bad g x → D.bad h x) : h ≤ g := by
  obtain ⟨U,sub,rfl⟩ := D.mem_respond.mp hr
  exact (ok U sub).2 g gr fun x hx bad => (ok U sub).1 x hx (agree x (sub hx) bad)

lemma determined (ok : D.first S) (hr : h ∈ D.respond S) (gr : g ∈ D.respond S)
    (agree : ∀ x ∈ S, D.bad h x ↔ D.bad g x) : h = g :=
  le_antisymm (D.precedes ok hr gr fun x hx => (agree x hx).mpr)
    (D.precedes ok gr hr fun x hx => (agree x hx).mp)

def entry (S : Finset X) (i : Fin n) : H :=
  if lt : i.val < (D.respond S).card then
    ((D.respond S).orderIsoOfFin rfl ⟨i.val,lt⟩).val
  else D.read S

lemma valid (S : Finset X) (i : Fin n) : D.entry S i ∈ D.respond S := by
  unfold entry
  split
  · exact Subtype.property _
  · exact D.issued (Subset.refl _)

lemma earlier (i : Fin n) (hmem : h ∈ D.respond S) (le : h ≤ D.entry S i) :
    ∃ j : Fin n, D.entry S j = h := by
  let e := (D.respond S).orderIsoOfFin rfl
  let t := e.symm ⟨h,hmem⟩
  have back : e t = ⟨h,hmem⟩ := e.apply_symm_apply _
  have lt : t.val < n := by
    by_cases hlt : i.val < (D.respond S).card
    · have small : e t ≤ e ⟨i.val,hlt⟩ := by
        rw [back]
        apply Subtype.coe_le_coe.mp
        simpa only [entry,hlt, ↓reduceDIte] using le
      exact Nat.lt_of_le_of_lt (Fin.le_def.mp (e.le_iff_le.mp small)) i.isLt
    · have := t.isLt
      omega
  refine ⟨⟨t.val,lt⟩,?_⟩
  have ht := t.isLt
  simp only [entry,ht,↓reduceDIte]
  exact congrArg Subtype.val back

lemma real (ok : D.first S) {i : Fin n} {x : X} (hx : x ∈ S)
    (bad : D.bad (D.entry S i) x) : i.val < (D.respond S).card := by
  by_contra lim
  simp only [entry,lim,↓reduceDIte] at bad
  exact (ok S (Subset.refl _)).1 x hx bad

def experiment (S : Finset X) (n : ℕ) : Test X (Fin n) (Fin n) where
  sample := S
  wrong := D.wrong
  miss i := D.bad (D.entry S i)
  err i := D.bad (D.entry S i)

lemma rare (ok : D.first S) (n : ℕ) {x : X} (hx : x ∈ S) :
    ((D.experiment S n).rarity x).card ≤ (D.misses S x).card := by
  classical
  have bad (i : Fin n) (m : i ∈ (D.experiment S n).rarity x) :
      D.bad (D.entry S i) x := (mem_filter.mp m).2
  apply card_le_card_of_injOn (D.entry S)
  · exact fun i hi => D.mem_misses.mpr ⟨D.valid S i,bad i hi⟩
  · intro i hi j hj eq
    have si := D.real ok hx (bad i hi)
    have sj := D.real ok hx (bad j hj)
    simp only [entry,si,sj,↓reduceDIte] at eq
    have idx := ((D.respond S).orderIsoOfFin rfl).injective (Subtype.ext eq)
    have ie := congrArg Fin.val idx
    exact Fin.ext ie

lemma accessible (ok : D.first S) (n : ℕ) : (D.experiment S n).accessible := by
  classical
  intro K sub i
  let U := K.filter fun x => ¬D.bad (D.entry S i) x
  have ku : U ⊆ K := filter_subset _ K
  have us : U ⊆ S := ku.trans sub
  have fit : ∀ x ∈ U, ¬D.bad (D.entry S i) x := fun _ hx => (mem_filter.mp hx).2
  have le := (ok U us).2 _ (D.valid S i) fit
  obtain ⟨j,eq⟩ := D.earlier i (D.issued us) le
  refine ⟨j,?_,U,ku,?_⟩
  · intro x hx
    change D.bad (D.entry S j) x → D.bad (D.entry S i) x
    rw [eq]
    exact fun bad => Classical.byContradiction fun no =>
      (ok U us).1 x (mem_filter.mpr ⟨hx,no⟩) bad
  · intro x _
    change D.bad (D.entry S j) x ↔ D.bad (D.read U) x
    rw [eq]

theorem votes (ok : D.first S) (hk : 0 < k)
    (small : ∀ x ∈ S, (D.misses S x).card ≤ k) :
    ballot S D.wrong (80*(k.sqrt+1)) := by
  exact (D.experiment S (40*k)).votes (D.accessible ok _) hk (Fintype.card_fin _)
    (Fintype.card_fin _).le fun x hx => (D.rare ok _ hx).trans (small _ hx)

end Rule
end
end AnchorSet
end

section
namespace AnchorSet
open Finset
noncomputable section

variable {X H : Type*} {S : Finset X} {b c k : ℕ}

lemma ballot.relax {wrong : Finset X → X → Prop}
    (h : ballot S wrong b) (le : b ≤ c) : ballot S wrong c := by
  obtain ⟨K,sub,size,v⟩ := h
  exact ⟨K,sub,size.trans le,v⟩

namespace Rule
variable (D : Rule X H) {A : Finset X} {x : X} {h : H}

def pin (A : Finset X) : Rule X H := by
  classical
  exact { D with read := fun U => D.read (A ∪ U) }

lemma lift (sub : A ⊆ S) (votes : ballot S (D.pin A).wrong b) :
    ballot S D.wrong (b+A.card) := by
  classical
  obtain ⟨K,ks,size,m,pos,U,uk,ok⟩ := votes
  refine ⟨K ∪ A,union_subset ks sub,(card_union_le _ _).trans
    (Nat.add_le_add_right size _),m,pos,fun i => A ∪ U i,
    fun i => union_subset subset_union_right ((uk i).trans subset_union_left),?_⟩
  exact ok

lemma pin_sub (sub : A ⊆ S) : (D.pin A).respond S ⊆ D.respond S := by
  classical
  intro h hx
  obtain ⟨U,us,rfl⟩ := (D.pin A).mem_respond.mp hx
  exact D.issued (union_subset sub us)

def hits (S : Finset X) (x : X) : Finset H := by
  classical
  exact (D.respond S).filter (fun h => ¬D.bad h x)

@[simp] lemma mem_hits : h ∈ D.hits S x ↔ h ∈ D.respond S ∧ ¬D.bad h x := by
  classical
  exact mem_filter

variable [LinearOrder H]

lemma pin_hits (ok : D.first S) (sub : A ⊆ S) (mem : x ∈ A) :
    (D.pin A).respond S ⊆ D.hits S x := by
  classical
  intro h hx
  refine D.mem_hits.mpr ⟨D.pin_sub sub hx,?_⟩
  obtain ⟨U,us,rfl⟩ := (D.pin A).mem_respond.mp hx
  exact (ok _ (union_subset sub us)).1 x (mem_union_left _ mem)

lemma pin_first (ok : D.first S) (sub : A ⊆ S) : (D.pin A).first S := by
  classical
  intro U us
  obtain ⟨hit,le⟩ := ok _ (union_subset sub us)
  refine ⟨fun x hx => hit _ (mem_union_right _ hx),fun h hm good =>
    le h (D.pin_sub sub hm) (fun x hx => ?_)⟩
  exact (mem_union.mp hx).elim (fun a => (D.mem_hits.mp (D.pin_hits ok sub a hm)).2)
    (good x)

theorem either_side (ok : D.first S) (hk : 0 < k)
    (side : ∀ x ∈ S, (D.misses S x).card ≤ k ∨ (D.hits S x).card ≤ k) :
    ballot S D.wrong (80*(k.sqrt+1)+1) := by
  classical
  by_cases low : ∀ x ∈ S, (D.misses S x).card ≤ k
  · exact (D.votes ok hk low).relax (by omega)
  push Not at low
  obtain ⟨x,hx,lt⟩ := low
  have few := (side x hx).resolve_left (not_le.mpr lt)
  have sub := singleton_subset_iff.mpr hx
  have lim := card_le_card (D.pin_hits ok sub (mem_singleton_self _))
  have votes := (D.pin {x}).votes (D.pin_first ok sub) hk (fun y _ =>
    le_trans (card_le_card (fun _ hm => ((D.pin {x}).mem_misses.mp hm).1)) (lim.trans few))
  simpa only [card_singleton] using D.lift sub votes

end Rule
end
end AnchorSet
end

theorem Conjectures.SampleCompression.FirstChoiceSquareRootAnchors :
  (by
  classical
  exact ∀ (X H : Type) [LinearOrder H] (bad : H → X → Prop) (read : Finset X → H)
    (S : Finset X) (k : ℕ),
    let F := S.powerset.image read
    (∀ U ⊆ S, (∀ x ∈ U, ¬bad (read U) x) ∧
      ∀ h ∈ F, (∀ x ∈ U, ¬bad h x) → read U ≤ h) →
    0 < k → (∀ x ∈ S, (F.filter (fun h => bad h x)).card ≤ k ∨
      (F.filter (fun h => ¬bad h x)).card ≤ k) →
    ∃ K ⊆ S, K.card ≤ 80*(k.sqrt+1)+1 ∧ ∃ m : ℕ, 0 < m ∧ ∃ U : Fin m → Finset X,
      (∀ i, U i ⊆ K) ∧ ∀ x ∈ S,
        4*(Finset.univ.filter (fun i => bad (read (U i)) x)).card ≤ m) := by
  classical
  intro X H _ bad read S k F first hk side
  let D : AnchorSet.Rule X H := ⟨bad,read⟩
  have eq : F = D.respond S := by
    ext h
    rw [AnchorSet.Rule.mem_respond, Finset.mem_image]
    simp only [Finset.mem_powerset, D]
  rw [eq] at first side
  exact AnchorSet.Rule.either_side D (S:=S) first hk side

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
open Finset
namespace OddRoad
abbrev Bag := Finset ℕ
def touch (S : Bag) (u : ℕ) := if u ∈ S then 1 else 0
def bit (u v : ℕ) := if u=v then 1 else 0
def deg (g : ℕ → Bag) (A : Bag) (u : ℕ) := ∑ a ∈ A, touch (g a) u
def reg (g : ℕ → Bag) (A : Bag) := ∀ a ∈ A, (g a).card = 2
def route (g : ℕ → Bag) (A : Bag) (x k : ℕ) :=
  ∃ v e : ℕ → ℕ,
   (v 0=x ∨ v 0=0) ∧ v (2*k+1)=0 ∧
   (∀ i ∈ Icc 1 (2*k), v i ≠ 0) ∧
   Set.InjOn e (↑(range (2*k+1)) : Set ℕ) ∧
   ∀ i < 2*k+1, e i ∈ A ∧ v i ≠ v (i+1) ∧ g (e i) = {v i,v (i+1)}
theorem touch_pair {u v : ℕ} (hne : u ≠ v) (r : ℕ) :
    touch {u,v} r = bit r u + bit r v := by
  unfold touch bit
  simp only [mem_insert,mem_singleton]
  split_ifs <;> simp_all
theorem step {g : ℕ → Bag} {A : Bag} (hr : reg g A) {u : ℕ} (hd : 0 < deg g A u) :
    ∃ e ∈ A, ∃ v, v ≠ u ∧ g e = {u,v} ∧
      ∀ r, deg g A r = deg g (A.erase e) r + bit r u + bit r v := by
  obtain ⟨e,he,hu⟩ : ∃ e ∈ A, u ∈ g e := by
    by_contra! h
    have : deg g A u = 0 := sum_eq_zero fun a ha => ite_eq_right (h a ha)
    omega
  obtain ⟨x,y,hxy,hg⟩ := card_eq_two.mp (hr e he)
  obtain ⟨v,hv,eq⟩ : ∃ v, v ≠ u ∧ g e = {u,v} := by
    rw [hg,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨y,Ne.symm hxy,hg⟩
    · exact ⟨x,hxy,hg.trans (pair_comm _ _)⟩
  refine ⟨e,he,v,hv,eq,fun r => ?_⟩
  unfold deg
  rw [← sum_erase_add _ _ he, eq, touch_pair (Ne.symm hv), Nat.add_assoc]
def join (a b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | i+2 => f i
theorem extendPath {g : ℕ → Bag} {A B : Bag} {x u y e d k : ℕ}
    (hd : Disjoint A B) (ha : e ∈ A) (hb : d ∈ B)
    (hu : u ≠ x) (hu0 : u ≠ 0) (hy : y ≠ u)
    (he : g e = {x,u}) (hf : g d = {u,y})
    (hh : route g (A.erase e ∪ B.erase d) y k) :
    ∃ j ≤ k+1, route g (A ∪ B) x j := by
  obtain ⟨v,f,hv,hend,hzero,hin,hf'⟩ := hh
  have hs : A.erase e ∪ B.erase d ⊆ A ∪ B := union_subset_union (erase_subset _ _) (erase_subset _ _)
  by_cases hz : v 0 = 0
  · exact ⟨k, by omega,v,f,Or.inr hz,hend,hzero,hin,fun i hi =>
      ⟨hs (hf' i hi).1,(hf' i hi).2⟩⟩
  have hv0 := hv.resolve_right hz
  have hed := disjoint_left.mp hd ha
  have ned : e ≠ d := by rintro rfl; contradiction
  have hne (i : ℕ) (hi : i < 2*k+1) : f i ≠ e ∧ f i ≠ d := by
    have hv' := (hf' i hi).1
    simp only [mem_union,mem_erase] at hv'
    rcases hv' with ⟨ne,h⟩ | ⟨ne,h⟩
    · exact ⟨ne,fun eq => disjoint_left.mp hd h (eq.symm ▸ hb)⟩
    · exact ⟨fun eq => hed (eq ▸ h),ne⟩
  refine ⟨k+1, le_rfl,join x u v,join e d f,Or.inl rfl,?_,?_,?_,?_⟩
  · rw [show 2*(k+1)+1=2*k+1+2 by omega]
    exact hend
  · intro i hi
    replace hi := mem_Icc.mp hi
    match i with
    | 0 => omega
    | 1 => exact hu0
    | i+2 =>
      by_cases hi0 : i=0
      · subst i; exact hz
      exact hzero i (mem_Icc.mpr (by omega))
  · intro i hi j hj hij
    simp only [mem_coe,mem_range] at hi hj
    match i,j with
    | 0,0 | 1,1 => rfl
    | 0,1 => exact False.elim (ned hij)
    | 1,0 => exact False.elim (ned hij.symm)
    | i+2,0 => exact False.elim ((hne i (by omega)).1 hij)
    | i+2,1 => exact False.elim ((hne i (by omega)).2 hij)
    | 0,j+2 => exact False.elim ((hne j (by omega)).1 hij.symm)
    | 1,j+2 => exact False.elim ((hne j (by omega)).2 hij.symm)
    | i+2,j+2 =>
      have hk : i=j := hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hij
      omega
  · intro i hi
    match i with
    | 0 => exact ⟨mem_union_left _ ha,Ne.symm hu,he⟩
    | 1 =>
      change d ∈ A ∪ B ∧ u ≠ v 0 ∧ g d = {u,v 0}
      rw [hv0]
      exact ⟨mem_union_right _ hb,Ne.symm hy,hf⟩
    | i+2 =>
      obtain ⟨ha',hz',he'⟩ := hf' i (by omega)
      exact ⟨hs ha',hz',he'⟩
theorem build {g : ℕ → Bag} {A B : Bag} (ha : reg g A) (hb : reg g B) (hd : Disjoint A B)
    {x m : ℕ} (hm : 0 < m)
    (eq : ∀ r, deg g A r = deg g B r + bit r x + (if r=0 then m else 0)) :
    ∃ k, k+1 ≤ A.card ∧ route g (A ∪ B) x k := by
  have hx : 0 < deg g A x := by rw [eq]; simp [bit]
  obtain ⟨e,he,u,hu,hg,heq⟩ := step ha hx
  have card := card_pos.mpr (show A.Nonempty from ⟨e,he⟩)
  by_cases hu0 : u = 0
  · subst u
    refine ⟨0,card,(fun i => if i=0 then x else 0),fun _ => e,Or.inl rfl,rfl,?_,?_,?_⟩
    · intro i hi; replace hi := mem_Icc.mp hi; omega
    · intro i hi j hj _
      simp only [mem_coe,mem_range] at hi hj
      omega
    · intro i hi
      have : i=0 := by omega
      subst i
      exact ⟨mem_union_left _ he,Ne.symm hu,hg⟩
  have hv : 0 < deg g B u := by
    have h := heq u
    rw [eq] at h
    rw [show bit u x = 0 by simp [bit,hu], show bit u u = 1 by simp [bit], ite_eq_right hu0] at h
    omega
  obtain ⟨d,hf,y,hy,hg',hde⟩ := step hb hv
  have newEq (r : ℕ) : deg g (A.erase e) r =
      deg g (B.erase d) r + bit r y + (if r=0 then m else 0) := by
    have h := eq r
    rw [heq,hde] at h
    omega
  obtain ⟨k,hk,hr⟩ := build
    (A := A.erase e) (B := B.erase d) (g := g)
    (fun _ h => ha _ (mem_erase.mp h).2) (fun _ h => hb _ (mem_erase.mp h).2)
    (hd.mono (erase_subset _ _) (erase_subset _ _)) hm newEq
  obtain ⟨j,hj,hj'⟩ := extendPath hd he hf hu hu0 hy hg hg' hr
  rw [card_erase_of_mem he] at hk
  exact ⟨j,by omega,hj'⟩
termination_by A.card
decreasing_by rw [card_erase_of_mem he]; omega

theorem total {g : ℕ → Bag} {A : Bag} {D : ℕ} (hr : reg g A) (hs : ∀ x ∈ A, g x ⊆ range (D+1)) :
    deg g A 0 + ∑ i ∈ range D, deg g A (i+1) = 2*A.card := by
  rw [add_comm, ← sum_range_succ' (deg g A) D]
  unfold deg
  rw [sum_comm]
  have h : ∀ a ∈ A, ∑ r ∈ range (D+1), touch (g a) r = 2 := by
    intro a ha
    unfold touch
    have e : (range (D+1)).filter (· ∈ g a) = g a := by
      ext i
      exact mem_filter.trans ⟨And.right, fun hi => ⟨hs a ha hi,hi⟩⟩
    rw [← sum_filter,e,sum_const,hr a ha]
    rfl
  rw [sum_congr rfl h,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem balance {g : ℕ → Bag} {A B : Bag} {D : ℕ}
    (hr : reg g A) (hs : ∀ x ∈ A, g x ⊆ range (D+1))
    (hr' : reg g B) (hs' : ∀ x ∈ B, g x ⊆ range (D+1))
    (hd : Disjoint A B) (hc : B.card < A.card)
    (heq : ∀ r, r ≠ 0 → deg g A r = deg g B r) :
    ∃ k, k+1 ≤ A.card ∧ route g (A ∪ B) 0 k := by
  have h1 := total hr hs
  have h2 := total hr' hs'
  rw [sum_congr rfl (fun i (_ : i ∈ range D) => heq (i+1) (by omega))] at h1
  apply build hr hr' hd (m:=deg g A 0-deg g B 0-1) (by omega)
  intro r
  by_cases hz : r=0
  · subst r; simp [bit]; omega
  simp [bit,hz,heq r hz]
theorem convertPath {g : ℕ → Bag} {A : Bag} {k : ℕ} (hr : route g A 0 k) :
    ∃ S T : Bag, S ⊆ A ∧ T ⊆ A ∧ S.card = k+1 ∧ T.card = k ∧
      ∀ r, r ≠ 0 → deg g S r = deg g T r := by
  obtain ⟨v,e,h0,hk,_,hin,he⟩ := hr
  have hv : v 0=0 := h0.elim id id
  have hin0 : Set.InjOn (fun i => e (2*i)) ↑(range (k+1)) := by
    intro i hi j hj hij
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have h : 2*i=2*j := hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hij
    omega
  have hin1 : Set.InjOn (fun i => e (2*i+1)) ↑(range k) := by
    intro i hi j hj hij
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have h : 2*i+1=2*j+1 := hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hij
    omega
  refine ⟨(range (k+1)).image (fun i => e (2*i)), (range k).image (fun i => e (2*i+1)),
      image_subset_iff.mpr (fun i hi => (he (2*i) (by replace hi := mem_range.mp hi; omega)).1),
      image_subset_iff.mpr (fun i hi => (he (2*i+1) (by replace hi := mem_range.mp hi; omega)).1),
      (card_image_of_injOn hin0).trans (card_range _), (card_image_of_injOn hin1).trans (card_range _), ?_⟩
  intro r hr
  have htt (i : ℕ) (hi : i < 2*k+1) :
      touch (g (e i)) r = bit r (v i) + bit r (v (i+1)) := by
    rw [(he i hi).2.2,touch_pair (he i hi).2.1]
  unfold deg
  rw [sum_image hin0,sum_image hin1]
  rw [sum_congr rfl (fun i (hi : i ∈ range (k+1)) => htt (2*i) (by replace hi := mem_range.mp hi; omega)),
    sum_congr rfl (fun i (hi : i ∈ range k) => htt (2*i+1) (by replace hi := mem_range.mp hi; omega)),
    sum_add_distrib,sum_add_distrib, sum_range_succ' (fun i => bit r (v (2*i))),
    sum_range_succ (fun i => bit r (v (2*i+1))),hv,hk]
  have hzero : bit r 0=0 := ite_eq_right hr
  simp only [hzero,add_zero,Nat.mul_succ,show ∀ i : ℕ, i+1+1=i+2 by intro;omega]
  exact Nat.add_comm _ _
end OddRoad
open Finset
namespace OddRoad

def vis (D x : ℕ) := (Icc 2 D).filter fun r => Nat.Prime r ∧ r ∣ x
def ends (D x : ℕ) := if (vis D x).card=1 then insert 0 (vis D x) else vis D x
theorem model {X D x : ℕ} (hd : X ≤ D^2) (hx : D < x) (hx' : 1 < x)
    (h : x < X) (hfac : x < x.minFac^3) (he : ¬Nat.Prime x) :
    (ends D x).card=2 ∧ ends D x ⊆ range (D+1) ∧
    ∀ r, r ≠ 0 → (r ∈ ends D x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x) := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  let p := x.minFac
  change x = p*q at hq
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hqp : q.Prime := by
    have hq1 : q ≠ 1 := by
      intro eq
      rw [eq,mul_one] at hq
      rw [hq] at he; exact he hp
    have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at hq; omega)
    by_contra hn
    have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
      ((Nat.minFac_dvd q).trans (by rw [hq]; exact Nat.dvd_mul_left q p : q ∣ x))
    have hsq' := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hqpos hn)
    apply (not_le_of_gt hfac)
    change p^3 ≤ x
    calc
      _ = p * p^2 := pow_succ' p 2
      _ ≤ p*q := Nat.mul_le_mul_left p hsq'
      _ = x := hq.symm
  have hpD : p ≤ D := by
    have hh : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) he
    by_contra! hh'
    have := Nat.pow_lt_pow_left hh' (by decide : 2 ≠ 0)
    omega
  have hprime (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ D) (hdv : r ∣ x) : Nat.Prime r := by
    obtain ⟨s,hxq⟩ := hdv
    have hf : p ∣ r*s := hxq ▸ (show p ∣ x from Nat.minFac_dvd _)
    rcases hp.dvd_mul.mp hf with hpr | hps
    · obtain ⟨u,hu'⟩ := hpr
      rw [hu',mul_assoc,hq] at hxq
      have hsu := Nat.eq_of_mul_eq_mul_left hp.pos hxq
      rcases (Nat.dvd_prime hqp).mp (show u ∣ q from ⟨s,hsu⟩) with ho|ho
      · simpa [hu',ho] using hp
      · rw [ho] at hu'; omega
    · obtain ⟨u,hu'⟩ := hps
      rw [hu',mul_left_comm,hq] at hxq
      have hsu := Nat.eq_of_mul_eq_mul_left hp.pos hxq
      rcases (Nat.dvd_prime hqp).mp (show r ∣ q from ⟨u,hsu⟩) with ho|ho
      · omega
      · exact ho.symm ▸ hqp
  have hlo : p ∈ vis D x := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le,hpD⟩,hp,Nat.minFac_dvd x⟩
  have his : vis D x ⊆ {p,q} := by
    intro r hr
    obtain ⟨_,hr,hrd⟩ := mem_filter.mp hr
    rw [hq,hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr hp,Nat.prime_dvd_prime_iff_eq hr hqp] at hrd
    exact mem_insert.mpr (hrd.imp_right mem_singleton.mpr)
  have hhi := card_le_card his
  have htwo : ({p,q}:Bag).card ≤ 2 := by
    simpa using card_insert_le p ({q}:Bag)
  have hlo' := card_pos.mpr (show (vis D x).Nonempty from ⟨p,hlo⟩)
  have hz : 0 ∉ vis D x := by simp [vis]
  constructor
  · unfold ends
    split
    · rw [card_insert_of_notMem hz];omega
    · omega
  have iffV (r : ℕ) (hr : r ≠ 0) : r ∈ ends D x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x := by
    have hit : r ∈ ends D x ↔ r ∈ vis D x := by unfold ends; split <;> simp [hr]
    rw [hit,vis,mem_filter,mem_Icc]
    exact ⟨fun h' => ⟨h'.1.1,h'.1.2,h'.2.2⟩,
      fun h' => ⟨⟨h'.1,h'.2.1⟩,hprime r h'.1 h'.2.1 h'.2.2,h'.2.2⟩⟩
  refine ⟨?_,iffV⟩
  intro r hr
  by_cases hz' : r=0
  · subst r; simp
  exact mem_range.mpr (Nat.lt_succ_of_le ((iffV r hz').mp hr).2.1)
end OddRoad
namespace OddRoad
def comp (A : Bag) := A.filter (fun x => ¬Nat.Prime x)
def cnt (A : Bag) (r : ℕ) := (A.filter (r ∣ ·)).card
def pr (A : Bag) := (A.filter Nat.Prime).card

theorem diff {A B : Bag} (h : A ⊆ B) (p : ℕ → Prop) [DecidablePred p] :
    ((B \ A).filter p).card + (A.filter p).card = (B.filter p).card := by
  have he : (B \ A).filter p = (B.filter p) \ (A.filter p) := by
    ext; simp; grind
  rw [he,card_sdiff_of_subset (filter_subset_filter p h), Nat.sub_add_cancel (card_le_card (filter_subset_filter p h))]
theorem cancel (A B : Bag) (p : ℕ → Prop) [DecidablePred p] :
    ((A \ B).filter p).card + (B.filter p).card = ((B \ A).filter p).card + (A.filter p).card := by
  have a := diff (show A ∩ B ⊆ A from inter_subset_left) p
  have b := diff (show B ∩ A ⊆ B from inter_subset_left) p
  rw [sdiff_inter_self_left] at a
  rw [sdiff_inter_self_left,inter_comm B A] at b
  omega
theorem subcomp {S T : Bag} (hS : S ⊆ T) : comp S ⊆ comp T := filter_subset_filter _ hS
theorem ofcomp {S T : Bag} (hS : S ⊆ comp T) : comp S=S ∧ pr S=0 := by
  have h (x : ℕ) (hx : x ∈ S) := (mem_filter.mp (hS hx)).2
  exact ⟨filter_true_of_mem h,card_eq_zero.mpr (filter_false_of_mem h)⟩
theorem todeg {g : ℕ → Bag} {D : ℕ} {R A : Bag}
    (ma : ∀ x ∈ comp R, ∀ r, r ≠ 0 → (r ∈ g x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x))
    (hp : ∀ x ∈ R, D < x) (ha : A ⊆ R) {r : ℕ} (hr : r ≠ 0) :
    deg g (comp A) r = if 2 ≤ r ∧ r ≤ D then cnt A r else 0 := by
  unfold deg comp
  rw [sum_filter]
  split
  · rename_i h
    unfold cnt
    have hsum : (A.filter (r ∣ ·)).card = ∑ a ∈ A, if r ∣ a then 1 else 0 := by
      rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    rw [hsum]
    apply sum_congr rfl
    intro x hx
    by_cases hq : Nat.Prime x
    · have nd : ¬ r ∣ x := by
        have := hp x (ha hx)
        rw [Nat.dvd_prime hq]
        omega
      simp [hq,nd]
    have iff' := ma x (mem_filter.mpr ⟨ha hx,hq⟩) r hr
    simp [hq,touch,iff',h.1,h.2]
  · rename_i h
    apply sum_eq_zero
    intro x hx
    split
    · rename_i hn
      apply ite_eq_right
      exact fun hm => h (let b := (ma x (mem_filter.mpr ⟨ha hx,hn⟩) r hr).mp hm; ⟨b.1,b.2.1⟩)
    · rfl
end OddRoad
namespace OddRoad
theorem forward {R : Bag} {D h : ℕ} {g : ℕ → Bag} (hD : 1 ≤ D)
    (modl : ∀ x ∈ comp R, (g x).card = 2 ∧ g x ⊆ range (D+1) ∧
       ∀ r, r ≠ 0 → (r ∈ g x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x))
    (hp : ∀ x ∈ R, D < x)
    {S T : Bag} (hs : S ⊆ R) (ht : T ⊆ R) (ha : (R \ S).card ≤ h) (hb : (R \ T).card ≤ h)
    (eq : ∀ r ∈ Icc 1 D, cnt S r = cnt T r) (ne : pr S ≠ pr T) :
    ∃ k, k+1 ≤ h ∧ route g (comp R) 0 k := by
  have hc : S.card=T.card := by
    simpa [cnt] using eq 1 (mem_Icc.mpr ⟨le_rfl,hD⟩)
  let A := comp (S \ T)
  let B := comp (T \ S)
  have asu : A ⊆ comp R := subcomp (sdiff_subset.trans hs)
  have bsu : B ⊆ comp R := subcomp (sdiff_subset.trans ht)
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_sdiff.mp (mem_filter.mp hy).1).1
  have une : A.card ≠ B.card := by
    have ca := card_filter_add_card_filter_not (s:=S \ T) Nat.Prime
    have cb := card_filter_add_card_filter_not (s:=T \ S) Nat.Prime
    have cc := card_sdiff_comm hc
    have dd := cancel S T Nat.Prime
    unfold A B comp
    unfold pr at ne
    omega
  have upper : ∀ Y : Bag, Y ⊆ A ∪ B → reg g Y ∧ ∀ x ∈ Y, g x ⊆ range (D+1) := by
    intro Y hy
    have hu := hy.trans (union_subset asu bsu)
    exact ⟨fun x hx => (modl x (hu hx)).1,fun x hx => (modl x (hu hx)).2.1⟩
  have ea (r : ℕ) (hr : r ≠ 0) : deg g A r = deg g B r := by
    have me := fun x hx => (modl x hx).2.2
    unfold A B
    rw [todeg me hp (sdiff_subset.trans hs) hr,todeg me hp (sdiff_subset.trans ht) hr]
    split
    · rename_i hh
      have hh' := eq r (mem_Icc.mpr (by omega))
      unfold cnt at hh' ⊢
      have ce := cancel S T (r ∣ ·)
      omega
    · rfl
  have ae : (S \ T) ⊆ R \ T := fun _ hx =>
    mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have boundA : A.card ≤ h :=
    (card_le_card ((filter_subset _ _).trans ae)).trans hb
  have boundB : B.card ≤ h := by
    have be : (T \ S) ⊆ R \ S := fun _ hx =>
      mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    exact (card_le_card ((filter_subset _ _).trans be)).trans ha
  have ex : ∃ k, k+1 ≤ h ∧ route g (A ∪ B) 0 k := by
    obtain ⟨ria,sia⟩ := upper A subset_union_left
    obtain ⟨rib,sib⟩ := upper B subset_union_right
    rcases lt_or_gt_of_ne une with hl|hl
    · obtain ⟨k,hk,hr⟩ := balance rib sib ria sia hdis.symm hl (fun r h' => (ea r h').symm)
      rw [union_comm] at hr
      exact ⟨k,hk.trans boundB,hr⟩
    · obtain ⟨k,hk,hr⟩ := balance ria sia rib sib hdis hl ea
      exact ⟨k,hk.trans boundA,hr⟩
  obtain ⟨k,hk,v,e,h0,h1,h2,h3,h4⟩ := ex
  exact ⟨k,hk,v,e,h0,h1,h2,h3,fun i hi => ⟨union_subset asu bsu (h4 i hi).1,(h4 i hi).2⟩⟩
end OddRoad
namespace OddRoad
theorem backward {R : Bag} {D h : ℕ} {g : ℕ → Bag} 
    (modl : ∀ x ∈ comp R, (g x).card = 2 ∧ g x ⊆ range (D+1) ∧
       ∀ r, r ≠ 0 → (r ∈ g x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x))
    (hp : ∀ x ∈ R, D < x) (hg : 0 < pr R)
    {k : ℕ} (hk : k+1 ≤ h) (hr : route g (comp R) 0 k) :
    ∃ S T : Bag, S ⊆ R ∧ T ⊆ R ∧ (R \ S).card ≤ h ∧ (R \ T).card ≤ h ∧
       (∀ r ∈ Icc 1 D, cnt S r = cnt T r) ∧ pr S ≠ pr T := by
  obtain ⟨S,T,hs,ht,cs,ct,eq⟩ := convertPath hr
  obtain ⟨p,hp'⟩ := card_pos.mp hg
  obtain ⟨hpr,hprime⟩ := mem_filter.mp hp'
  have hnt : p ∉ T := fun h' => (mem_filter.mp (ht h')).2 hprime
  let U := insert p T
  have hs' : S ⊆ R := hs.trans (filter_subset _ _)
  have hu : U ⊆ R := insert_subset hpr (ht.trans (filter_subset _ _))
  have cu : U.card = k+1 := by unfold U; rw [card_insert_of_notMem hnt,ct]
  have es := (ofcomp hs).1
  have eu : comp U = T := by
    unfold U comp
    rw [filter_insert,ite_eq_right (not_not.mpr hprime)]
    exact (ofcomp ht).1
  refine ⟨R \ S,R \ U,sdiff_subset,sdiff_subset,?_,?_,?_,?_⟩
  · rw [Finset.sdiff_sdiff_eq_self hs',cs]; exact hk
  · rw [Finset.sdiff_sdiff_eq_self hu,cu]; exact hk
  · intro r hr'
    obtain ⟨hl,hr'⟩ := mem_Icc.mp hr'
    have same : cnt S r = cnt U r := by
      by_cases hz : r=1
      · subst r; simp [cnt,cs,cu]
      have me := fun x hx => (modl x hx).2.2
      have e := todeg me hp hs' (show r ≠ 0 by omega)
      have e' := todeg me hp hu (show r ≠ 0 by omega)
      rw [es,ite_eq_left (show 2 ≤ r ∧ r ≤ D by omega)] at e
      rw [eu,ite_eq_left (show 2 ≤ r ∧ r ≤ D by omega)] at e'
      exact e.symm.trans ((eq r (by omega)).trans e')
    unfold cnt at same ⊢
    have h1 := diff hs' (r ∣ ·)
    have h2 := diff hu (r ∣ ·)
    omega
  · have ps := (ofcomp hs).2
    have pu : 0 < pr U := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_insert_self _ _,hprime⟩⟩
    have h1 := diff hs' Nat.Prime
    have h2 := diff hu Nat.Prime
    unfold pr at ps pu ⊢
    omega
end OddRoad
open OddRoad


theorem Conjectures.TriangleLogSaving.Da07 : (open scoped Classical in
∀ N D : ℕ, 1024 ≤ N → Even N →
let X := N/2
X ≤ D^2 → 2*D < X →
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
0 < G R →
let vis := fun x : ℕ => (Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x
let ends := fun x : ℕ => if (vis x).card = 1 then insert 0 (vis x) else vis x
∀ h : ℕ,
 (∃ S T : Finset ℕ, S ⊆ R ∧ T ⊆ R ∧ (R \ S).card ≤ h ∧ (R \ T).card ≤ h ∧
  same S T ∧ G S ≠ G T) ↔
 (∃ k : ℕ, k+1 ≤ h ∧ ∃ v e : ℕ → ℕ,
  v 0 = 0 ∧ v (2*k+1) = 0 ∧ (∀ i ∈ Finset.Icc 1 (2*k), v i ≠ 0) ∧
  Set.InjOn e (↑(Finset.range (2*k+1)) : Set ℕ) ∧
  ∀ i < 2*k+1, e i ∈ R ∧ ¬(e i).Prime ∧ v i ≠ v (i+1) ∧
    ends (e i) = {v i, v (i+1)})) := by
  intro N D hN hn X hd hD I R G same hg vis ends h
  have he : 2*X = N := by
    obtain ⟨m,hm⟩ := hn
    unfold X
    omega
  have hp (x : ℕ) (hx : x ∈ R) : D < x := by
    obtain ⟨hi,_⟩ := mem_filter.mp hx
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
    omega
  have hpos : 1 ≤ D := by
    by_contra! hh
    rw [show D=0 by omega] at hd
    simp at hd
    omega
  have modl (x : ℕ) (hx : x ∈ comp R) :
      (ends x).card=2 ∧ ends x ⊆ range (D+1) ∧
      ∀ r, r ≠ 0 → (r ∈ ends x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x) := by
    obtain ⟨hr,he'⟩ := mem_filter.mp hx
    obtain ⟨hi,_,hm⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
    exact model hd (hp x hr) (by omega) (by omega) (by omega) he'
  constructor
  · rintro ⟨S,T,hs,ht,ha,hb,eq,ne⟩
    obtain ⟨k,hk,v,e,h0,h1,h2,h3,h4⟩ := forward hpos modl hp hs ht ha hb eq ne
    refine ⟨k,hk,v,e,h0.elim id id,h1,h2,h3,?_⟩
    intro i hi
    obtain ⟨hm,hn'⟩ := mem_filter.mp (h4 i hi).1
    exact ⟨hm,hn',(h4 i hi).2⟩
  · rintro ⟨k,hk,v,e,h0,h1,h2,h3,h4⟩
    refine backward modl hp hg hk ⟨v,e,Or.inl h0,h1,h2,h3,?_⟩
    intro i hi
    obtain ⟨hm,hn',he'⟩ := h4 i hi
    exact ⟨mem_filter.mpr ⟨hm,hn'⟩,he'⟩

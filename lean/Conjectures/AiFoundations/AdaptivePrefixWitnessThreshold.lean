import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.Hall.Finite
import Conjectures.AiFoundations.AdaptivePrefixWitnessThreshold.PartB

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

variable {X Y : Type*} {u h b D v : ℕ}

lemma find_group (lo : 2^(4*pitch u 0) ≤ b) (hi : b ≤ 2^(8*pitch u h)) :
    ∃ i ≤ h, Window (pitch u i) b := by
  induction h with
  | zero => exact ⟨0,le_rfl,lo,hi⟩
  | succ h ih =>
    by_cases stop : b ≤ 2^(8*pitch u h)
    · obtain ⟨i,le,ok⟩ := ih stop
      exact ⟨i,by omega,ok⟩
    exact ⟨h+1,le_rfl,by rw [pitch_next,show 4*(2*pitch u h)=8*pitch u h by omega]; omega,hi⟩

def Profiles (need : ℕ → Finset X → Prop) (D u : ℕ) :=
  ∀ a, 2*u ≤ a → ∃ f : X → Fin (2^(D*a)), ∀ B b, b ≤ 2^(8*a) → need b B →
    b ≤ (B.image f).card

def Delivered (P : Finset X → Finset Y) (V : ℕ → Finset Y) (B : Finset X) (b r : ℕ) :=
  ∃ n, n ≤ B.card ∧ b < 2*n ∧ ∀ y ∈ V n, ∃ T ⊆ B, T.card ≤ r ∧ y ∈ P T

def weight (D v : ℕ) := 53248*v+2*(D+3)

variable (need : ℕ → Finset X → Prop) (V : ℕ → Finset Y)

theorem initial (hu : 16 ≤ u) (pd : 0 < D) (pv : 0 < v)
    (cap : ∀ n, (V n).card ≤ v*(n+1)) (prof : Profiles need D u) :
    ∃ P : Finset X → Finset Y, Supported P (D*(2*u)) ∧
      (∀ B b, 0 < b → b ≤ 2^(4*pitch u 0) → need b B →
        ∃ n, n ≤ B.card ∧ b < 2*n ∧ V n ⊆ P B) ∧
      ∀ B, (P B).card ≤ 4096*v*B.card := by
  obtain ⟨f,fit⟩ := prof _ le_rfl
  have hr : 2 ≤ D*(2*u) := (show 2 ≤ 2*u by omega).trans (Nat.le_mul_of_pos_left _ pd)
  have sz (n) (p : 0 < n) : (V n).card ≤ 2*v*n := by
    rw [mul_comm 2 v,mul_assoc]
    exact (cap _).trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨P,ok,get,low⟩ := count_load V hr (by decide : 0 < 2) (by positivity)
    (card_fin (2^(D*(2*u)))).le sz
  refine ⟨fun B => P (B.image f),pull f ok,?_,fun B => ?_⟩
  · intro B b pos le yes
    have small : b ≤ 2^(8*(2*u)) := by
      apply le.trans
      exact Nat.pow_le_pow_right (by decide) (by simp [pitch]; omega)
    have high := fit B b small yes
    obtain ⟨n,m,lt,sub⟩ := get _ (card_pos.mp (pos.trans_le high))
    exact ⟨n,m.trans card_image_le,by omega,sub⟩
  exact (low _).trans ((Nat.mul_le_mul_left _ card_image_le).trans_eq (by ring))

variable [Fintype X]

theorem responsive (hu : 16 ≤ u) (pd : 0 < D) (pv : 0 < v) (vv : v ≤ 2^(2*u))
    (cap : ∀ n, (V n).card ≤ v*(n+1)) (prof : Profiles need D u) :
    ∃ P : Finset X → Finset Y, Monotone P ∧ (∀ B, (P B).card ≤ weight D v*B.card) ∧
      ∀ B b, 0 < b → b ≤ B.card → need b B →
        ∀ s, b ≤ 2^s → Delivered P V B b ((D+1)*(2*u+s)) := by
  have one (i) : Profile need D (pitch u i) := by
    obtain ⟨f,high⟩ := prof _ (pitch_low u i)
    exact ⟨f,fun B b win => high B b win.2⟩
  choose Q oq read bill using fun i => read_group
    ((show 32 ≤ 2*u by omega).trans (pitch_low u i)) pd pv
    (vv.trans (Nat.pow_le_pow_right (by decide) (pitch_low u i))) V cap (one i)
  obtain ⟨P,op,start,small⟩ := initial need V hu pd pv cap prof
  let N := Fintype.card X
  let R (B) := P B ∪ (range (N+1)).biUnion fun i => Q i B
  refine ⟨R,?_,?_,?_⟩
  · intro B C inc
    apply union_subset_union (op.1 inc)
    intro y hy
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,hi,(oq i).1 inc hit⟩
  · intro B
    have fees := total (H:=N+1) (by omega : 0 < u) pv _ (fun i => bill i B)
    have h : ((range (N+1)).biUnion fun i => Q i B).card ≤ (49152*v+2*(D+3))*B.card :=
      card_biUnion_le.trans fees
    exact (card_union_le _ _).trans ((Nat.add_le_add (small B) h).trans_eq (by unfold weight; ring))
  intro B b pos le yes s pow
  by_cases early : b ≤ 2^(4*pitch u 0)
  · obtain ⟨n,ns,lt,all⟩ := start B b pos early yes
    refine ⟨n,ns,lt,?_⟩
    intro y hy
    obtain ⟨T,sub,sz,ty⟩ := op.2 B y (all hy)
    exact ⟨T,sub,sz.trans (Nat.mul_le_mul (by omega) (by omega)),mem_union_left _ ty⟩
  have high : b ≤ 2^(8*pitch u N) := by
    have n : b ≤ N := le.trans (card_le_univ _)
    apply (n.trans Nat.lt_two_pow_self.le).trans
    apply Nat.pow_le_pow_right (by decide)
    have q : 2^N ≤ u*2^N := Nat.le_mul_of_pos_left _ (by omega)
    have := Nat.lt_two_pow_self (n:=N)
    unfold pitch
    omega
  obtain ⟨i,small',win⟩ := find_group (le_of_not_ge early) high
  obtain ⟨n,ns,lt,all⟩ := read i B b win yes
  refine ⟨n,ns,lt,?_⟩
  intro y hy
  obtain ⟨T,sub,sz,ty⟩ := (oq i).2 B y (all hy)
  have cmp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (win.1.trans pow)
  exact ⟨T,sub,sz.trans (Nat.mul_le_mul_left _ (by omega)),
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),ty⟩)⟩

end
end PrefixSignals
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

open SmallWitness
variable {d e a j k : ℕ}

lemma add_one (n : ℕ) : 2^n+1 ≤ 2^(n+1) := by
  rw [pow_succ]
  have : 0 < (2:ℕ)^n := by positivity
  omega

lemma first_length (ha : 32 ≤ a) (hj : j ≤ 2^a) (hk : k ≤ 2^(8*a)) :
    j*(4*j*k) ≤ 2^(11*a) := by
  apply (Nat.mul_le_mul hj (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hj) hk)).trans
  rw [show 4=(2:ℕ)^2 by decide,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma total_length (ha : 32 ≤ a) (he : e ≤ 2^a) (hk : k ≤ 2^(8*a)) :
    e*k+2 ≤ 2^(10*a) := by
  have b := Nat.mul_le_mul he hk
  rw [← pow_add,show a+8*a=9*a by omega] at b
  exact (Nat.add_le_add_right b 2).trans
    (((Nat.add_le_add_right (add_one (9*a)) 1).trans (add_one _)).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))

lemma level_space (ha : 32 ≤ a) (hj : j ≤ 2^a) (he : e ≤ 2^a) (hk : k ≤ 2^(8*a)) :
    256*(j*(4*j*k))*(e*k+2)+1 ≤ 2^(24*a) := by
  have q := Nat.mul_le_mul (Nat.mul_le_mul_left 256 (first_length ha hj hk)) (total_length ha he hk)
  rw [show 256=(2:ℕ)^8 by decide,← pow_add,← pow_add] at q
  exact (Nat.add_le_add_right q 1).trans ((add_one _).trans (Nat.pow_le_pow_right (by decide) (by omega)))

lemma rounds_space (ha : 32 ≤ a) (he : e ≤ 2^a) (hk : k ≤ 2^(8*a)) :
    SmallWitness.rounds (24*a) e k ≤ 2^(13*a) := by
  have h : depth (24*a) ≤ 2^(2*a) := by
    unfold depth
    apply le_trans (show 2*(24*a)+2 ≤ 64*a by omega)
    apply (Nat.mul_le_mul_left 64 (Nat.lt_two_pow_self (n:=a)).le).trans
    rw [show 64=(2:ℕ)^6 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold SmallWitness.rounds
  apply le_trans (b:=4*((e*k+2)*depth (24*a)))
  · apply Nat.mul_le_mul_left
    rw [add_mul]
    unfold depth; omega
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (total_length ha he hk) h)).trans
  rw [show 4=(2:ℕ)^2 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma cut_space (ha : 32 ≤ a) (hj : j ≤ 2^a) (he : e ≤ 2^a) (hk : k ≤ 2^(8*a)) :
    32*(j*(4*j*k))*SmallWitness.rounds (24*a) e k ≤ 2^(25*a) := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 32 (first_length ha hj hk)) (rounds_space ha he hk)).trans
  rw [show 32=(2:ℕ)^5 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def digits (e : ℕ) := 35*(e+1)

lemma grouped_space (ha : 32 ≤ a) (hz : k ≤ (2^(8*a)+1)*2^(25*a)) (e : ℕ) :
    (k+1)^e ≤ 2^(digits e*a) := by
  have p := hz.trans (Nat.mul_le_mul_right _ (add_one _))
  rw [← pow_add] at p
  apply (Nat.pow_le_pow_left ((Nat.add_le_add_right p 1).trans (add_one _)) e).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold digits
  nlinarith

end
end PrefixSignals
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

open SmallWitness
variable {X I : Type*} [Fintype X] [Fintype I] {d e j k a : ℕ} (E : I → Finset X)

theorem read_types (du : dual E ≤ e) (W : Finset I) (space : (W.card+1)^e ≤ k) :
    ∃ f : X → Fin k, ∀ B : Finset X, ∃ T ⊆ B, T.card ≤ (B.image f).card ∧
      ∀ i ∈ W, Meets B (E i) → Meets T (E i) := by
  let R (x : X) (i : I) := x ∈ E i
  let F (i : ↥W) := i.val
  let Y := traces R F
  have cmp : Fintype.card ↥Y ≤ Fintype.card (Fin k) := by
    have q := slots_bound R F du
    rw [Fintype.card_coe] at q
    rw [Fintype.card_coe,Fintype.card_fin]
    exact q.trans space
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le cmp
  let w (x : X) : ↥Y := ⟨marks fun i => R x (F i),mem_traces.mpr ⟨x,rfl⟩⟩
  let f (x) := g (w x)
  refine ⟨f,fun B => ?_⟩
  obtain ⟨T,inc,le,sub⟩ := pick_copy f (Subset.refl (B.image f))
  refine ⟨T,inc,le,?_⟩
  rintro i hi ⟨x,hx,xi⟩
  obtain ⟨y,hy,link⟩ := mem_image.mp (sub (mem_image_of_mem f hx))
  have eq : w y = w x := g.injective link
  have hit : (⟨i,hi⟩ : ↥W) ∈ (w y).val := by
    rw [eq]
    simp [w,R,F,xi]
  refine ⟨y,hy,?_⟩
  simpa [w,R,F] using hit

variable [LinearOrder I]

def Demand (j b : ℕ) (B : Finset X) :=
  ∃ i, Before E B i ∧ ¬Paid E (j*b) i

variable [Nonempty X]

lemma prior (vc : primal E ≤ d) (du : dual E ≤ e) (jd : 2*d+1 ≤ j)
    (ha : 32 ≤ a) (hj : j ≤ 2^a) (he : e ≤ 2^a) (hk : k ≤ 2^(8*a)) :
    ∃ S : Finset I, S.card ≤ 2^(25*a) ∧ ∀ B, Demand E j k B → 0 < k →
      ∀ V : Finset X, V.card ≤ k → ∃ i ∈ S, Meets B (E i) ∧ ¬Meets V (E i) := by
  let P := marks fun i => ¬Paid E (j*k) i
  by_cases pos : 0 < k
  · by_cases live : P.Nonempty
    · let t := P.min' live
      let J := {i : I // i < t}
      let F (i : J) := E i.val
      have pv : primal F ≤ d :=
        (dim_pull (fun i x => x ∈ E i) (fun i : J => i.val) id).trans vc
      have dv : dual F ≤ e :=
        (dim_pull (fun x i => x ∈ E i) id (fun i : J => i.val)).trans du
      have no : ¬Hit F (j*k) := by
        rintro ⟨V,small,all⟩
        have unpaid : ¬Paid E (j*k) t := by
          have := P.min'_mem live
          simpa [P,t] using this
        exact unpaid ⟨V,small,fun i hi => all ⟨i,hi⟩⟩
      obtain ⟨S,bnd,block⟩ := quadratic F pv dv jd pos (level_space ha hj he hk) no
      refine ⟨S.image Subtype.val,card_image_le.trans (bnd.trans (cut_space ha hj he hk)),?_⟩
      rintro B ⟨i,before,large⟩ _ V sz
      have ti : t ≤ i := min'_le P i (mem_marks.mpr large)
      obtain ⟨s,hs,miss⟩ := block V sz
      exact ⟨s.val,mem_image_of_mem _ hs,before _ (lt_of_lt_of_le s.property ti),miss⟩
    refine ⟨∅,by simp,?_⟩
    rintro B ⟨i,_,no⟩
    exact (live ⟨i,mem_marks.mpr no⟩).elim
  exact ⟨∅,by simp,fun _ _ p => (pos p).elim⟩

theorem enough_types (vc : primal E ≤ d) (du : dual E ≤ e) (jd : 2*d+1 ≤ j)
    {u : ℕ} (hu : 16 ≤ u) (hj : j ≤ 2^(2*u)) (he : e ≤ 2^(2*u)) :
    Profiles (Demand E j) (digits e) u := by
  intro a high
  have ha : 32 ≤ a := by omega
  have up := Nat.pow_le_pow_right (by decide : 0 < 2) high
  let A := range (2^(8*a)+1)
  choose S size rule using fun k : ↥A => prior E vc du jd ha (hj.trans up) (he.trans up)
    (show k.val ≤ 2^(8*a) by have := mem_range.mp k.property; omega)
  let W := univ.biUnion S
  have cap : W.card ≤ (2^(8*a)+1)*2^(25*a) := by
    have t := card_biUnion_le_card_mul univ S _ (fun k _ => size k)
    rw [card_univ,Fintype.card_coe,show A.card=2^(8*a)+1 by rw [show A=range _ from rfl,card_range]] at t
    exact t
  obtain ⟨f,get⟩ := read_types E du W (grouped_space ha cap e)
  refine ⟨f,fun B b small need => ?_⟩
  by_contra! short
  obtain ⟨T,_,le,same⟩ := get B
  let k : ↥A := ⟨b,mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,hit,miss⟩ := rule k B need (show 0 < b by omega) T (le.trans short.le)
  exact miss (same i (mem_biUnion.mpr ⟨k,mem_univ _,hi⟩) hit)

end
end PrefixSignals
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

variable {X I : Type*} [LinearOrder I] (E : I → Finset X) {j u d e : ℕ}

def Responds (P : Finset X → Finset X) (D u : ℕ) :=
  ∀ B i, Before E B i → ∀ s, Paid E (2^s) i →
    ∃ T ⊆ B, T.card ≤ (D+1)*(2*u+s) ∧ Meets (P T) (E i)

lemma paid_up {c v : ℕ} {i : I} (h : Paid E c i) (le : c ≤ v) : Paid E v i := by
  obtain ⟨W,cap,before⟩ := h
  exact ⟨W,cap.trans le,before⟩

lemma last_needed (pj : 0 < j) (B : Finset X) (i : I) (before : Before E B i)
    (s : ℕ) (short : Paid E (2^s) i) (hard : ¬Paid E j i) :
    ∃ b, 0 < b ∧ b ≤ B.card ∧ b ≤ 2^s ∧ Demand E j b B ∧ Paid E (j*(b+1)) i := by
  let p (b) := Paid E (j*(b+1)) i
  have own : p B.card :=
    ⟨B,(Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ pj),before⟩
  have other : p (2^s) :=
    paid_up E short ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ pj))
  have live : ∃ b, p b := ⟨_,own⟩
  let b := Nat.find live
  have src : p b := Nat.find_spec live
  have pos : 0 < b := by
    by_contra! low
    have eq : b = 0 := by omega
    exact hard (by simpa [p,eq] using src)
  refine ⟨b,pos,Nat.find_min' live own,Nat.find_min' live other,⟨i,before,?_⟩,src⟩
  intro can
  have prev : p (b-1) := by unfold p; rw [Nat.sub_add_cancel pos]; exact can
  have le : b ≤ b-1 := Nat.find_min' live prev
  omega

variable [Fintype I] [Fintype X] [Nonempty X]

theorem linear (inh : ∀ i, (E i).Nonempty) (vc : primal E ≤ d) (du : dual E ≤ e)
    (jd : 2*d+1 ≤ j) (hu : 16 ≤ u) (hj : 2*j+1 ≤ 2^(2*u)) (he : e ≤ 2^(2*u)) :
    ∃ P : Finset X → Finset X, Monotone P ∧
      (∀ B, (P B).card ≤ (2*j+1)+weight (digits e) (2*j+1)*B.card) ∧
      Responds E P (digits e) u := by
  have pj : 0 < j := by omega
  have prof := enough_types E vc du jd hu (show j ≤ 2^(2*u) by omega) he
  choose V small serves using fun n : ℕ => next_set E inh (j*(2*n+1))
  have cap (n) : (V n).card ≤ (2*j+1)*(n+1) := (small n).trans (by nlinarith)
  obtain ⟨P,mono,low,go⟩ := responsive _ V hu (by unfold digits; omega) (by omega) hj cap prof
  refine ⟨fun B => V 0 ∪ P B,fun _ _ sub => union_subset_union (Subset.refl _) (mono sub),?_,?_⟩
  · intro B
    exact (card_union_le _ _).trans (Nat.add_le_add (by simpa using cap 0) (low B))
  intro B i before s enough
  by_cases paid : Paid E j i
  · obtain ⟨x,hx,hit⟩ := serves 0 i (by simpa using paid)
    exact ⟨∅,empty_subset _,by simp,x,mem_union_left _ hx,hit⟩
  obtain ⟨b,pos,size,fit,req,can⟩ := last_needed E pj B i before s enough paid
  obtain ⟨n,_,above,good⟩ := go B b pos size req s fit
  obtain ⟨x,hx,hit⟩ := serves n i (paid_up E can (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨T,sub,sz,yes⟩ := good x hx
  exact ⟨T,sub,sz,x,mem_union_right _ yes,hit⟩

def factor (d : ℕ) := weight (digits (2^(d+1)-1)) (4*d+3)

theorem dimension_only (inh : ∀ i, (E i).Nonempty) (vc : primal E ≤ d) :
    ∃ P : Finset X → Finset X, Monotone P ∧
      (∀ B, (P B).card ≤ (4*d+3)+factor d * B.card) ∧
      Responds E P (digits (2^(d+1)-1)) (d+16) := by
  have le : 2*(2*d+1)+1 ≤ 2^(2*(d+16)) := by
    apply le_trans (show 2*(2*d+1)+1 ≤ 4*2^d by have := Nat.lt_two_pow_self (n:=d); omega)
    rw [show 4=(2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have du : 2^(d+1)-1 ≤ 2^(2*(d+16)) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have q := linear E inh vc (indexed_dual E vc) le_rfl (by omega) le du
  rw [show 2*(2*d+1)+1 = 4*d+3 by omega] at q
  exact q

end
end PrefixSignals
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [Nonempty X] {s t l u m v : ℕ}

lemma too_small (S : Stream X s t m) (space : SmallSpace (Fintype.card X) s m l u) :
    4*qty (fun f => ¬Expansion (S.make f) l u) ≤ Fintype.card (Draw X s m) := by
  apply add_losses (range u) (fun i f => cramped (S.make f) l (i+1))
  · intro f h
    unfold Expansion at h
    push Not at h
    obtain ⟨J,le,lt⟩ := h
    have pos : 0 < J.card := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at lt
      omega
    exact ⟨J.card-1,mem_range.mpr (by omega),J,by omega,by rwa [Nat.sub_add_cancel pos]⟩
  intro i hi
  rw [card_range]
  exact narrow S space (by omega) (mem_range.mp hi)

theorem frame_exists (hs : 2 ≤ s) (sparse : Spare (Fintype.card X) s t m)
    (space : SmallSpace (Fintype.card X) s m l u)
    (catalog : 4*2^Fintype.card X*(Fintype.card X+1)^(t*(Fintype.card X+1)) ≤ 2^v)
    (many : 2^(s+1)*v ≤ m) :
    ∃ E : Rows X m, Frame E s t l u := by
  obtain ⟨S⟩ := stream_exists hs sparse
  have a := too_small S space
  have b := exceptional S catalog many
  by_contra! no
  have sub : qty (fun f => Expansion (S.make f) l u) ≤
      qty (fun f => ¬Complete (S.make f) t) :=
    qty_mono fun f exp hyp => no (S.make f) ⟨S.valid f,exp,hyp⟩
  have pos : 0 < Fintype.card (Draw X s m) := Fintype.card_pos
  have tot := qty_not (fun f => Expansion (S.make f) l u)
  omega

omit [Nonempty X] in
lemma no_cover {I : Type*} [LinearOrder I] {E : I → Finset X}
    {P : Finset X → Finset X} (finds : Finds E P) (live : ∀ i, (E i).Nonempty)
    (H : Finset X) (C : X → Finset X)
    (controlled : ∀ y ∉ H, ∀ B, y ∈ P B → Meets (C y) B)
    (leaves : ∀ y ∉ H, ∀ i, ¬E i ⊆ insert y (C y))
    (i : I) (free : ¬ Meets (E i) H)
    (unique : ∀ j < i, ∀ y ∈ E i, Meets (insert y (C y)) (E j) →
      ∀ z ∈ E i, Meets (insert z (C z)) (E j) → y = z) :
    False := by
  let B := univ \ (E i).biUnion fun y => insert y (C y)
  have out (y) (hy : y ∈ E i) : y ∉ H := fun h => free ⟨y,hy,h⟩
  have exclude (y) (hy : y ∈ E i) (x) (hx : x ∈ B) : x ∉ insert y (C y) :=
    fun h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨y,hy,h⟩)
  have miss : ¬Meets B (E i) := by
    rintro ⟨y,hy,hit⟩
    exact exclude y hit y hy (mem_insert_self _ _)
  have before : Before E B i := by
    intro j lt
    by_contra h
    have all (x) (hx : x ∈ E j) : ∃ y ∈ E i, x ∈ insert y (C y) := by
      by_contra n
      exact h ⟨x,mem_sdiff.mpr ⟨mem_univ _,fun ht => n (mem_biUnion.mp ht)⟩,hx⟩
    · obtain ⟨x,hx⟩ := live j
      obtain ⟨y,hy,xy⟩ := all x hx
      apply leaves y (out y hy) j
      intro u hu
      obtain ⟨z,hz,uz⟩ := all u hu
      rw [unique j lt y hy ⟨x,xy,hx⟩ z hz ⟨u,uz,hu⟩]
      exact uz
  obtain ⟨y,hit,hy⟩ := finds B i before miss
  obtain ⟨x,inC,inB⟩ := controlled y (out y hy) B hit
  exact exclude y hy x inB (mem_insert_of_mem inC)

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} {m u L : ℕ} (E : Rows X m) (y : X) (K : Finset X)

def contained := univ.filter fun i => E i ⊆ insert y K

lemma contain_hit {i : Fin m} : i ∈ contained E y K ↔ E i ⊆ insert y K := by
  simp only [contained,mem_filter,mem_univ,true_and]

lemma contain_few (wide : Expansion E (2*L) u) (pos : 0 < L) (room : K.card+1 ≤ u) :
    (contained E y K).card ≤ u := by
  by_contra! big
  obtain ⟨J,sub,sz⟩ := exists_subset_card_eq big.le
  have b : J.biUnion E ⊆ insert y K := by
    intro x hx
    obtain ⟨i,hi,ok⟩ := mem_biUnion.mp hx
    exact (contain_hit E y K).mp (sub hi) ok
  have w := (wide J sz.le).trans ((card_le_card b).trans ((card_insert_le _ _).trans room))
  rw [sz] at w
  nlinarith

lemma enough_copies (wide : Expansion E (2*L) u) (pos : 0 < L) (room : K.card+1 ≤ u)
    (J : Finset (↥(contained E y K) × Fin L)) :
    J.card ≤ (J.biUnion fun z => (E z.1.val).erase y).card := by
  let A := J.image fun z => z.1.val
  have sub : A ⊆ contained E y K := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.1.property
  have size : J.card ≤ A.card*L := by
    let g : ↥J → ↥A × Fin L := fun i =>
      (⟨i.val.1.val,mem_image_of_mem (fun z => z.1.val) i.property⟩,i.val.2)
    have inj : Function.Injective g := by
      intro i j h
      apply Subtype.ext
      exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) h)) (congrArg (fun z : ↥A × Fin L => z.2) h)
    have h := Fintype.card_le_of_injective g inj
    rwa [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin] at h
  let R := J.biUnion fun z => (E z.1.val).erase y
  have out : A.biUnion E ⊆ insert y R := by
    intro x hx
    obtain ⟨i,hi,v⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    by_cases h : x = y
    · rw [h]; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,hz,mem_erase.mpr ⟨h,v⟩⟩)
  have z := (wide A ((card_le_card sub).trans (contain_few E y K wide pos room))).trans
    ((card_le_card out).trans (card_insert_le y R))
  rw [mul_assoc,mul_comm L] at z
  change J.card ≤ R.card
  omega

theorem reserve (wide : Expansion E (2*L) u) (pos : 0 < L) (room : K.card+1 ≤ u) :
    ∃ f : ↥(contained E y K) × Fin L → X, Function.Injective f ∧
      ∀ z, f z ∈ E z.1.val ∧ f z ≠ y ∧ f z ∈ K := by
  let t (z : ↥(contained E y K) × Fin L) := (E z.1.val).erase y
  obtain ⟨f,inj,mem⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' t).mp (enough_copies E y K wide pos room)
  refine ⟨f,inj,fun z => ?_⟩
  obtain ⟨ne,inside⟩ := mem_erase.mp (mem z)
  exact ⟨inside,ne,(mem_insert.mp ((contain_hit E y K).mp z.1.property inside)).resolve_left ne⟩

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X A : Type*} [Fintype A] {L r : ℕ} (f : A × Fin L → X)

def picked (g : A → Fin L) := univ.image fun i => f (i,g i)

lemma pinned [Nonempty (Fin L)] (inj : Function.Injective f) (T : Finset X) :
    L^T.card*qty (fun g => T ⊆ picked f g) ≤ Fintype.card (A → Fin L) := by
  let W := univ.filter fun z => f z ∈ T
  by_cases small : T.card ≤ W.card
  · have v := qty_pins (B:=Fin L) small
    rw [Fintype.card_fin] at v
    apply le_trans _ v
    apply Nat.mul_le_mul_left
    apply qty_mono
    intro g sub z hz
    have incl : f z ∈ picked f g := sub (mem_filter.mp hz).2
    obtain ⟨i,_,eq⟩ := mem_image.mp incl
    have q := inj eq
    rw [← q]
  have z : qty (fun g => T ⊆ picked f g) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro g hg
    have sub : T ⊆ picked f g := (mem_marks (p:=fun u => T ⊆ picked f u)).mp hg
    have gt : T ⊆ W.image f := by
      intro x hx
      obtain ⟨i,_,e⟩ := mem_image.mp (sub hx)
      exact mem_image.mpr ⟨(i,g i),mem_filter.mpr ⟨mem_univ _,e.symm ▸ hx⟩,e⟩
    exact small ((card_le_card gt).trans card_image_le)
  rw [z,mul_zero]
  exact Nat.zero_le _

def charge (r L : ℕ) (C : Finset (Finset X)) :=
  ∑ T ∈ C, L^(r-T.card)

lemma choose_free (inj : Function.Injective f) (C : Finset (Finset X))
    (pos : 0 < L) (size : ∀ T ∈ C, T.card ≤ r)
    (light : charge r L C < L^r) :
    ∃ g, ∀ T ∈ C, ¬T ⊆ picked f g := by
  let : Nonempty (Fin L) := ⟨⟨0,pos⟩⟩
  let D := Fintype.card (A → Fin L)
  let G (T : Finset X) := marks (fun g => T ⊆ picked f g)
  have cost (T) (hT : T ∈ C) : L^r*(G T).card ≤ L^(r-T.card)*D := by
    have z := Nat.mul_le_mul_left (L^(r-T.card)) (pinned f inj T)
    rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel (size T hT)] at z
  have bound := sum_le_sum cost
  rw [← mul_sum,← sum_mul] at bound
  have low : L^r*(C.biUnion G).card < L^r*D :=
    lt_of_le_of_lt ((Nat.mul_le_mul_left _ card_biUnion_le).trans bound)
      (Nat.mul_lt_mul_of_pos_right light (show 0 < D from Fintype.card_pos))
  by_contra! no
  apply low.not_ge
  apply Nat.mul_le_mul_left
  unfold D
  rw [← card_univ]
  apply card_le_card
  intro g _
  obtain ⟨T,hT,sub⟩ := no g
  exact mem_biUnion.mpr ⟨T,hT,mem_marks.mpr sub⟩

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {r m u L : ℕ}
variable (P : Finset X → Finset X) (y : X)

def fragments (D : Finset X) :=
  marks fun S => y ∈ P (D ∪ S) ∧ ∀ x ∈ S, y ∉ P (D ∪ S.erase x)

lemma fragment_hit {S D : Finset X} (hs : S ∈ fragments P y D) : y ∈ P (D ∪ S) :=
  (mem_marks.mp hs).1

lemma avoids_base {D S : Finset X} (hs : S ∈ fragments P y D) {x : X} (hx : x ∈ S) :
    x ∉ D := by
  intro inD
  have e : D ∪ S.erase x = D ∪ S := by
    ext z
    by_cases a : z = x <;> simp [a,inD]
  apply (mem_marks.mp hs).2 x hx
  rw [e]
  exact fragment_hit P y hs

lemma fragment_in (h : Monotone P) {D S W : Finset X} (hs : S ∈ fragments P y D)
    (sub : W ⊆ D ∪ S) (hit : y ∈ P W) : S ⊆ W := by
  intro x hx
  by_contra no
  apply (mem_marks.mp hs).2 x hx
  apply h _ hit
  intro v hv
  rcases mem_union.mp (sub hv) with g|g
  · exact mem_union_left _ g
  exact mem_union_right _ (mem_erase.mpr ⟨fun e => no (e ▸ hv),g⟩)

lemma fragment_size (h : Local P r) (D) : ∀ S ∈ fragments P y D, S.card ≤ r := by
  intro S hs
  obtain ⟨W,sub,small,hit⟩ := h.2 _ _ (fragment_hit P y hs)
  exact (card_le_card (fragment_in P y h.1 hs sub hit)).trans small

lemma fragment_cover (h : Monotone P) (D B) (hit : y ∈ P B) :
    ∃ S ∈ fragments P y D, S ⊆ B := by
  let A := B.powerset.filter fun S => y ∈ P (D ∪ S)
  have good : B ∈ A := mem_filter.mpr ⟨mem_powerset.mpr fun _ hx => hx,
    h subset_union_right hit⟩
  obtain ⟨S,hs,small⟩ := exists_min_image A Finset.card ⟨B,good⟩
  obtain ⟨s1,s2⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp s1
  refine ⟨S,mem_marks.mpr ⟨s2,?_⟩,sub⟩
  intro x hx yes
  exact (card_erase_lt_of_mem hx).not_ge (small (S.erase x)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),yes⟩))

def Protects (E : Rows X m) (u : ℕ) (C : Finset X) :=
  C.card+1 ≤ u ∧ (∀ B, y ∈ P B → Meets C B) ∧ ∀ i, ¬E i ⊆ insert y C

def Covers (D : Finset X) (r : ℕ) (F : Finset (Finset X)) :=
  (∀ S ∈ F, S.card ≤ r) ∧ (∀ S ∈ F, ∀ x ∈ S, x ∉ D) ∧
    ∀ B, y ∈ P B → ∃ S ∈ F, S ⊆ B

omit [Fintype X] in
lemma avoid_sparse {d : ℕ} {E : Rows X m} (wide : Expansion E (2*L) u) (pos : 0 < L)
    (budget : 1+r*d ≤ u) (D : Finset X) (F : Finset (Finset X))
    (ok : Covers P y D r F) (count : F.card ≤ d) (light : charge r L F < L^r) :
    ∃ C, Protects P y E u C ∧ ∀ x ∈ C, x ∉ D := by
  obtain ⟨size,free,covers⟩ := ok
  let K := F.biUnion id
  have cap : K.card+1 ≤ u := by
    have w := card_biUnion_le_card_mul F id r size
    have l := Nat.mul_le_mul_right r count
    rw [mul_comm d r] at l
    change K.card ≤ F.card*r at w
    omega
  obtain ⟨f,inj,mem⟩ := reserve E y K wide pos cap
  obtain ⟨g,dodge⟩ := choose_free f inj F pos size light
  let C := K \ picked f g
  have sub : C ⊆ K := sdiff_subset
  refine ⟨C,⟨(Nat.succ_le_succ (card_le_card sub)).trans cap,?_,?_⟩,?_⟩
  · intro B hit
    obtain ⟨S,hs,inc⟩ := covers B hit
    by_contra no
    apply dodge S hs
    intro x hx
    by_contra out
    have xK : x ∈ K := mem_biUnion.mpr ⟨S,hs,hx⟩
    exact no ⟨x,mem_sdiff.mpr ⟨xK,out⟩,inc hx⟩
  · intro i incl
    let z : ↥(contained E y K) := ⟨i,(contain_hit _ _ _).mpr
      (incl.trans (insert_subset_insert y sub))⟩
    let v := (z,g z)
    have a := mem v
    have b := (mem_insert.mp (incl a.1)).resolve_left a.2.1
    apply (mem_sdiff.mp b).2
    exact mem_image.mpr ⟨z,mem_univ _,rfl⟩
  · intro x hx
    obtain ⟨S,hs,v⟩ := mem_biUnion.mp (sub hx)
    exact free S hs x v

omit [Fintype X] in
lemma avoid_list {E : Rows X m} (wide : Expansion E (2*L) u) (pos : 0 < L)
    (budget : 1+r*L^r ≤ u) (D : Finset X) (F : Finset (Finset X))
    (ok : Covers P y D r F) (light : charge r L F < L^r) :
    ∃ C, Protects P y E u C ∧ ∀ x ∈ C, x ∉ D := by
  apply avoid_sparse P y wide pos budget D F ok _ light
  exact le_trans (show F.card ≤ charge r L F from
    calc
      _ = ∑ _ ∈ F, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun _ _ => Nat.pow_pos pos) light.le

lemma avoid_all {E : Rows X m} (wide : Expansion E (2*L) u) (pos : 0 < L)
    (h : Local P r) (budget : 1+r*L^r ≤ u) (D : Finset X)
    (light : charge r L (fragments P y D) < L^r) :
    ∃ C, Protects P y E u C ∧ ∀ x ∈ C, x ∉ D := by
  exact avoid_list P y wide pos budget D _
    ⟨fragment_size P y h D,fun _ hs _ => avoids_base P y hs,
      fragment_cover P y h.1 D⟩ light

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {q r L : ℕ}
variable (P : Finset X → Finset X) (y : X) (Z : Finset X) (a : Fin q)

def base (c : X → Fin q) := Z ∪ marks fun x => c x = a
def paint (S : Finset X) (c : X → Fin q) (x : X) := if x ∈ S then a else c x

lemma painted (S : Finset X) (c : X → Fin q) :
    base Z a (paint a S c) = base Z a c ∪ S := by
  ext x
  by_cases h : x ∈ S <;> simp [base,mem_marks,paint,h]

def prior (g : X → Fin q) (S : Finset X) :=
  marks fun c => paint a S c = g ∧ S ∈ fragments P y (base Z a c)

lemma same_outside (g : X → Fin q) (S : Finset X) :
    (prior P y Z a g S).card ≤ q^S.card := by
  let f : ↥(prior P y Z a g S) → ↥S → Fin q := fun c x => c.val x.val
  have inj : Function.Injective f := by
    intro c d eq
    apply Subtype.ext
    funext x
    by_cases h : x ∈ S
    · exact congrFun eq ⟨x,h⟩
    have z := (mem_marks.mp c.property).1.trans (mem_marks.mp d.property).1.symm
    simpa only [paint,ite_eq_right h] using congrFun z x
  have bound := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin] at bound

lemma prior_in (h : Local P r) (g : X → Fin q) (W : Finset X)
    (sub : W ⊆ base Z a g) (ok : y ∈ P W) {S : Finset X}
    (pos : (prior P y Z a g S).Nonempty) : S ⊆ W := by
  obtain ⟨c,hc⟩ := pos
  obtain ⟨eq,good⟩ := mem_marks.mp hc
  apply fragment_in P y h.1 good _ ok
  rw [← painted,eq]
  exact sub

omit [Fintype X] in
lemma charge_subsets (W : Finset X) (le : W.card ≤ r) :
    (∑ S ∈ W.powerset, q^S.card * L^(r-S.card)) ≤ (q+L)^r := by
  calc
    _ = (∑ S ∈ W.powerset, q^S.card * L^(W.card-S.card))*L^(r-W.card) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro S hs
      have sub := card_le_card (mem_powerset.mp hs)
      rw [mul_assoc,← pow_add,show W.card-S.card+(r-W.card) = r-S.card by omega]
    _ ≤ _ := by
      rw [sum_pow_mul_eq_add_pow]
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left L q) (r-W.card))).trans
      rw [← pow_add,Nat.add_sub_of_le le]

lemma prior_cost (h : Local P r) (g : X → Fin q) (L : ℕ) :
    (∑ S, (prior P y Z a g S).card * L^(r-S.card)) ≤
      (if y ∈ P (base Z a g) then 1 else 0) * (q+L)^r := by
  by_cases fire : y ∈ P (base Z a g)
  · obtain ⟨W,sub,le,ok⟩ := h.2 _ _ fire
    rw [ite_eq_left fire,one_mul,← sum_subset (subset_univ W.powerset)]
    · apply le_trans _ (charge_subsets W le)
      exact sum_le_sum fun S _ => Nat.mul_le_mul_right _ (same_outside P y Z a g S)
    intro S _ no
    have e : prior P y Z a g S = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun yes =>
        no (mem_powerset.mpr (prior_in P y Z a h g W sub ok yes)))
    rw [e,card_empty,zero_mul]
  rw [ite_eq_right fire,zero_mul]
  apply le_of_eq
  apply sum_eq_zero
  intro S _
  have e : prior P y Z a g S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨eq,good⟩ := mem_marks.mp hc
    apply fire
    rw [← eq,painted]
    exact fragment_hit P y good
  rw [e,card_empty,zero_mul]

lemma split_cost (S : Finset X) :
    qty (fun c => S ∈ fragments P y (base Z a c)) =
      ∑ g, (prior P y Z a g S).card := by
  have e := (marks fun c => S ∈ fragments P y (base Z a c)).sum_fiberwise
    (paint a S) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  rw [qty,← e]
  apply sum_congr rfl
  intro g _
  congr 1
  ext c
  simp only [prior,mem_marks,mem_filter,and_comm]

theorem combined (h : Local P r) (L : ℕ) :
    (∑ c, charge r L (fragments P y (base Z a c))) ≤
    qty (fun c => y ∈ P (base Z a c)) * (q+L)^r := by
  let w (c : X → Fin q) := fragments P y (base Z a c)
  calc
    _ = ∑ c, ∑ S, (if S ∈ w c then 1 else 0) * L^(r-S.card) := by
      apply sum_congr rfl
      intro c _
      simp only [ite_mul,one_mul,zero_mul,← sum_filter]
      have e : (univ.filter fun S => S ∈ w c) = w c := by ext; simp
      rw [e]; rfl
    _ = ∑ S, qty (fun c => S ∈ w c) * L^(r-S.card) := by
      rw [sum_comm]
      simp only [qty_sum,sum_mul]
      refine sum_congr rfl fun S _ => sum_congr rfl fun c _ => ?_
      by_cases h0 : S ∈ w c <;> simp [h0]
    _ = ∑ g, ∑ S, (prior P y Z a g S).card * L^(r-S.card) := by
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun g S => (prior P y Z a g S).card * L^(r-S.card))]
      unfold w
      simp only [split_cost,sum_mul]
    _ ≤ _ := by
      rw [qty_sum,sum_mul]
      apply sum_le_sum
      intro g _
      apply (prior_cost P y Z a h g L).trans
      by_cases h0 : y ∈ P (base Z a g) <;> simp [h0]

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} {t u m : ℕ} (P : Finset X → Finset X) (E : Rows X m)

def used (G : Finset X) (C : X → Finset X) (x : X) := G.filter fun y => x ∈ C y

def Permitted (t u : ℕ) (G : Finset X) :=
  ∃ C : X → Finset X, (∀ y ∈ G, Protects P y E u (C y)) ∧
    ∀ x, (used G C x).card ≤ t

variable [Fintype X]

lemma cannot_cover (t u : ℕ) (full : Complete E t) (live : ∀ i, (E i).Nonempty)
    (finds : Finds E P) {G : Finset X} (ok : Permitted P E t u G) :
    Fintype.card X < 2*(univ \ G).card := by
  by_contra! low
  obtain ⟨C,legal,cap⟩ := ok
  let b : Book X t := fun a => match a with
    | none => ⟨∅,by simp⟩
    | some x => ⟨used G C x,cap x⟩
  obtain ⟨i,free,unique⟩ := full (univ \ G) b low
  have good (y) (hy : y ∉ univ \ G) : y ∈ G := by simpa using hy
  apply no_cover (C:=C) finds live (univ \ G)
    (fun y h => (legal y (good y h)).2.1) (fun y h => (legal y (good y h)).2.2) i free
  intro j lt
  have reach (y) (hy : y ∈ E i) (h : Meets (insert y (C y)) (E j)) :
      y ∈ cloud b (E j) := by
    obtain ⟨x,hx,hit⟩ := h
    refine mem_biUnion.mpr ⟨x,hit,?_⟩
    rcases mem_insert.mp hx with eq|inside
    · rw [eq]; exact mem_insert_self _ _
    have yG : y ∈ G := good y fun n => free ⟨y,hy,n⟩
    exact mem_insert_of_mem (show y ∈ used G C x from mem_filter.mpr ⟨yG,inside⟩)
  exact fun y hy hit z hz ht => unique j lt y (reach y hy hit) hy z (reach z hz ht) hz

lemma cost_degree (G : Finset X) (C : X → Finset X)
    (small : ∀ y ∈ G, (C y).card ≤ u) :
    ∑ x, (used G C x).card ≤ Fintype.card X*u := by
  have eq : ∑ x, (used G C x).card = ∑ y ∈ G, (C y).card := by
    simp only [used,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← card_filter]
    simp
  rw [eq]
  apply le_trans _ (Nat.mul_le_mul_right u (card_le_univ G))
  apply (sum_le_sum small).trans
  simp

omit [Fintype X] in
lemma more {C : X → Finset X} {G D : Finset X} {y : X}
    (legal : ∀ z ∈ G, Protects P z E u (C z))
    (cap : ∀ x, (used G C x).card ≤ t)
    (new : y ∉ G) (safe : Protects P y E u D)
    (room : ∀ x ∈ D, (used G C x).card < t) :
    Permitted P E t u (insert y G) := by
  let C' (z : X) := if z = y then D else C z
  have ne (z) (hz : z ∈ G) : z ≠ y := fun e => new (e ▸ hz)
  refine ⟨C',?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with h|h
    · rw [h]; simpa only [C',ite_eq_left rfl] using safe
    · rw [show C' z = C z from ite_eq_right (ne z h)]
      exact legal z h
  intro x
  have prev (z) (hz : z ∈ G) (h : x ∈ C' z) : z ∈ used G C x := by
    rw [show C' z = C z from ite_eq_right (ne z hz)] at h
    exact mem_filter.mpr ⟨hz,h⟩
  by_cases h : x ∈ D
  · apply le_trans _ (show (insert y (used G C x)).card ≤ t from
      (card_insert_le _ _).trans (room x h))
    apply card_le_card
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_insert.mpr ((mem_insert.mp a).imp_right fun i => prev z i b)
  apply le_trans _ (cap x)
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  rcases mem_insert.mp a with e|e
  · rw [e] at b
    exact (h (by simpa [C'] using b)).elim
  exact prev z e b

theorem saturate (full : Complete E t) (live : ∀ i, (E i).Nonempty)
    (finds : Finds E P) (u : ℕ) :
    ∃ H Z : Finset X, Fintype.card X < 2*H.card ∧ Z.card*t ≤ Fintype.card X*u ∧
      ∀ y ∈ H, ¬ ∃ C, Protects P y E u C ∧ ∀ x ∈ C, x ∉ Z := by
  let A := marks (Permitted P E t u)
  have ini : ∅ ∈ A := mem_marks.mpr ⟨fun _ => ∅,by simp,by simp [used]⟩
  obtain ⟨G,hG,optimal⟩ := exists_max_image A Finset.card ⟨∅,ini⟩
  have ok : Permitted P E t u G := mem_marks.mp hG
  have large := cannot_cover P E t u full live finds ok
  obtain ⟨C,legal,cap⟩ := ok
  let Z := marks fun x => t ≤ (used G C x).card
  refine ⟨univ \ G,Z,large,?_,?_⟩
  · calc
      _ = ∑ _ ∈ Z,t := by simp
      _ ≤ ∑ x ∈ Z,(used G C x).card := sum_le_sum fun _ hx => (mem_marks (p:=fun x => t ≤ (used G C x).card)).mp hx
      _ ≤ ∑ x,(used G C x).card := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := cost_degree G C fun y hy => (Nat.le_succ _).trans (legal y hy).1
  rintro y hy ⟨D,safe,free⟩
  have newer := (mem_sdiff.mp hy).2
  have extend := more P E legal cap newer safe
    (fun x hx => lt_of_not_ge fun h => free x hx (mem_marks.mpr h))
  have no := optimal (insert y G) (mem_marks.mpr extend)
  rw [card_insert_of_notMem newer] at no
  omega

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {q r L m u : ℕ}

lemma half_factor (pos : 0 < L) (space : 2*(r*q) ≤ L) : (q+L)^r ≤ 2*L^r := by
  have step (i : ℕ) (hi : i*q ≤ L) : (q+L)^i*(L-i*q) ≤ L^i * L := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul] at hi
      have e : q+ (L-(i*q+q)) = L-i*q := by omega
      have one : (q+L)*(L-(i*q+q)) ≤ L*(L-i*q) := by
        conv_rhs => rw [← e,mul_add]
        rw [add_mul]
        exact Nat.add_le_add_right ((Nat.mul_le_mul_left q (Nat.sub_le _ _)).trans_eq
          (mul_comm _ _)) _
      rw [pow_succ,Nat.succ_mul,mul_assoc]
      apply (Nat.mul_le_mul_left _ one).trans
      rw [mul_left_comm,pow_succ]
      apply le_trans (Nat.mul_le_mul_left L (ih (by omega)))
      exact le_of_eq (by ring)
  have h := step r (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ (q+L)^r*(2*(L-r*q)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((q+L)^r*(L-r*q)) := by ring
    _ ≤ 2*(L^r*L) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

variable {X : Type*} [Fintype X] (E : Rows X m) (P : Finset X → Finset X)

theorem frequent (wide : Expansion E (2*L) u) (pos : 0 < L)
    (h : Local P r) (budget : 1+r*L^r ≤ u) (Z : Finset X) (a : Fin q) (y : X)
    (space : 2*(r*q) ≤ L) (no : ¬∃ C, Protects P y E u C ∧ ∀ x ∈ C, x ∉ Z) :
    Fintype.card (X → Fin q) ≤ 2*qty (fun c => y ∈ P (base Z a c)) := by
  have one (c : X → Fin q) (_ : c ∈ univ) :
      L^r ≤ charge r L (fragments P y (base Z a c)) := by
    by_contra! small
    obtain ⟨C,ok,free⟩ := avoid_all P y wide pos h budget _ small
    exact no ⟨C,ok,fun x hx mem => free x hx (mem_union_left _ mem)⟩
  have s := (sum_le_sum one).trans (combined P y Z a h L)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at s
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=r) pos)
  exact (s.trans (Nat.mul_le_mul_left _ (half_factor pos space))).trans_eq (by ring)

lemma base_size (Z : Finset X) (a : Fin q) (small : q*Z.card ≤ Fintype.card X) :
    q*(∑ c, (base Z a c).card) ≤ 2*Fintype.card X*Fintype.card (X → Fin q) := by
  let M := Fintype.card (X → Fin q)
  let A (c : X → Fin q) := marks fun x => c x = a
  have key (x : X) : q * qty (fun c : X → Fin q => c x = a) = M := by
    have val : qty (fun b : Fin q => b = a) = 1 := by
      have z : marks (fun b : Fin q => b = a) = {a} := by ext; rw [mem_marks,mem_singleton]
      rw [qty,z,card_singleton]
    have u := qty_small_coord (fun b => b = a) x
    rw [Fintype.card_fin,val,one_mul] at u
    exact u
  have tot : q * ∑ c, (A c).card = Fintype.card X*M := by
    change q*∑ c : X → Fin q, qty (fun x => c x = a) = _
    rw [qty_swap (fun c : X → Fin q => fun x => c x = a),mul_sum]
    simp only [key,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ]
  have b (c) (_ : c ∈ univ) : (base Z a c).card ≤ Z.card+(A c).card :=
    card_union_le Z _
  apply (Nat.mul_le_mul_left _ (sum_le_sum b)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_add,tot]
  have le := Nat.mul_le_mul_right M small
  change q*(M*Z.card)+Fintype.card X*M ≤ 2*Fintype.card X*M
  nlinarith only [le]

lemma fired (Z H : Finset X) (a : Fin q)
    (every : ∀ y ∈ H, Fintype.card (X → Fin q) ≤
      2*qty (fun c => y ∈ P (base Z a c))) :
    H.card*Fintype.card (X → Fin q) ≤ 2*∑ c, (P (base Z a c)).card := by
  have h := sum_le_sum every
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum_of_subset (subset_univ H))
  rw [qty_swap (fun y c => y ∈ P (base Z a c))]
  apply sum_le_sum
  intro c _
  apply card_le_card
  exact fun _ hy => mem_marks.mp hy

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {r L k m u : ℕ}
variable (P : Finset X → Finset X) (y : X) (Z : Finset X)

omit [Fintype X] in
lemma covers_empty (r : ℕ) : Covers P y Z r {∅} := by
  simp [Covers]

def options (r : ℕ) := marks (Covers P y Z r)

lemma offer_exists (r : ℕ) : (options P y Z r).Nonempty :=
  ⟨{∅},mem_marks.mpr (covers_empty P y Z r)⟩

def bill (w : ℕ → ℕ) (F : Finset (Finset X)) := ∑ S ∈ F, w S.card

def leastBill (r : ℕ) (w : ℕ → ℕ) := ((options P y Z r).image (bill w)).min'
  ((offer_exists P y Z r).image _)

lemma chosenBill (r : ℕ) (w : ℕ → ℕ) :
    ∃ F, Covers P y Z r F ∧ bill w F = leastBill P y Z r w := by
  obtain ⟨F,hF,eq⟩ := mem_image.mp (min'_mem _ ((offer_exists P y Z r).image (bill w)))
  exact ⟨F,mem_marks.mp hF,eq⟩

lemma leastBill_le {F : Finset (Finset X)} (ok : Covers P y Z r F) (w : ℕ → ℕ) :
    leastBill P y Z r w ≤ bill w F :=
  min'_le _ _ (mem_image.mpr ⟨F,mem_marks.mpr ok,rfl⟩)

lemma leastBill_cap (r : ℕ) (w : ℕ → ℕ) : leastBill P y Z r w ≤ w 0 := by
  simpa [bill] using leastBill_le P y Z (covers_empty P y Z r) w

def tariff (r L : ℕ) := leastBill P y Z r (fun t => L^(r-t))

lemma tariff_le {F : Finset (Finset X)} (ok : Covers P y Z r F) (L : ℕ) :
    tariff P y Z r L ≤ charge r L F :=
  leastBill_le P y Z ok (fun t => L^(r-t))

lemma tariff_cap (r L : ℕ) : tariff P y Z r L ≤ L^r :=
  leastBill_cap P y Z r (fun t => L^(r-t))

lemma full_price {E : Rows X m} (wide : Expansion E (2*L) u) (pos : 0 < L)
    (budget : 1+r*L^r ≤ u)
    (no : ¬∃ C, Protects P y E u C ∧ ∀ x ∈ C, x ∉ Z) :
    L^r ≤ tariff P y Z r L := by
  obtain ⟨F,ok,eq⟩ := chosenBill P y Z r (fun t => L^(r-t))
  unfold tariff
  rw [← eq]
  exact le_of_not_gt fun low => no (avoid_list P y wide pos budget Z _ ok low)

def shortened (D : Finset X) (k : ℕ) (B : Finset X) :=
  marks fun x => ∃ T ⊆ B, T.card < k ∧ x ∈ P (D ∪ T)

lemma short_local (D : Finset X) (k : ℕ) : Local (shortened P D k) (k-1) := by
  constructor
  · intro B C sub x hx
    obtain ⟨T,inc,sz,yes⟩ := mem_marks.mp hx
    exact mem_marks.mpr ⟨T,inc.trans sub,sz,yes⟩
  intro B x hx
  obtain ⟨T,inc,sz,yes⟩ := mem_marks.mp hx
  exact ⟨T,inc,by omega,mem_marks.mpr ⟨T,fun _ h => h,sz,yes⟩⟩

lemma short_sub (mono : Monotone P) (D : Finset X) (k : ℕ) (B : Finset X) :
    shortened P D k B ⊆ P (D ∪ B) := by
  intro x hx
  obtain ⟨T,inc,_,yes⟩ := mem_marks.mp hx
  exact mono (union_subset_union (fun _ h => h) inc) yes

def debris (D : Finset X) (k : ℕ) := (fragments P y D).filter fun S => k ≤ S.card

lemma step_bill (loc : Local P r) (D : Finset X) (inc : Z ⊆ D) (k : ℕ) (w : ℕ → ℕ) :
    leastBill P y Z r w ≤ leastBill (shortened P D k) y Z r w + bill w (debris P y D k) := by
  obtain ⟨F,⟨sz,free,covers⟩,eq⟩ := chosenBill (shortened P D k) y Z r w
  let G := debris P y D k
  have ok : Covers P y Z r (F ∪ G) := by
    refine ⟨fun S hs => ?_,fun S hs x hx => ?_,fun B yes => ?_⟩
    · exact (mem_union.mp hs).elim (sz S)
        fun h => fragment_size P y loc D _ (mem_filter.mp h).1
    · exact (mem_union.mp hs).elim (fun h => free S h x hx)
        fun h w => avoids_base P y (mem_filter.mp h).1 hx (inc w)
    obtain ⟨S,hs,sub⟩ := fragment_cover P y loc.1 D B yes
    rcases lt_or_ge S.card k with lt|ge
    · obtain ⟨T,ht,sub'⟩ := covers B (mem_marks.mpr ⟨S,sub,lt,fragment_hit P y hs⟩)
      exact ⟨T,mem_union_left _ ht,sub'⟩
    exact ⟨S,mem_union_right _ (mem_filter.mpr ⟨hs,ge⟩),sub⟩
  apply (leastBill_le P y Z ok w).trans
  rw [← eq]
  exact Nat.le.intro (show bill w (F ∪ G) + bill w (F ∩ G) = _ from sum_union_inter)

lemma reassess (loc : Local P r) (D : Finset X) (inc : Z ⊆ D) (k L : ℕ) :
    tariff P y Z r L ≤ tariff (shortened P D k) y Z r L + charge r L (debris P y D k) :=
  step_bill P y Z loc D inc k (fun t => L^(r-t))

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

universe v
variable {X : Type v} [Fintype X] {q : ℕ}

structure Trial (X : Type v) where
  Index : Type v
  finite : Fintype Index
  live : Nonempty Index
  draw : Index → Finset X

instance (b : Trial X) : Fintype b.Index := b.finite
instance (b : Trial X) : Nonempty b.Index := b.live

def noneYet (X : Type v) : Trial X where
  Index := PUnit.{v+1}
  finite := inferInstance
  live := inferInstance
  draw _ := ∅

variable (S : Trial X) (a : Fin q)
def coat : Trial X where
  Index := (X → Fin q) × S.Index
  finite := inferInstance
  live := by
    let : Nonempty (Fin q) := ⟨a⟩
    exact inferInstance
  draw p := base ∅ a p.1 ∪ S.draw p.2

def trialSize := Fintype.card S.Index
def lengthTotal := ∑ i, (S.draw i).card

lemma size_coat : trialSize (coat S a) = Fintype.card (X → Fin q)*trialSize S :=
  Fintype.card_prod _ _

omit [Fintype X] in
lemma length_none : lengthTotal (noneYet X) = 0 := by
  simp [lengthTotal,noneYet]

lemma exact_base :
    q*(∑ c : X → Fin q, (base ∅ a c).card) =
      Fintype.card X*Fintype.card (X → Fin q) := by
  let M := Fintype.card (X → Fin q)
  have key (x : X) : q * qty (fun c : X → Fin q => c x = a) = M := by
    have val : qty (fun b : Fin q => b = a) = 1 := by
      have z : marks (fun b : Fin q => b = a) = {a} := by ext; rw [mem_marks,mem_singleton]
      rw [qty,z,card_singleton]
    have u := qty_small_coord (fun b => b = a) x
    rw [Fintype.card_fin,val,one_mul] at u
    exact u
  simp only [base,empty_union]
  change q*∑ c : X → Fin q, qty (fun x => c x = a) = _
  rw [qty_swap (fun c : X → Fin q => fun x => c x = a),mul_sum]
  simp only [key,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,M]

lemma length_coat :
    q*lengthTotal (coat S a) ≤
      trialSize S*(Fintype.card X*Fintype.card (X → Fin q))+
      q*(Fintype.card (X → Fin q)*lengthTotal S) := by
  change q*(∑ p : (X → Fin q) × S.Index, (base ∅ a p.1 ∪ S.draw p.2).card) ≤ _
  apply (Nat.mul_le_mul_left q (sum_le_sum fun p _ => card_union_le _ _)).trans
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← mul_sum]
  rw [mul_add,mul_left_comm q,exact_base]
  exact le_rfl

def wins (Z : Finset X) (P : Finset X → Finset X) (y : X) :=
  qty fun i => y ∈ P (Z ∪ S.draw i)

lemma add_base (Z : Finset X) (P : Finset X → Finset X) (y : X)
    (mono : Monotone P) (k : ℕ) :
    (∑ c, wins S Z (shortened P (base Z a c) k) y) ≤ wins (coat S a) Z P y := by
  simp only [wins,qty_sum]
  change _ ≤ ∑ p : (X → Fin q) × S.Index, @ite ℕ (y ∈ P (Z ∪ (base ∅ a p.1 ∪ S.draw p.2))) (Classical.propDecidable _) 1 0
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro i _
  split_ifs with h g
  · exact le_rfl
  · have good := short_sub P mono _ _ _ h
    have eq : base Z a c ∪ (Z ∪ S.draw i) = Z ∪ (base ∅ a c ∪ S.draw i) := by
      ext; simp only [mem_union,base,empty_union]; tauto
    rw [eq] at good
    exact False.elim (g good)
  all_goals exact Nat.zero_le _

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {k r q L t : ℕ}

lemma decay_factor (pos : 0 < k) : 4*k*2^(2*k) ≤ 16^k := by
  rw [pow_mul,show (16:ℕ) = 4*4 by decide,mul_pow]
  apply Nat.mul_le_mul_right
  induction k, pos using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

def Light (w : ℕ → ℕ) (k r q : ℕ) :=
  ∀ t, k ≤ t → t ≤ r → t ≤ 2*k → (16*q)^t*w t ≤ w 0

lemma long_piece {w : ℕ → ℕ} (pos : 0 < k) (wide : Light w k r q) (ge : k ≤ t)
    (le : t ≤ r) (lim : t ≤ 2*k) :
    4*k*(q+q)^(2*k)*w t ≤ w 0*q^(2*k-t) := by
  rw [show q+q = 2*q by omega,mul_pow,← mul_assoc]
  have a : 4*k*2^(2*k) ≤ 16^t :=
    (decay_factor pos).trans (Nat.pow_le_pow_right (by decide) ge)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a)).trans
  have b : q^(2*k) = q^t*q^(2*k-t) := by rw [← pow_add,Nat.add_sub_of_le lim]
  rw [b,← mul_assoc,← mul_pow,mul_right_comm]
  exact Nat.mul_le_mul_right _ (wide t ge le lim)

variable {w : ℕ → ℕ}
variable (P : Finset X → Finset X) (y : X) (Z : Finset X) (a : Fin q)

lemma debris_at (D : Finset X) (pos : 0 < k) (wide : Light w k r q)
    (loc : Local P r) (len : Local P (2*k)) :
    4*k*(q+q)^(2*k)*bill w (debris P y D k) ≤
    w 0*charge (2*k) q (fragments P y D) := by
  rw [bill,charge,mul_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun S => k ≤ S.card)
    (fragments P y D)))
  apply sum_le_sum
  intro S hs
  obtain ⟨inF,ge⟩ := mem_filter.mp hs
  exact long_piece pos wide ge (fragment_size P y loc D S inF)
    (fragment_size P y len D S inF)

theorem debris_bound (pos : 0 < k) (wide : Light w k r q)
    (loc : Local P r) (len : Local P (2*k)) :
    4*k*(∑ c, bill w (debris P y (base Z a c) k)) ≤
      Fintype.card (X → Fin q)*w 0 := by
  have bound := sum_le_sum fun c (_ : c ∈ univ) =>
    debris_at P y (base Z a c) pos wide loc len
  rw [← mul_sum,← mul_sum] at bound
  have le : qty (fun c => y ∈ P (base Z a c)) ≤ Fintype.card (X → Fin q) :=
    card_le_univ _
  have s := (combined P y Z a len q).trans (Nat.mul_le_mul_right _ le)
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2*k) (by omega : 0 < q+q))
  rw [mul_right_comm (4*k)]
  exact (bound.trans (Nat.mul_le_mul_left _ s)).trans_eq (by ring)

theorem debris_cost (pos : 0 < k) (wide : 16*q ≤ L)
    (loc : Local P r) (len : Local P (2*k)) :
    4*k*(∑ c, charge r L (debris P y (base Z a c) k)) ≤
      Fintype.card (X → Fin q)*L^r := by
  apply debris_bound (w:=fun t => L^(r-t)) P y Z a pos _ loc len
  intro t _ le _
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left wide t)).trans
  rw [← pow_add,Nat.add_sub_of_le le]
  exact le_rfl

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {j q : ℕ}
abbrev Rounds (X : Type*) (q j : ℕ) := Fin j → X → Fin q

lemma rounds_card :
    Fintype.card (Rounds X q (j+1)) =
      Fintype.card (X → Fin q)*Fintype.card (Rounds X q j) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Fin.consEquiv (n:=j) fun _ => X → Fin q).symm

lemma rounds_sum (f : Rounds X q (j+1) → ℕ) :
    ∑ u, f u = ∑ c : X → Fin q, ∑ d : Rounds X q j,
      f (Fin.cons (α:=fun _ => X → Fin q) c d) := by
  rw [← (Fin.consEquiv (n:=j) fun _ => X → Fin q).sum_comp f,Fintype.sum_prod_type]
  rfl

variable (Z : Finset X) (a : Fin q)
def draw (u : Rounds X q j) := Z ∪ marks fun x => ∃ i, u i x = a

lemma draw_none (u : Rounds X q 0) : draw Z a u = Z := by
  ext x
  simp [draw,mem_marks]

lemma draw_cons (c : X → Fin q) (d : Rounds X q j) :
    draw Z a (Fin.cons (α:=fun _ => X → Fin q) c d) = base Z a c ∪ draw Z a d := by
  ext x
  simp only [draw,base,mem_union,mem_marks,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]
  tauto

lemma draw_size (small : q*Z.card ≤ Fintype.card X) (j : ℕ) :
    q*(∑ u : Rounds X q j, (draw Z a u).card) ≤
      (2*j+1)*Fintype.card X*Fintype.card (Rounds X q j) := by
  induction j with
  | zero =>
    simp only [draw_none,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,zero_add,mul_zero,one_mul]
    simpa only [mul_left_comm,mul_comm,mul_assoc] using
      Nat.mul_le_mul_left (Fintype.card (Rounds X q 0)) small
  | succ j ih =>
    rw [rounds_sum,rounds_card]
    have step (c : X → Fin q) (_ : c ∈ univ) :
        (∑ d : Rounds X q j, (draw Z a (Fin.cons (α:=fun _ => X → Fin q) c d)).card) ≤
        Fintype.card (Rounds X q j)*(base Z a c).card +
          ∑ d : Rounds X q j,(draw Z a d).card := by
      simp only [draw_cons]
      have l := sum_le_sum fun d (_ : d ∈ (univ : Finset (Rounds X q j))) =>
        card_union_le (base Z a c) (draw Z a d)
      rwa [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at l
    apply (Nat.mul_le_mul_left q (sum_le_sum step)).trans
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_add,
      mul_left_comm q,mul_left_comm q]
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (base_size Z a small))
      (Nat.mul_le_mul_left _ ih)).trans
    exact le_of_eq (by ring)

variable (P : Finset X → Finset X) (y : X)

def times (j : ℕ) := qty fun u : Rounds X q j => y ∈ P (draw Z a u)

lemma times_next (mono : Monotone P) (k : ℕ) :
    (∑ c, times Z a (shortened P (base Z a c) k) y j) ≤ times Z a P y (j+1) := by
  simp only [times,qty_sum]
  rw [rounds_sum]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro d _
  rw [draw_cons]
  split_ifs with h g
  · exact le_rfl
  · exact False.elim (g (short_sub P mono _ _ _ h))
  all_goals exact Nat.zero_le _

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {q r k L j : ℕ}

lemma keep_width {P : Finset X → Finset X} (D : Finset X) (k : ℕ) (orig : Local P r) :
    Local (shortened P D k) r := by
  refine ⟨(short_local P D k).1,?_⟩
  intro B y hy
  obtain ⟨T,sub,len,hit⟩ := mem_marks.mp hy
  obtain ⟨A,inc,le,ok⟩ := orig.2 _ _ hit
  have h : A ∩ T ⊆ T := inter_subset_right
  refine ⟨A ∩ T,h.trans sub,(card_le_card inter_subset_left).trans le,
    mem_marks.mpr ⟨A ∩ T,fun _ a => a,lt_of_le_of_lt (card_le_card h) len,orig.1 ?_ ok⟩⟩
  intro x hx
  exact mem_union.mpr ((mem_union.mp (inc hx)).imp_right fun f => mem_inter.mpr ⟨hx,f⟩)

lemma roll_step {a M N p S D U V T : ℕ} (pos : 0 < a)
    (price : M*p ≤ S+D)
    (ih : 2*a*N*S ≤ 2*a*T*U+M*((a-1)*N*T))
    (debt : 4*a*D ≤ M*T) (inc : U ≤ V) :
    2*(2*a)*(M*N)*p ≤ 2*(2*a)*T*V+(2*a-1)*(M*N)*T := by
  have eq : 2*a-1 = 2*(a-1)+1 := by omega
  have extra := Nat.mul_le_mul_left (2*a*T) inc
  calc
    _ = 4*a*N*(M*p) := by ring
    _ ≤ 4*a*N*(S+D) := Nat.mul_le_mul_left _ price
    _ = 2*(2*a*N*S)+N*(4*a*D) := by ring
    _ ≤ 2*(2*a*T*V+M*((a-1)*N*T))+N*(M*T) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 (ih.trans (Nat.add_le_add_right extra _)))
        (Nat.mul_le_mul_left _ debt)
    _ = _ := by rw [eq]; ring

variable (P : Finset X → Finset X) (y : X) (Z : Finset X) (a : Fin q)

lemma zero_round (h : Local P 0) (r L : ℕ) :
    Fintype.card (Rounds X q 0)*tariff P y Z r L ≤ L^r*times Z a P y 0 := by
  by_cases yes : y ∈ P Z
  · have e : times Z a P y 0 = Fintype.card (Rounds X q 0) := by
      simp [times,qty_sum,draw_none,yes]
    rw [e,mul_comm (L^r)]
    exact Nat.mul_le_mul_left _ (tariff_cap P y Z r L)
  have no : Covers P y Z r ∅ := by
    refine ⟨by simp,by simp,?_⟩
    intro B hit
    obtain ⟨T,_,le,ok⟩ := h.2 B y hit
    rw [card_eq_zero.mp (by omega : T.card = 0)] at ok
    exact False.elim (yes (h.1 (empty_subset _) ok))
  have l := tariff_le P y Z no L
  simp only [charge,sum_empty] at l
  rw [Nat.eq_zero_of_le_zero l,mul_zero]
  exact Nat.zero_le _

lemma price_step (orig : Local P r) (k L : ℕ) :
    Fintype.card (X → Fin q)*tariff P y Z r L ≤
      (∑ c, tariff (shortened P (base Z a c) k) y Z r L) +
      (∑ c, charge r L (debris P y (base Z a c) k)) := by
  have z := sum_le_sum fun c (_ : c ∈ univ) =>
    reassess P y Z orig (base Z a c) subset_union_left k L
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] using z

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {j q r L : ℕ}
variable (P : Finset X → Finset X) (y : X) (Z : Finset X) (a : Fin q)

theorem price_rounds (orig : Local P r) (len : Local P (2^j-1)) (wide : 16*q ≤ L) :
    2*2^j*Fintype.card (Rounds X q j)*tariff P y Z r L ≤
      2*2^j*L^r*times Z a P y j+(2^j-1)*Fintype.card (Rounds X q j)*L^r := by
  induction j generalizing P with
  | zero =>
    have lb := Nat.mul_le_mul_left 2 (zero_round P y Z a len r L)
    simpa only [pow_zero,tsub_self,zero_mul,add_zero,mul_one,mul_assoc] using lb
  | succ j ih =>
    let Q (c) := shortened P (base Z a c) (2^j)
    have one (c : X → Fin q) (_ : c ∈ univ) :
        2*2^j*Fintype.card (Rounds X q j)*tariff (Q c) y Z r L ≤
          2*2^j*L^r*times Z a (Q c) y j+(2^j-1)*Fintype.card (Rounds X q j)*L^r :=
      ih (Q c) (keep_width _ _ orig) (short_local P _ _)
    have all := sum_le_sum one
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
      Nat.cast_id] at all
    have strong : Local P (2*2^j) :=
      local_increase len (by rw [pow_succ']; omega)
    have hp : 0 < 2^j := Nat.pow_pos (by decide)
    rw [rounds_card,pow_succ']
    exact roll_step hp (price_step P y Z a orig (2^j) L) all
      (debris_cost P y Z a hp wide orig strong)
      (times_next Z a P y orig.1 _)

lemma paid_half {k M p T v : ℕ} (pos : 0 < k) (tp : 0 < T) (high : T ≤ p)
    (step : 2*k*M*p ≤ 2*k*T*v+(k-1)*M*T) : M ≤ 2*v := by
  have a : 2*k*M*T ≤ 2*k*T*v+(k-1)*M*T :=
    (Nat.mul_le_mul_left _ high).trans step
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos tp)
  have b : (k-1)*M*T ≤ k*M*T :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  nlinarith only [a,b]

theorem paid_often (orig : Local P r) (few : r < 2^j)
    (wide : 16*q ≤ L) (high : L^r ≤ tariff P y Z r L) :
    Fintype.card (Rounds X q j) ≤ 2*times Z a P y j := by
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have step := price_rounds P y Z a orig
    (local_increase orig (show r ≤ 2^j-1 by omega)) wide
  exact paid_half (by exact Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by omega))
    high step

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {L D r k q m u : ℕ}

def floorFee (r L D t : ℕ) := max (D*L^(r-t)) (L^r)

lemma floor_zero (r L : ℕ) (pos : 0 < D) : floorFee r L D 0 = D*L^r :=
  max_eq_left (Nat.le_mul_of_pos_left _ pos)

lemma floor_light (pos : 0 < D) (wide : 16*q ≤ L) (cap : (16*q)^(2*k) ≤ D)
    (hq : 0 < q) :
    Light (floorFee r L D) k r q := by
  intro t _ le lim
  rw [floor_zero r L pos,floorFee]
  rcases max_choice (D*L^(r-t)) (L^r) with h|h <;> rw [h]
  · apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left wide t)).trans
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le le]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) lim).trans cap)

variable {X : Type*} [Fintype X]
variable (P : Finset X → Finset X) (y : X) (Z : Finset X)

theorem floor_full {E : Rows X m} (wide : Expansion E (2*L) u)
    (pos : 0 < L) (pd : 0 < D) (budget : 1+r*D ≤ u)
    (no : ¬∃ C, Protects P y E u C ∧ ∀ x ∈ C, x ∉ Z) :
    floorFee r L D 0 ≤ leastBill P y Z r (floorFee r L D) := by
  obtain ⟨F,ok,eq⟩ := chosenBill P y Z r (floorFee r L D)
  rw [← eq,floor_zero r L pd]
  by_contra! bad
  have count : F.card ≤ D := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=r) pos)
    apply le_trans _ bad.le
    calc
      _ = ∑ _ ∈ F, L^r := by simp
      _ ≤ _ := sum_le_sum fun S _ => le_max_right (D*L^(r-S.card)) _
  have cheap : charge r L F < L^r := by
    by_contra! high
    apply bad.not_ge
    apply (Nat.mul_le_mul_left D high).trans
    rw [charge,mul_sum]
    exact sum_le_sum fun S _ => le_max_left _ (L^r)
  exact no (avoid_sparse P y wide pos budget Z F ok count cheap)

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {r q j : ℕ} {w : ℕ → ℕ}
variable (Z : Finset X)

def Typical (S : Trial X) (r j : ℕ) (w : ℕ → ℕ) :=
  ∀ (P : Finset X → Finset X) y, Local P r → Local P (2^j-1) →
    2*2^j*trialSize S*leastBill P y Z r w ≤
      2*2^j*w 0*wins S Z P y+(2^j-1)*trialSize S*w 0

lemma typical_start (r : ℕ) (w : ℕ → ℕ) : Typical Z (noneYet X) r 0 w := by
  intro P y _ h
  have z : Local P 0 := h
  simp only [pow_zero,tsub_self,zero_mul,add_zero,mul_one]
  by_cases yes : y ∈ P Z
  · have e : wins (noneYet X) Z P y = trialSize (noneYet X) := by
      rw [wins,qty_sum]
      have every (i : (noneYet X).Index) : y ∈ P (Z ∪ (noneYet X).draw i) := by
        change y ∈ P (Z ∪ ∅)
        simpa using yes
      simp only [every,↓reduceIte,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,trialSize]
    rw [e,mul_right_comm 2 (w 0)]
    exact Nat.mul_le_mul_left _ (leastBill_cap P y Z r w)
  have no : Covers P y Z r ∅ := by
    refine ⟨by simp,by simp,?_⟩
    intro B hit
    obtain ⟨T,_,le,ok⟩ := z.2 B y hit
    rw [card_eq_zero.mp (by omega : T.card = 0)] at ok
    exact False.elim (yes (z.1 (empty_subset _) ok))
  have l := leastBill_le P y Z no w
  simp only [bill,sum_empty] at l
  rw [Nat.eq_zero_of_le_zero l,mul_zero]
  exact Nat.zero_le _

lemma typical_add (S : Trial X) (a : Fin q) (next : Typical Z S r j w)
    (cheap : Light w (2^j) r q) : Typical Z (coat S a) r (j+1) w := by
  intro P y orig len
  let Q (c) := shortened P (base Z a c) (2^j)
  have one (c : X → Fin q) (_ : c ∈ univ) :
      2*2^j*trialSize S*leastBill (Q c) y Z r w ≤
        2*2^j*w 0*wins S Z (Q c) y+(2^j-1)*trialSize S*w 0 :=
    next (Q c) y (keep_width _ _ orig) (short_local P _ _)
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at all
  have strong : Local P (2*2^j) :=
    local_increase len (by rw [pow_succ']; omega)
  have hp : 0 < 2^j := Nat.pow_pos (by decide)
  have step := sum_le_sum fun c (_ : c ∈ univ) =>
    step_bill P y Z orig (base Z a c) subset_union_left (2^j) w
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,sum_add_distrib] at step
  rw [size_coat,pow_succ']
  exact roll_step hp step all (debris_bound P y Z a hp cheap orig strong)
    (add_base S a Z P y orig.1 _)

theorem typical_end (S : Trial X) (ok : Typical Z S r j w) (few : r < 2^j)
    (pos : 0 < w 0) (P : Finset X → Finset X) (y : X) (orig : Local P r)
    (high : w 0 ≤ leastBill P y Z r w) :
    trialSize S ≤ 2*wins S Z P y :=
  paid_half (Nat.pow_pos (n:=j) (by decide : 0 < 2)) pos high
    (ok P y orig (local_increase orig (by omega)))

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {q r j J t D L : ℕ}

lemma times_linear (hq : 0 < q) (ht : 0 < t) : 16*q*t ≤ (16*q)^t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [Nat.mul_succ,pow_succ]
    have a : 16*q ≤ 16*q*t := Nat.le_mul_of_pos_right _ ht
    have g := Nat.mul_le_mul_left ((16*q)^t) (show 2 ≤ 16*q by omega)
    omega

lemma cap_step (hq : 0 < q) (ht : 0 < t) (room : 2^j*t ≤ r) :
    (16*(q*min t J))^(2*2^j) ≤ (16*q)^(2*r) := by
  have bd : 16*(q*min t J) ≤ (16*q)^t := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (times_linear hq ht)
  apply (Nat.pow_le_pow_left bd _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  nlinarith only [room]

lemma min_budget (t J : ℕ) : J*t ≤ (J+t)*min t J := by
  rcases le_total t J with h|h
  · rw [min_eq_left h]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  rw [min_eq_right h,mul_comm J]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

lemma roll_cost {N M A C B : ℕ} (ht : 0 < t) (hj : 0 < J)
    (step : q*min t J*C ≤ M*(N*A)+q*min t J*(A*B))
    (rest : J*(2*t)*q*B ≤ (2*J+2*t*j)*N*M) :
    J*t*q*C ≤ (2*J+t*(j+1))*N*(A*M) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*min t J by omega)
  calc
    _ = 2*(J*t)*(q*min t J*C) := by ring
    _ ≤ 2*(J*t)*(M*(N*A)+q*min t J*(A*B)) := Nat.mul_le_mul_left _ step
    _ = (J*t)*(2*M*N*A)+(min t J*A)*(J*(2*t)*q*B) := by ring
    _ ≤ ((J+t)*min t J)*(2*M*N*A)+(min t J*A)*((2*J+2*t*j)*N*M) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (min_budget t J)) (Nat.mul_le_mul_left _ rest)
    _ = _ := by ring

theorem schedule (Z : Finset X) (hq : 0 < q) (hj : 0 < J)
    (wide : 16*(q*J) ≤ L) (room : (16*q)^(2*r) ≤ D)
    (ht : 0 < t) (span : 2^j*t ≤ 2*r) :
    ∃ S : Trial X, Typical Z S r j (floorFee r L D) ∧
      J*t*q*lengthTotal S ≤ (2*J+t*j)*Fintype.card X*trialSize S := by
  induction j generalizing t with
  | zero =>
    exact ⟨noneYet X,typical_start Z _ _,by rw [length_none,mul_zero]; exact Nat.zero_le _⟩
  | succ j ih =>
    have len : 2^j*t ≤ r := by
      rw [pow_succ',mul_assoc] at span
      omega
    obtain ⟨S,ok,bd⟩ := ih (t:=2*t) (by omega) (by nlinarith only [len])
    have hqt : 0 < q*min t J := Nat.mul_pos hq (by omega)
    let a : Fin (q*min t J) := ⟨0,hqt⟩
    refine ⟨coat S a,typical_add Z S a ok ?_,?_⟩
    · have pd := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 16*q)) room
      exact floor_light pd ((Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left q
        (min_le_right t J))).trans wide) ((cap_step hq ht len).trans room) hqt
    rw [size_coat]
    exact roll_cost ht hj (length_coat S a) bd

theorem planned (Z : Finset X) (hq : 0 < q) (hj : 0 < J)
    (wide : 16*(q*J) ≤ L) (room : (16*q)^(2*r) ≤ D) (span : 2^J ≤ 2*r) :
    ∃ S : Trial X, Typical Z S r J (floorFee r L D) ∧
      q*lengthTotal S ≤ 3*Fintype.card X*trialSize S := by
  obtain ⟨S,ok,bd⟩ := schedule Z hq hj wide room
    (show 0 < 1 by decide) (show 2^J*1 ≤ 2*r by omega)
  refine ⟨S,ok,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hj
  nlinarith only [bd]

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {h : ℕ}

lemma succ_pow (n : ℕ) : 2^n+1 ≤ 2^(n+1) := by
  rw [pow_succ]
  have z : 0 < 2^n := Nat.pow_pos (by decide)
  omega

lemma short (hh : 16 ≤ h) : 16*h ≤ 2^(2*h) := by
  calc
    _ = 2^4*h := by norm_num
    _ ≤ 2^4*2^h := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma spare_bound (hh : 16 ≤ h) :
    Spare (2^(128*h)) (16*h) (2^(8*h)) (2^(160*h)) := by
  let t := 2^(8*h)
  have z : 2^(160*h)*(16*h*(t+1))^2 ≤ 2^(182*h) := by
    apply (Nat.mul_le_mul_left (2^(160*h)) (Nat.pow_le_pow_left (Nat.mul_le_mul
      (short hh) (succ_pow (8*h))) 2)).trans
    rw [← pow_add,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y : 2^(128*h)+2^(160*h)*(16*h*(t+1))^2 ≤ 2^(182*h+1) := by
    rw [pow_succ 2 (182*h),mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega)) z
  unfold Spare
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (short hh) 2) y)).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma space_bound (hh : 16 ≤ h) :
    SmallSpace (2^(128*h)) (16*h) (2^(160*h)) (8*h) (2^(4*h)) := by
  have u : 8*h*2^(4*h) ≤ 2^(6*h) := by
    apply (Nat.mul_le_mul_right _ ((show 8*h ≤ 16*h by omega).trans (short hh))).trans
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have l := Nat.mul_le_mul (succ_pow (160*h)) (Nat.pow_le_pow_left (succ_pow (128*h)) (8*h))
  unfold SmallSpace
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left (4*2^(4*h)) l)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left u (16*h)))).trans
  change 2^2*2^(4*h)*(2^(160*h+1)*(2^(128*h+1))^(8*h))*
    (2^1*(2^(6*h))^(16*h)) ≤ _
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

lemma total_bound (hh : 16 ≤ h) :
    4*2^(2^(128*h))*(2^(128*h)+1)^(2^(8*h)*(2^(128*h)+1)) ≤ 2^(2^(140*h)) := by
  have p : 128*h+1 ≤ 2^(2*h) := by
    calc
      _ ≤ 2^7*(h+1) := by omega
      _ ≤ 2^7*2^h := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have l : (128*h+1)*(2^(8*h)*(2^(128*h)+1)) ≤ 2^(139*h) := by
    apply (Nat.mul_le_mul p (Nat.mul_le_mul_left (2^(8*h)) (succ_pow (128*h)))).trans
    rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_left (4*2^(2^(128*h)))
    (Nat.pow_le_pow_left (succ_pow (128*h)) (2^(8*h)*(2^(128*h)+1)))).trans
  change 2^2*2^(2^(128*h))*_ ≤ _
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have u : 2+2^(128*h) ≤ 2^(139*h) := by
    have a : 2 ≤ 2^(128*h) := Nat.one_lt_two_pow (by omega)
    apply le_trans (show 2+2^(128*h) ≤ 2^(128*h+1) by rw [pow_succ]; omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.add_le_add u l).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem universal (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)),
      Frame E (16*h) (2^(8*h)) (8*h) (2^(4*h)) := by
  let : Nonempty (Fin (2^(128*h))) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  apply frame_exists (v:=2^(140*h)) (by omega)
  · rw [Fintype.card_fin]; exact spare_bound hh
  · rw [Fintype.card_fin]; exact space_bound hh
  · rw [Fintype.card_fin]; exact total_bound hh
  · rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {s q r t u L h m : ℕ}

lemma big_batch (P : Finset X → Finset X) (Z H : Finset X) (a : Fin q)
    (large : Fintype.card X < 2*H.card) (small : q*Z.card ≤ Fintype.card X)
    (every : ∀ y ∈ H, Fintype.card (X → Fin q) ≤
      2*qty (fun c => y ∈ P (base Z a c))) :
    ∃ B, q*B.card ≤ 16*Fintype.card X ∧ Fintype.card X < 8*(P B).card := by
  let : Nonempty (Fin q) := ⟨a⟩
  let M := Fintype.card (X → Fin q)
  have high := Nat.mul_lt_mul_of_pos_right large (show 0 < M from Fintype.card_pos)
  have lo := base_size Z a small
  have hi := fired P Z H a every
  by_contra! no
  have step (c : X → Fin q) (_ : c ∈ univ) :
      16*(P (base Z a c)).card ≤ 2*Fintype.card X+q*(base Z a c).card := by
    have cap := card_le_univ (P (base Z a c))
    have lim := no (base Z a c)
    omega
  have total := sum_le_sum step
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,
    ← mul_sum] at total
  unfold M at high
  rw [mul_assoc] at high
  rw [mul_assoc] at lo
  rw [mul_comm (Fintype.card (X → Fin q)),mul_assoc] at total
  omega

theorem lower_on (E : Rows X m) (ok : Frame E s t (2*L) u) (size : 0 < s)
    (pos : 0 < L) (cover : 1+r*L^r ≤ u) (rate : 2*(r*q) ≤ L)
    (hq : 0 < q) (room : q*u ≤ t) (P : Finset X → Finset X)
    (locality : Local P r) (finds : Finds E P) :
    ∃ B, q*B.card ≤ 16*Fintype.card X ∧ Fintype.card X < 8*(P B).card := by
  have live (i) : (E i).Nonempty := card_pos.mp (by rw [ok.1.2]; exact size)
  obtain ⟨H,Z,big,lim,obst⟩ := saturate P E ok.2.2 live finds u
  have qz : q*Z.card ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < u by omega)
    rw [mul_comm q,mul_assoc]
    exact (Nat.mul_le_mul_left _ room).trans lim
  let a : Fin q := ⟨0,hq⟩
  exact big_batch P Z H a big qz fun y hy =>
    frequent E P ok.2.1 pos locality cover Z a y rate (obst y hy)

theorem rate_lower (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)), Legal E (16*h) ∧
      primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ r q : ℕ, 1 ≤ r → 1 ≤ q → r*q ≤ 2*h → 1+r*(4*h)^r ≤ 2^(4*h) →
      ∀ P, Local P r → Finds E P →
      ∃ B, q*B.card ≤ 16*2^(128*h) ∧ 2^(128*h) < 8*(P B).card := by
  obtain ⟨E,ok⟩ := universal hh
  refine ⟨E,ok.1,ok.1.1.bounds.1,ok.1.1.bounds.2,?_⟩
  intro r q hr hq rate cover P hP hf
  rw [show 8*h = 2*(4*h) by omega] at ok
  have room : q*2^(4*h) ≤ 2^(2*(4*h)) := by
    have z : q ≤ 16*h := (Nat.le_mul_of_pos_left q hr).trans (rate.trans (by omega))
    apply (Nat.mul_le_mul_right _ (z.trans (short hh))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Fintype.card_fin] using lower_on E ok (by omega) (by omega)
    cover (show 2*(r*q) ≤ 4*h by omega) hq room P hP hf

lemma large_ratio {B Y : Finset X} (small : q*B.card ≤ 16*Fintype.card X)
    (big : Fintype.card X < 8*Y.card) (le : q ≤ Fintype.card X) :
    q*(B.card+1) < 136*Y.card := by rw [Nat.mul_succ]; omega

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {q r L D m u t s h J : ℕ}

lemma trial_batch (P : Finset X → Finset X) (Z H : Finset X) (S : Trial X)
    (large : Fintype.card X < 2*H.card) (small : q*Z.card ≤ Fintype.card X)
    (lim : q*lengthTotal S ≤ 3*Fintype.card X*trialSize S)
    (every : ∀ y ∈ H, trialSize S ≤ 2*wins S Z P y) :
    ∃ B, q*B.card ≤ 32*Fintype.card X ∧ Fintype.card X < 8*(P B).card := by
  have high := Nat.mul_lt_mul_of_pos_right large (show 0 < trialSize S from Fintype.card_pos)
  have hi : H.card*trialSize S ≤ 2*∑ i, (P (Z ∪ S.draw i)).card := by
    have c := sum_le_sum every
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at c
    apply c.trans
    apply Nat.mul_le_mul_left
    apply le_trans (sum_le_sum_of_subset (subset_univ H))
    unfold wins
    rw [qty_swap (fun y i => y ∈ P (Z ∪ S.draw i))]
    apply sum_le_sum
    intro i _
    apply card_le_card
    exact fun _ hy => mem_marks.mp hy
  by_contra! no
  have each (i) (_ : i ∈ univ) :
      32*(P (Z ∪ S.draw i)).card ≤ 4*Fintype.card X+q*Z.card+q*(S.draw i).card := by
    have cap := card_le_univ (P (Z ∪ S.draw i))
    have lim' := no (Z ∪ S.draw i)
    have len := Nat.mul_le_mul_left q (card_union_le Z (S.draw i))
    rw [mul_add] at len
    omega
  have total := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← mul_sum] at total
  have le := Nat.mul_le_mul_right (trialSize S) small
  unfold lengthTotal at lim
  unfold trialSize at high hi lim le
  nlinarith only [high,hi,lim,total,le]

theorem width_on (E : Rows X m) (ok : Frame E s t (2*L) u) (size : 0 < s)
    (pos : 0 < L) (cover : 1+r*D ≤ u) (room : (16*q)^(2*r) ≤ D)
    (wide : 16*(q*J) ≤ L) (hj : 0 < J) (span : 2^J ≤ 2*r) (few : r < 2^J)
    (hq : 0 < q) (sparse : q*u ≤ t) (P : Finset X → Finset X)
    (locality : Local P r) (finds : Finds E P) :
    ∃ B, q*B.card ≤ 32*Fintype.card X ∧ Fintype.card X < 8*(P B).card := by
  have live (i) : (E i).Nonempty := card_pos.mp (by rw [ok.1.2]; exact size)
  obtain ⟨H,Z,big,lim,obst⟩ := saturate P E ok.2.2 live finds u
  have qz : q*Z.card ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < u by omega)
    rw [mul_comm q,mul_assoc]
    exact (Nat.mul_le_mul_left _ sparse).trans lim
  obtain ⟨S,good,sz⟩ := planned Z hq hj wide room span
  have pd := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 16*q)) room
  have pw : 0 < floorFee r L D 0 := by rw [floor_zero r L pd]; exact Nat.mul_pos pd (Nat.pow_pos pos)
  exact trial_batch P Z H S big qz sz fun y hy =>
    typical_end Z S good few pw P y locality (floor_full P y Z ok.2.1 pos pd cover (obst y hy))

theorem width_lower (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)), Legal E (16*h) ∧
      primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ r q J : ℕ, 0 < J → 2^J ≤ 2*r → r < 2^J → 1 ≤ q → 4*(q*J) ≤ h →
      1+r*(16*q)^(2*r) ≤ 2^(4*h) →
      ∀ P, Local P r → Finds E P →
      ∃ B, q*B.card ≤ 32*2^(128*h) ∧ 2^(128*h) < 8*(P B).card := by
  obtain ⟨E,ok⟩ := universal hh
  refine ⟨E,ok.1,ok.1.1.bounds.1,ok.1.1.bounds.2,?_⟩
  intro r q J hj span few hq wide cover P hP hf
  rw [show 8*h = 2*(4*h) by omega] at ok
  have spare : q*2^(4*h) ≤ 2^(2*(4*h)) := by
    have z : q ≤ 16*h := (Nat.le_mul_of_pos_right q hj).trans (by omega)
    apply (Nat.mul_le_mul_right _ (z.trans (short hh))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Fintype.card_fin] using width_on E ok (by omega) (by omega)
    cover le_rfl (show 16*(q*J) ≤ 4*h by omega) hj span few hq spare P hP hf

lemma width_ratio {B Y : Finset X} (small : q*B.card ≤ 32*Fintype.card X)
    (big : Fintype.card X < 8*Y.card) (le : q ≤ Fintype.card X) :
    q*(B.card+1) < 264*Y.card := by rw [Nat.mul_succ]; omega

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {r q j z h : ℕ}

lemma binary_interval (hr : 0 < r) : ∃ j, 0 < j ∧ j ≤ r ∧ 2^j ≤ 2*r ∧ r < 2^j := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨1,by decide,by decide,by decide,by decide⟩
  | succ r hr ih =>
    obtain ⟨j,pos,le,lo,hi⟩ := ih
    by_cases a : r+1 < 2^j
    · exact ⟨j,pos,by omega,by omega,a⟩
    exact ⟨j+1,by omega,by omega,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

lemma capacity_room (hh : 16 ≤ h) (hz : 0 < z) (exp : 16*q ≤ 2^z)
    (range : z*r ≤ h) : 1+r*(16*q)^(2*r) ≤ 2^(4*h) := by
  have small : r ≤ h := (Nat.le_mul_of_pos_left r hz).trans range
  have bound : (16*q)^(2*r) ≤ 2^(2*h) := by
    apply (Nat.pow_le_pow_left exp _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [range])
  have rate : r ≤ 2^h := small.trans Nat.lt_two_pow_self.le
  have a := Nat.mul_le_mul rate bound
  rw [← pow_add] at a
  have b : 2^(h+2*h+1) ≤ (2:ℕ)^(4*h) := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0 < 2^(h+2*h) := Nat.pow_pos (by decide)
  rw [pow_succ] at b
  omega

lemma enough_bits (hq : 0 < q) : 16*q ≤ 2^(4*q) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih => rw [Nat.mul_succ 4,pow_add]; omega

theorem relevant (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)), Legal E (16*h) ∧
      primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ r q j z : ℕ, 0 < j → 2^j ≤ 2*r → r < 2^j → 1 ≤ q → 4*(q*j) ≤ h →
      0 < z → 16*q ≤ 2^z → z*r ≤ h →
      ∀ P, Local P r → Finds E P → ∃ B, q*(B.card+1) < 264*(P B).card := by
  obtain ⟨E,ok,d,e,low⟩ := width_lower hh
  refine ⟨E,ok,d,e,?_⟩
  intro r q j z hj lo hi hq wide hz exp len P rule yes
  obtain ⟨B,small,big⟩ := low r q j hj lo hi hq wide (capacity_room hh hz exp len) P rule yes
  have b : q ≤ h := (Nat.le_mul_of_pos_right q hj).trans (by omega)
  have le : q ≤ 2^(128*h) := b.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨B,width_ratio (by rw [Fintype.card_fin];exact small)
    (by rw [Fintype.card_fin];exact big) (by rw [Fintype.card_fin];exact le)⟩

theorem linear_needs (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)), Legal E (16*h) ∧
      primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ r C : ℕ, 1 ≤ r → ∀ P, Local P r → Finds E P →
      (∀ B, (P B).card ≤ C*(B.card+1)) → h < 4*(264*C+1)*r := by
  obtain ⟨E,ok,d,e,low⟩ := relevant hh
  refine ⟨E,ok,d,e,?_⟩
  intro r C hr P rule yes upper
  obtain ⟨j,hj,jr,lo,hi⟩ := binary_interval hr
  by_contra! no
  let q := 264*C+1
  have hq : 0 < q := Nat.succ_pos _
  have lim : 4*(q*j) ≤ h := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ jr).trans no
  obtain ⟨B,bad⟩ := low r q j (4*q) hj lo hi hq lim (by omega) (enough_bits hq) no P rule yes
  unfold q at bad
  nlinarith only [bad,upper B,show 0 ≤ B.card by omega]

end
end WitnessRate
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

open WitnessRate
variable {X I : Type*} [LinearOrder I] {h r : ℕ}

def limit (P : Finset X → Finset X) (r : ℕ) (B : Finset X) :=
  (B.powerset.filter (fun T => T.card ≤ r)).biUnion P

lemma mem_limit {P : Finset X → Finset X} {B : Finset X} {x : X} :
    x ∈ limit P r B ↔ ∃ T ⊆ B, T.card ≤ r ∧ x ∈ P T := by
  simp only [limit,mem_biUnion,mem_filter,mem_powerset,and_assoc]

lemma restricted (P : Finset X → Finset X) (r : ℕ) : Local (limit P r) r := by
  constructor
  · intro B C sub y hy
    obtain ⟨T,inc,sz,yes⟩ := mem_limit.mp hy
    exact mem_limit.mpr ⟨T,inc.trans sub,sz,yes⟩
  intro B y hy
  obtain ⟨T,inc,sz,yes⟩ := mem_limit.mp hy
  exact ⟨T,inc,sz,mem_limit.mpr ⟨T,Subset.refl _,sz,yes⟩⟩

def Brief (E : I → Finset X) (P : Finset X → Finset X) (r : ℕ) :=
  ∀ B i, Before E B i → ¬Meets B (E i) → ∃ T ⊆ B, T.card ≤ r ∧ Meets (P T) (E i)

lemma finds_short {E : I → Finset X} {P : Finset X → Finset X}
    (short : Brief E P r) : Finds E (limit P r) := by
  intro B i done miss
  obtain ⟨T,sub,sz,x,hx,hit⟩ := short B i done miss
  exact ⟨x,mem_limit.mpr ⟨T,sub,sz,hx⟩,hit⟩

theorem threshold (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)), Legal E (16*h) ∧
      primal E ≤ 2 ∧ dual E ≤ 2 ∧
      (∃ P, Monotone P ∧ (∀ B, (P B).card ≤ 11+weight (digits 2) 11*B.card) ∧
        Responds E P (digits 2) 16) ∧
      ∀ r C : ℕ, 1 ≤ r → ∀ P, Monotone P → Brief E P r →
      (∀ B, (P B).card ≤ C*(B.card+1)) → h < 4*(264*C+1)*r := by
  obtain ⟨E,ok,d,e,low⟩ := linear_needs hh
  have live (i) : (E i).Nonempty := card_pos.mp (by rw [ok.2]; omega)
  refine ⟨E,ok,d,e,linear E live d e (j:=5) le_rfl le_rfl (by decide) (by decide),?_⟩
  intro r C hr P mono short bounded
  apply low r C hr _ (restricted P r) (finds_short short)
  intro B
  apply le_trans _ (bounded B)
  apply card_le_card
  intro x hx
  obtain ⟨T,sub,_,yes⟩ := mem_limit.mp hx
  exact mono sub yes

end
end PrefixSignals
end

theorem Conjectures.AiFoundations.AdaptivePrefixWitnessThreshold :
  (by
  classical
  exact let dim := fun (I X : Type) [Fintype I] [Fintype X] (H : I → X → Prop) =>
      (Finset.univ.image (fun i => Finset.univ.filter (H i))).vcDim
    ∀ h : ℕ, 16 ≤ h →
    let X := Fin (2^(128*h))
    let I := Fin (2^(160*h))
    let meet := fun (B A : Finset X) => ∃ x ∈ B, x ∈ A
    let prior := fun (E : I → Finset X) B (i : I) => ∀ j < i, meet B (E j)
    ∃ E : I → Finset X,
      ((∀ i j, i ≠ j → ∀ x ∈ E i, x ∈ E j → ∀ y ∈ E i, y ∈ E j → x = y) ∧
        ∀ i, (E i).card = 16*h) ∧
      dim I X (fun i x => x ∈ E i) ≤ 2 ∧ dim X I (fun x i => x ∈ E i) ≤ 2 ∧
      (∃ P : Finset X → Finset X, Monotone P ∧
        (∀ B, (P B).card ≤ 11+585944*B.card) ∧
        ∀ B i, prior E B i → ∀ s : ℕ, (∃ V : Finset X, V.card ≤ 2^s ∧ prior E V i) →
          ∃ T ⊆ B, T.card ≤ 106*(32+s) ∧ meet (P T) (E i)) ∧
      ∀ r C : ℕ, 1 ≤ r → ∀ P : Finset X → Finset X, Monotone P →
        (∀ B i, prior E B i → ¬meet B (E i) → ∃ T ⊆ B, T.card ≤ r ∧ meet (P T) (E i)) →
        (∀ B, (P B).card ≤ C*(B.card+1)) → h < 4*(264*C+1)*r) := by
  classical
  intro dim h hh X I meet prior
  exact PrefixSignals.threshold hh

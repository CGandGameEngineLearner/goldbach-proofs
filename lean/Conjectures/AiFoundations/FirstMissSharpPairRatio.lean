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
import Mathlib.Combinatorics.Hall.Finite
import Conjectures.AiFoundations.FirstMissSharpPairRatio.PartA

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X] {m q h p t : ℕ}
    (E : Fin m → Finset X)

theorem cascade (hh : 0 < h) (iters : 2^(16*h+1)*t ≤ p)
    (few : (Fintype.card X+1)^(q*(Fintype.card X+1)) < 2^t)
    (j : ℕ) (hj : j ≤ h) (old : RangeOK E (width h j) (width h h))
    (cap : safeCap (Fintype.card X) q h (m+j*p) (width h h)) :
    ∃ n ≤ m+j*p, ∃ F : Fin n → Finset X, RangeOK F (width h 0) (width h h) ∧
      remain F q ⊆ remain E q ∧ ∀ b ∈ remain F q, ∀ i < j, ¬Vulnerable b h (width h i) := by
  induction j generalizing m with
  | zero => exact ⟨m,by simp,E,old,fun _ hx => hx,fun _ _ _ bad => by omega⟩
  | succ j ih =>
    have hs : 2 ≤ width h j := by
      have pos : 1 ≤ 2^j := Nat.pow_pos (by decide)
      exact (show 2 ≤ 16*1*1 by decide).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) pos)
    have step : RangeOK E (width h j) (width h h) :=
      ⟨old.1,fun i => ⟨(width_mono h (Nat.le_succ j)).trans (old.2 i).1,(old.2 i).2⟩⟩
    rw [Nat.succ_mul] at cap ⊢
    obtain ⟨l,bd,U,ok,sub,bound⟩ := rounds_level E step hs (width_mono h (by omega)) p
      (cap.mono (by omega))
    have gone (b : Book X q) (hb : b ∈ remain U q) : ¬Vulnerable b h (width h j) := by
      intro bad
      have pos : 1 ≤ (atRisk U q h (width h j)).card :=
        card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,bad⟩⟩
      let c := 2^(16*h+1)
      have cp : 1 < c := Nat.one_lt_two_pow (by omega)
      have book : Fintype.card (Book X q) < 2^t := lt_of_le_of_lt (book_count q) few
      have gap := Nat.mul_lt_mul_of_pos_left book (Nat.pow_pos (n:=p) (show 0 < c-1 by omega))
      rw [mul_comm _ (2^t)] at gap
      have fail := lt_of_lt_of_le gap (ProperList.miss_times (show 0 < c by omega) iters)
      exact fail.not_ge ((Nat.le_mul_of_pos_right _ pos).trans bound)
    obtain ⟨n,sz,F,valid,prev,live⟩ := ih U (by omega) ok (cap.mono (by omega))
    refine ⟨n,by omega,F,valid,prev.trans sub,?_⟩
    intro b hb i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact live b hb i lt
    exact gone b (prev hb)

theorem many_scales (hh : 0 < h) (iters : 2^(16*h+1)*t ≤ p)
    (few : (Fintype.card X+1)^(h^2*(Fintype.card X+1)) < 2^t)
    (room : width h h * h^2 ≤ h*Fintype.card X)
    (cap : safeCap (Fintype.card X) (h^2) h (h*p) (width h h)) :
    ∃ n ≤ h*p, ∃ F : Fin n → Finset X, RangeOK F (width h 0) (width h h) ∧
      ∀ R G, R.card ≤ h^2 → (∀ x, (G x).card ≤ h^2) → ¬Correct F R G := by
  let empty : Fin 0 → Finset X := Fin.elim0
  obtain ⟨n,sz,F,valid,_,live⟩ := cascade empty hh iters few h le_rfl
    ⟨fun i => i.elim0,fun i => i.elim0⟩ (by rw [zero_add]; exact cap)
  rw [zero_add] at sz
  refine ⟨n,sz,F,valid,?_⟩
  intro R G hR hG yes
  let b : Book X (h^2) := fun z => match z with
    | none => ⟨R,hR⟩
    | some x => ⟨G x,hG x⟩
  have hb : b ∈ remain F (h^2) := mem_marks.mpr ((unary_iff _ _ _).mp yes)
  obtain ⟨j,hj,weak⟩ := weak_level hh b room
  exact live b hb j hj weak

end
end PairWitness
end

section
namespace PairWitness
noncomputable section
variable {h : ℕ}

lemma square_le : h^2+1 ≤ 2^(2*h) := by
  have a : h+1 ≤ 2^h := Nat.lt_two_pow_self
  rw [mul_comm,pow_mul]
  exact (show h^2+1 ≤ (h+1)^2 by nlinarith).trans (Nat.pow_le_pow_left a 2)

private lemma log_room (hh : 0 < h) : width h h * h^2 ≤ h*2^(128*h) := by
  have u := Nat.mul_le_mul (width_le hh) (Nat.le_of_succ_le (square_le (h:=h)))
  apply u.trans
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*h+2*h ≤ 128*h by omega)).trans
    (Nat.le_mul_of_pos_left _ hh)

private lemma log_sparse (hh : 0 < h) :
    safeCap (2^(128*h)) (h^2) h (h*2^(180*h)) (width h h) := by
  let s := width h h
  let m := h*2^(180*h)
  have u : s*(h^2+1) ≤ 2^(8*h) := by
    apply (Nat.mul_le_mul (width_le hh) square_le).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v : m*(s*(h^2+1))^2 ≤ 2^(197*h) := by
    have w := Nat.mul_le_mul_right (2^(180*h)) (Nat.lt_two_pow_self (n:=h)).le
    apply (Nat.mul_le_mul w (Nat.pow_le_pow_left u 2)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z : 2^(128*h)+m*(s*(h^2+1))^2 ≤ 2^(198*h) := by
    apply (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 128*h ≤ 197*h by omega)) v).trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_left (2^(16*h+1)) (Nat.mul_le_mul
    (Nat.pow_le_pow_left (width_le hh) 2) z)).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma log_catalog (hh : 0 < h) :
    (2^(128*h)+1)^(h^2*(2^(128*h)+1)) < 2^(2^(154*h)) := by
  have next : 2^(128*h)+1 ≤ 2^(128*h+1) := by
    rw [pow_succ]
    have pos : 0 < 2^(128*h) := Nat.pow_pos (by decide)
    omega
  have small : 128*h+1 ≤ 2^(8*h) := by
    calc
      _ ≤ 2^7*(h+1) := by omega
      _ ≤ 2^7*2^h := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have exp : (128*h+1)*(h^2*(2^(128*h)+1)) < 2^(154*h) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul small (Nat.mul_le_mul (Nat.le_of_succ_le square_le) next))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left next (h^2*(2^(128*h)+1)))
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) exp

theorem log_squared (hh : 0 < h) :
    ∃ n ≤ h*2^(180*h), ∃ E : Fin n → Finset (Fin (2^(128*h))),
      (∀ i, 16*h ≤ (E i).card ∧ (E i).card ≤ 16*h*2^h) ∧
      Thin E ∧ primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ R G, R.card ≤ h^2 → (∀ x, (G x).card ≤ h^2) → ¬Correct E R G := by
  let X := Fin (2^(128*h))
  let : Nonempty X := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  have iters : 2^(16*h+1)*2^(154*h) ≤ 2^(180*h) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨n,sz,E,ok,bad⟩ := many_scales (X:=X) hh iters
    (by rw [Fintype.card_fin]; exact log_catalog hh)
    (by rw [Fintype.card_fin]; exact log_room hh)
    (by rw [Fintype.card_fin]; exact log_sparse hh)
  refine ⟨n,sz,E,?_,ok.1,ok.1.bounds.1,ok.1.bounds.2,bad⟩
  simpa only [width,pow_zero,mul_one] using ok.2

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {X I : Type*} {r a u c k : ℕ}

lemma delegate (V : Finset X) (space : V.card ≤ k) (F : Fin k → Finset X)
    (low : ∀ x, qty (fun i => x ∈ F i) ≤ r) :
    ∃ L : X → Finset X, (∀ x, (L x).card ≤ r) ∧ ∀ B, (∀ i, Meets B (F i)) →
      ∀ z ∈ V, ∃ x ∈ B, z ∈ L x := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥V ≤ Fintype.card (Fin k) by simpa using space)
  let S (x : X) := marks (fun i => x ∈ F i)
  let A (x : X) := univ.filter fun z : ↥V => g z ∈ S x
  refine ⟨fun x => (A x).image Subtype.val,fun x => ?_,?_⟩
  · apply card_image_le.trans
    apply le_trans _ (low x)
    exact card_le_card_of_injOn g (fun _ h => (mem_filter.mp h).2) g.injective.injOn
  intro B hb z hz
  obtain ⟨x,hx,hf⟩ := hb (g ⟨z,hz⟩)
  exact ⟨x,hx,mem_image.mpr ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_univ _,mem_marks.mpr hf⟩,rfl⟩⟩

variable [LinearOrder I] [Fintype I] (E : I → Finset X)

def Paid (r : ℕ) (i : I) := ∃ V : Finset X, V.card ≤ r ∧ Before E V i

lemma next_set (inh : ∀ i, (E i).Nonempty) (r : ℕ) :
    ∃ V : Finset X, V.card ≤ r+1 ∧ ∀ i, Paid E r i → Meets V (E i) := by
  let A := univ.filter (Paid E r)
  by_cases h : A.Nonempty
  · let t := A.max' h
    obtain ⟨U,bd,good⟩ := (mem_filter.mp (A.max'_mem h)).2
    obtain ⟨x,hx⟩ := inh t
    refine ⟨insert x U,(card_insert_le _ _).trans (Nat.add_le_add_right bd 1),?_⟩
    intro i hi
    have le : i ≤ t := le_max' A i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rcases lt_or_eq_of_le le with lt|rfl
    · obtain ⟨y,hy,p⟩ := good i lt
      exact ⟨y,mem_insert_of_mem hy,p⟩
    · exact ⟨x,mem_insert_self _ _,hx⟩
  · exact ⟨∅,by simp,fun i hi => (h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩

variable [Fintype X] [Nonempty X]

lemma choose_layer (inh : ∀ i, (E i).Nonempty)
    (size : Fintype.card X ≤ 2^a) (few : (univ.image E).card < 2^u) (pos : 0 < c) :
    ∃ L : X → Finset X, (∀ x, (L x).card ≤ 4*u+1+a) ∧ ∀ B i, Before E B i →
      ¬Paid E (2*c*u) i → Paid E (2*(c*2)*u) i → ∃ x ∈ B, Meets (L x) (E i) := by
  let P := univ.filter fun i => ¬Paid E (2*c*u) i
  by_cases h : P.Nonempty
  · let t := P.min' h
    let J := {i : I // i < t}
    let F (i : J) := E i.val
    have sub : univ.image F ⊆ univ.image E := by
      intro W hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨i.val,mem_univ _,rfl⟩
    have avoid : ¬heavy (fun i x => x ∈ F i) (2*c) := by
      intro heavy
      obtain ⟨V,bd,all⟩ := weights_hit F (Nat.mul_pos (by decide) pos)
        (lt_of_le_of_lt (card_le_card sub) few) heavy
      have no : ¬Paid E (2*c*u) t := (mem_filter.mp (P.min'_mem h)).2
      exact no ⟨V,bd,fun i hi => all ⟨i,hi⟩⟩
    obtain ⟨f,low⟩ := few_rounds F pos size (4*u+1) avoid
    obtain ⟨V,bd,hits⟩ := next_set E inh (2*(c*2)*u)
    have space : V.card ≤ c*(4*u+1) := bd.trans (by nlinarith only [pos])
    obtain ⟨L,small,use⟩ := delegate V space (fun i => F (f i)) low
    refine ⟨L,small,?_⟩
    intro B i before unpaid paid
    have le : t ≤ i := min'_le P i (mem_filter.mpr ⟨mem_univ _,unpaid⟩)
    obtain ⟨z,hz,meet⟩ := hits i paid
    obtain ⟨x,hx,out⟩ := use B (fun j => before (f j).val (lt_of_lt_of_le (f j).property le)) z hz
    exact ⟨x,hx,z,out,meet⟩
  exact ⟨fun _ => ∅,fun x => by simp,fun _ i _ no => (h ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩).elim⟩

theorem unary_upper (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X ≤ 2^a)
    (pos : 0 < u) (few : (univ.image E).card < 2^u) :
    ∃ R F, R.card ≤ 2*u+1 ∧ (∀ x, (F x).card ≤ a*(4*u+1+a)) ∧ Correct E R F := by
  choose L small use using fun j : ℕ =>
    choose_layer E inh size few (Nat.pow_pos (n:=j) (by decide : 0 < 2))
  let F (x : X) := (range a).biUnion fun j => L j x
  obtain ⟨R,bd,start⟩ := next_set E inh (2*u)
  refine ⟨R,F,bd,fun x => ?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ (fun j _ => small j x)).trans (by rw [card_range])
  intro B i before _
  have solve (j : ℕ) (bound : j ≤ a) (paid : Paid E (2*2^j*u) i) :
      Meets (unary R F B) (E i) := by
    induction j with
    | zero =>
      rw [pow_zero,mul_one] at paid
      obtain ⟨x,hx,hi⟩ := start i paid
      exact ⟨x,mem_union_left _ hx,hi⟩
    | succ j ih =>
      by_cases old : Paid E (2*2^j*u) i
      · exact ih (by omega) old
      rw [pow_succ] at paid
      obtain ⟨x,hx,z,hz,hit⟩ := use j B i before old paid
      have out : z ∈ F x := mem_biUnion.mpr ⟨j,mem_range.mpr bound,hz⟩
      exact ⟨z,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,out⟩),hit⟩
  apply solve a le_rfl
  have big := size.trans (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide))
  refine ⟨univ,by rw [card_univ]; exact big.trans (Nat.le_mul_of_pos_right _ pos),fun j _ => ?_⟩
  obtain ⟨x,hx⟩ := inh j
  exact ⟨x,mem_univ _,hx⟩

theorem unary_vc {d : ℕ} (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X+1 ≤ 2^a)
    (vc : primal E ≤ d) :
    ∃ R F, R.card ≤ 2*(a*d+1)+1 ∧ (∀ x, (F x).card ≤ a*(4*(a*d+1)+1+a)) ∧ Correct E R F := by
  have cnt : (univ.image E).card ≤ (Fintype.card X + 1)^d := by
    have eq : traces (fun i x => x ∈ E i) id = univ.image E := by
      ext S
      have h (i : I) : (marks fun x => id x ∈ E i) = E i := by ext x; simp
      simp only [mem_traces,h,mem_image,mem_univ,true_and]
    rw [← eq]
    exact slots_bound _ _ vc
  apply unary_upper E inh (Nat.le_of_succ_le size) (Nat.succ_pos _)
  apply lt_of_le_of_lt (cnt.trans (Nat.pow_le_pow_left size d))
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end
end PairWitness
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] [Nonempty X] [LinearOrder I] [Fintype I]
variable (E : I → Finset X) {c u : ℕ}

def Extends (S : Mixture X) (start stop : ℕ) :=
  ∀ i, ∀ B j, Before E B j → ¬Paid E start j → Paid E stop j → Meets (S.output i B) (E j)

theorem stage (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X ≤ 2^u)
    (few : (univ.image E).card < 2^u) (hu : 0 < u) (hc : 0 < c) :
    ∃ S : Mixture X, Cheap S (fun b => fee (17*u) (b+1) c) ∧
      Extends E S (8*c*u) (8*(c*2)*u) := by
  let P := univ.filter fun i => ¬Paid E (8*c*u) i
  by_cases h : P.Nonempty
  · let t := P.min' h
    let J := {i : I // i < t}
    let F (i : J) := E i.val
    have sub : univ.image F ⊆ univ.image E := by
      intro W hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨i.val,mem_univ _,rfl⟩
    have avoid : ¬heavy (fun i x => x ∈ F i) (2*(4*c)) := by
      intro high
      obtain ⟨V,bd,all⟩ := weights_hit F (by positivity : 0 < 2*(4*c))
        (lt_of_le_of_lt (card_le_card sub) few) high
      have no : ¬Paid E (8*c*u) t := (mem_filter.mp (P.min'_mem h)).2
      rw [← mul_assoc 2 4 c] at bd
      exact no ⟨V,bd,fun i hi => all ⟨i,hi⟩⟩
    obtain ⟨f,low⟩ := few_rounds F (by positivity : 0 < 4*c) size u avoid
    obtain ⟨V,bd,hits⟩ := next_set E inh (8*(c*2)*u)
    have cost : Fintype.card ↥V ≤ 17*u*c := by
      rw [Fintype.card_coe]
      exact bd.trans (by nlinarith only [show 1 ≤ u*c from Nat.mul_pos hu hc])
    let A := Fin (4*c*u)
    let : Nonempty A := ⟨⟨0,by positivity⟩⟩
    let w (i : Fin (Fintype.card ↥V)) := ((Fintype.equivFin ↥V).symm i).val
    let D (i : A) := F (f i)
    let S : Mixture X := ⟨Fin (Fintype.card ↥V) → A × A, inferInstance,inferInstance,
      prizes w D,prizes_local w D⟩
    refine ⟨S,fun B => layer_cost w D hc hu (Fintype.card_fin _) low cost B,?_⟩
    intro g B i before no yes
    have le : t ≤ i := min'_le P i (mem_filter.mpr ⟨mem_univ _,no⟩)
    obtain ⟨x,hx,ok⟩ := hits i yes
    let j := Fintype.equivFin ↥V ⟨x,hx⟩
    have eq : w j = x := by simp [w,j]
    refine ⟨w j,?_,eq.symm ▸ ok⟩
    exact prizes_all w D g B (fun a => before (f a).val (lt_of_lt_of_le (f a).property le)) j
  exact ⟨blanks X,blank_ok _ _,fun _ _ i _ no => (h ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩).elim⟩

theorem stages (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X ≤ 2^u)
    (few : (univ.image E).card < 2^u) (hu : 0 < u) (m : ℕ) (hc : 0 < c) :
    ∃ S : Mixture X, Cheap S (fun b => credit (17*u) (b+1) c+m) ∧
      Extends E S (8*c*u) (8*(c*2^m)*u) := by
  induction m generalizing c with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨blanks X,blank_ok _ _,fun _ _ _ _ no yes => (no yes).elim⟩
  | succ m ih =>
    obtain ⟨S,cost,x⟩ := stage E inh size few hu hc
    obtain ⟨T,rest,y⟩ := ih (c:=c*2) (by positivity)
    refine ⟨combine S T,cheaper (cheap_union cost rest) (fun b => ?_),?_⟩
    · have a := charge_next hc (17*u) (b+1)
      omega
    intro i B j before no yes
    by_cases p : Paid E (8*(c*2)*u) j
    · obtain ⟨w,hw,ok⟩ := x i.1 B j before no p
      exact ⟨w,mem_union_left _ hw,ok⟩
    rw [show c*2^(m+1) = c*2*2^m by rw [pow_succ]; ring] at yes
    obtain ⟨w,hw,ok⟩ := y i.2 B j before p yes
    exact ⟨w,mem_union_right _ hw,ok⟩

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {A X : Type*} [Fintype A] {s : ℕ}

theorem repair (P : A → Prop) (large : Fintype.card A ≤ 2*qty P) :
    ∃ f : A → A, (∀ a, P (f a)) ∧ (∀ a, P a → f a = a) ∧
      ∀ Q : A → Prop, qty (fun a => Q (f a)) ≤ 2*qty Q := by
  let S := marks P
  let T := marks fun a => ¬ P a
  have bound : Fintype.card ↥T ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe,Fintype.card_coe]
    change qty (fun a => ¬ P a) ≤ qty P
    have := qty_not P
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let f (a : A) := if h : P a then a else (e ⟨a,mem_marks.mpr h⟩).val
  have fix (a) (ha : P a) : f a = a := dite_eq_left ha
  refine ⟨f,?_,fix,?_⟩
  · intro a
    by_cases ha : P a
    · rwa [fix a ha]
    rw [show f a = (e ⟨a,mem_marks.mpr ha⟩).val from dite_eq_right ha]
    exact mem_marks.mp (e _).property
  intro Q
  let v : ↥(marks fun a => Q (f a)) → Bool × ↥(marks Q) :=
    fun a => (decide (P a.val),⟨f a.val,mem_marks.mpr ((mem_marks (p:=fun a => Q (f a))).mp a.property)⟩)
  have inj : Function.Injective v := by
    intro a b eq
    have val : f a.val = f b.val := congrArg (fun t => t.2.val) eq
    have tag : decide (P a.val) = decide (P b.val) := congrArg Prod.fst eq
    by_cases ha : P a.val
    · have hb : P b.val := by simpa [ha] using tag.symm
      rw [fix _ ha,fix _ hb] at val
      exact Subtype.ext val
    have hb : ¬P b.val := by simpa [ha] using tag.symm
    simp only [f,dite_eq_right ha,dite_eq_right hb] at val
    exact Subtype.ext (congrArg (fun t : ↥T => t.val) (e.injective (Subtype.ext val)))
  have res := Fintype.card_le_of_injective v inj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at res
  exact res

variable [Fintype X]

lemma all_in (W : Finset X) (s : ℕ) :
    qty (fun f : Fin s → X => univ.image f ⊆ W) ≤ W.card^s := by
  let A := marks (fun f : Fin s → X => univ.image f ⊆ W)
  let g : ↥A → Fin s → ↥W := fun f i =>
    ⟨f.val i,(mem_marks.mp f.property) (mem_image_of_mem f.val (mem_univ i))⟩
  have inj : Function.Injective g := by
    intro a b eq
    exact Subtype.ext (funext fun i => congrArg (fun u => (u i).val) eq)
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at le
  exact le

lemma snoc_count {m : ℕ} (P : (Fin (m+1) → X) → Prop)
    (Q : (Fin m → X) → Prop) (c d : ℕ)
    (row : ∀ u : Fin m → X,
      c*qty (fun x => P (Fin.snoc (α:=fun _ => X) u x)) ≤ if Q u then d else 0) :
    c*qty P ≤ d*qty Q := by
  let e := (Equiv.prodComm (Fin m → X) X).trans (Fin.snocEquiv (n:=m) fun _ => X)
  rw [← qty_equiv e P]
  change c*qty (fun v : (Fin m → X) × X => P (Fin.snoc (α:=fun _ => X) v.1 v.2)) ≤ _
  rw [qty_curry (fun u x => P (Fin.snoc (α:=fun _ => X) u x)),
    mul_sum,qty_sum Q,mul_sum]
  apply sum_le_sum
  intro u _
  apply (row u).trans
  by_cases h : Q u <;> simp [h]

lemma enough_product {m : ℕ} :
    Fintype.card (Fin (m+1) → A) = Fintype.card A * Fintype.card (Fin m → A) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_succ,mul_comm]

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} {s m t p : ℕ} (E : Fin m → Finset X)

def Fresh (W : Finset X) : Prop :=
  ∀ i, ∀ x ∈ E i, x ∈ W → ∀ z ∈ E i, z ∈ W → x = z

def Pass (b : Book X t) (H W : Finset X) : Prop :=
  ¬Meets W H ∧ ∀ i, ∀ x ∈ cloud b (E i), x ∈ W →
    ∀ z ∈ cloud b (E i), z ∈ W → x = z

def Admissible (f : Fin s → X) : Prop :=
  (univ.image f).card = s ∧ Fresh E (univ.image f)

lemma add_valid (h : Legal E s) {W : Finset X} (hw : W.card = s) (z : Fresh E W) :
    Legal (append E W) s := by
  constructor
  · intro i j ne
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (ne rfl).elim
    · rename_i j
      rw [append_old,append_new]
      exact fun x hx hy y tx ty => z j x hy hx y ty tx
    · rename_i i
      rw [append_new,append_old]
      exact z i
    · rename_i i j
      rw [append_old,append_old]
      exact h.1 i j (fun e => ne (congrArg Fin.castSucc e))
  · intro i
    cases i using Fin.lastCases
    · rwa [append_new]
    · rw [append_old,h.2]

variable [Fintype X]

def Spare (N s t p : ℕ) := 2^(s+1)*(s^2*(N+p*(s*(t+1))^2)) ≤ N^2

lemma accepted (b : Book X t) {H : Finset X} {f : Fin s → X}
    (away : ∀ i, f i ∈ univ \ H) (good : avoids (forbidden b E) f) :
    Admissible E f ∧ Pass E b H (univ.image f) := by
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply good i j ne
    rw [eq]
    exact mem_union_left _ (mem_image.mpr ⟨f j,mem_univ _,rfl⟩)
  have unique (i : Fin m) (x) (hx : x ∈ cloud b (E i)) (xt : x ∈ univ.image f)
      (z) (hz : z ∈ cloud b (E i)) (zt : z ∈ univ.image f) : x = z := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp xt
    obtain ⟨c,_,rfl⟩ := mem_image.mp zt
    by_cases e : a = c
    · rw [e]
    exact (good a c e (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_product.mpr ⟨hx,hz⟩⟩))).elim
  refine ⟨⟨by rw [card_image_of_injective _ inj,card_fin],?_⟩,?_,unique⟩
  · have self (i : Fin m) : E i ⊆ cloud b (E i) :=
      fun x hx => mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩
    exact fun i x hx xt z hz zt => unique i x (self i hx) xt z (self i hz) zt
  · rintro ⟨x,hx,hy⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (away a)).2 hy

lemma available (hs : 2 ≤ s) (sparse : Spare (Fintype.card X) s t p)
    (sz : m ≤ p) (h : Legal E s) (b : Book X t) (H : Finset X) (a : ℕ) (le : a ≤ s)
    (plenty : Fintype.card X^s ≤ 2^a*(univ \ H).card^s) :
    Fintype.card (Fin s → X) ≤ 2^(a+1) * qty (fun f : Fin s → X =>
      Admissible E f ∧ Pass E b H (univ.image f)) := by
  have bd : 2^(a+1)*(s^2*(forbidden b E).card) ≤ Fintype.card X^2 := by
    apply le_trans _ sparse
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    apply Nat.mul_le_mul_left
    apply (forbid_bound b E (fun i => (h.2 i).le)).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ sz) _
  exact (enough_power (univ \ H) (forbidden b E) hs plenty bd).trans
    (Nat.mul_le_mul_left _ (qty_mono fun _ g => accepted E b g.1 g.2))

structure Sampler (X : Type*) [Fintype X] (s t : ℕ) (E : Fin m → Finset X) where
  emit : (Fin s → X) → Finset X
  valid : ∀ f, (emit f).card = s ∧ Fresh E (emit f)
  target : ∀ (b : Book X t) (H : Finset X), 2*H.card ≤ Fintype.card X →
    Fintype.card (Fin s → X) ≤ 2^(s+1)*qty (fun f => Pass E b H (emit f))
  limited : ∀ K : Finset X, qty (fun f => emit f ⊆ K) ≤ 2*K.card^s

theorem sample_step (hs : 2 ≤ s) (sparse : Spare (Fintype.card X) s t p)
    (sz : m ≤ p) (h : Legal E s) : Nonempty (Sampler X s t E) := by
  let empty : Book X t := fun _ => ⟨∅,by simp⟩
  have big := available E hs sparse sz h empty ∅ 0 (by omega) (by simp)
  have ok : Fintype.card (Fin s → X) ≤ 2 * qty (Admissible (s:=s) E) :=
    big.trans (Nat.mul_le_mul_left _ (qty_mono fun _ g => g.1))
  obtain ⟨f,sound,same,cap⟩ := repair _ ok
  refine ⟨⟨fun a => univ.image (f a),sound,?_,fun K =>
    (cap fun g => univ.image g ⊆ K).trans (Nat.mul_le_mul_left _ (all_in K s))⟩⟩
  intro b H room
  have plenty : Fintype.card X^s ≤ 2^s*(univ \ H).card^s := by
    rw [← mul_pow,card_univ_sdiff]
    exact Nat.pow_le_pow_left (by omega) _
  apply (available E hs sparse sz h b H s le_rfl plenty).trans
  apply Nat.mul_le_mul_left
  exact qty_mono fun x hy => by rw [same x hy.1]; exact hy.2

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} {s m p t : ℕ}

def Escapes (E : Fin m → Finset X) (b : Book X t) (H : Finset X) : Prop :=
  ∃ i, ¬Meets (E i) H ∧ ∀ j < i, ∀ x ∈ cloud b (E j), x ∈ E i →
    ∀ z ∈ cloud b (E j), z ∈ E i → x = z

lemma reject (E : Fin m → Finset X) (W : Finset X) (b : Book X t) (H : Finset X)
    (bad : ¬Escapes (append E W) b H) :
    ¬Escapes E b H ∧ ¬Pass E b H W := by
  constructor
  · rintro ⟨i,ok,h⟩
    apply bad
    refine ⟨i.castSucc,by rwa [append_old],?_⟩
    intro j lt
    cases j using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last i).not_ge lt.le).elim
    | cast j =>
      rw [append_old,append_old]
      exact h j (Fin.castSucc_lt_castSucc_iff.mp lt)
  · rintro ⟨ok,h⟩
    apply bad
    refine ⟨Fin.last m,by rwa [append_new],?_⟩
    intro j lt
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ lt).elim
    | cast j =>
      rw [append_old,append_new]
      exact h j

def restriction (J : Finset (Fin (m+1))) :=
  univ.filter fun i : Fin m => i.castSucc ∈ J

lemma size_rest (J : Finset (Fin (m+1))) :
    (restriction J).card = (J.erase (Fin.last m)).card := by
  rw [← card_image_of_injective _ (Fin.castSucc_injective m)]
  congr 1
  ext i
  cases i using Fin.lastCases with
  | last =>
    constructor
    · rintro h
      obtain ⟨a,_,e⟩ := mem_image.mp h
      exact ((Fin.castSucc_lt_last a).ne e).elim
    · simp
  | cast i =>
    constructor
    · intro h
      obtain ⟨a,ha,e⟩ := mem_image.mp h
      rw [← e]
      exact mem_erase.mpr ⟨(Fin.castSucc_lt_last a).ne,(mem_filter.mp ha).2⟩
    · intro h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_erase.mp h).2⟩,rfl⟩

def Inside (E : Fin m → Finset X) (J : Finset (Fin m)) (K : Finset X) :=
  ∀ i ∈ J, E i ⊆ K

abbrev Draw (X : Type*) (s m : ℕ) := Fin m → Fin s → X
abbrev Rows (X : Type*) (m : ℕ) := Fin m → Finset X

variable [Fintype X]

structure Stream (X : Type*) [Fintype X] (s t m : ℕ) where
  make : Draw X s m → Rows X m
  valid : ∀ u, Legal (make u) s
  misses : ∀ (b : Book X t) (H : Finset X), 2*H.card ≤ Fintype.card X →
    (2^(s+1))^m * qty (fun f => ¬Escapes (make f) b H) ≤
      (2^(s+1)-1)^m * Fintype.card (Draw X s m)
  rare : ∀ (J : Finset (Fin m)) (K : Finset X), (Fintype.card X^s)^J.card * qty (fun f => Inside (make f) J K) ≤
    (2*K.card^s)^J.card * Fintype.card (Draw X s m)

lemma empty_stream (X : Type*) [Fintype X] (s t : ℕ) : Nonempty (Stream X s t 0) := by
  refine ⟨⟨fun _ => Fin.elim0,fun _ => ⟨fun i => i.elim0,fun i => i.elim0⟩,?_,?_⟩⟩
  · intro b H hh
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact qty_le _
  intro J K
  have j : J.card = 0 := by
    have x := card_le_univ J
    rw [Fintype.card_fin] at x
    omega
  rw [j,pow_zero,pow_zero,one_mul,one_mul]
  exact qty_le _

variable (S : Stream X s t m) (next : ∀ f, Sampler X s t (S.make f))

def continued (u : Draw X s (m+1)) : Rows X (m+1) :=
  append (S.make (Fin.init u)) ((next (Fin.init u)).emit (u (Fin.last m)))

lemma next_row (u : Draw X s m) (x : Fin s → X) :
    continued S next (Fin.snoc (α:=fun _ => Fin s → X) u x) =
      append (S.make u) ((next u).emit x) := by
  let g (f : Draw X s m) := (next f).emit
  change append (S.make (Fin.init (Fin.snoc (α:=fun _ => Fin s → X) u x)))
    (g (Fin.init (Fin.snoc (α:=fun _ => Fin s → X) u x)) _ ) = _
  simp only [Fin.init_snoc,Fin.snoc_last]
  rfl

theorem lose (b : Book X t) (H : Finset X) (hh : 2*H.card ≤ Fintype.card X) :
    (2^(s+1))^(m+1) * qty (fun f => ¬Escapes (continued S next f) b H) ≤
      (2^(s+1)-1)^(m+1) * Fintype.card (Draw X s (m+1)) := by
  let c := 2^(s+1)
  let D := Fintype.card (Fin s → X)
  let P (f) := ¬Escapes (continued S next f) b H
  let Q (f) := ¬Escapes (S.make f) b H
  have step : c*qty P ≤ ((c-1)*D)*qty Q := by
    apply snoc_count
    intro u
    have sub (x) (hx : P (Fin.snoc (α:=fun _ => Fin s → X) u x)) :
        Q u ∧ ¬Pass (S.make u) b H ((next u).emit x) := by
      unfold P at hx
      rw [next_row] at hx
      exact reject _ _ _ _ hx
    by_cases hu : Q u
    · rw [ite_eq_left hu]
      apply (Nat.mul_le_mul_left _ (qty_mono fun x h => (sub x h).2)).trans
      have d := (next u).target b H hh
      have e := qty_not (fun x => Pass (S.make u) b H ((next u).emit x))
      change D ≤ c*_ at d
      change _ + _ = D at e
      have v := congrArg (fun z => c*z) e
      rw [mul_add] at v
      rw [Nat.sub_mul,one_mul]
      apply Nat.le_sub_of_add_le
      omega
    · rw [ite_eq_right hu]
      have z := qty_mono (P:=fun x => P (Fin.snoc (α:=fun _ => Fin s → X) u x))
        (Q:=fun _ => False) fun x h => (hu (sub x h).1).elim
      have h0 := Nat.eq_zero_of_le_zero (z.trans (show qty (fun _ : Fin s → X => False) ≤ 0 by simp [qty,marks]))
      rw [h0,mul_zero]
  have du : Fintype.card (Draw X s (m+1)) = D * Fintype.card (Draw X s m) :=
    enough_product
  calc
    _ = c^m * (c*qty P) := by rw [pow_succ,mul_assoc]
    _ ≤ c^m * (((c-1)*D)*qty Q) := Nat.mul_le_mul_left _ step
    _ = ((c-1)*D)*(c^m*qty Q) := by ring
    _ ≤ ((c-1)*D)*((c-1)^m * Fintype.card (Draw X s m)) :=
      Nat.mul_le_mul_left _ (S.misses b H hh)
    _ = _ := by rw [du,pow_succ]; dsimp [c]; ring

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {s m p t : ℕ}
variable (S : Stream X s t m) (next : ∀ f, Sampler X s t (S.make f))

theorem confined (J : Finset (Fin (m+1))) (K : Finset X) :
    (Fintype.card X^s)^J.card * qty (fun f => Inside (continued S next f) J K) ≤
    (2*K.card^s)^J.card * Fintype.card (Draw X s (m+1)) := by
  let P (u) := Inside (continued S next u) J K
  let Q (u) := Inside (S.make u) (restriction J) K
  let D := Fintype.card (Fin s → X)
  have du : Fintype.card (Draw X s (m+1)) = D * Fintype.card (Draw X s m) :=
    enough_product
  have dn : Fintype.card X^s = D := by simp [D]
  have old : D^(restriction J).card*qty Q ≤ (2*K.card^s)^(restriction J).card *
      Fintype.card (Draw X s m) := by rw [← dn]; exact S.rare _ K
  have back (u : Draw X s m) (x) (h : P (Fin.snoc (α:=fun _ => Fin s → X) u x)) :
      Q u ∧ (Fin.last m ∈ J → (next u).emit x ⊆ K) := by
    unfold P at h
    rw [next_row] at h
    constructor
    · intro i hi
      simpa only [append_old] using h i.castSucc (mem_filter.mp hi).2
    · intro hi
      simpa only [append_new] using h _ hi
  rw [du,dn]
  by_cases last : Fin.last m ∈ J
  · have step : 1*qty P ≤ (2*K.card^s)*qty Q := by
      apply snoc_count
      intro u
      rw [one_mul]
      by_cases h : Q u
      · rw [ite_eq_left h]
        exact (qty_mono fun x ok => (back u x ok).2 last).trans ((next u).limited K)
      rw [ite_eq_right h]
      apply le_trans _ (show qty (fun _ : Fin s → X => False) ≤ 0 by simp [qty,marks])
      exact qty_mono fun x ok => h (back u x ok).1
    rw [one_mul] at step
    have size : J.card = (restriction J).card+1 := by
      rw [size_rest,card_erase_add_one last]
    rw [size,pow_succ,pow_succ]
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ step
      _ = (D*(2*K.card^s)) * (D^(restriction J).card * qty Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ old
      _ = _ := by ring
  have step : 1*qty P ≤ D*qty Q := by
    apply snoc_count
    intro u
    rw [one_mul]
    by_cases h : Q u
    · rw [ite_eq_left h]
      exact qty_le _
    rw [ite_eq_right h]
    apply le_trans _ (show qty (fun _ : Fin s → X => False) ≤ 0 by simp [qty,marks])
    exact qty_mono fun x ok => h (back u x ok).1
  rw [one_mul] at step
  have size : J.card = (restriction J).card := by
    rw [size_rest,erase_eq_of_notMem last]
  rw [size]
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ step
    _ = D * (D^(restriction J).card * qty Q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ old
    _ = _ := by ring

theorem stream_exists (hs : 2 ≤ s) (sparse : Spare (Fintype.card X) s t p) :
    Nonempty (Stream X s t p) := by
  suffices ∀ m ≤ p, Nonempty (Stream X s t m) from this _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ => empty_stream _ _ _
  | succ m ih =>
    intro mp
    obtain ⟨S⟩ := ih (by omega)
    let draw (u) := Classical.choice (sample_step _ hs sparse (by omega) (S.valid u))
    refine ⟨⟨continued S draw,fun u => ?_,lose S draw,confined S draw⟩⟩
    exact add_valid _ (S.valid _) ((draw _).valid _).1 ((draw _).valid _).2

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X A B : Type*} {s m t u l v : ℕ}

lemma add_losses [Fintype A] (S : Finset B) (Q : B → A → Prop) (c : ℕ)
    (bad : A → Prop) (ex : ∀ a, bad a → ∃ b ∈ S, Q b a)
    (each : ∀ b ∈ S, c*S.card*qty (Q b) ≤ Fintype.card A) :
    c*qty bad ≤ Fintype.card A := by
  by_cases h : 0 < S.card
  · apply Nat.le_of_mul_le_mul_left _ h
    have one := sum_le_sum each
    rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at one
    rw [← mul_assoc,mul_comm S.card]
    apply le_trans _ one
    apply Nat.mul_le_mul_left
    apply le_trans _ (card_biUnion_le (s:=S) (t:=fun b => marks (Q b)))
    apply card_le_card
    intro x hx
    obtain ⟨b,hb,ok⟩ := ex x (mem_marks.mp hx)
    exact mem_biUnion.mpr ⟨b,hb,mem_marks.mpr ok⟩
  have no : marks bad = ∅ := by
    refine eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨b,hb,_⟩ := ex a (mem_marks.mp ha)
    exact h (card_pos.mpr ⟨b,hb⟩)
  rw [qty,no,card_empty,mul_zero]
  exact Nat.zero_le _

def Expansion (E : Rows X m) (l u : ℕ) :=
  ∀ J : Finset (Fin m), J.card ≤ u → l*J.card ≤ (J.biUnion E).card

variable [Fintype X]

def Complete (E : Rows X m) (t : ℕ) :=
  ∀ (H : Finset X) (b : Book X t), 2*H.card ≤ Fintype.card X → Escapes E b H

def Frame (E : Rows X m) (s t l u : ℕ) :=
  Legal E s ∧ Expansion E l u ∧ Complete E t

variable (S : Stream X s t m)

lemma exceptional (catalog : 4*2^Fintype.card X *
    (Fintype.card X+1)^(t*(Fintype.card X+1)) ≤ 2^v) (many : 2^(s+1)*v ≤ m) :
    4*qty (fun f => ¬ Complete (S.make f) t) ≤ Fintype.card (Draw X s m) := by
  let A := (Finset X) × Book X t
  let tests := univ.filter fun a : A => 2*a.1.card ≤ Fintype.card X
  let fail (a : A) (f) := ¬Escapes (S.make f) a.2 a.1
  apply add_losses tests fail
  · intro u h
    unfold Complete at h
    push Not at h
    obtain ⟨H,b,le,z⟩ := h
    exact ⟨(H,b),mem_filter.mpr ⟨mem_univ _,le⟩,z⟩
  intro a ha
  have few : 4*tests.card ≤ 2^v := by
    apply le_trans _ catalog
    apply le_trans (Nat.mul_le_mul_left _ (card_le_univ tests))
    unfold A
    rw [Fintype.card_prod,Fintype.card_finset,← mul_assoc]
    exact Nat.mul_le_mul_left _ (book_count _)
  have div := ProperList.miss_times (show 0 < 2^(s+1) by positivity) many
  have raw := S.misses a.2 a.1 (mem_filter.mp ha).2
  let z := 2^(s+1)-1
  have pos : 0 < z := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=m) pos)
  rw [← mul_assoc]
  apply le_trans _ raw
  apply Nat.mul_le_mul_right
  rw [mul_comm (2^v)] at div
  exact (Nat.mul_le_mul_left _ few).trans div

def SmallSpace (N s m l u : ℕ) :=
  4*u*((m+1)*(N+1)^l)*(2*(l*u)^s) ≤ N^s

def cramped (E : Rows X m) (l j : ℕ) :=
  ∃ J : Finset (Fin m), J.card = j ∧ (J.biUnion E).card < l*j

lemma narrow [Nonempty X] {j : ℕ} (space : SmallSpace (Fintype.card X) s m l u)
    (pos : 0 < j) (size : j ≤ u) :
    4*u*qty (fun f => cramped (S.make f) l j) ≤ Fintype.card (Draw X s m) := by
  let N := Fintype.card X
  let M := (m+1)*(N+1)^l
  let small := univ.filter fun K : Finset X => K.card ≤ l*j
  let D : Finset (Finset (Fin m) × Finset X) := univ.powersetCard j ×ˢ small
  let P (d : Finset (Fin m) × Finset X) (f) := Inside (S.make f) d.1 d.2
  apply add_losses D P
  · rintro f ⟨J,hj,bd⟩
    refine ⟨(J,J.biUnion (S.make f)),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,hj⟩,mem_filter.mpr ⟨mem_univ _,bd.le⟩⟩,?_⟩
    exact fun i hi _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  rintro ⟨J,K⟩ hk
  obtain ⟨a,b⟩ := mem_product.mp hk
  have ji : J.card = j := (mem_powersetCard.mp a).2
  have kn : K.card ≤ l*j := (mem_filter.mp b).2
  have bd : D.card ≤ M^j := by
    unfold D M
    rw [card_product,mul_pow,← pow_mul]
    apply Nat.mul_le_mul
    · have w := count_slots (e:=j) (univ.powersetCard j : Finset (Finset (Fin m)))
        (fun _ h => (mem_powersetCard.mp h).2.le)
      rwa [Fintype.card_fin] at w
    · exact count_slots small fun _ h => (mem_filter.mp h).2
  have line : 4*u*M*(2*K.card^s) ≤ N^s := by
    apply le_trans _ space
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (kn.trans (Nat.mul_le_mul_left _ size)) _))
  have rate : 4*u*D.card*(2*K.card^s)^j ≤ (N^s)^j := by
    apply le_trans _ (Nat.pow_le_pow_left line j)
    rw [mul_pow (4*u*M) (2*K.card^s),mul_pow (4*u) M]
    have h : 4*u ≤ (4*u)^j := Nat.le_self_pow (by omega) _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h bd)
  have low := S.rare J K
  rw [ji] at low
  have pn : 0 < (N^s)^j := Nat.pow_pos (Nat.pow_pos Fintype.card_pos)
  apply Nat.le_of_mul_le_mul_left _ pn
  rw [mul_left_comm]
  apply le_trans (Nat.mul_le_mul_left _ low)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ rate

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] {u d a : ℕ}

def exceeds (P : Finset X → Finset X) (u : ℕ) (B : Finset X) :=
  100*u*(B.card+1) < (P B).card

lemma exceptional_mass (S : Mixture X) (size : Fintype.card X + 1 ≤ 2^u) (pos : 0 < u)
    (mom : Cheap S (fun b => credit (17*u) (b+1) 1+u)) (B : Finset X) :
    2*(Fintype.card X+1)*(Fintype.card X+1)^B.card *
       qty (fun i => exceeds (S.output i) u B) ≤ Fintype.card S.Index := by
  let k := 100*u*(B.card+1)
  let e := credit (17*u) (B.card+1) 1+u
  let D := 2*(Fintype.card X+1)*(Fintype.card X+1)^B.card
  let L := marks fun i => exceeds (S.output i) u B
  have main : L.card * 2^k ≤ Fintype.card S.Index * 2^e := by
    calc
      _ = ∑ _ ∈ L, 2^k := by simp
      _ ≤ ∑ i ∈ L, 2^(S.output i B).card :=
        sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide)
          (le_of_lt ((mem_marks (p:=fun j => exceeds (S.output j) u B)).mp hi))
      _ ≤ ∑ i, 2^(S.output i B).card := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := mom B
  have many : D * 2^e ≤ 2^k := by
    have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 size) (Nat.pow_le_pow_left size B.card)
    apply (Nat.mul_le_mul_right (2^e) a).trans
    change 2^1*2^u*(2^u)^B.card*2^e ≤ _
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have z := first_credit (17*u) (B.card+1) (Nat.succ_pos _)
    unfold e k
    nlinarith only [z,pos,show (0:ℕ) ≤ u*B.card by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=e) (by decide : 0 < 2))
  change D*L.card*2^e ≤ _
  rw [mul_comm D,mul_assoc]
  exact (Nat.mul_le_mul_left _ many).trans main

theorem one_draw (S : Mixture X) (size : Fintype.card X+1 ≤ 2^u) (pos : 0 < u)
    (mom : Cheap S (fun b => credit (17*u) (b+1) 1+u)) :
    ∃ i, ∀ B, (S.output i B).card ≤ 100*u*(B.card+1) := by
  let N := Fintype.card X
  let fail (i : S.Index) := ∃ B, exceeds (S.output i) u B
  let F (b : ℕ) (i : S.Index) := ∃ B : Finset X, B.card = b ∧ exceeds (S.output i) u B
  have low : 2*qty fail ≤ Fintype.card S.Index := by
    apply add_losses (range (N+1)) F
    · rintro i ⟨B,h⟩
      exact ⟨B.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),B,rfl,h⟩
    intro b _
    rw [card_range]
    let A : Finset (Finset X) := univ.powersetCard b
    apply add_losses A (fun B i => exceeds (S.output i) u B)
    · rintro i ⟨B,eq,h⟩
      exact ⟨B,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,h⟩
    intro B hb
    have le : A.card ≤ (N+1)^B.card := by
      rw [(mem_powersetCard.mp hb).2]
      exact count_slots A fun _ h => (mem_powersetCard.mp h).2.le
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans
      (exceptional_mass S size pos mom B)
  by_contra! no
  have all : marks fail = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨B,h⟩ := no i
    exact mem_marks.mpr ⟨B,h⟩
  rw [qty,all,card_univ] at low
  have z : 0 < Fintype.card S.Index := Fintype.card_pos
  omega

variable [Nonempty X] [LinearOrder I] [Fintype I] (E : I → Finset X)

theorem rate_upper (live : ∀ i, (E i).Nonempty) (size : Fintype.card X+1 ≤ 2^u)
    (few : (univ.image E).card < 2^u) :
    ∃ P, Local P 2 ∧ (∀ B i, Before E B i → Meets (P B) (E i)) ∧
      ∀ B, (P B).card ≤ 128*u*(B.card+1) := by
  have pos : 0 < u := by
    have z : 0 < Fintype.card X := Fintype.card_pos
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at size
    omega
  obtain ⟨S,mom,ok⟩ := stages E live (Nat.le_of_succ_le size) few pos u
    (show 0 < 1 by decide)
  obtain ⟨a,lim⟩ := one_draw S size pos mom
  obtain ⟨R,small,hit⟩ := next_set E live (8*1*u)
  let unit : Finset X → Finset X := fun _ => R
  have lu : Local unit 2 := ⟨fun _ _ _ => fun _ h => h,fun _ _ h =>
    ⟨∅,empty_subset _,by simp,h⟩⟩
  refine ⟨_,local_union lu (S.legal a),?_,?_⟩
  · intro B i before
    by_cases paid : Paid E (8*1*u) i
    · obtain ⟨x,hx,xt⟩ := hit i paid
      exact ⟨x,mem_union_left _ hx,xt⟩
    have last : Paid E (8*(1*2^u)*u) i := by
      have big : Fintype.card X ≤ 8*(1*2^u)*u := by
        apply le_trans (Nat.le_of_succ_le size)
        rw [one_mul]
        exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
          (Nat.le_mul_of_pos_right _ pos)
      refine ⟨univ,by rw [card_univ];exact big,fun j _ => ?_⟩
      obtain ⟨x,hx⟩ := live j
      exact ⟨x,mem_univ _,hx⟩
    obtain ⟨x,hx,xt⟩ := ok a B i before paid last
    exact ⟨x,mem_union_right _ hx,xt⟩
  intro B
  apply (card_union_le R (S.output a B)).trans
  apply (Nat.add_le_add small (lim B)).trans
  nlinarith only [pos,show (0:ℕ) ≤ u*B.card by omega]

theorem rate_vc (live : ∀ i, (E i).Nonempty) (size : Fintype.card X+1 ≤ 2^a)
    (vc : primal E ≤ d) :
    ∃ P, Local P 2 ∧ Finds E P ∧ ∀ B, (P B).card ≤ 128*((d+1)*a)*(B.card+1) := by
  have cnt : (univ.image E).card ≤ (Fintype.card X + 1)^d := by
    have eq : traces (fun i x => x ∈ E i) id = univ.image E := by
      ext S
      have h (i : I) : (marks fun x => id x ∈ E i) = E i := by ext x; simp
      simp only [mem_traces,h,mem_image,mem_univ,true_and]
    rw [← eq]
    exact slots_bound _ _ vc
  have h : 0 < a := by
    have z : 0 < Fintype.card X := Fintype.card_pos
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,pow_zero] at size
    omega
  have b : Fintype.card X+1 ≤ 2^((d+1)*a) := size.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left a (Nat.succ_pos _)))
  have c : (univ.image E).card < 2^((d+1)*a) := by
    apply lt_of_le_of_lt (cnt.trans (Nat.pow_le_pow_left size d))
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  obtain ⟨P,two,ok,small⟩ := rate_upper E live b c
  exact ⟨P,two,fun B i h _ => ok B i h,small⟩

end
end WitnessRate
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

variable {h : ℕ}

lemma two_room (hh : 16 ≤ h) : 1+2*(4*h)^2 ≤ 2^(4*h) := by
  have z : 1+2*(4*h)^2 ≤ 2^5*(h^2+1) := by nlinarith
  apply (z.trans (Nat.mul_le_mul_left _ square_le)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sharp_two (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)), Legal E (16*h) ∧
      primal E ≤ 2 ∧ dual E ≤ 2 ∧
      (∃ P, Local P 2 ∧ Finds E P ∧
        ∀ B, (P B).card ≤ 128*(3*(128*h+1))*(B.card+1)) ∧
      (∀ P, Local P 2 → Finds E P → ∃ B, h*(B.card+1) < 136*(P B).card) := by
  obtain ⟨E,ok,dim,dual,low⟩ := rate_lower hh
  let : Nonempty (Fin (2^(128*h))) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  refine ⟨E,ok,dim,dual,?_,?_⟩
  · have live (i) : (E i).Nonempty := card_pos.mp (by rw [ok.2]; omega)
    exact rate_vc E live (a:=128*h+1) (by rw [Fintype.card_fin]; exact succ_pow _) dim
  intro P loc finds
  obtain ⟨B,small,big⟩ := low 2 h (by decide) (by omega) le_rfl (two_room hh) P loc finds
  have le : h ≤ 2^(128*h) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨B,large_ratio (by rw [Fintype.card_fin];exact small)
    (by rw [Fintype.card_fin];exact big) (by rw [Fintype.card_fin];exact le)⟩

theorem exact_length (hh : 16 ≤ h) :
    ∃ E : Rows (Fin (2^(128*h))) (2^(160*h)), Legal E (16*h) ∧
      primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ r q b : ℕ, 1 ≤ r → 1 ≤ q → r*q ≤ 2*h → 1+r*(4*h)^r ≤ 2^(4*h) →
      16*2^(128*h) ≤ q*b → b ≤ 2^(128*h) →
      ∀ P, Local P r → Finds E P → ∃ B : Finset (Fin (2^(128*h))), B.card = b ∧ 2^(128*h) < 8*(P B).card := by
  obtain ⟨E,ok,d,e,lower⟩ := rate_lower hh
  refine ⟨E,ok,d,e,?_⟩
  intro r q b hr hq lim count b1 b2 P loc finds
  obtain ⟨A,small,big⟩ := lower r q hr hq lim count P loc finds
  have size : A.card ≤ b := Nat.le_of_mul_le_mul_left (small.trans b1) hq
  obtain ⟨B,sub,sz⟩ := exists_superset_card_eq size (by rw [Fintype.card_fin]; exact b2)
  exact ⟨B,sz,lt_of_lt_of_le big (Nat.mul_le_mul_left _ (card_le_card (loc.1 sub)))⟩

end
end WitnessRate
end

theorem Conjectures.AiFoundations.FirstMissSharpPairRatio :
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
      (let small := fun (P : Finset X → Finset X) =>
           Monotone P ∧ ∀ B, ∀ y ∈ P B, ∃ T ⊆ B, T.card ≤ 2 ∧ y ∈ P T
       let ok := fun (P : Finset X → Finset X) => ∀ B i, prior E B i → ¬meet B (E i) → meet (P B) (E i)
       (∃ P, small P ∧ ok P ∧ ∀ B, (P B).card ≤ 128*(3*(128*h+1))*(B.card+1)) ∧
       ∀ P, small P → ok P → ∃ B, h*(B.card+1) < 136*(P B).card)) := by
  classical
  intro dim h hh X I meet prior
  exact WitnessRate.sharp_two hh

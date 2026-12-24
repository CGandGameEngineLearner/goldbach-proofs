import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Areas

namespace OnePoint
open Finset Extra
open JRSeven (D)

def Clean (x y : ℕ) (V : List ℕ) (e : ℕ) :=
  ∀ i ∈ V, i ∈ I ∧ i ≠ 175 ∧ i ≠ e ∧ (R i ∩ {x,y}).card = 1

lemma member {a : ℕ} {s : List ℕ} {i : ℕ} (h : i ∈ usable a s) :
    i ≠ 175 ∧ ∃ x ∈ s, iso a x i = true := by
  simp only [usable,List.mem_filter,bne_iff_ne,opts,List.mem_flatMap] at h
  obtain ⟨⟨x,hx,_,iso⟩,ne⟩ := h
  exact ⟨ne,x,hx,iso⟩

lemma pair_set (pass : Solos) {x y : ℕ} (hx : x ∈ R 175) (hy : y ∈ D)
    (ne : x ≠ y) (e : ℕ) :
    ∃ V : List ℕ, Clean x y V e ∧ box V = mask [x,y] := by
  have h : passes x y = true := by
    rw [← tab (by decide : 175 ∈ I),List.mem_toFinset] at hx
    simpa [ne] using List.all_eq_true.mp (pass x hx) y (List.mem_range.mpr (mem_range.mp hy))
  let V := usable (mask [x,y]) [x,y]
  have build (A : List ℕ) (ha : ∀ i ∈ A, i ∈ V ∧ i ≠ e) : Clean x y A e := by
    intro i hi
    obtain ⟨hi,ne⟩ := ha i hi
    obtain ⟨ok,z,_,hz⟩ := member hi
    obtain ⟨u,v⟩ := iso_ok hz
    refine ⟨u,ok,ne,?_⟩
    simpa using (show (R i ∩ [x,y].toFinset).card = 1 by rw [v,card_singleton])
  unfold passes at h
  dsimp only at h
  split at h
  · let e' := if e ∈ V then e else 176
    have ee : e' ∈ 176 :: V := by unfold e';split <;> simp_all
    refine ⟨V.filter (· != e'),build _ ?_,beq_iff_eq.mp (List.all_eq_true.mp h e' ee)⟩
    intro i hi
    obtain ⟨hi,ok⟩ := List.mem_filter.mp hi
    exact ⟨hi,fun he => by subst i;simp [e',hi] at ok⟩
  let t := (dyes x >>> (8*y)) % 256
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  by_cases he : color t e = true
  · refine ⟨_,build _ ?_,beq_iff_eq.mp right⟩
    intro i hi
    obtain ⟨hi,ok⟩ := List.mem_filter.mp hi
    exact ⟨hi,fun eq => by subst i;simp [t] at he; simp [he] at ok⟩
  refine ⟨_,build _ ?_,beq_iff_eq.mp left⟩
  intro i hi
  obtain ⟨hi,ok⟩ := List.mem_filter.mp hi
  exact ⟨hi,fun eq => by subst i;exact he ok⟩

def ClashIn (S A : Finset ℕ) (e : ℕ) :=
  ∃ i ∈ I, i ≠ 175 ∧ i ≠ e ∧ ∃ j ∈ I, j ≠ 175 ∧ j ≠ e ∧
    (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

lemma guard_ok {s maybe sure : List ℕ} {A : Finset ℕ}
    (g : guardSet (mask s) maybe sure = true)
    (lo : ∀ x ∈ sure, x ∈ A) (hi : ∀ x ∈ A, x ∈ maybe ∨ x ∈ sure) (e : ℕ) :
    ClashIn s.toFinset A e := by
  let V := usable (mask (maybe ++ sure)) sure
  have pick {i} (h : i ∈ V) : i ∈ I ∧ i ≠ 175 ∧ (R i ∩ A).card = 1 := by
    obtain ⟨u,x,hx,a⟩ := member h
    obtain ⟨v,c⟩ := iso_ok a
    have sup : A ⊆ (maybe ++ sure).toFinset :=
      fun y hy => List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have le := inter_subset_inter (Subset.rfl : R i ⊆ R i) sup
    rw [c] at le
    have rv : x ∈ R i := (mem_inter.mp (show x ∈ R i ∩ (maybe ++ sure).toFinset by
      rw [c]; exact mem_singleton_self _)).1
    have eq := Subset.antisymm le (singleton_subset_iff.mpr (mem_inter.mpr ⟨rv,lo x hx⟩))
    exact ⟨v,u,by rw [eq,card_singleton]⟩
  obtain ⟨⟨i,j⟩,a,b⟩ := twice_ok g e
  simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq] at a
  obtain ⟨i,hi,j,⟨hj,z⟩,rfl,rfl⟩ := a
  obtain ⟨ii,it,ic⟩ := pick hi
  obtain ⟨ji,jt,jc⟩ := pick hj
  simp only [avoids,Bool.and_eq_true,bne_iff_ne] at b
  refine ⟨i,ii,it,b.1,j,ji,jt,b.2,ic,jc,disjoint_left.mpr ?_⟩
  intro x hz hx
  have w : (rb i &&& rb j &&& mask s).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,bit ii,bit ji,mark]
    exact ⟨⟨(mem_inter.mp hz).1,(mem_inter.mp hx).1⟩,List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  simp [z] at w


lemma scan_ok {s : List ℕ} {A : Finset ℕ} (e) (size : 1 < A.card)
    (maybe sure : List ℕ) (test : scan (mask s) maybe sure = true)
    (lo : ∀ x ∈ sure, x ∈ A) (hi : ∀ x ∈ A, x ∈ maybe ∨ x ∈ sure) :
    ClashIn s.toFinset A e := by
  induction maybe generalizing sure with
  | nil =>
    have sub : A ⊆ sure.toFinset := fun x hx =>
      List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le sure)
    have ns : ¬sure.length < 2 := by omega
    simp only [scan,ns,decide_false,Bool.false_or] at test
    exact guard_ok test lo hi e
  | cons x xs ih =>
    rw [scan,Bool.or_eq_true] at test
    rcases test with good|both
    · exact guard_ok (Bool.and_eq_true_iff.mp good).2 lo hi e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    by_cases hx : x ∈ A
    · refine ih (x::sure) b ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        exact lo _ hy
      · intro y hy
        simpa only [List.mem_cons,or_assoc,or_left_comm] using (hi y hy)
    refine ih sure a lo ?_
    intro y hy
    have ne : y ≠ x := fun he => hx (he ▸ hy)
    simpa only [List.mem_cons,ne,false_or] using hi y hy

lemma check_ok {s : List ℕ} {A : Finset ℕ} (test : check s = true)
    (sub : A ⊆ s.toFinset) (size : 1 < A.card) (e : ℕ)
    (exp : ∀ x ∈ A, ∀ i ∈ I, i ≠ 175 → R i ∩ s.toFinset = {x} → i = e) :
    ClashIn s.toFinset A e := by
  let p := seen (mask s)
  let pool := s.dedup.filter fun x => !p x
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
  have mem (x) (hx : x ∈ A) : x ∈ s.dedup := List.mem_dedup.mpr (List.mem_toFinset.mp (sub hx))
  have forced (x) (hx : x ∈ A) (u : p x = true) : R e ∩ s.toFinset = {x} := by
    obtain ⟨i,_,t⟩ := List.any_eq_true.mp u
    obtain ⟨v,r⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨hi,he⟩ := iso_ok r
    rw [exp x hx i hi (bne_iff_ne.mp v) he] at he
    exact he
  by_cases h : ∃ x ∈ A, p x = true
  · obtain ⟨x,hx,u⟩ := h
    have t := List.all_eq_true.mp b x (List.mem_filter.mpr ⟨mem x hx,u⟩)
    refine scan_ok e size pool [x] t (by simpa) ?_
    intro y hy
    by_cases v : p y = true
    · exact Or.inr (List.mem_singleton.mpr (singleton_inj.mp
        ((forced y hy v).symm.trans (forced x hx u))))
    exact Or.inl (List.mem_filter.mpr ⟨mem y hy,by simp [v]⟩)
  refine scan_ok e size pool [] a (by simp) ?_
  intro y hy
  have v : ¬p y = true := fun t => h ⟨y,hy,t⟩
  exact Or.inl (List.mem_filter.mpr ⟨mem y hy,by simp [v]⟩)

lemma sorted_check (good : Safe) {p q x} (hp : p < 38) (hq : q < 38) (le : p ≤ q)
    (hx : x ∈ R 175) (hit : x ∈ R (block p) ∪ R (block q)) : check (board p q) = true := by
  have r : region p q = true := (Bool.or_eq_true _ _).mp
    (List.all_eq_true.mp (good p hp) q (List.mem_range.mpr hq)) |>.resolve_left (by simp [le])
  rw [region,Bool.or_eq_true,beq_iff_eq] at r
  apply r.resolve_left
  intro miss
  have t : ((rb (block p) ||| rb (block q)) &&& rb 175).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,bit (bin hp),
      bit (bin hq),bit (by decide : 175 ∈ I)]
    exact ⟨mem_union.mp hit,hx⟩
  simp [miss] at t

lemma region_ok (good : Safe) {p q x} (hp : p < 38) (hq : q < 38)
    (hx : x ∈ R 175) (hit : x ∈ R (block p) ∪ R (block q)) :
    ∃ s : List ℕ, s.toFinset = R (block p) ∪ R (block q) ∧ check s = true := by
  rcases le_total p q with le|le
  · exact ⟨_,board_eq hp hq,sorted_check good hp hq le hx hit⟩
  rw [union_comm] at hit ⊢
  exact ⟨_,board_eq hq hp,sorted_check good hq hp le hx hit⟩

end OnePoint

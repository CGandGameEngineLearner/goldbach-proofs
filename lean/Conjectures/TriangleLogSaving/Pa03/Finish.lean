import Conjectures.TriangleLogSaving.Pa03.Third
namespace PA3
open Finset
variable {e : ℕ} {w x y u v p q : Signal}

theorem order160 (hx : Pos x) : readAt x 160 ≤ readAt x 182 := by
  have sub : ouRow 182 ⊆ ouRow 160 := by
    rw [owRow182]
    decide +kernel
  unfold readAt ouLin
  apply sum_le_sum
  intro i hi
  by_cases h : i ∈ ouRow 182
  · simp [h,sub h]
  by_cases a : i ∈ ouRow 160
  · simp only [h,a,ite_false,ite_true]
    linarith only [hx i hi]
  simp [h,a]

theorem equal160 (hx : Pos x) (hy : Pos y) (hs : readAt x 182 + readAt y 182 = 0)
    (hd : readAt x 160 = readAt y 160) : readAt x 160 ≤ 0 := by
  linarith only [hs,hd,order160 hx,order160 hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem two_missing (he : e < 181) (hne : e ≠ 128) (d : Signal)
    (h0 : ∀ i < 181, i ≠ e → i ≠ 128 → readAt d i = 0)
    (h1 : readAt d 182 = 0) : readAt d 128 = 0 := by
  let G := (range 181).image ouRow
  let F : Finset (Finset ℕ) := {ouRow e,ouRow 128}
  have hf : F ∈ (insert (ouRow 182) G).powersetCard 2 := by
    apply mem_powersetCard.mpr
    constructor
    · intro U hU
      rcases mem_insert.mp hU with h|h
      · rw [h]
        exact mem_insert_of_mem (mem_image_of_mem ouRow (mem_range.mpr he))
      · rw [mem_singleton.mp h]
        exact mem_insert_of_mem (mem_image_of_mem ouRow (mem_range.mpr (by decide)))
    · exact card_pair (fun h => hne (ouInj e 128 (by omega) (by decide) h))
  have hobs : ∀ C ∈ insert (ouRow 182) G \ F, ouLin C d = 0 := by
    intro C hC
    obtain ⟨hc,hf'⟩ := mem_sdiff.mp hC
    rcases mem_insert.mp hc with h|h
    · rw [h]
      exact h1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine h0 i (mem_range.mp hi) ?_ ?_
    · intro heq
      subst i
      exact hf' (mem_insert_self _ _)
    · intro heq
      subst i
      exact hf' (mem_insert_of_mem (mem_singleton_self _))
  have h := owDouble (ouDot_full span) ouInj 182 (by decide) (by decide) F hf d hobs
  unfold readAt ouLin
  apply sum_eq_zero
  intro i hi
  simp only [h i hi, neg_zero, ite_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem contradiction_of_three (r : Realized 181 e w x y leftN)
    (s : Realized 182 e w u v rightN) (l : Realized 183 e w p q lastN) : False := by
  have he := r.s.er
  have ha : e ≠ 128 := r.s.other.1
  have hb : e ≠ 135 := r.s.other.2.1
  have hc : e ≠ 160 := s.s.other.2.1
  have hh := List.all_eq_true.mp lastFlip e (List.mem_range.mpr he)
  simp only [lastCheck,r.s.p,s.s.p,l.s.p,Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne] at hh
  have flipX : readAt x 182 ≠ readAt y 182 := by
    have a := r.s.numbers 182 (by decide) (by omega) (by decide)
    intro h
    apply mul_ne_zero (show (value 181 (128,135,182) e 182 : ℝ) ≠ 0 by exact_mod_cast hh.1) r.s.nz
    rw [← a,delta,h,sub_self,mul_zero]
  have flipP : readAt p 182 ≠ readAt q 182 := by
    have a := l.s.numbers 182 (by decide) (by omega) (by decide)
    intro h
    apply mul_ne_zero (show (value 183 (135,181,182) e 182 : ℝ) ≠ 0 by exact_mod_cast hh.2) l.s.nz
    rw [← a,delta,h,sub_self,mul_zero]
  have x182 := sum_zero (r.m.matchSq 182 (by decide) (by decide) (by decide)) flipX
  have p182 := sum_zero (l.m.matchSq 182 (by decide) (by decide) (by decide)) flipP
  have x135 := sum_zero (r.m.sq (by decide : 135 < 184) (Ne.symm hb) (by decide))
    (r.changed (by decide : 135 ∈ leftN.2))
  have p135 := sum_zero (l.m.sq (by decide : 135 < 184) (Ne.symm hb) (by decide))
    (l.changed (by decide : 135 ∈ lastN.2))
  have x160 : readAt x 160 = readAt y 160 :=
    sub_eq_zero.mp (r.s.out 160 (by decide) (by decide) (by decide) (by decide) (Ne.symm hc) (by decide))
  have p160 : readAt p 160 = readAt q 160 :=
    sub_eq_zero.mp (l.s.out 160 (by decide) (by decide) (by decide) (by decide) (Ne.symm hc) (by decide))
  have xp : readAt x 160 = readAt p 160 := by
    have eq := (r.m.fx.2 160 (by decide) (Ne.symm hc)).trans (l.m.fx.2 160 (by decide) (Ne.symm hc)).symm
    have hx := equal160 r.m.fx.1 r.m.fy.1 x182 x160
    have hp := equal160 l.m.fx.1 l.m.fy.1 p182 p160
    by_contra h
    apply h
    linarith only [sum_zero eq h,hx,hp]
  let d : Signal := fun i => (x i + y i) - (p i + q i)
  have eval (i : ℕ) : readAt d i = (readAt x i + readAt y i) - (readAt p i + readAt q i) := by
    unfold readAt d
    rw [ouLin_sub,ouLin_add,ouLin_add]
  have h0 (i : ℕ) (hi : i < 181) (ne : i ≠ e) (ni : i ≠ 128) : readAt d i = 0 := by
    rw [eval]
    by_cases a : i = 135
    · rw [a,x135,p135,sub_self]
    by_cases b : i = 160
    · rw [b,← x160,← p160,xp,sub_self]
    rw [frozen r s r.m.fx l.m.fx hi ne ni a b, frozen r s r.m.fy l.m.fy hi ne ni a b,sub_self]
  have hd := two_missing he ha d h0 (by rw [eval,x182,p182,sub_self])
  rw [eval] at hd
  have x128 := sum_zero (r.m.sq (by decide : 128 < 184) (Ne.symm ha) (by decide))
    (r.changed (by decide : 128 ∈ leftN.2))
  have p128 : readAt p 128 = readAt q 128 :=
    sub_eq_zero.mp (l.s.out 128 (by decide) (by decide) (by decide) (by decide) (Ne.symm ha) (by decide))
  have hp : readAt p 128 = 0 := by linarith only [hd,x128,p128]
  have hx := (r.m.fx.2 128 (by decide) (Ne.symm ha)).trans (l.m.fx.2 128 (by decide) (Ne.symm ha)).symm
  have hxx : readAt x 128 = 0 := by rw [hp,zero_pow (by decide)] at hx; exact sq_eq_zero_iff.mp hx
  apply r.changed (by decide : 128 ∈ leftN.2)
  linarith only [x128,hxx]

theorem select_pair (he : e < 181) (w : Signal) :
    ∃ j ∈ ({181,182,183} : Finset ℕ), ∀ x y : Signal, ¬ Miss j e w x y := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x,y,hx⟩ := h 181 (by decide)
  obtain ⟨u,v,hu⟩ := h 182 (by decide)
  obtain ⟨p,q,hp⟩ := h 183 (by decide)
  obtain ⟨n,hn,hs⟩ := first_cases hx he (Or.inl rfl)
  obtain ⟨b,hb,ht⟩ := first_cases hu he (Or.inr rfl)
  have r : Realized 181 e w x y n := ⟨hx,hn,hs⟩
  have s : Realized 182 e w u v b := ⟨hu,hb,ht⟩
  obtain ⟨rfl,rfl⟩ := merge r s
  exact contradiction_of_three r s (last_realized r s hp)
end PA3

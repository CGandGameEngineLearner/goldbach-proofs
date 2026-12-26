import Conjectures.TriangleLogSaving.Pa03.Fiber
import Conjectures.TriangleLogSaving.Pa03.Compare
import Conjectures.TriangleLogSaving.Pa03.ForcesA
import Conjectures.TriangleLogSaving.Pa03.ForcesB
import Conjectures.TriangleLogSaving.Pa03.ForcesC

namespace PA3
open Finset

structure Realized (j e : ℕ) (w x y : Signal) (n : Node) : Prop where
  m : Miss j e w x y
  ht : n ∈ triples j
  s : Support j e (delta x y) n.1

variable {j e h i l : ℕ} {w x y u v : Signal} {n b : Node} {t : Tri}

theorem Support.p {z : Signal} (s : Support j e z t) : possible j t e = true := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ha,hb,hc⟩ : e ≠ a ∧ e ≠ b ∧ e ≠ c := s.other
  simp only [possible,bne_iff_ne, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨ha,hb⟩,hc⟩,s.res⟩

theorem Realized.forced (r : Realized j e w x y n) (hi : i ∈ n.2) :
    i < 181 ∧ value j n.1 e i ≠ 0 := by
  have good : (triples j).all (supports j) = true := by
    rcases r.s.hj with rfl|rfl|rfl
    · exact fa
    · exact fb
    · exact fc
  have f := List.all_eq_true.mp good n r.ht
  have g := List.all_eq_true.mp f e (List.mem_range.mpr r.s.er)
  simp only [r.s.p, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, bne_iff_ne] at g
  exact g.2 i hi

theorem Realized.ne (r : Realized j e w x y n) (hz : value j n.1 e i ≠ 0) : i ≠ e := by
  intro h
  subst i
  have aux {t : Tri} (hs : e ≠ t.1 ∧ e ≠ t.2.1 ∧ e ≠ t.2.2) :
      value j t e e = 0 := by
    obtain ⟨a,b,c⟩ := t
    obtain ⟨ha,hb,hc⟩ : e ≠ a ∧ e ≠ b ∧ e ≠ c := hs
    simp [value,ha,hb,hc]
  exact hz (aux r.s.other)

theorem Realized.eqn (r : Realized j e w x y n) (hi : i < 181) (hne : i ≠ e) :
    (scale j n.1 : ℝ) * delta x y i = (value j n.1 e i : ℝ) * delta x y e := by
  obtain ⟨⟨a,b,c⟩,l⟩ := n
  have hj := r.s.hj
  unfold valid at hj
  exact r.s.numbers i (by omega) hne (by omega)

theorem Realized.changed (r : Realized j e w x y n) (hi : i ∈ n.2) :
    readAt x i ≠ readAt y i := by
  obtain ⟨hb,hz⟩ := r.forced hi
  have hm : (value j n.1 e i : ℝ) ≠ 0 := by exact_mod_cast hz
  have he := r.eqn hb (r.ne hz)
  intro heq
  apply mul_ne_zero hm r.s.nz
  rw [← he,delta,heq,sub_self,mul_zero]

theorem Realized.mv (r : Realized j e w x y n) (hi : i ∈ n.2) : moves e w i :=
  ⟨(r.forced hi).1,r.ne (r.forced hi).2,x,y,r.m.fx,r.m.fy,r.changed hi⟩

theorem Realized.squared (r : Realized j e w x y n) (hi : i ∈ n.2) :
    (value j n.1 e i : ℝ)^2 * delta x y e ^ 2 =
      (scale j n.1 : ℝ)^2 * (4 * readAt w i ^ 2) := by
  obtain ⟨hb,hne,_⟩ := r.mv hi
  have hx := r.m.fx.2 i hb hne
  have hy := r.m.fy.2 i hb hne
  have ha := sum_zero (hx.trans hy.symm) (r.changed hi)
  rw [← mul_pow, ← r.eqn hb hne, mul_pow, ← hx]
  have hh : readAt y i = -readAt x i := by linarith only [ha]
  simp only [delta,hh]
  ring

theorem compatible (r : Realized j e w x y n) (s : Realized h e w u v b) :
    incompatible j h n b e ≠ true := by
  intro ht
  simp only [incompatible,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at ht
  obtain ⟨i,hi,hi',l,hl,hl',hne⟩ := ht
  apply hne
  have eq : ((value j n.1 e i : ℝ) * (value h b.1 e l : ℝ))^2 =
      ((value j n.1 e l : ℝ) * (value h b.1 e i : ℝ))^2 := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 r.s.nz) (pow_ne_zero 2 s.s.nz))
    rw [mul_pow,mul_pow]
    calc
      _ = ((value j n.1 e i : ℝ)^2 * delta x y e ^ 2) *
          ((value h b.1 e l : ℝ)^2 * delta u v e ^ 2) := by ring
      _ = ((value j n.1 e l : ℝ)^2 * delta x y e ^ 2) *
          ((value h b.1 e i : ℝ)^2 * delta u v e ^ 2) := by
        rw [r.squared hi,s.squared hl',r.squared hl,s.squared hi']
        ring
      _ = _ := by ring
  exact_mod_cast eq

theorem merge (r : Realized 181 e w x y n) (s : Realized 182 e w u v b) :
    n = leftN ∧ b = rightN := by
  have hl : link n b = true :=
    List.all_eq_true.mpr fun _ hi => List.all_eq_true.mpr fun _ hj =>
      linked_of_move (r.mv hi) (s.mv hj)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp pairChecked n r.ht) b s.ht
  simp only [excludePair,hl,Bool.not_true,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ok|bad
  · exact ok
  have ex := List.all_eq_true.mp bad e (List.mem_range.mpr r.s.er)
  simp only [r.s.p,s.s.p,Bool.not_true,Bool.false_or] at ex
  exact (compatible r s ex).elim

theorem last_case {p q : Signal} (r : Realized 181 e w x y leftN)
    (s : Realized 182 e w u v rightN) (l : Realized 183 e w p q n) : n = lastN := by
  have good := List.all_eq_true.mp lastPair n l.ht
  rw [excludeLast, Bool.or_eq_true,beq_iff_eq] at good
  rcases good with h|h
  · exact h
  have ex := List.all_eq_true.mp h e (List.mem_range.mpr r.s.er)
  simp only [r.s.p,s.s.p,l.s.p,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ex
  exact False.elim (ex.elim (compatible r l) (compatible s l))

end PA3

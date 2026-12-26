import Mathlib
import Conjectures.TriangleLogSaving.Od04.Data
import Conjectures.TriangleLogSaving.Od04.Indices
import Conjectures.TriangleLogSaving.Od04.Lemmas
import Conjectures.TriangleLogSaving.Od04.Relation

/- FailD -/

namespace Reed
open Finset

theorem failD {b x y : ℕ} (hb : b < 3) (hx : x ∈ D) (hy : y ∈ D) (xy : x < y)
    {f : Frame} (bad : breakD b x y f = true) (ids : f.i ∈ I ∧ f.j ∈ I ∧ f.k ∈ I)
    (sh : f.x < 171 →
      (row b f.i ∩ row b f.j = {f.x}) ∧ (row b f.i ∩ row b f.k = {f.x}) ∧
      (row b f.j ∩ row b f.k = {f.x}) ∧ (2 ≤ (row b f.i).card ∧ (row b f.i).card ≤ 6) ∧
      (2 ≤ (row b f.j).card ∧ (row b f.j).card ≤ 6) ∧
      (2 ≤ (row b f.k).card ∧ (row b f.k).card ≤ 6)) :
    ∃ m, pos m ∧ (∀ i ∈ ({f.i,f.j,f.k} : Finset ℕ), lin (row b i) m = 0) ∧
      (lin {x,y} m = 0 ∨ valD f x + valD f y = 262144) := by
  simp only [breakD,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at bad
  have never {t : Bool} (h : (!t) = true) : t ≠ true := by
    intro ht
    simp [ht] at h
  obtain ⟨a,c,e,u,v,w⟩ := sh bad.1
  obtain ⟨hi,hj,hk⟩ := ids
  let U := row b f.i ∪ row b f.j ∪ row b f.k
  have cover_bit {z : ℕ} (hz : z ∈ D) : overD b f z = true ↔ z ∈ U := by
    simp only [U,overD,Nat.testBit_or,Bool.or_eq_true,mem_union,actual b hb f.i hi,
      actual b hb f.j hj,actual b hb f.k hk,mem_cells,hz,true_and]
  have choose : ∃ C : Finset ℕ, C ⊆ D ∧ C.card = 2 ∧ (f.x ∈ C → ¬ C ⊆ U) ∧
      ((C = {x,y} ∧ f.x ∈ C) ∨ valD f x + valD f y = 262144) := by
    by_cases eq : valD f x + valD f y = 262144
    · obtain ⟨C,s,n,h⟩ : ∃ C : Finset ℕ, C ⊆ D ∧ C.card = 2 ∧ f.x ∉ C := by
        by_cases h : f.x < 2
        · exact ⟨{2,3},by decide,by decide,by simp only [mem_insert,mem_singleton]; omega⟩
        · exact ⟨{0,1},by decide,by decide,by simp only [mem_insert,mem_singleton]; omega⟩
      exact ⟨C,s,n,fun q => (h q).elim,Or.inr eq⟩
    have hit : f.x ∈ ({x,y} : Finset ℕ) ∧ ¬ ({x,y} : Finset ℕ) ⊆ U := by
      have hb' := bad.2
      simp only [eq,false_or] at hb'
      rcases hb' with ⟨h,r⟩ | ⟨h,r⟩
      · exact ⟨by simp [h],fun s => never r ((cover_bit hy).mpr (s (by simp)))⟩
      · exact ⟨by simp [h],fun s => never r ((cover_bit hx).mpr (s (by simp)))⟩
    exact ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),by simp [xy.ne],
      fun _ => hit.2,Or.inl ⟨rfl,hit.1⟩⟩
  obtain ⟨C,s,n,cover,alt⟩ := choose
  obtain ⟨m,pm,gi,gj,gk,gc⟩ := star_flat (size_ok b hb _ hi).1 (size_ok b hb _ hj).1
    (size_ok b hb _ hk).1 a c e u v w C s n cover
  refine ⟨m,pm,?_,?_⟩
  · intro i hi'
    simp only [mem_insert,mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl
    · exact gi
    · exact gj
    · exact gk
  · rcases alt with ⟨rfl,h⟩ | eq
    · exact Or.inl (gc h)
    · exact Or.inr eq
end Reed

/- PassD -/

namespace Reed
open Finset

theorem lin_pair {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (xy : x < y) (d : ℕ → ℝ) :
    lin {x,y} d = (∑ i ∈ D, d i) - 2 * (d x + d y) := by
  have s : ({x,y} : Finset ℕ) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have fm : D.filter (· ∈ ({x,y} : Finset ℕ)) = {x,y} := by
    ext i
    rw [mem_filter]
    exact ⟨And.right, fun hi => ⟨s hi,hi⟩⟩
  calc
    lin {x,y} d = ∑ i ∈ D, (d i - 2 * (if i ∈ ({x,y} : Finset ℕ) then d i else 0)) := by
      exact sum_congr rfl fun i _ => by split <;> ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter, fm, sum_insert (by simpa using xy.ne),
        sum_singleton]

theorem avoidD {b x y : ℕ} (hb : b < 3) (hx : x ∈ D) (hy : y ∈ D) (xy : x < y)
    {f : Frame} (ids : f.i ∈ I ∧ f.j ∈ I ∧ f.k ∈ I) (a : aliveD b x y f = true)
    {m : ℕ → ℝ} (pm : pos m)
    (bm : ∀ i ∈ ({f.i,f.j,f.k} : Finset ℕ), lin (row b i) m = 0) : lin {x,y} m ≠ 0 := by
  intro z
  have s : ({x,y} : Finset ℕ) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have n : ({x,y} : Finset ℕ).card = 2 := by simp [xy.ne]
  have hit (i : ℕ) (hi : i ∈ I) (h : lin (row b i) m = 0) : meetD b i x y = true := by
    have both : (x ∈ row b i ∨ y ∈ row b i) ∧
        (x ∈ row b i → y ∈ row b i → mark b i = 2) := by
      by_cases e : row b i = {x,y}
      · exact ⟨.inl (by rw [e]; simp),fun _ _ => by rw [(spot_ok b hb i hi).2.2,e,n]⟩
      obtain ⟨sub,p⟩ := size_ok b hb i hi
      obtain ⟨⟨u,hu⟩,bad⟩ := data_cross sub s n p e m pm h z
      obtain ⟨ip,ic⟩ := mem_inter.mp hu
      refine ⟨?_,fun ix iy => (bad (insert_subset ix (singleton_subset_iff.mpr iy))).elim⟩
      simp only [mem_insert,mem_singleton] at ic
      rcases ic with rfl|rfl
      · exact .inl ip
      · exact .inr ip
    have bit (j : ℕ) (hj : j ∈ D) : (code b i).testBit j = true ↔ j ∈ row b i := by
      rw [actual b hb i hi,mem_cells,and_iff_right hj]
    by_cases tx : (code b i).testBit x = true
    · by_cases ty : (code b i).testBit y = true
      · have e := both.2 ((bit x hx).mp tx) ((bit y hy).mp ty)
        simp [meetD,tx,ty,e]
      simp [meetD,tx,Bool.eq_false_iff.mpr ty]
    have ty := (bit y hy).mpr (both.1.resolve_left (mt (bit x hx).mpr tx))
    simp [meetD,Bool.eq_false_iff.mpr tx,ty]
  unfold aliveD at a
  rw [hit f.i ids.1 (bm _ (by simp)),hit f.j ids.2.1 (bm _ (by simp)),
    hit f.k ids.2.2 (bm _ (by simp))] at a
  simp at a

end Reed

/- AlgebraD -/

namespace Reed
open Finset
def orthD (b : ℕ) := ∀ j : ℕ, j < 3 → ∀ d : ℕ → ℝ,
  ∑ i ∈ I, (coefD b j i : ℝ) * lin (row b i) d = 0

theorem restrictD {b : ℕ} (o : orthD b) {S : Finset ℕ} (sub : S ⊆ I)
    {d : ℕ → ℝ} (h : homogeneous (row b) S d) (j : ℕ) (hj : j < 3) :
    ∑ i ∈ S, (coefD b j i : ℝ) * lin (row b i) d = 0 := by
  rw [← o j hj d]
  exact sum_subset sub fun i hi ni => by rw [h i (mem_sdiff.mpr ⟨hi, ni⟩), mul_zero]

private theorem twoAux {a b c d x y : ℝ}
    (h : a*x + b*y = 0) (g : c*x + d*y = 0) (r : a*d - b*c ≠ 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d - b*c)*x = 0 by linear_combination d*h - b*g)).resolve_left r
  · apply (mul_eq_zero.mp (show (a*d - b*c)*y = 0 by linear_combination a*g - c*h)).resolve_left r

theorem smallZero {b : ℕ} (hb : b < 3) (o : orthD b) (pf : firstTest b = true)
    {S : Finset ℕ} (sub : S ⊆ I) (ok : crossing (row b) S)
    {d : ℕ → ℝ} (h : homogeneous (row b) S d) (n : S.card ≤ 2) :
    eqD d 0 := by
  have test := fun (i : ℕ) (hi : i ∈ I) =>
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp pf i (List.mem_range.mpr (mem_range.mp hi)))
  have l := restrictD o sub h 0 (by decide)
  have r := restrictD o sub h 1 (by decide)
  apply full_rank b hb
  intro i hi
  by_cases m : i ∈ S
  · by_cases two : S.card = 2
    · obtain ⟨j,k,ne,eq⟩ := card_eq_two.mp two
      have hj : j ∈ S := eq ▸ by simp
      have hk : k ∈ S := eq ▸ by simp
      have p := ClusterD.pair hb sub ok hj hk ne
      have s := List.all_eq_true.mp (test j (sub hj)).2 k
        (List.mem_range.mpr (mem_range.mp (sub hk)))
      have dn : dyad b j k ≠ 0 := by simpa [p] using s
      simp only [eq, sum_pair ne] at l r
      have zz := twoAux l r (by unfold dyad at dn; exact_mod_cast dn)
      rw [eq, mem_insert, mem_singleton] at m
      rcases m with rfl | rfl
      · exact zz.1
      · exact zz.2
    · have e : S = {i} := eq_singleton_iff_unique_mem.mpr
        ⟨m, fun j hj => card_le_one.mp (show S.card ≤ 1 by omega) j hj i m⟩
      rw [e,sum_singleton] at l
      have h0 : coefD b 0 i ≠ 0 := bne_iff_ne.mp (test i hi).1
      exact (mul_eq_zero.mp l).resolve_left (by exact_mod_cast h0)
  · exact h i (mem_sdiff.mpr ⟨hi, m⟩)

private theorem depAux {a b c d e f g h i x y z : ℝ}
    (l : a*x + (b*y + c*z) = 0)
    (m : d*x + (e*y + f*z) = 0)
    (n : g*x + (h*y + i*z) = 0) (nz : x ≠ 0) :
    (a*e-b*d)*i + (c*d-a*f)*h + (b*f-c*e)*g = 0 := by
  apply (mul_eq_zero.mp (show ((a*e-b*d)*i + (c*d-a*f)*h + (b*f-c*e)*g)*x = 0 by
    linear_combination (e*i-f*h)*l + (c*h-b*i)*m + (b*f-c*e)*n)).resolve_right nz

theorem keyFrame {b : ℕ} (hb : b < 3) (o : orthD b)
    (pf : firstTest b = true) (pl : lastTest b = true)
    {S : Finset ℕ} (sub : S ⊆ I) (ok : crossing (row b) S)
    {d : ℕ → ℝ} (h : homogeneous (row b) S d)
    (nz : ∀ i ∈ S, lin (row b i) d ≠ 0) (ne : ¬ eqD d 0) :
    ∃ f ∈ frames b, S = {f.i,f.j,f.k} := by
  have sz := narrow hb sub ok
  have three : S.card = 3 := by
    have : ¬ S.card ≤ 2 := fun e => ne (smallZero hb o pf sub ok h e)
    omega
  obtain ⟨i,j,k,hit,eq⟩ := all_three hb sub ok three
  have n := nz i (by rw [eq]; simp)
  have a := restrictD o sub h 0 (by decide)
  have c := restrictD o sub h 1 (by decide)
  have r := restrictD o sub h 2 (by decide)
  rw [eq] at three
  have jk : j ≠ k := by
    intro hkj
    rw [← hkj,insert_eq_of_mem (mem_singleton_self j)] at three
    exact (show ({i,j} : Finset ℕ).card ≤ 2 by
      simpa using card_insert_le i ({j} : Finset ℕ)) |>.not_gt (by omega)
  have ni : i ∉ ({j,k} : Finset ℕ) := by
    intro k1
    rw [insert_eq_of_mem k1, card_pair jk] at three
    omega
  simp only [eq, sum_insert ni, sum_pair jk] at a c r
  have det0 : triad b i j k = 0 := by
    unfold triad dyad
    exact_mod_cast depAux a c r n
  have ch := List.all_eq_true.mp pl (i,j,k) hit
  simp only [det0, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at ch
  obtain ⟨f,hf,⟨u,v⟩,w⟩ := ch
  exact ⟨f,hf,by rw [eq,u,v,w]⟩
end Reed

/- UniqueD -/

namespace Reed
open Finset
theorem bothD {b : ℕ} (hb : b < 3) : orthD b ∧ firstTest b = true ∧ lastTest b = true := by
  refine ⟨relationD b hb, ?_⟩
  interval_cases b
  · exact ⟨firstPass0,lastPass0⟩
  · exact ⟨firstPass1,lastPass1⟩
  · exact ⟨firstPass2,lastPass2⟩

theorem oneDirection {b : ℕ} (hb : b < 3) {S : Finset ℕ} (sub : S ⊆ I)
    (ok : crossing (row b) S) {i : ℕ} (hi : i ∈ S)
    {d v : ℕ → ℝ} (hd : homogeneous (row b) S d) (hv : homogeneous (row b) S v)
    (nz : lin (row b i) d ≠ 0) (C : Finset ℕ) (hc : lin C d = 0) : lin C v = 0 := by
  let A := lin (row b i) v
  let B := lin (row b i) d
  let w := fun x => A * d x - B * v x
  have linear (U : Finset ℕ) : lin U w = A * lin U d - B * lin U v := by
    unfold lin w
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by split <;> ring
  have sub' : S.erase i ⊆ I := (erase_subset i S).trans sub
  have ok' : crossing (row b) (S.erase i) := fun x hx y hy =>
    ok x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have hw : homogeneous (row b) (S.erase i) w := by
    intro j hj
    rw [linear]
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    by_cases e : j = i
    · rw [e]
      unfold A B
      ring
    · have out : j ∈ I \ S :=
        mem_sdiff.mpr ⟨h1,fun hm => h2 (mem_erase.mpr ⟨e, hm⟩)⟩
      rw [hd j out, hv j out, mul_zero, mul_zero, sub_zero]
  have sz : (S.erase i).card ≤ 2 := by
    rw [card_erase_of_mem hi]
    have := narrow hb sub ok
    omega
  have zw := smallZero hb (bothD hb).1 (bothD hb).2.1 sub' ok' hw sz
  have zc : lin C w = 0 := sum_eq_zero fun j hj => by simp only [zw j hj, Pi.zero_apply,
    neg_zero,ite_self]
  rw [linear,hc,mul_zero,zero_sub,neg_eq_zero] at zc
  exact (mul_eq_zero.mp zc).resolve_left nz
end Reed

import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreSplit
import Conjectures.Erdos.DissociatedSevenOdds.ChooseShape

/-! The only magnitude that can occur with both signs is the second.
All other signs are fixed by one four-point total. -/

namespace SevenOdd.Shape
open Finset

variable {S : ZS} {w h a b c d e k : ℤ}

/-- Choose the scale so that the largest magnitude has positive sign
in the normalized set. -/
private lemma orient {y : ℤ} (ha : 0 < a) (hy : |2*y-w| = 9*a) :
    ∃ k : ℤ, k ≠ 0 ∧ |k| = a ∧ -w+2*y = k*9 := by
  rcases abs_choice (2*y-w) with eq | eq
  · exact ⟨a,ha.ne',abs_of_pos ha,by omega⟩
  · exact ⟨-a,by omega,by rw [abs_neg,abs_of_pos ha],by omega⟩

private lemma factor {n y : ℤ} (hn : 0 ≤ n) (hk : |k| = a)
    (hy : |2*y-w| = n*a) : ∃ i : ℤ, (i=n ∨ i= -n) ∧ -w+2*y = k*i := by
  have eq : |2*y-w| = |k*n| := by rw [abs_mul,abs_of_nonneg hn,hk,mul_comm a n,hy]
  rcases abs_eq_abs.mp eq with he | he
  · exact ⟨n,Or.inl rfl,by omega⟩
  · exact ⟨-n,Or.inr rfl,by rw [mul_neg]; omega⟩

/-- The magnitudes 1,5,7,9 do not have a signed zero. Any representatives
of these four magnitudes must therefore have the same total. -/
private lemma fixed (hb : Bad S w h) (ha : 0 < a)
    (hi : b ∈ S) (hj : c ∈ S) (hl : d ∈ S) (hn : e ∈ S)
    (mi : |2*b-w| = a) (mj : |2*c-w| = 5*a)
    (ml : |2*d-w| = 7*a) (mn : |2*e-w| = 9*a) :
    b+c+d+e = h := by
  have ij : b ≠ c := by rintro rfl; omega
  have il : b ≠ d := by rintro rfl; omega
  have in' : b ≠ e := by rintro rfl; omega
  have jl : c ≠ d := by rintro rfl; omega
  have jn : c ≠ e := by rintro rfl; omega
  have ln : d ≠ e := by rintro rfl; omega
  have nr : ({b,c,d,e} : ZS).card = 4 :=
    card_eq_four.mpr ⟨b,c,d,e,ij,il,in',jl,jn,ln,rfl⟩
  have mm : magnitudes {b,c,d,e} w = {a,5*a,7*a,9*a} := by
    simp only [magnitudes,image_insert,image_singleton,mi,mj,ml,mn]
  have cn : ({a,5*a,7*a,9*a} : ZS).card = 4 :=
    Choose.four_card (by omega) (by omega) (by omega)
  have nf : NoSignedFour {a,5*a,7*a,9*a} := by
    apply noSignedFour_quad (by omega) (by omega) (by omega)
    rw [show 5*a+7*a-9*a = 3*a by omega, abs_of_pos (by omega)]
    omega
  have he := forced_sum hb (Choose.four_subset hi hj hl hn) nr mm cn nf
  rw [sum_insert (by simp [ij,il,in']), sum_insert (by simp [jl,jn]), sum_pair ln] at he
  simp only [id_eq] at he
  omega

/-- Centering x at w/2 and doubling makes all coordinates integral.
The inner and outer templates differ only at the magnitude 3. -/
structure Model (S : ZS) (w : ℤ) where
  scale : ℤ
  nz : scale ≠ 0
  i : ℤ
  j : ℤ
  l : ℤ
  n : ℤ
  hi : i = 1 ∨ i = -1
  hj : j = 3 ∨ j = -3
  hl : l = 5 ∨ l = -5
  hn : n = 7 ∨ n = -7
  inner : affine 0 scale {i,j,l,n,9} ⊆ affine (-w) 2 S
  outer : affine (-w) 2 S ⊆ affine 0 scale {i,3,-3,l,n,9}

private lemma representatives (hs : magnitudes S w = {a,3*a,5*a,7*a,9*a}) :
    ∃ b ∈ S, ∃ z ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S,
      |2*b-w| = a ∧ |2*z-w| = 3*a ∧ |2*c-w| = 5*a ∧
      |2*d-w| = 7*a ∧ |2*e-w| = 9*a := by
  have rep (r : ℤ) (hr : r ∈ ({a,3*a,5*a,7*a,9*a} : ZS)) :
      ∃ x ∈ S, |2*x-w| = r := mem_image.mp (show r ∈ magnitudes S w by rwa [hs])
  obtain ⟨b,hb,mb⟩ := rep a (by simp)
  obtain ⟨z,hz,mz⟩ := rep (3*a) (by simp)
  obtain ⟨c,hc,mc⟩ := rep (5*a) (by simp)
  obtain ⟨d,hd,md⟩ := rep (7*a) (by simp)
  obtain ⟨e,he,me⟩ := rep (9*a) (by simp)
  exact ⟨b,hb,z,hz,c,hc,d,hd,e,he,mb,mz,mc,md,me⟩

theorem model (hb : Bad S w h) (hsize : 5 ≤ (magnitudes S w).card) :
    Nonempty (Model S w) := by
  obtain ⟨a,ha,hm⟩ := progression hb hsize
  obtain ⟨b,bi,z,zj,c,cl,d,dn,e,ee,mb,mz,mc,md,me⟩ := representatives hm
  obtain ⟨k,nz,hk,ek⟩ := orient ha me
  obtain ⟨i,hi,ei⟩ := factor (by decide : (0 : ℤ) ≤ 1) hk
    (show |2*b-w| = 1*a by rw [one_mul,mb])
  obtain ⟨j,hj,ej⟩ := factor (by decide : (0 : ℤ) ≤ 3) hk mz
  obtain ⟨l,hl,el⟩ := factor (by decide : (0 : ℤ) ≤ 5) hk mc
  obtain ⟨n,hn,en⟩ := factor (by decide : (0 : ℤ) ≤ 7) hk md
  refine ⟨⟨k,nz,i,j,l,n,hi,hj,hl,hn,?_,?_⟩⟩
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_affine.mp hy
    rw [zero_add]
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact mem_affine.mpr ⟨b,bi,ei⟩
    · exact mem_affine.mpr ⟨z,zj,ej⟩
    · exact mem_affine.mpr ⟨c,cl,el⟩
    · exact mem_affine.mpr ⟨d,dn,en⟩
    · exact mem_affine.mpr ⟨e,ee,ek⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_affine.mp hy
    have mx : |2*x-w| ∈ magnitudes S w := mem_image_of_mem _ hx
    rw [hm] at mx
    simp only [mem_insert,mem_singleton] at mx
    have hs := fixed hb ha bi cl dn ee mb mc md me
    rcases mx with mx | mx | mx | mx | mx
    · have hx' := fixed hb ha hx cl dn ee mx mc md me
      have r : x = b := by omega
      exact mem_affine.mpr ⟨i,by simp,by rw [r,zero_add,ei]⟩
    · obtain ⟨u,hu,eu⟩ := factor (by decide : (0 : ℤ) ≤ 3) hk mx
      exact mem_affine.mpr ⟨u,by rcases hu with rfl | rfl <;> simp,by rw [zero_add,eu]⟩
    · have hx' := fixed hb ha bi hx dn ee mb mx md me
      have r : x = c := by omega
      exact mem_affine.mpr ⟨l,by simp,by rw [r,zero_add,el]⟩
    · have hx' := fixed hb ha bi cl hx ee mb mc mx me
      have r : x = d := by omega
      exact mem_affine.mpr ⟨n,by simp,by rw [r,zero_add,en]⟩
    · have hx' := fixed hb ha bi cl dn hx mb mc md mx
      have r : x = e := by omega
      exact mem_affine.mpr ⟨9,by simp,by rw [r,zero_add,ek]⟩

namespace Model

variable (m : Model S w)

theorem inner_card : ({m.i,m.j,m.l,m.n,9} : ZS).card = 5 := by
  have aux {i j l n : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 3 ∨ j = -3)
      (hl : l = 5 ∨ l = -5) (hn : n = 7 ∨ n = -7) :
      ({i,j,l,n,9} : ZS).card = 5 := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hl with rfl | rfl <;> rcases hn with rfl | rfl <;> decide
  exact aux m.hi m.hj m.hl m.hn

theorem outer_card : ({m.i,3,-3,m.l,m.n,9} : ZS).card = 6 := by
  have aux {i l n : ℤ} (hi : i = 1 ∨ i = -1)
      (hl : l = 5 ∨ l = -5) (hn : n = 7 ∨ n = -7) :
      ({i,3,-3,l,n,9} : ZS).card = 6 := by
    rcases hi with rfl | rfl <;> rcases hl with rfl | rfl <;> rcases hn with rfl | rfl <;> decide
  exact aux m.hi m.hl m.hn

include m in
theorem card_le : S.card ≤ 6 := by
  have hle := card_le_card m.outer
  rwa [card_affine (by decide : (2 : ℤ) ≠ 0),card_affine m.nz,m.outer_card] at hle

theorem eq_five (hs : S.card = 5) :
    affine (-w) 2 S = affine 0 m.scale {m.i,m.j,m.l,m.n,9} := by
  symm
  apply eq_of_subset_of_card_le m.inner
  rw [card_affine (by decide : (2 : ℤ) ≠ 0),card_affine m.nz,m.inner_card,hs]

theorem eq_six (hs : 6 ≤ S.card) :
    affine (-w) 2 S = affine 0 m.scale {m.i,3,-3,m.l,m.n,9} := by
  apply eq_of_subset_of_card_le m.outer
  rw [card_affine (by decide : (2 : ℤ) ≠ 0),card_affine m.nz,m.outer_card]
  exact hs

end Model
end SevenOdd.Shape

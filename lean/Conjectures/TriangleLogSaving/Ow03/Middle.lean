import Conjectures.TriangleLogSaving.Ow03.MidBase
import Conjectures.TriangleLogSaving.Ow03.Classify
import Conjectures.TriangleLogSaving.Ow03.Cover

namespace OW03
open PairErasure Finset OW02

private theorem restore_order {v : ℕ → ℝ} {i j k e : ℕ} (h : HasMinor v (i,k,j) e) :
    HasMinor v (i,j,k) e := by
  obtain ⟨X,Y,Z,W,x,y,z,w,a,b,c,d,h⟩ := h
  refine ⟨X,Y,Z,W,x,y,z,w,a,b,c,d,?_⟩
  have swap : det4 X Y Z W i j k e = -det4 X Y Z W i k j e := by
    unfold det4 det3 det2
    ring
  change det4 X Y Z W i j k e ≠ 0
  rw [swap]
  exact neg_ne_zero.mpr h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem mid_case
    (signal_sound : ∀ {i j k b c e : ℕ}, b < 42 → c < 42 → i ∈ I → j ∈ I → k ∈ I →
      e ∈ I → (Mid.signal i j k b c).testBit (slot e) = true →
        det4 u p (fastR b) (fastR c) i j k e ≠ 0)
    (all_checked : plans.all Mid.check = true)
    {t : Trio} (ht : t ∈ mid) (ht' : t ∈ OV01.tris) {e : ℕ} (he : e ∈ I)
    (out : e ∉ ({t.1,t.2.1,t.2.2} : Finset ℕ))
    {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (g : good b c d = true) {v : ℕ → ℝ}
    (hb : obs (w b) v = 0) (hc : obs (w c) v = 0) (hd' : obs (w d) v = 0) :
    HasMinor v t e := by
  obtain ⟨i,j,k⟩ := t
  obtain ⟨hi,hj,hk,_⟩ := index_tris.mp ht'
  obtain ⟨r,hplan,hr⟩ := planned ht
  have checked := List.all_eq_true.mp all_checked _ hplan
  have use_pair {x y : ℕ} (hx : x < 42) (hy : y < 42)
      (ox : obs (w x) v = 0) (oy : obs (w y) v = 0) (pair : (x,y) ∈ catalog r)
      {l m : ℕ} (hl : l ∈ I) (hm : m ∈ I) (ei : e ≠ i) (el : e ≠ l) (em : e ≠ m)
      (test : Mid.test i l m r = true) : HasMinor v (i,l,m) e := by
    have h : Mid.combined i l m x y = tags i l m :=
      eq_of_beq (List.all_eq_true.mp test (x,y) pair)
    have bit : (Mid.combined i l m x y).testBit (slot e) = true := by
      rw [h]
      exact tag_on he ei el em
    simp only [Mid.combined,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with a|a
    · exact ⟨u,p,fastR x,fastR y,small_u,small_p,small_fastR hx,small_fastR hy,
        orth_u v,orth_p v,orth_fastR hx ox,orth_fastR hy oy,
        signal_sound hx hy hi hl hm he a⟩
    · split at a
      · exact ⟨u,p,q,fastR x,small_u,small_p,small_q,small_fastR hx,
          orth_u v,orth_p v,orth_q v,orth_fastR hx ox,
          mask4_sound small_u small_p small_q (small_fastR hx) hi hl hm he a⟩
      · simp at a
  have from_test {l m : ℕ} (hl : l ∈ I) (hm : m ∈ I)
      (ei : e ≠ i) (el : e ≠ l) (em : e ≠ m)
      (test : Mid.test i l m r = true) : HasMinor v (i,l,m) e := by
    have c42 := cd.trans hd
    have b42 := bc.trans c42
    rcases purpose bc cd hd g hr with a|a|a
    · exact use_pair b42 c42 hb hc a hl hm ei el em test
    · exact use_pair b42 hd hb hd' a hl hm ei el em test
    · exact use_pair c42 hd hc hd' a hl hm ei el em test
  simp only [mem_insert,mem_singleton,not_or] at out
  dsimp only [Mid.check] at checked
  split at checked
  · exact restore_order (from_test hk hj out.1 out.2.2 out.2.1 checked)
  · exact from_test hj hk out.1 out.2.1 out.2.2 checked

end OW03

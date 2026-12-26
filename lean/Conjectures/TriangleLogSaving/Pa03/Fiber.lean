import Conjectures.TriangleLogSaving.Pa03.Screen181
import Conjectures.TriangleLogSaving.Pa03.Screen182
import Conjectures.TriangleLogSaving.Pa03.Linear
import Conjectures.TriangleLogSaving.Pa03.Graph
import Conjectures.TriangleLogSaving.Ow01

namespace PA3
open Finset
def Pos (x : Signal) := ∀ i ∈ range 171, 0 < x i
def samePoint (x y : Signal) := ∀ i ∈ range 171, x i = y i
def Fiber (e : ℕ) (w x : Signal) :=
  Pos x ∧ ∀ i < 181, i ≠ e → (readAt x i)^2 = (readAt w i)^2

structure Miss (j e : ℕ) (w x y : Signal) : Prop where
  fx : Fiber e w x
  fy : Fiber e w y
  diff : ¬ samePoint x y
  matchSq : ∀ i : ℕ, 181 ≤ i → i < 184 → i ≠ j → (readAt x i)^2 = (readAt y i)^2

def moves (e : ℕ) (w : Signal) (i : ℕ) :=
  i < 181 ∧ i ≠ e ∧ ∃ x y, Fiber e w x ∧ Fiber e w y ∧ readAt x i ≠ readAt y i

variable {j e i l : ℕ} {w x y : Signal}

theorem sum_zero {u v : ℝ} (h : u ^ 2 = v ^ 2) (hne : u ≠ v) : u + v = 0 := by
  exact (mul_eq_zero.mp (show (u-v)*(u+v) = 0 by nlinarith only [h])).resolve_left
    (sub_ne_zero.mpr hne)

theorem common (h : moves e w i) (g : moves e w l) :
    ∃ u v, Fiber e w u ∧ Fiber e w v ∧ readAt u i ≠ readAt v i ∧ readAt u l ≠ readAt v l := by
  obtain ⟨_,_,x,y,hx,hy,hi⟩ := h
  obtain ⟨_,_,p,q,hp,hq,hl⟩ := g
  by_cases hxy : readAt x l = readAt y l
  · obtain ⟨t,ht,ne⟩ : ∃ t, Fiber e w t ∧ readAt x l ≠ readAt t l := by
      by_cases hxp : readAt x l = readAt p l
      · exact ⟨q,hq,fun h => hl (hxp.symm.trans h)⟩
      exact ⟨p,hp,hxp⟩
    by_cases hxt : readAt x i = readAt t i
    · exact ⟨y,t,hy,ht,fun h => hi (hxt.trans h.symm),fun h => ne (hxy.trans h)⟩
    exact ⟨x,t,hx,ht,hxt,ne⟩
  exact ⟨x,y,hx,hy,hi,hxy⟩

theorem linked_of_move (h : moves e w i) (g : moves e w l) : adj i l = true := by
  obtain ⟨x,y,hx,hy,hi,hl⟩ := common h g
  have zero (r : ℕ) (hr : r < 181) (he : r ≠ e) (ne : readAt x r ≠ readAt y r) :
      ouLin (ouRow r) (fun k => x k + y k) = 0 := by
    rw [ouLin_add]
    exact sum_zero ((hx.2 r hr he).trans (hy.2 r hr he).symm) ne
  obtain ⟨a,b,c,_,_,_,hab,cover⟩ := ouCover graph linked (fun k => x k + y k)
    (fun k hk => add_pos (hx.1 k hk) (hy.1 k hk))
  have p := cover i (by have := h.1; omega) (zero i h.1 h.2.1 hi)
  have q := cover l (by have := g.1; omega) (zero l g.1 g.2.1 hl)
  simp only [graph,Bool.and_eq_true] at hab
  have refl (v : ℕ) : adj v v = true := by simp [adj]
  obtain ⟨⟨⟨⟨⟨ab,ac⟩,bc⟩,ba⟩,ca⟩,cb⟩ := hab
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl
  · exact refl _
  · exact ab
  · exact ac
  · exact ba
  · exact refl _
  · exact bc
  · exact ca
  · exact cb
  · exact refl _

theorem span : ∀ a < 171, ouSpan a := by
  intro x hx
  by_cases h : x < 44
  · exact ouInv_sound ouIV0 x (by omega) (by omega)
  by_cases h' : x < 88
  · exact ouInv_sound ouIV44 x (by omega) (by omega)
  by_cases h'' : x < 132
  · exact ouInv_sound ouIV88 x (by omega) (by omega)
  exact ouInv_sound ouIV132 x (by omega) (by omega)

theorem standard {r : ℕ} (hr : r < 4) : ouKT r = true := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact ouKT0
  · exact ouKT1
  · exact ouKT2
  · exact ouKT3

theorem Miss.sq (m : Miss j e w x y) (hi : i < 184) (he : i ≠ e) (hj : i ≠ j) :
    (readAt x i)^2 = (readAt y i)^2 := by
  by_cases h : i < 181
  · exact (m.fx.2 i h he).trans (m.fy.2 i h he).symm
  exact m.matchSq i (by omega) hi hj

set_option maxHeartbeats 3000000 in
theorem first_cases (m : Miss j e w x y) (he : e < 181) (hj : j = 181 ∨ j = 182) :
    ∃ n ∈ triples j, Support j e (delta x y) n.1 := by
  have hj' : valid j := hj.imp_right Or.inl
  have check : allTriples (screen j) = true := by
    rcases hj with rfl|rfl
    · exact screen181
    · exact screen182
  obtain ⟨a,b,c,hab,hbc,hc,hsc,cover⟩ := ouCover (screen j) check (fun k => x k + y k)
    (fun k hk => add_pos (m.fx.1 k hk) (m.fy.1 k hk))
  have ht : ouFF a b c = true := by
    have aux := hsc
    rw [screen, Bool.and_eq_true] at aux
    exact aux.1
  have outside (r : ℕ) (hr : r < 184) (ha : r ≠ a) (hb : r ≠ b) (hc' : r ≠ c)
      (ne : r ≠ e) (nj : r ≠ j) : delta x y r = 0 := by
    change ouLin (ouRow r) x - ouLin (ouRow r) y = 0
    rw [← ouLin_sub]
    apply ouDiff _ _ _ (m.sq hr ne nj)
    intro h
    exact (cover r hr h).elim ha (fun k => k.elim hb hc')
  have old (r : ℕ) (hr : r < 4) :
      ∑ i ∈ range 184, (ouK r i : ℝ) * delta x y i = 0 := by
    simp only [delta,readAt,← ouLin_sub]
    exact ouK_real (fun _ r => standard r) (fun k => x k - y k) r hr
  have impossible (p : ℕ)
      (hz : ∀ r < 184, r ≠ a → r ≠ b → r ≠ c → r ≠ p → delta x y r = 0) : False := by
    have hzero := ouK_sound a b c hab hbc hc ht p (delta x y) hz old
    apply m.diff
    intro u hu
    exact sub_eq_zero.mp (ouDot_full span (fun k => x k - y k)
      (fun r hr => by rw [ouLin_sub]; exact hzero r (by omega)) u hu)
  have ea : e ≠ a ∧ e ≠ b ∧ e ≠ c := by
    by_contra hn
    exact impossible j fun r hr ha hb hd nj => outside r hr ha hb hd (by omega) nj
  have ja : j ≠ a ∧ j ≠ b ∧ j ≠ c := by
    by_contra hn
    exact impossible e fun r hr ha hb hd ne => outside r hr ha hb hd ne (by omega)
  have nz : delta x y e ≠ 0 := by
    intro hh
    apply impossible j
    intro r hr ha hb hd nj
    by_cases eq : r = e
    · exact eq.symm ▸ hh
    exact outside r hr ha hb hd eq nj
  have hs : Support j e (delta x y) (a,b,c) :=
    ⟨hab,hbc,hc,he,hj',ea,ja,nz,outside,orth hj' x y⟩
  obtain ⟨n,hn,hnt⟩ := lookup hj' he ea ja hs.res hsc
  exact ⟨n,hn,hnt.symm ▸ hs⟩

end PA3

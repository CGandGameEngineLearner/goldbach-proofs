import Conjectures.TriangleLogSaving.Oz03.Zp1Bound
import Conjectures.TriangleLogSaving.Oz03.Zp1Last

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- A possible sign change is a clique for the two fixed repairs.
   On the exceptional triples either a face already suffices, or
   positivity fixes the sign of the third repair. In the latter case
   the fourth relation excludes all erasures outside the listed set. -/
namespace OZ03Rows1
open Finset

def Pos (m : ℕ → ℝ) := ∀ x ∈ D, 0 < m x

private theorem strict_sub {m : ℕ → ℝ} (hm : Pos m) {S T : Finset ℕ}
    (st : S ⊆ T) (td : T ⊆ D) (hne : S ≠ T) : ∑ x ∈ S, m x < ∑ x ∈ T, m x := by
  have hs : (T \ S).Nonempty := sdiff_nonempty.mpr fun ts => hne (Subset.antisymm st ts)
  have h : 0 < ∑ x ∈ T \ S, m x := sum_pos (fun x hx => hm x (td (mem_sdiff.mp hx).1)) hs
  rw [← sum_sdiff st]
  exact lt_add_of_pos_left _ h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem small_rows : ∀ i ∈ I, (row i).card ≤ 56 := by decide +kernel

set_option maxRecDepth 8192 in
theorem cross {m : ℕ → ℝ} (hm : Pos m) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (zi : lin m i = 0) (zj : lin m j = 0) : compatible i j := by
  unfold compatible
  by_cases eq : i = j
  · exact Or.inl eq
  right
  have ne : row i ≠ row j := fun h => eq (inj hi hj h)
  rw [lin_eq m hi] at zi
  rw [lin_eq m hj] at zj
  refine ⟨?_,fun s => ?_,fun s => ?_⟩
  · by_contra e
    have ds : Disjoint (row i) (row j) :=
      disjoint_left.mpr fun x h1 h2 => e ⟨x,mem_inter.mpr ⟨h1,h2⟩⟩
    have su := union_subset (row_sub i hi) (row_sub j hj)
    have ns : row i ∪ row j ≠ D := by
      intro e'
      have h := card_union_of_disjoint ds
      rw [e'] at h
      have hd : D.card = 171 := card_range _
      have h1 := small_rows i hi
      have h2 := small_rows j hj
      omega
    have hlt := strict_sub hm su (Subset.refl D) ns
    rw [sum_union ds] at hlt
    linarith
  · linarith [strict_sub hm s (row_sub j hj) ne]
  · linarith [strict_sub hm s (row_sub i hi) ne.symm]

open Cover Gale

private theorem two_rows {m d : ℕ → ℝ} {e i j : ℕ} {f : Frame}
    (he : e ∈ I) (sc : Scene e m d) (h : active e d ⊆ ({i,j} : Finset ℕ))
    (ok : pairOK i j f = true) : ∀ x ∈ I, lin d x = 0 := by
  simp only [pairOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨v,p⟩,a⟩,b⟩ := ok
  have sub : ({i,j} : Finset ℕ) ⊆ f.foot := insert_subset a (singleton_subset_iff.mpr b)
  exact projected he sc (h.trans sub) (valid_sound v) p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem exceptional {m d : ℕ → ℝ} {e j k : ℕ}
    (hk : k ∈ OZ03Ext.pool 1) (he : e < 181) (clean : (OZ03Ext.failMask 1 k).testBit e = false)
    (hm : PairErasure.Pos m) (sc : Scene e m d)
    (newrow : PairErasure.obs (OW02.w k) d ≠ 0 → PairErasure.obs (OW02.w k) m = 0)
    (hj : j ∈ range 32) (sub : active e d ⊆ Cover.front (df j)) :
    ∀ i ∈ I, lin d i = 0 := by
  obtain ⟨ha,hb,hc,ab,ac,bc,eq,pab,pac,pbc⟩ := geometry.2 j hj
  have hs : active e d ⊆ ({aa j,bb j,cc j} : Finset ℕ) := by
    change active e d ⊆ ({aa j,bb j,cc j,(df j).d.1} : Finset ℕ) at sub
    rwa [eq,insert_eq_of_mem (mem_singleton_self _)] at sub
  have hei : e ∈ I := mem_range.mpr (show e < 183 by omega)
  by_cases ca : aa j ∈ active e d
  case neg =>
    refine two_rows hei sc ?_ pbc
    intro i hi
    exact (mem_insert.mp (hs hi)).resolve_left (fun h => ca (h ▸ hi))
  by_cases cb : bb j ∈ active e d
  case neg =>
    refine two_rows hei sc ?_ pac
    intro i hi
    rcases mem_insert.mp (hs hi) with h|h
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun h' => cb (h' ▸ hi)))
  by_cases cd : cc j ∈ active e d
  case neg =>
    refine two_rows hei sc ?_ pab
    intro i hi
    have u := hs hi
    simp only [mem_insert,mem_singleton] at u ⊢
    exact u.imp_right fun h => h.resolve_right (fun h' => cd (h' ▸ hi))
  have bk := mem_range.mp (geometry.1 hk)
  have zz : PairErasure.obs (OW02.w k) d = 0 := by
    by_contra nz
    obtain ⟨i,hi,ne,nc⟩ := avoid k hk j hj
    have inA : i ∈ active e d :=
      (insert_subset ca (insert_subset cb (singleton_subset_iff.mpr cd))) hi
    have ip := active_label inA
    exact OZ03Ext.incompatible hm (row_sub i ip) (OZ03Ext.win_props bk).1
      (small_rows i ip) (OZ03Ext.win_props bk).2 ne nc (sc.bisects inA) (newrow nz)
  have out {i : ℕ} (hi : i ∈ active e d) : i ≠ e := (mem_erase.mp (mem_active.mp hi).1).1
  have killA := kill hk bk he clean ha hb hc ab ac bc (out ca) (out cb) (out cd)
    (extra_test k hk j hj) zz (fun i hi ne nz => hs (mem_active.mpr ⟨mem_erase.mpr ⟨ne,hi⟩,nz⟩))
  exact ((mem_active.mp ca).2 killA).elim

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem upper : ∀ k ∈ OZ03Ext.pool 1, ∀ e < 181, (OZ03Ext.failMask 1 k).testBit e = false →
    OZ03Ext.uniqueOn ((PairErasure.M ∪ OZ03Ext.pack 1 k).erase (PairErasure.row e)) := by
  apply last
  intro k hk e he clean m d hm sc newrow
  have hei : e ∈ I := mem_range.mpr (show e < 183 by omega)
  obtain ⟨j,hj,sub⟩ := Cover.cover_index (active e d) (fun _ h => active_label h)
    (fun _ hi _ hl => cross hm (active_label hi) (active_label hl)
      (sc.bisects hi) (sc.bisects hl))
  by_cases easy : j < 4177
  · exact projected hei sc (sub.trans (front_sub _)) (frame_valid easy) (tested _ easy)
  apply exceptional hk he clean hm sc newrow (j := j-4177) (mem_range.mpr (by omega))
  rw [df, Nat.add_sub_of_le (by omega : 4177 ≤ j)]
  exact sub

end OZ03Rows1

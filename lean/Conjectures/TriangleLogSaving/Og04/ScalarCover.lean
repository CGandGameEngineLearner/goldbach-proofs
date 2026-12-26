import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.FourPlan
import Conjectures.TriangleLogSaving.Og04.RowControl
import Conjectures.TriangleLogSaving.Og04.CertifiedPart01

/- Specialization of JD04, ScalarCover (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide.Scalar
variable {f : ℕ → ℕ} {L K U X : Block} {H : Family} {i j x a v : ℕ} {s : Bool}

lemma mask_sub_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (e : par ∩ L = K) (c : Tagged L H i s U) (steps : List (List ℕ)) :
    bits (mask K i s steps) ⊆ pts \ face pts U (pivot i) := by
  obtain ⟨_,onX,onY⟩ := side_data_tests g su c.mem c.wide (face_eq U (pivot i))
  exact run_sub e onX onY c.pos c.neg steps

end TapeRigidity.JD04.Wide.Scalar
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Wide
variable {f : ℕ → ℕ} {L J R U X A B : Block} {H : Family} {i : ℕ}

private lemma arm_rest_tests (g : TestState f L H)
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (pi : i ∈ pairs) (keep : i ∉ L)
    (sub : B ⊆ par ∩ L) (few : B.card ≤ 1) (live : B.Nonempty → base i ∈ clean L)
    (cov : R ⊆ row i ∪ B.image gap) (z : ∑ x ∈ R, label f x = 0)
    {d : Signal} (gd : Guard L (insert i (below (base i))) d) :
    ∑ x ∈ R, d x = 0 := by
  have old := g.laws _ (g.ret _ (kids_rows (pair_kid pi)) keep)
  rw [tip_sum _ pi] at old
  have eq := gd.children i (mem_insert_self _ _) keep
  by_cases cl : base i ∈ clean L
  · have px : label f (pivot i) = 0 :=
      darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
    have py : label f (tip i) = 0 := by rwa [px,zero_add] at old
    have lab : ∀ x ∈ row i, label f x = 0 := by
      intro x hx
      rw [pair_row pi,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact px
      · exact py
    have vr : R ⊆ row i := by
      let T := R \ (R ∩ row i)
      have ts : T ⊆ B.image gap := by
        intro t ht
        obtain ⟨rt,ot⟩ := mem_sdiff.mp ht
        exact (mem_union.mp (cov rt)).resolve_left fun h => ot (mem_inter.mpr ⟨rt,h⟩)
      have s : ∑ x ∈ T, label f x = 0 := by
        rw [show T = R \ (R ∩ row i) from rfl,sum_sdiff_eq_sub inter_subset_left,
          z,sum_eq_zero (fun _ h => lab _ (mem_inter.mp h).2),sub_zero]
      intro x rx
      by_contra nx
      have xt : x ∈ T := mem_sdiff.mpr ⟨rx,fun h => nx (mem_inter.mp h).2⟩
      have e : T = {x} := by
        apply Eq.symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr xt)
        rw [card_singleton]
        exact (card_le_card ts).trans (card_image_le.trans few)
      obtain ⟨p,hp,h⟩ := mem_image.mp (ts xt)
      have k := mem_inter.mp (sub hp)
      rw [e,sum_singleton,← h] at s
      exact br p (mem_image.mpr ⟨p,k.2,own_par k.1⟩) s
    have dx : d (pivot i) = 0 := zeroAtGap cl gd (subset_insert _ _)
    have dy : d (tip i) = 0 := by rwa [tip_sum _ pi,dx,zero_add] at eq
    apply sum_eq_zero
    intro x hx
    have t := vr hx
    rw [pair_row pi,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · exact dx
    · exact dy
  · have e : B = ∅ := by
      by_contra h
      exact cl (live (nonempty_iff_ne_empty.mpr h))
    have vr : R ⊆ row i := by simpa only [e,image_empty,union_empty] using cov
    have acts : base i ∈ touched L := Classical.byContradiction fun h =>
      cl (mem_sdiff.mpr ⟨baseP pi,h⟩)
    have px : label f (pivot i) ≠ 0 := br _ acts
    have py : label f (tip i) ≠ 0 := fun h => px (by simpa [h] using old)
    by_cases r : R = ∅
    · simp [r]
    have notOne : R.card ≠ 1 := by
      intro n
      obtain ⟨x,rfl⟩ := card_eq_one.mp n
      rw [sum_singleton] at z
      have xr := vr (mem_singleton_self _)
      rw [pair_row pi,mem_insert,mem_singleton] at xr
      rcases xr with rfl|rfl
      · exact px z
      · exact py z
    have rpos := card_pos.mpr (nonempty_iff_ne_empty.mpr r)
    have same : R = row i := eq_of_subset_of_card_le vr (by
      rw [pair_row pi]
      exact (card_insert_le _ _).trans (by rw [card_singleton]; omega))
    rwa [same]

theorem drop_pair_tests (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (u : U ∈ H) (h : X = U ∨ X = pts \ U)
    (pi : i ∈ pairs) (keep : i ∉ L)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (count : (A ∩ kids).card ≤ 8)
    (sub : B ⊆ par ∩ L) (few : B.card ≤ 1) (live : B.Nonempty → base i ∈ clean L)
    (cover : ∀ x ∈ X, x ∈ row i ∨ (∃ p ∈ B, x = gap p) ∨
      ∃ j ∈ A, j ∈ carrierRows L ∧ x ∈ row j ∧ row j ⊆ X) : Controlled L U := by
  let J := A.filter fun j => j ∈ carrierRows L ∧ row j ⊆ X
  let Y := J.biUnion row
  have ja : J ⊆ A := filter_subset _ _
  have jc : J ⊆ carrierRows L := fun _ hj => (mem_filter.mp hj).2.1
  have jd : Set.PairwiseDisjoint (↑J : Set ℕ) row :=
    fun _ hi _ hj ne => dis (ja hi) (ja hj) ne
  have ys : Y ⊆ X := by
    intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).2.2 xj
  have cov : X \ Y ⊆ row i ∪ B.image gap := by
    intro x hx
    obtain ⟨xx,ny⟩ := mem_sdiff.mp hx
    rcases cover x xx with xi|⟨p,bp,e⟩|⟨j,hj,cj,xj,s⟩
    · exact mem_union_left _ xi
    · exact mem_union_right _ (mem_image.mpr ⟨p,bp,e.symm⟩)
    · exact (ny (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,cj,s⟩,xj⟩)).elim
  have us := mem_powerset.mp (g.dom u)
  have zx : ∑ x ∈ X, label f x = 0 := by
    rcases h with rfl|rfl
    · exact g.laws _ u
    · rw [sum_sdiff_eq_sub us,totalLabel_tests g,g.laws _ u,sub_zero]
  have rest : ∑ x ∈ X \ Y, label f x = 0 := by
    rw [sum_sdiff_eq_sub ys,zx,show Y = J.biUnion row from rfl,
      sum_biUnion jd,sum_eq_zero (fun j hj => carrier_label_tests g su j (jc hj)),sub_zero]
  have t := kid_toll A
  have a := toll_arm (pair_kid pi) (baseP pi)
  have e := sizes.2.2 _ (baseP pi)
  refine ⟨(A ∩ kids) ∪ insert i (below (base i)),
    union_subset inter_subset_right (insert_subset (pair_kid pi) (filter_subset _ _)),
    (card_union_le _ _).trans ?_,(toll_union _ _).trans (by omega),?_⟩
  · have := card_insert_le i (below (base i))
    omega
  intro d gd
  have zy : ∑ x ∈ Y, d x = 0 := by
    rw [show Y = J.biUnion row from rfl,sum_biUnion jd]
    apply sum_eq_zero
    intro j hj
    rcases mem_union.mp (jc hj) with k|k
    · exact gd.parents j (mem_sdiff.mp k).1 (mem_sdiff.mp k).2
    · exact gd.children j (mem_union_left _ (mem_inter.mpr ⟨ja hj,wideKids_sub L k⟩))
        (wideKid_kept su k)
  have answer := arm_rest_tests g br pi keep sub few live cov rest (gd.mono subset_union_right)
  rw [sum_sdiff_eq_sub ys,zy,sub_zero] at answer
  rcases h with rfl|rfl
  · exact answer
  · rwa [sum_sdiff_eq_sub us,gd.total,zero_sub,neg_eq_zero] at answer

end TapeRigidity.JD04.Wide
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide.Scalar
variable {f : ℕ → ℕ} {L K F B U X A T : Block} {H : Family}
  {i j x a v p r : ℕ} {s : Bool}

lemma busy_row_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (e : par ∩ L = K) (d : failures L H = F) (u : U ∈ H)
    (wide : ∀ q ∈ par, ¬ U ⊆ row q) (side : X = U ∨ X = pts \ U)
    (n : bits v ⊆ pts \ X) (xg : gap p ∈ X)
    (sup : Matching.Supplies L (broken L \ failures L H) H p)
    (h : busy K F v p) :
    ∃ r ∈ carrierRows L, gap p ∈ row r ∧ row r ⊆ X := by
  obtain ⟨j,hj,ej,W,w,_,_,a,loc,wj⟩ := sup
  have b := (mem_sdiff.mp hj).1
  have pj := broken_pair b
  have eq : pivot (Matching.other j) = gap p := congrArg gap ej
  obtain ⟨pk,eo,_⟩ := Matching.otherData pj
  obtain ⟨pv,t⟩ := h _ pj ej (viable_of su e d hj)
  have hit := (Matching.split pj ej a loc).1
  have gone {y : ℕ} (k : v.testBit y = true) : y ∉ X := by
    intro hy
    have dom := (side_data_tests g su u wide side).1
    exact (mem_sdiff.mp (n (bits_mem.mpr ⟨dom hy,k⟩))).2 hy
  rw [← eq] at hit xg ⊢
  exact blocked_gap_tests g su u wide side pj pk (Matching.otherKept su b) eo.symm
    w loc wj hit xg (gone pv) (gone t)

lemma scalar_cover_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (e : par ∩ L = K) (d : failures L H = F)
    (sup : ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p)
    (mi : Miss L H i) (c : Tagged L H i s U)
    (n : bits v ⊆ pts \ face pts U (pivot i))
    (clear : canStay v corners = 0) (q : gaps K F B (anchor i s) v) :
    let Y := face pts U (pivot i)
    ∀ x ∈ Y, (∃ p ∈ B, x = gap p) ∨
      ∃ r ∈ plain K v, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
  let Y := face pts U (pivot i)
  have side := face_eq U (pivot i)
  obtain ⟨dom,onX,_⟩ := side_data_tests g su c.mem c.wide side
  dsimp only
  intro x hx
  have take (z : ∃ r ∈ carrierRows L, x ∈ row r ∧ row r ⊆ Y) :
      ∃ r ∈ plain K v, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
    obtain ⟨r,hr,xr,m⟩ := z
    exact ⟨r,in_plain e n hr m,hr,xr,m⟩
  rcases onX x hx with ⟨p,hp,rfl⟩|⟨p,r,y,rx,ry⟩|⟨t,m,z,w,_⟩
  · rcases q p (e ▸ hp) with b|b|b|b
    · exact .inl ⟨p,b,rfl⟩
    · exact ((mem_sdiff.mp (n (bits_mem.mpr ⟨dom hx,b⟩))).2 hx).elim
    · obtain ⟨kb,kp⟩ := mi.keep su
      have pos := c.pos
      rw [anchorRow (broken_pair mi.1)] at pos
      exact .inr (take ⟨anchorIndex i s,mem_carrierRows.mpr
        (.inl ⟨anchorPar (broken_pair mi.1) s,anchorKept kb kp s⟩),asRow.mpr b,pos⟩)
    · exact .inr (take (busy_row_tests g su e d c.mem c.wide side n hx (sup p hp) b))
  · exact .inr (take ⟨r,y.carrier,rx,ry⟩)
  · have k := still_there m (seed := v)
      (disjoint_left.mpr fun _ y z => (mem_sdiff.mp (n z)).2 (w y)) z
    rw [clear,(bits_empty 0).mpr (by decide)] at k
    exact (notMem_empty _ k).elim

theorem checked_tests {D : Script} (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (e : par ∩ L = K) (d : failures L H = F)
    (sup : ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p)
    (h : valid K F D) (live : D.free.Nonempty → base D.omitRow ∈ clean L) :
    FreeWide L H := by
  obtain ⟨i,pi,lo,sub,few,clear,gp,dis,cnt⟩ := h
  have mi := mem_failures.mp (d.symm ▸ i : D.arm ∈ failures L H)
  have keep : D.omitRow ∉ L :=
    wideKid_kept su (mem_wideKids.mpr ⟨pair_kid pi,(mem_inter.mp
      (e.symm ▸ lo : owner D.omitRow ∈ par ∩ L)).2⟩)
  obtain ⟨U,c⟩ : ∃ U, Tagged L H D.arm D.dir U := by
    obtain ⟨U,V,u,v,_⟩ := mi.tags_tests g su
    cases hs : D.dir with
    | false => exact ⟨U,u⟩
    | true => exact ⟨V,v⟩
  have n := mask_sub_tests g su e c D.steps
  have cov := scalar_cover_tests g su e d sup mi c n clear gp
  refine ⟨U,c.mem,c.fresh,c.wide,drop_pair_tests g su br c.mem (face_eq U (pivot D.arm))
    pi keep (sep_rows dis) cnt (sub.trans e.symm.subset) few live ?_⟩
  intro x hx
  rcases cov x hx with z|⟨r,a,b,y,w⟩
  · exact .inr (.inl z)
  by_cases eq : r = D.omitRow
  · exact .inl (eq ▸ y)
  · exact .inr (.inr ⟨r,mem_erase.mpr ⟨eq,a⟩,b,y,w⟩)

end TapeRigidity.JD04.Wide.Scalar
end
end

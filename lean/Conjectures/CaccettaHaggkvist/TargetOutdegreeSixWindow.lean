import Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow

/- Based on the verified Apache-2.0 proofs TargetOutdegreeSevenWindow,
   its Layers, and HoangReedOutdegreeFive. Changes for degree six:
   a unified long-layer argument, explicit trimming at length six,
   and compensation estimates at lengths four and five. -/
namespace Shen.DegreeSix
open Finset Shen.Three Shen.Six Shen.High Shen.Mid
open scoped Classical
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}

namespace Tri
lemma edgeBound (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 6)
    (sm : S.card ≤ 18) (hx : x ∈ S) (xy : y ∈ R x) :
    6 + (back S R x).card + (back S R y).card + (R y ∩ R x).card ≤
      18 + (back S R x ∩ back S R y).card ∧
    ((R y ∩ R x).card ≤ 3 →
      6 + (back S R x).card + (back S R y).card + (R y ∩ R x).card <
      18 + (back S R x ∩ back S R y).card) := by
  let B := back S R x ∪ back S R y
  let D := R y ∩ R x
  have hy := h.2.2.1 _ hx xy
  have xs := h.2.2.1 x hx
  have ys := h.2.2.1 y hy
  have ds : D ⊆ S := inter_subset_left.trans ys
  have bs : B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have dy : y ∉ R y := fun a => h.2.2.2 y hy 1 (by decide) (by decide) (edge a)
  have ny : y ∉ B := by
    intro a
    rcases mem_union.mp a with t|t
    · exact h.2.2.2 x hx 2 (by decide) (by decide) ((edge xy).join (edge (mem_filter.mp t).2))
    exact dy (mem_filter.mp t).2
  have db : Disjoint (R y) B := by
    apply disjoint_left.mpr
    intro v vy vb
    rcases mem_union.mp vb with t|t
    · exact h.2.2.2 x hx 3 (by decide) (by decide)
        (((edge xy).join (edge vy)).join (edge (mem_filter.mp t).2))
    exact h.2.2.2 y hy 2 (by decide) (by decide)
      ((edge vy).join (edge (mem_filter.mp t).2))
  have mix : B.card + (back S R x ∩ back S R y).card =
      (back S R x).card + (back S R y).card := card_union_add_card_inter _ _
  have count : ∀ W : Finset V, W ⊆ S → y ∉ W → Disjoint W B →
      (R y ∪ W).card + B.card + 1 ≤ S.card := by
    intro W ws yw wb
    have sub := insert_subset hy (union_subset (union_subset ys ws) bs)
    have t := card_le_card sub
    have no : y ∉ (R y ∪ W) ∪ B := by simp [dy,yw,ny]
    rw [card_insert_of_notMem no,card_union_of_disjoint (disjoint_union_left.mpr ⟨db,wb⟩)] at t
    exact t
  have deg := sp y hy
  by_cases ne : D.Nonempty
  · have dc : D.card ≤ 6 := by
      have su : D ⊆ (R x).erase y :=
        fun u hu => mem_erase.mpr ⟨by rintro rfl;exact dy (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩
      have t := card_le_card su
      rw [card_erase_of_mem xy,sp x hx] at t;omega
    obtain ⟨w,wd,le,dz⟩ := small h ds ne dc
    obtain ⟨yw,xw⟩ := mem_inter.mp wd
    have ws := ds wd
    have wb : Disjoint (R w) B := by
      apply disjoint_left.mpr
      intro v vw vb
      rcases mem_union.mp vb with t|t
      · exact h.2.2.2 x hx 3 (by decide) (by decide)
          (((edge xw).join (edge vw)).join (edge (mem_filter.mp t).2))
      exact h.2.2.2 y hy 3 (by decide) (by decide)
        (((edge yw).join (edge vw)).join (edge (mem_filter.mp t).2))
    have yn : y ∉ R w := fun a => h.2.2.2 y hy 2 (by decide) (by decide) ((edge yw).join (edge a))
    have b := count _ (h.2.2.1 _ ws) yn wb
    have sub : D ∪ R w ⊆ R y ∪ R w := union_subset_union inter_subset_left Subset.rfl
    have l := card_le_card sub
    have g := card_union_add_card_inter D (R w)
    rw [sp w ws,inter_comm D (R w)] at g
    unfold D at *
    omega
  have b := count _ ys dy db
  rw [union_idempotent] at b
  have e : D.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
  unfold D at e
  omega


lemma quadratic (d : ℕ) : 12*d ≤ d*d + 36 := by
  by_cases h : 6 ≤ d
  · have l := Nat.mul_le_mul_right (d-6) h
    have a := Nat.mul_le_mul_left d h
    rw [Nat.mul_sub,Nat.mul_sub] at l;omega
  have l := Nat.mul_le_mul_right (6-d) (show d ≤ 6 by omega)
  have a := Nat.mul_le_mul_left d (show d ≤ 6 by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at l;omega

lemma regular (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 6) :
    6*3 < S.card := by
  by_contra no
  have sm : S.card ≤ 18 := by omega
  have b : ∀ x ∈ S,
      (∑ y ∈ R x, (6 + (back S R x).card + (back S R y).card + (R y ∩ R x).card))
      < ∑ y ∈ R x, (18 + (back S R x ∩ back S R y).card) := by
    intro x hx
    obtain ⟨y,hy,m0,_⟩ := Three.small h (h.2.2.1 x hx) (h.2.1 x hx) (by rw [sp x hx])
    have m : (R y ∩ R x).card ≤ 3 := by omega
    exact sum_lt_sum (fun _ a => (edgeBound h sp sm hx a).1)
      ⟨y,hy,(edgeBound h sp sm hx hy).2 m⟩
  obtain ⟨u,hu⟩ := h.1
  have global := sum_lt_sum (fun a t => (b a t).le) ⟨u,hu,b u hu⟩
  have tt : (∑ x ∈ S, (back S R x).card) = S.card * 6 := by
    have u := interchange h (fun _ _ => 1)
    simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at u
    rw [← u,sum_congr rfl sp,sum_const,Nat.nsmul_eq_mul]
  have fin : (∑ x ∈ S, ∑ y ∈ R x, (back S R y).card) =
      ∑ y ∈ S, (back S R y).card * (back S R y).card := by
    rw [interchange h (fun _ y => (back S R y).card)]
    simp only [sum_const,Nat.nsmul_eq_mul]
  have sq := sum_le_sum (s:=S) (fun x _ => quadratic (back S R x).card)
  rw [← mul_sum,tt,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at sq
  have const : ∀ f : V → ℕ, (∑ x ∈ S, ∑ _ ∈ R x, f x) = 6 * ∑ x ∈ S, f x := by
    intro f
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [sum_const,Nat.nsmul_eq_mul,sp x hx]
  simp only [sum_add_distrib] at global
  rw [triangleSum h,fin,const (fun _ => 6),const (fun _ => 18),const (fun x => (back S R x).card),
      tt,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at global
  omega

lemma six (h : Nice S R 3) (sp : ∀ v ∈ S, 6 ≤ (R v).card) :
    6*3 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 6 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 6 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 3 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg


end Tri
namespace Long
lemma trimFee (h : Nice S R 6) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (us : U ⊆ D) (nu : U.card = j)
    (hc : fee R D U ≤ 5-Y.card) (hy : Y.card ≤ 5) (jc : j ≤ 2) :
    24 < X.card - j + ((D.card-j)*(Y.card-2) + fee R D U - 1) := by
  let A := X \ U
  let B := D \ U
  let T := fun v => R v ∩ A
  have ux := us.trans dx
  have na : A.card = X.card - j := by rw [show A = X \ U from rfl,card_sdiff_of_subset ux,nu]
  have nd : B.card = D.card - j := by rw [show B = D \ U from rfl,card_sdiff_of_subset us,nu]
  have bl := (h.subset sb ne pos).growth
  have an : A.Nonempty := card_pos.mp (by omega)
  have ins : A ⊆ S := sdiff_subset.trans sb
  have ba : B ⊆ A := by
    intro v hv
    exact mem_sdiff.mpr ⟨dx (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have outer : ∀ v ∈ A, v ∉ B → 4 ≤ (T v).card := by
    intro v hv nv
    have vz : v ∉ D := fun vd => nv (mem_sdiff.mpr ⟨vd,(mem_sdiff.mp hv).2⟩)
    have le : R v ⊆ T v ∪ U := by
      intro w hw
      by_cases wu : w ∈ U
      · exact mem_union.mpr (.inr wu)
      exact mem_union.mpr (.inl (mem_inter.mpr
        ⟨hw,mem_sdiff.mpr ⟨old v (mem_sdiff.mp hv).1 vz hw,wu⟩⟩))
    have bd := (card_le_card le).trans (card_union_le _ _)
    have := sp _ (ins hv)
    omega
  have inner : ∀ v ∈ B, 6 ≤ (T v).card + (R v ∩ U).card + Y.card := by
    intro v hv
    have sub : R v ⊆ (T v ∪ (R v ∩ U)) ∪ Y := by
      intro w hw
      rcases mem_union.mp (thin v (mem_sdiff.mp (ba hv)).1 hw) with t|t
      · apply mem_union.mpr
        left
        apply mem_union.mpr
        by_cases wu : w ∈ U
        · exact .inr (mem_inter.mpr ⟨hw,wu⟩)
        exact .inl (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨t,wu⟩⟩)
      · exact mem_union.mpr (.inr t)
    exact (sp _ (ins (ba hv))).trans ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
  have atmost : ∀ v ∈ B, (R v ∩ U).card ≤ fee R D U := by
    intro v hv
    exact single_le_sum (s:=B) (f:= fun w => (R w ∩ U).card) (by intros;omega) hv
  have apos : ∀ v ∈ A, (T v).Nonempty := by
    intro v hv
    apply card_pos.mp
    by_cases vd : v ∈ B
    · have := inner v vd
      have := atmost v vd
      omega
    have := outer v hv vd;omega
  have subN := h.subset ins an apos
  have dc : debt A T 4 ≤ (D.card-j)*(Y.card-2) + fee R D U := by
    have eq : ∑ v ∈ B, (4-(T v).card) = debt A T 4 :=
      sum_subset ba (fun v hv nv => Nat.sub_eq_zero_of_le (outer _ hv nv))
    have le : ∀ v ∈ B, 4-(T v).card ≤ (Y.card-2) + (R v ∩ U).card := by
      intro v hv
      have := inner v hv;omega
    have t := sum_le_sum le
    rw [eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nd] at t
    exact t
  have bound := shen (k:=4) (L:=6) (by decide) (by decide) A T subN
  unfold rank at bound
  omega

lemma expandSix (lo : 6 ≤ L) (high : L ≤ 9) (h : Nice S R L) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ L)
    (small : (ball S R x (i+2)).card ≤ 6*((L+1)/2)) :
    6 ≤ (shell S R x (i+1)).card ∨ 2*6 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*6 := by
    have hn : ¬ 2*6 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩

  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)

  have hy : Y.card ≤ 5 := Nat.le_of_not_gt (fun e => no (.inl e))
  have cap : X.card + Y.card + 1 ≤ 6*((L+1)/2) := by omega
  by_cases a : L ≤ 7
  · have ll := High.trimFull (j:=0) (c:=2) h sp sx dx ne pos thin old
      (empty_subset _) rfl (by simp) (by decide) (by decide) (by omega)
      (shen (by decide) (by omega))
    have cases : (Y.card = 5 ∧ 2 ≤ D.card ∧ D.card ≤ 6) ∨
        (Y.card = 4 ∧ L = 6 ∧ D.card = 7) ∨
        (Y.card = 4 ∧ L = 7 ∧ 2 ≤ D.card ∧ D.card ≤ 7) := by
      have zz : Y.card = 0 ∨ Y.card = 1 ∨ Y.card = 2 ∨ Y.card = 3 ∨ Y.card = 4 ∨ Y.card = 5 := by omega
      rcases zz with t|t|t|t|t|t <;> rw [t] at ll <;> omega
    by_cases hard : Y.card = 4 ∧ L = 6 ∧ D.card = 7
    · obtain ⟨ye,rfl,dd⟩ := hard
      obtain ⟨u,ud,uc⟩ := Six.secondSource h (dx.trans sx) (by omega) (card_pos.mp (by omega))
      have ft := Mid.feeAdd R D ∅ u
      have zz : Mid.fee R D ∅ = 0 := by simp [Mid.fee]
      rw [zz,sdiff_empty,Nat.zero_add] at ft
      change Mid.fee R D {u} ≤ _ at ft
      have l := trimFee (j:=1) h sp sx dx ne pos thin old
        (singleton_subset_iff.mpr ud) (card_singleton _) (by omega) (by omega) (by decide)
      rw [ye,dd] at l
      omega
    obtain ⟨U,us,nu,free⟩ := High.shave (j:=2) h (dx.trans sx) (by omega) (by omega)
    have l := High.trimFull (j:=2) (c:=2) h sp sx dx ne pos thin old
      us nu free (by decide) (by decide) (by omega) (shen (by decide) (by omega))
    rcases show Y.card = 4 ∨ Y.card = 5 by omega with ye|ye <;> rw [ye] at l <;> omega
  have ll := High.trimFull (j:=0) (c:=1) h sp sx dx ne pos thin old
    (empty_subset _) rfl (by simp) (by decide) (by decide) (by omega)
    (shen (by decide) (by omega))
  have only : Y.card = 5 ∧ 1 ≤ D.card ∧ D.card ≤ L := by
    have zz : Y.card = 0 ∨ Y.card = 1 ∨ Y.card = 2 ∨ Y.card = 3 ∨ Y.card = 4 ∨ Y.card = 5 := by omega
    rcases zz with t|t|t|t|t|t <;> rw [t] at ll <;> omega
  obtain ⟨U,us,nu,free⟩ := High.shave (j:=1) h (dx.trans sx) only.2.2 only.2.1
  have l := High.trimFull (j:=1) (c:=1) h sp sx dx ne pos thin old
    us nu free (by decide) (by decide) (by omega) (shen (by decide) (by omega))
  rw [only.1] at l
  omega

lemma layerSix (lo : 6 ≤ L) (high : L ≤ 9) (h : Nice S R L) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ L)
    (small : (ball S R x (i+1)).card ≤ 6*((L+1)/2)) :
    1 + 6*(i+1) + ((shell S R x i).card-6) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 6 (i+1)]
    rcases expandSix lo high h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverSix (lo : 6 ≤ L) (high : L ≤ 9) (h : Nice S R L) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (L+1)/2) :
    1 + 6*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 6*((L+1)/2)
  · have := layerSix lo high h sp hx (by omega) small; omega
  omega

lemma pairsSix (lo : 6 ≤ L) (high : L ≤ 9) (h : Nice S R L) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (du : i+1+(j+1) = L) (qi : i+1 ≤ (L+1)/2) (qj : j+1 ≤ (L+1)/2) :
    6 * L < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverSix lo high h sp hx qi) (coverSix lo high h sp hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma six (lo : 6 ≤ L) (high : L ≤ 9) (h : Nice S R L) (od : ∀ v ∈ S, 6 ≤ (R v).card) :
    6 * L < S.card := by
  exact pairsSix (i:=L/2-1) (j:=L-(L/2)-1) lo high h od (by omega) (by omega) (by omega)


end Long

end Shen.DegreeSix

namespace Shen.DegreeSix
open Finset Shen.Three Shen.Six Shen.High Shen.Mid
open scoped Classical
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}

namespace ShortSix
open Shen.Five (lanes wInc)
open Shen.Four (wInside wD transCard base2 sink)
lemma wTrans (h : Nice S R 4) (a : ∀ v ∈ S, 6 ≤ (R v).card)
    (ys : Y ⊆ S) (yn : Y.Nonempty) (i : ℕ) :
    ((wave R Y i).card + 5 ≤ (wave R Y (i+1)).card ∨ 9 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 4 ≤ (wave R Y (i+1)).card ∨ 13 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 3 ≤ (wave R Y (i+1)).card ∨ 17 ≤ (wave R Y i).card) := by
  have ne : (wave R Y i).Nonempty := by
    induction i with
    | zero => exact yn
    | succ i ih => exact ih.mono (wUp _ _ _)
  have d : ∀ v ∈ wave R Y i, R v ⊆ wave R Y i ∪ (wave R Y (i+1) \ wave R Y i) := by
    intro v hv w hw
    by_cases t : w ∈ wave R Y i
    · exact mem_union.mpr (.inl t)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep v hv hw,t⟩))
  have b := transCard (wInside h ys i) h ne a d
  rw [card_sdiff_of_subset (wUp _ _ _)] at b
  omega

structure Band (S : Finset V) (R : V → Finset V) (H Y : Finset V) : Prop where
  h : Nice S R 4
  sp : ∀ v ∈ S, 6 ≤ (R v).card
  hs : H ⊆ S
  ys : Y ⊆ S
  hc : H.card ≤ 6
  yc : Y.card = 5
  fw : Nice H (fun v => R v ∩ H) 4
  thin : ∀ v ∈ H, R v ⊆ H ∪ Y
  dis : Disjoint H Y

lemma Band.make (h : Nice S R 4) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (hs : H ⊆ S) (ne : H.Nonempty) (hc : H.card ≤ 6)
    (ys : Y ⊆ S) (yc : Y.card = 5)
    (thin : ∀ v ∈ H, R v ⊆ H ∪ Y) (dis : Disjoint H Y) : Band S R H Y := by
  refine ⟨h,sp,hs,ys,hc,yc,h.subset hs ne ?_,thin,dis⟩
  intro v vh
  by_contra no
  have su : R v ⊆ Y := fun u hu => (mem_union.mp (thin v vh hu)).resolve_left
    (fun a => no ⟨u,mem_inter.mpr ⟨hu,a⟩⟩)
  have := sp _ (hs vh)
  have := card_le_card su
  omega

lemma Band.lanesCount (c : Band S R H Y) : 10 ≤ (lanes R H).card + H.card := by
  have a := shen (k:=2) (L:=4) (by decide) (by decide) H _ c.fw
  have t : debt H (fun v => R v ∩ H) 2 = (lanes R H).card := by
    unfold lanes debt
    rw [card_filter]
    apply sum_congr rfl
    intro v vh
    have p : 0 < (R v ∩ H).card := card_pos.mpr (c.fw.2.1 _ vh)
    dsimp
    split <;> omega
  rw [rank,t] at a
  have := c.hc
  omega

lemma Band.cost (c : Band S R H Y) (xh : x ∈ H) :
    6 ≤ (R x ∩ H).card + (R x ∩ Y).card := by
  have sub : R x ⊆ (R x ∩ H) ∪ (R x ∩ Y) := by
    intro v hv
    rcases mem_union.mp (c.thin x xh hv) with l|r
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,l⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,r⟩))
  exact (c.sp _ (c.hs xh)).trans ((card_le_card sub).trans (card_union_le _ _))

lemma Band.laneExit (c : Band S R H Y) (xl : x ∈ lanes R H) : Y ⊆ R x := by
  obtain ⟨xh,a⟩ := mem_filter.mp xl
  have b := c.cost xh
  have := c.yc
  have e : R x ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact inter_eq_right.mp e

lemma Band.few (c : Band S R H Y) :
    (H \ lanes R H).card + 10 ≤ 2*H.card := by
  have lu : lanes R H ⊆ H := filter_subset _ _
  rw [card_sdiff_of_subset lu]
  have := c.lanesCount
  have := card_le_card lu
  omega

lemma Band.nearTwo (hc : H.card ≤ 6) (c : Band S R H Y) (xh : x ∈ H) (yt : y ∈ Y) :
    ∃ d, 0 < d ∧ d ≤ 2 ∧ Walk R d x y := by
  by_cases good : x ∈ lanes R H
  · exact ⟨1,by decide,by decide,edge (c.laneExit good yt)⟩
  have big : 2 ≤ (R x ∩ H).card :=
    Nat.lt_of_not_ge (fun e => good (mem_filter.mpr ⟨xh,e⟩))
  by_contra no
  have sub : insert x (R x ∩ H) ⊆ H \ lanes R H := by
    intro v hv
    rcases mem_insert.mp hv with rfl|r
    · exact mem_sdiff.mpr ⟨xh,good⟩
    exact mem_sdiff.mpr ⟨(mem_inter.mp r).2,fun vl => no
      ⟨2,by decide,by decide,(edge (mem_inter.mp r).1).join (edge (c.laneExit vl yt))⟩⟩
  have nx : x ∉ R x ∩ H := fun t => c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide)
    (edge (mem_inter.mp t).1)
  have t := card_le_card sub
  have lu : lanes R H ⊆ H := filter_subset _ _
  rw [card_sdiff_of_subset lu,card_insert_of_notMem nx] at t
  have := c.lanesCount
  omega

lemma Band.firstDis (c : Band S R H Y) : Disjoint H (wave R Y 1) := by
  apply disjoint_left.mpr
  intro u uh uw
  obtain ⟨v,vy,r,lr,ru⟩ := wNear uw
  obtain ⟨d,dp,dl,dw⟩ := c.nearTwo c.hc uh vy
  exact c.h.2.2.2 _ (c.hs uh) (d+r) (by omega) (by omega) (dw.join ru)

lemma littleBand (h : Nice S R 4) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 5) (sm : (wave R Y 1).card ≤ 10) :
    Band S R Y (wave R Y 1 \ Y) := by
  have ty : Y.card + 5 ≤ (wave R Y 1).card ∨ 9 ≤ Y.card :=
    (wTrans h sp ys (card_pos.mp (by omega)) 0).1
  have sub : Y ⊆ wave R Y 1 := wUp _ _ 0
  apply Band.make h sp ys (card_pos.mp (by omega)) (by omega)
    (sdiff_subset.trans (wInside h ys 1))
    (by rw [card_sdiff_of_subset sub];omega) _ disjoint_sdiff_self_right
  intro v vh u hu
  by_cases a : u ∈ Y
  · exact mem_union.mpr (.inl a)
  exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep (i:=0) (Y:=Y) v vh hu,a⟩))

lemma wTwo (h : Nice S R 4) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 5) : 15 ≤ (wave R Y 2).card := by
  by_cases low : (wave R Y 1).card ≤ 10
  · let Z := wave R Y 1 \ Y
    have p := littleBand h sp ys yc low
    have zc : Z.card = 5 := p.yc
    have zf : Z.card + 5 ≤ (wave R Z 1).card ∨ 9 ≤ Z.card :=
      (wTrans h sp p.ys (card_pos.mp (by omega : 0 < Z.card)) 0).1
    have t : Y ∪ wave R Z 1 ⊆ wave R Y 2 :=
      union_subset ((wUp _ _ 0).trans (wUp _ _ 1)) (wInc R sdiff_subset 1)
    have b := card_le_card t
    rw [card_union_of_disjoint p.firstDis] at b
    unfold Z at zf zc
    omega
  have yn := card_pos.mp (by omega : 0 < Y.card)
  by_contra no
  have t := wTrans h sp ys yn 1
  have u := card_le_card (wUp R Y 1)
  simp only [Nat.reduceAdd] at t u
  omega

lemma Band.growth (c : Band S R H Y) (_xh : x ∈ H) :
    (wave R (R x ∩ Y) 1).card + (ball H (fun v => R v ∩ H) x 2).card ≤
    (ball S R x 2).card := by
  let B := ball H (fun v => R v ∩ H) x 2
  have bs : B ⊆ ball S R x 2 := by
    intro v hv
    obtain ⟨vd,r,lr,w⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨c.hs vd,r,lr,w.map id (fun _ _ t => (mem_inter.mp t).1)⟩
  have wt : wave R (R x ∩ Y) 1 ⊆ ball S R x 2 := by
    intro v hv
    obtain ⟨w,wy,r,lr,wv⟩ := wNear hv
    exact mem_filter.mpr ⟨wInside c.h (inter_subset_right.trans c.ys) _ hv,1+r,by omega,
      (edge (mem_inter.mp wy).1).join wv⟩
  have sm : wave R (R x ∩ Y) 1 ⊆ wave R Y 1 := by
    intro u hu
    rw [wave] at hu
    rcases mem_union.mp hu with a|b
    · exact wUp _ _ 0 (mem_inter.mp a).2
    obtain ⟨w,wh,wu⟩ := mem_biUnion.mp b
    exact wStep (Y:=Y) (i:=0) w (mem_inter.mp wh).2 wu
  have d : Disjoint B (wave R (R x ∩ Y) 1) :=
    c.firstDis.mono (filter_subset _ _) sm
  have u := card_le_card (union_subset bs wt)
  rw [card_union_of_disjoint d] at u
  exact (Nat.add_comm _ _).le.trans u

lemma Band.medium (c : Band S R H Y) (hc : H.card = 6)
    (xh : x ∈ H) : 13 ≤ (ball S R x 2).card := by
  have t := c.growth xh
  let B := ball H (fun v => R v ∩ H) x 2
  have ext : insert x (R x ∩ H) ⊆ B := by
    intro v hv
    rcases mem_insert.mp hv with rfl|e
    · exact ballX _ xh _
    exact mem_filter.mpr ⟨(mem_inter.mp e).2,1,by decide,edge e⟩
  have nx : x ∉ R x ∩ H := fun e => c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide)
    (edge (mem_inter.mp e).1)
  have ex := card_le_card ext
  rw [card_insert_of_notMem nx] at ex
  unfold B at ex
  have lb := volumes c.fw xh (by decide : 2 ≤ 4)
  have b := c.cost xh
  have a : (R x ∩ H).card ≤ 5 := by
    have sub : R x ∩ H ⊆ H.erase x := by
      intro v hv
      have ne : v ≠ x := by
        rintro rfl
        exact c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide) (edge (mem_inter.mp hv).1)
      exact mem_erase.mpr ⟨ne,(mem_inter.mp hv).2⟩
    have := card_le_card sub
    rw [card_erase_of_mem xh,hc] at this;omega
  have yy : R x ∩ Y ⊆ S := inter_subset_right.trans c.ys
  have ne : (R x ∩ Y).Nonempty := card_pos.mp (by omega)
  by_cases small : (R x ∩ Y).card ≤ 4
  · obtain ⟨v,hv,d⟩ := sink c.h yy ne small
    have sub : (R x ∩ Y) ∪ R v ⊆ wave R (R x ∩ Y) 1 :=
      union_subset (wUp _ _ 0) (wStep (i:=0) (Y:=R x ∩ Y) v hv)
    have u := card_le_card sub
    rw [card_union_of_disjoint d] at u
    have := c.sp v (yy hv)
    omega
  have u : (R x ∩ Y).card + 5 ≤ (wave R (R x ∩ Y) 1).card ∨ 9 ≤ (R x ∩ Y).card :=
    (wTrans c.h c.sp yy ne 0).1
  have cap : (R x ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
  have := c.yc
  omega

noncomputable def cheap (S : Finset V) (R : V → Finset V) :=
  S.filter (fun x => (ball S R x 2).card = 12)

def pays (S : Finset V) (R : V → Finset V) (v : V) :=
  13 ≤ (ball S R v 2).card ∧ (back (cheap S R) R v).card ≤ 3

lemma Band.limit (c : Band S R H Y) (hc : H.card = 6) (sm : S.card ≤ 24)
    (vl : x ∈ lanes R H) : pays S R x := by
  refine ⟨c.medium hc (mem_filter.mp vl).1,?_⟩
  let B := back (cheap S R) R x
  have bs : B ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
  have ds : Disjoint B H := by
    apply disjoint_left.mpr
    intro u ub uh
    have := c.medium hc uh
    have bd : (ball S R u 2).card = 12 := (mem_filter.mp (mem_filter.mp ub).1).2
    omega
  have dis : Disjoint (B ∪ H) (wave R Y 2) := by
    apply wD c.h c.ys (union_subset bs c.hs) (by decide)
    intro u hu y hy
    rcases mem_union.mp hu with ub|uh
    · exact ⟨2,by decide,by decide,(edge (mem_filter.mp ub).2).join (edge (c.laneExit vl hy))⟩
    exact c.nearTwo hc.le uh hy
  have b := card_le_card (union_subset (union_subset bs c.hs) (wInside c.h c.ys 2))
  rw [card_union_of_disjoint dis,card_union_of_disjoint ds] at b
  have := wTwo c.h c.sp c.ys c.yc
  change B.card ≤ 3
  omega

lemma supply (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 6)
    (sm : S.card ≤ 24) (x : V) (hx : x ∈ cheap S R) :
    4 ≤ ((R x).filter (pays S R)).card := by
  obtain ⟨hx,bad⟩ := mem_filter.mp hx
  let Y := ball S R x 2 \ insert x (R x)
  have ds := h.2.2.1 x hx
  have dc := sp x hx
  have dn := h.2.1 x hx
  have df : x ∉ R x := fun t => h.2.2.2 x hx 1 (by decide) (by decide) (edge t)
  have sub : insert x (R x) ⊆ ball S R x 2 :=
    insert_subset (ballX _ hx _) fun v hv => mem_filter.mpr ⟨ds hv,1,by decide,edge hv⟩
  have yc : Y.card = 5 := by
    unfold Y
    rw [card_sdiff_of_subset sub,card_insert_of_notMem df,bad,dc]
  have small (v) (hv : v ∈ R x) : R v ⊆ (R v ∩ R x) ∪ Y := by
    intro u hu
    by_cases uv : u ∈ R x
    · exact mem_union_left _ (mem_inter.mpr ⟨hu,uv⟩)
    have ne : u ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 2 (by decide) (by decide) ((edge hv).join (edge hu))
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 _ (ds hv) hu,2,le_rfl,(edge hv).join (edge hu)⟩,
        by simp [ne,uv]⟩)

  have t : Band S R (R x) Y := by
    apply Band.make h (fun v hv => (sp v hv).ge) ds dn dc.le (sdiff_subset.trans (filter_subset _ _)) yc
    · exact fun v hv => (small v hv).trans (union_subset_union inter_subset_right Subset.rfl)
    · exact disjoint_left.mpr fun v hv vy => (mem_sdiff.mp vy).2 (mem_insert_of_mem hv)
  have sub' : lanes R (R x) ⊆ (R x).filter (pays S R) := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,t.limit dc sm hv⟩
  have := t.lanesCount
  have := card_le_card sub'
  omega

lemma regular (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 6) : 6*4 < S.card := by
  by_contra! sm
  let D := cheap S R
  let g := pays S R
  have es : D ⊆ S := filter_subset _ _
  let F := S.filter g
  have eq : (∑ x ∈ D, ((R x).filter g).card) = ∑ y ∈ F, (back D R y).card := by
    have all : ∀ x ∈ D, ((R x).filter g).card = (F.filter fun y => y ∈ R x).card := by
      intro x hx
      have t : (F.filter fun y => y ∈ R x) = (R x).filter g := by
        ext y
        simp only [F,mem_filter]
        exact ⟨fun b => ⟨b.2,b.1.2⟩,fun b => ⟨⟨h.2.2.1 _ (es hx) b.1,b.2⟩,b.1⟩⟩
      rw [t]
    rw [sum_congr (s₂:=D) (g:=fun x => (F.filter fun y => y ∈ R x).card) rfl all]
    simp only [back,card_filter]
    rw [sum_comm]

  have costs : ∀ y ∈ F, (back D R y).card ≤ 3 := fun y hy => (mem_filter.mp hy).2.2
  have le := sum_le_sum (s := D) (supply h sp sm)
  have ge := sum_le_sum costs
  change (∑ _x ∈ D, 4) ≤ ∑ x ∈ D, ((R x).filter g).card at le
  rw [sum_const,Nat.nsmul_eq_mul,eq] at le
  rw [sum_const,Nat.nsmul_eq_mul] at ge
  have low : ∀ v ∈ S, 13 ≤ (ball S R v 2).card + (if (ball S R v 2).card = 12 then 1 else 0) := by
    intro v hv
    have := base2 h (fun u hu => (sp u hu).ge) hv (by decide)
    split <;> omega
  have total := sum_le_sum low
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul] at total
  change S.card*13 ≤ (∑ v ∈ S, (ball S R v 2).card) + D.card*1 at total
  have up := sum_le_sum (s:=S) (fun x hx =>
    (cross h hx (by decide : 2+2 ≤ 4)).trans (by omega : S.card+1 ≤ 25))
  rw [sum_add_distrib,← sums,sum_const,Nat.nsmul_eq_mul] at up
  have df : Disjoint D F := by
    apply disjoint_left.mpr
    intro v vd vf
    have a : (ball S R v 2).card = 12 := (mem_filter.mp vd).2
    have b : 13 ≤ (ball S R v 2).card := (mem_filter.mp vf).2.1
    omega
  have cap := card_le_card (show D ∪ F ⊆ S from union_subset es (filter_subset _ _))
  rw [card_union_of_disjoint df] at cap
  have := card_pos.mpr h.1
  omega

lemma six (h : Nice S R 4) (sp : ∀ v ∈ S, 6 ≤ (R v).card) :
    6*4 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 6 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 6 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 4 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg
end ShortSix
end Shen.DegreeSix

namespace Shen.DegreeSix
open Finset Shen.Three Shen.Six Shen.High Shen.Mid
open scoped Classical
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}

namespace MidSix
open Shen.Five (cyclicLow isolate base base2 wInside wD)
structure Patch (S : Finset V) (R : V → Finset V) (X D Y : Finset V) : Prop where
  h : Nice S R 5
  sp : ∀ v ∈ S, 6 ≤ (R v).card
  sb : X ⊆ S
  dx : D ⊆ X
  ne : X.Nonempty
  thin : ∀ v ∈ X, R v ⊆ X ∪ Y
  old : ∀ v ∈ X, v ∉ D → R v ⊆ X
  hy : Y.card ≤ 5

lemma Patch.inside (p : Patch S R X D Y) (vx : x ∈ X) :
    6 ≤ (R x ∩ X).card + Y.card := by
  have su : R x ⊆ (R x ∩ X) ∪ Y := by
    intro w hw
    rcases mem_union.mp (p.thin x vx hw) with a|b
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hw,a⟩))
    exact mem_union.mpr (.inr b)
  exact (p.sp _ (p.sb vx)).trans ((card_le_card su).trans (card_union_le _ _))

lemma Patch.pos (p : Patch S R X D Y) (v : V) (vx : v ∈ X) :
    (R v ∩ X).Nonempty := by
  have := p.inside vx
  have := p.hy
  exact card_pos.mp (by omega)

lemma ballPatch (h : Nice S R 5) (sp : ∀ v ∈ S, 6 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 5) (hy : (shell S R x (i+1)).card ≤ 5) :
    Patch S R ((ball S R x (i+1)).erase x) (shell S R x i) (shell S R x (i+1)) := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  exact ⟨h,sp,sx,dx,ne,thin,old,hy⟩

lemma ringBarrier (p : Patch S R X D Y) (dc : D.card = 6) (cs : H ⊆ D) (hd : Nice H (back H R) 5)
    (mx : X.card ≤ 12) (xd : x ∈ H) (xy : y ∈ R x) : y ∉ X \ D := by
  intro yH
  let K := X \ D
  have ds := p.dx.trans p.sb
  have hs : K ⊆ S := sdiff_subset.trans p.sb
  have hc : K.card ≤ 6 := by
    rw [show K = X \ D from rfl,card_sdiff_of_subset p.dx];omega
  have reach : ∀ z ∈ K, ∀ r a : ℕ, Near R r y z → a+r+2 ≤ 5 →
      a+1 ≤ (R z ∩ K).card := by
    intro z zh r a ry ip
    let F := ball H (back H R) x a
    have fs : F ⊆ D := (filter_subset _ _).trans cs
    have more : a+1 ≤ F.card := volumes hd xd (by omega)
    have dis : Disjoint (R z ∩ D) F := (isolate p.h (cs.trans ds) xd xy r ry ip).mono_left inter_subset_left
    have count := card_le_card (show (R z ∩ D) ∪ F ⊆ D from union_subset inter_subset_right fs)
    rw [card_union_of_disjoint dis] at count
    obtain ⟨zx,zn⟩ := mem_sdiff.mp zh
    have cash : R z ⊆ (R z ∩ K) ∪ (R z ∩ D) := by
      intro v hv
      by_cases vd : v ∈ D
      · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,vd⟩))
      exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨p.old z zx zn hv,vd⟩⟩))
    have le := (card_le_card cash).trans (card_union_le _ _)
    have := p.sp _ (hs zh)
    omega
  let J := R y ∩ K
  have jh : J ⊆ K := inter_subset_right
  have nj : 4 ≤ J.card := reach y yH 0 3 (Near.self _ _ _) (by decide)
  have ny : y ∉ J := fun t => p.h.2.2.2 y (hs yH) 1 (by decide) (by decide)
    (edge (mem_inter.mp t).1)
  let B := K \ insert y J
  have hdj : B.card = K.card - (J.card+1) := by
    rw [show B = K \ insert y J from rfl,
      card_sdiff_of_subset (insert_subset yH jh),card_insert_of_notMem ny]
  have od : ∀ v ∈ J, 3 ≤ (R v ∩ J).card + B.card := by
    intro v hv
    have d := reach v (jh hv) 1 2 ⟨1,le_rfl,edge (mem_inter.mp hv).1⟩ (by decide)
    have sb : R v ∩ K ⊆ (R v ∩ J) ∪ B := by
      intro u hu
      obtain ⟨ur,uh⟩ := mem_inter.mp hu
      by_cases uj : u ∈ J
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ur,uj⟩))
      have ne : u ≠ y := by
        rintro rfl
        exact p.h.2.2.2 _ (hs uh) 2 (by decide) (by decide)
          ((edge (mem_inter.mp hv).1).join (edge ur))
      exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨uh,by simp [ne,uj]⟩))
    exact d.trans ((card_le_card sb).trans (card_union_le _ _))
  have good := p.h.subset (jh.trans hs) (card_pos.mp (by omega))
     (fun v hv => card_pos.mp (by have := od v hv;omega))
  have lg := good.growth
  have low := shen (k:=2) (L:=5) (by decide) (by decide) J _ good
  have z : debt J (fun v => R v ∩ J) 2 = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (by dsimp;have := od v hv;omega))
  rw [rank,z] at low
  have := card_le_card jh
  omega
lemma wTrans (h : Nice S R 5) (a : ∀ v ∈ S, 6 ≤ (R v).card)
    (ys : Y ⊆ S) (yn : Y.Nonempty) (i : ℕ) :
    ((wave R Y i).card + 5 ≤ (wave R Y (i+1)).card ∨ 11 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 4 ≤ (wave R Y (i+1)).card ∨ 16 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 3 ≤ (wave R Y (i+1)).card ∨ 21 ≤ (wave R Y i).card) := by
  have ne : (wave R Y i).Nonempty := by
    induction i with
    | zero => exact yn
    | succ i ih => exact ih.mono (wUp _ _ _)
  have d : ∀ v ∈ wave R Y i, R v ⊆ wave R Y i ∪ (wave R Y (i+1) \ wave R Y i) := by
    intro v hv w hw
    by_cases t : w ∈ wave R Y i
    · exact mem_union.mpr (.inl t)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep v hv hw,t⟩))
  have b := Five.transCard (wInside h ys i) h ne a d
  rw [card_sdiff_of_subset (wUp _ _ _)] at b
  omega


def HighScore (S : Finset V) (R : V → Finset V) (v : V) : Prop :=
  33 ≤ Five.measure S R v ∧ (back S R v).card ≤ 11

lemma control (p : Patch S R X D Y) (dc : D.card = 6) (mx : X.card ≤ 12)
    (ys : Y ⊆ S) (sm : S.card ≤ 30) :
    Y.card = 5 ∧ 11 ≤ (wave R Y 1).card ∧ (∀ v ∈ D, Y ⊆ R v) ∧ ∀ v ∈ D, HighScore S R v := by
  have ds := p.dx.trans p.sb
  have dn : D.Nonempty := card_pos.mp (by omega)
  have hy := p.hy
  have rev : Nice D (back D R) 5 := by
    apply Five.revNice p.h ds dn
    intro v hv
    by_contra no
    have ns : ∀ w ∈ D, v ∉ R w := fun w hw t => no ⟨w,mem_filter.mpr ⟨hw,t⟩⟩
    have de : (D.erase v).card = 5 := by rw [card_erase_of_mem hv,dc]
    obtain ⟨U,us,uc,fr⟩ := High.shave (j:=2) p.h ((erase_subset v D).trans ds)
      de.le (by omega)
    have vu : v ∉ U := fun t => (mem_erase.mp (us t)).1 rfl
    have ff : ∀ w ∈ D, w ∉ insert v U → Disjoint (R w) (insert v U) := by
      intro w hw hu
      rw [mem_insert,not_or] at hu
      exact disjoint_insert_right.mpr ⟨ns w hw,fr w (mem_erase.mpr ⟨hu.1,hw⟩) hu.2⟩
    have lo := High.trimFull (j:=3) (c:=3) p.h p.sp p.sb p.dx p.ne p.pos p.thin p.old
      (insert_subset hv (us.trans (erase_subset _ _))) (by rw [card_insert_of_notMem vu,uc])
      ff (by decide) (by decide) (by decide) (shen (by decide) (by decide))
    rw [dc] at lo
    omega
  have out (v) (vh : v ∈ D) : R v ⊆ (R v ∩ D) ∪ Y := by
    intro y hy'
    rcases mem_union.mp (p.thin _ (p.dx vh) hy') with a|a
    · have t : y ∈ D := by
        by_contra bad
        exact ringBarrier p dc Subset.rfl rev mx vh hy' (mem_sdiff.mpr ⟨a,bad⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨hy',t⟩)
    exact mem_union_right _ a
  have cost (v) (vh : v ∈ D) : 6 ≤ (R v ∩ D).card + Y.card :=
    (p.sp _ (ds vh)).trans ((card_le_card (out v vh)).trans (card_union_le _ _))
  obtain ⟨u,ud⟩ := (show D.Nonempty from dn)
  have yc : Y.card = 5 := by
    have := cost u ud
    have := cyclicLow p.h ds dc rev ud
    omega
  have fw := p.h.subset ds (card_pos.mp (by omega)) (fun v hv => card_pos.mp (by have := cost v hv;omega))
  have all (v) (vh : v ∈ D) : Y ⊆ R v := by
    have z := cyclicLow p.h ds dc rev vh
    have eq := eq_of_subset_of_card_le (out v vh)
      ((card_union_le _ _).trans (by have := p.sp v (ds vh); omega))
    exact (show Y ⊆ (R v ∩ D) ∪ Y from subset_union_right).trans eq.ge
  have yn : Y.Nonempty := card_pos.mp (by omega)
  have first : 11 ≤ (wave R Y 1).card := by
    obtain ⟨w,wy,dis⟩ : ∃ w ∈ Y, Disjoint Y (R w) := by
      by_contra no
      have g := p.h.subset ys yn (by
        intro w hw
        by_contra nn
        exact no ⟨w,hw,disjoint_left.mpr (fun v a b => nn ⟨v,mem_inter.mpr ⟨b,a⟩⟩)⟩)
      have := g.growth
      omega
    have su : Y ∪ R w ⊆ wave R Y 1 :=
      union_subset (wUp _ _ 0) (fun _ t => wStep (Y:=Y) (i:=0) w wy t)
    have q := card_le_card su
    rw [card_union_of_disjoint dis] at q
    have := p.sp w (ys wy)
    omega
  have second : 15 ≤ (wave R Y 2).card := by
    have inc : (wave R Y 1).card ≤ (wave R Y 2).card := card_le_card (wUp _ _ 1)
    have a := wTrans p.h p.sp ys yn 1
    simp only [Nat.reduceAdd] at a
    omega
  refine ⟨yc,first,all,?_⟩
  intro v vh
  have exp (i : ℕ) (le : i ≤ 2) :
      (wave R Y i).card + (i+2) ≤ (ball S R v (i+1)).card := by
    let B := ball D (fun a => R a ∩ D) v (i+1)
    have lb : (i+1)+1 ≤ B.card := volumes fw vh (by omega)
    have bs : B ⊆ ball S R v (i+1) := by
      intro z hz
      obtain ⟨zd,r,lr,w⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨ds zd,r,lr,w.map id (fun _ _ t => (mem_inter.mp t).1)⟩
    have wt : wave R Y i ⊆ ball S R v (i+1) := by
      intro z hz
      obtain ⟨w,wy,r,lr,wz⟩ := wNear hz
      exact mem_filter.mpr ⟨wInside p.h ys _ hz,1+r,by omega,(edge (all v vh wy)).join wz⟩
    have t := card_le_card (union_subset bs wt)
    have d : Disjoint D (wave R Y i) := wD p.h ys ds (by omega)
      (fun a ha b hb => ⟨1,by decide,by decide,edge (all a ha hb)⟩)
    rw [card_union_of_disjoint (d.mono_left (show B ⊆ D from filter_subset _ _))] at t
    omega
  have e := exp 1 (by decide)
  have f := exp 2 (by decide)
  simp only [Nat.reduceAdd] at e f
  refine ⟨by unfold Five.measure; omega,?_⟩
  have dis : Disjoint (back S R v) (ball S R v 3) := by
    apply disjoint_left.mpr
    intro a ha ab
    obtain ⟨r,lr,w⟩ := (mem_filter.mp ab).2
    exact p.h.2.2.2 _ (ds vh) (r+1) (by omega) (by omega) (w.join (edge (mem_filter.mp ha).2))
  have bd := card_le_card (show back S R v ∪ ball S R v 3 ⊆ S from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at bd
  omega

lemma analysis (h : Nice S R 5) (sp : ∀ v ∈ S, (R v).card = 6)
    (sm : S.card ≤ 30) (hx : x ∈ S) :
    30 ≤ Five.measure S R x ∧
    (Five.measure S R x ≤ 30 → 6 ≤ ((R x).filter (HighScore S R)).card) ∧
    (Five.measure S R x ≤ 31 → ∃ y ∈ S, HighScore S R y) := by
  have od : ∀ v ∈ S, 6 ≤ (R v).card := fun v hv => (sp v hv).ge
  obtain ⟨c0,d0⟩ := headBall h hx (by decide)
  have s0 : (ball S R x 1).card = (shell S R x 0).card + (ball S R x 0).card := numShell S R x 0
  have s1 : (ball S R x 2).card = (shell S R x 1).card + (ball S R x 1).card := numShell S R x 1
  have s2 : (ball S R x 3).card = (shell S R x 2).card + (ball S R x 2).card := numShell S R x 2
  have deg := sp _ hx

  by_cases q : (shell S R x 1).card ≤ 5
  · let D := shell S R x 0
    let Y := shell S R x 1
    have p : Patch S R ((ball S R x 1).erase x) D Y := ballPatch (i:=0) h od hx (by decide) q
    have ce := card_erase_of_mem (ballX R hx 1)
    have dc : D.card = 6 := d0.trans deg
    have e : D = (ball S R x 1).erase x := eq_of_subset_of_card_le p.dx (by omega)
    have ys : Y ⊆ S := shellInside _ _ _ _
    obtain ⟨yc,first,all,wr⟩ := control p dc (by omega) ys sm
    have dis : Disjoint (ball S R x 1) (wave R Y 1) := by
      apply disjoint_left.mpr
      intro v vb vw
      obtain ⟨w,wy,r,lr,wv⟩ := wNear vw
      by_cases vx : v = x
      · subst v
        obtain ⟨i,hi,t⟩ := (mem_filter.mp (mem_sdiff.mp wy).1).2
        have ip : 0 < i := by
          by_contra no
          have eq : i = 0 := by omega
          subst i
          have z := zeroEq t
          subst w
          exact (mem_sdiff.mp wy).2 (ballX R hx _)
        exact h.2.2.2 _ hx (i+r) (by omega) (by omega) (t.join wv)
      have vd : v ∈ D := by rw [e];exact mem_erase.mpr ⟨vx,vb⟩
      exact h.2.2.2 _ (p.sb (p.dx vd)) (1+r) (by omega) (by omega)
        ((edge (all v vd wy)).join wv)
    have sub : ball S R x 1 ∪ wave R Y 1 ⊆ ball S R x 3 := by
      intro v hv
      rcases mem_union.mp hv with a|u
      · exact mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.inc (by decide)⟩
      obtain ⟨w,wy,r,lr,wv⟩ := wNear u
      obtain ⟨i,hi,z⟩ := (mem_filter.mp (mem_sdiff.mp wy).1).2
      exact mem_filter.mpr ⟨wInside h ys _ u,i+r,by omega,z.join wv⟩
    have q := card_le_card sub
    rw [card_union_of_disjoint dis] at q

    obtain ⟨v,vw⟩ := card_pos.mp (show 0 < D.card by omega)
    refine ⟨?_,fun _ => ?_,fun _ => ⟨v,p.sb (p.dx vw),wr _ vw⟩⟩
    · unfold Five.measure
      unfold Y at yc
      omega
    have inc : D ⊆ (R x).filter (HighScore S R) := by
      intro u hu
      refine mem_filter.mpr ⟨?_,wr u hu⟩
      obtain ⟨t,n⟩ := mem_sdiff.mp hu
      obtain ⟨d,dl,w⟩ := (mem_filter.mp t).2
      cases d with
      | zero => rw [← zeroEq w] at n;exact False.elim (n (ballX R hx _))
      | succ d =>
        have eq : d = 0 := by omega
        subst d
        obtain ⟨b,tb,ub⟩ := w.last
        rwa [zeroEq tb]
    exact dc.ge.trans (card_le_card inc)
  by_cases cheap : Five.measure S R x ≤ 31
  · have val := base (i:=1) h od hx (by decide)
    simp only [Nat.reduceAdd] at val
    unfold Five.measure at cheap
    have dc : (shell S R x 1).card = 6 := by omega
    have p : Patch S R ((ball S R x 2).erase x) (shell S R x 1) (shell S R x 2) :=
      ballPatch (i:=1) h od hx (by decide) (by simp only [Nat.reduceAdd];omega)
    have z : ((ball S R x 2).erase x).card = (ball S R x 2).card-1 :=
      card_erase_of_mem (ballX R hx _)

    obtain ⟨yc,_,_,wr⟩ := control p dc (by omega) (shellInside _ _ _ _) sm
    obtain ⟨v,vw⟩ := card_pos.mp (show 0 < (shell S R x 1).card by omega)
    unfold Five.measure
    exact ⟨by omega,by intro;omega,fun _ => ⟨v,p.sb (p.dx vw),wr v vw⟩⟩
  exact ⟨by omega,by intro;omega,fun e => False.elim (cheap e)⟩

lemma regular (h : Nice S R 5) (sp : ∀ v ∈ S, (R v).card = 6) :
    6*5 < S.card := by
  by_contra no
  have sm : S.card ≤ 30 := by omega
  let E := S.filter (fun x => Five.measure S R x ≤ 30)
  let F := S.filter (HighScore S R)
  have es : E ⊆ S := filter_subset _ _
  have eq : (∑ x ∈ E, ((R x).filter (HighScore S R)).card) = ∑ y ∈ F, (back E R y).card := by
    have all : ∀ x ∈ E, ((R x).filter (HighScore S R)).card = (F.filter fun y => y ∈ R x).card := by
      intro x hx
      have t : (F.filter fun y => y ∈ R x) = (R x).filter (HighScore S R) := by
        ext y
        simp only [F,mem_filter]
        exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨h.2.2.1 _ (es hx) a.1,a.2⟩,a.1⟩⟩
      rw [t]
    rw [sum_congr (s₂:=E) (g:=fun x => (F.filter fun y => y ∈ R x).card) rfl all]
    simp only [back,card_filter];rw [sum_comm]
  have costs : ∀ y ∈ F, (back E R y).card ≤ 11 := by
    intro y hy
    have sub : back E R y ⊆ back S R y := by
      intro x hx
      exact mem_filter.mpr ⟨es (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact (card_le_card sub).trans (mem_filter.mp hy).2.2
  have le := sum_le_sum (s:=E) (fun v hv =>
    (analysis h sp sm (es hv)).2.1 (mem_filter.mp hv).2)
  have ge := sum_le_sum costs
  rw [sum_const,Nat.nsmul_eq_mul,eq] at le
  rw [sum_const,Nat.nsmul_eq_mul] at ge
  have up := sum_le_sum (s:=S) (fun x hx => cross h hx (by decide : 2+3 ≤ 5))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sums,← sum_add_distrib] at up
  change (∑ x ∈ S, Five.measure S R x) ≤ S.card*(S.card + 1) at up
  have lim := Nat.mul_le_mul_left S.card (by omega : S.card+1 ≤ 31)
  have fp : 0 < F.card := by
    by_contra nf
    have u : ∀ x ∈ S, 32 ≤ Five.measure S R x := by
      intro x hx
      by_contra l
      obtain ⟨v,vs,vr⟩ := (analysis h sp sm hx).2.2 (by omega)
      exact nf (card_pos.mpr ⟨v,mem_filter.mpr ⟨vs,vr⟩⟩)
    have lu := sum_le_sum u
    rw [sum_const,Nat.nsmul_eq_mul] at lu
    have := card_pos.mpr h.1;omega
  have cv : ∀ x ∈ S,
      31 + (if HighScore S R x then 2 else 0) ≤
      Five.measure S R x + (if Five.measure S R x ≤ 30 then 1 else 0) := by
    intro x hx
    have low := (analysis h sp sm hx).1
    by_cases hi : HighScore S R x
    · have := hi.1;split <;> omega
    rw [ite_eq_right hi]
    split <;> omega
  have lo := sum_le_sum cv
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at lo
  change S.card*31 + F.card*2 ≤ (∑ x ∈ S, Five.measure S R x) + E.card*1 at lo
  omega

lemma six (h : Nice S R 5) (sp : ∀ v ∈ S, 6 ≤ (R v).card) :
    6*5 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 6 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 6 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 5 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg
end MidSix
end Shen.DegreeSix

open Shen Shen.DegreeSix Finset


theorem Conjectures.CaccettaHaggkvist.TargetOutdegreeSixWindow : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r =>
      ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    ∀ A, Prem A 6 → 18 ≤ Fintype.card V → Fintype.card V ≤ 54 → Target A 6) := by
  classical
  intro V inst ne
  dsimp only
  rintro A ⟨_,nl,od⟩ hn hu
  let R := fun v => univ.filter (A v)
  let L := (Fintype.card V+6-1)/6
  have upper : (univ : Finset V).card ≤ 6*L := by rw [card_univ]; dsimp [L]; omega
  have sp : ∀ v ∈ (univ : Finset V), 6 ≤ (R v).card := fun v _ => od v
  have b : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
    by_contra no
    have good : Nice univ R L := by
      refine ⟨univ_nonempty,fun x _ => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) (od x)),
        fun _ _ => subset_univ _,?_⟩
      intro x _ d hd dl w
      exact no ⟨d,hd,dl,x,w⟩
    apply Nat.not_lt_of_ge upper
    rcases show L = 3 ∨ L = 4 ∨ L = 5 ∨ (6 ≤ L ∧ L ≤ 9) by dsimp [L]; omega with e|e|e|e
    · rw [e] at good ⊢
      exact Tri.six good sp
    · rw [e] at good ⊢
      exact ShortSix.six good sp
    · rw [e] at good ⊢
      exact MidSix.six good sp
    · exact Long.six e.1 e.2 good sp
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R b (fun x hx => nl x (mem_filter.mp hx).2)
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩

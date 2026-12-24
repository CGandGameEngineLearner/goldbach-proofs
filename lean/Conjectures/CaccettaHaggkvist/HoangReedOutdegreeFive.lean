import Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow
/- Outdegree five. Adapted from the verified Apache-2.0 modules
   TargetOutdegreeSevenWindow and its Layers (Shen's layer method).
   Changes: degree-five triangle estimate, modified deletion budgets at
   lengths five and seven, and a separate charge for deficient two-balls. -/
namespace Shen.DegreeFive
open Finset Shen.Three Shen.Six Shen.High Shen.Mid
open scoped Classical
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}

namespace Tri
lemma edgeBound (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 5)
    (sm : S.card ≤ 15) (hx : x ∈ S) (xy : y ∈ R x) :
    5 + (back S R x).card + (back S R y).card + (R y ∩ R x).card ≤
      15 + (back S R x ∩ back S R y).card ∧
    ((R y ∩ R x).card ≤ 3 →
      5 + (back S R x).card + (back S R y).card + (R y ∩ R x).card <
      15 + (back S R x ∩ back S R y).card) := by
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


lemma quadratic (d : ℕ) : 10*d ≤ d*d + 25 := by
  by_cases h : 5 ≤ d
  · have l := Nat.mul_le_mul_right (d-5) h
    have a := Nat.mul_le_mul_left d h
    rw [Nat.mul_sub,Nat.mul_sub] at l;omega
  have l := Nat.mul_le_mul_right (5-d) (show d ≤ 5 by omega)
  have a := Nat.mul_le_mul_left d (show d ≤ 5 by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at l;omega

lemma regular (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 5) :
    5*3 < S.card := by
  by_contra no
  have sm : S.card ≤ 15 := by omega
  have b : ∀ x ∈ S,
      (∑ y ∈ R x, (5 + (back S R x).card + (back S R y).card + (R y ∩ R x).card))
      < ∑ y ∈ R x, (15 + (back S R x ∩ back S R y).card) := by
    intro x hx
    obtain ⟨y,hy,m0,_⟩ := Three.small h (h.2.2.1 x hx) (h.2.1 x hx) (by rw [sp x hx]; decide)
    have m : (R y ∩ R x).card ≤ 3 := by omega
    exact sum_lt_sum (fun _ a => (edgeBound h sp sm hx a).1)
      ⟨y,hy,(edgeBound h sp sm hx hy).2 m⟩
  obtain ⟨u,hu⟩ := h.1
  have global := sum_lt_sum (fun a t => (b a t).le) ⟨u,hu,b u hu⟩
  have tt : (∑ x ∈ S, (back S R x).card) = S.card * 5 := by
    have u := interchange h (fun _ _ => 1)
    simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at u
    rw [← u,sum_congr rfl sp,sum_const,Nat.nsmul_eq_mul]
  have fin : (∑ x ∈ S, ∑ y ∈ R x, (back S R y).card) =
      ∑ y ∈ S, (back S R y).card * (back S R y).card := by
    rw [interchange h (fun _ y => (back S R y).card)]
    simp only [sum_const,Nat.nsmul_eq_mul]
  have sq := sum_le_sum (s:=S) (fun x _ => quadratic (back S R x).card)
  rw [← mul_sum,tt,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at sq
  have const : ∀ f : V → ℕ, (∑ x ∈ S, ∑ _ ∈ R x, f x) = 5 * ∑ x ∈ S, f x := by
    intro f
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [sum_const,Nat.nsmul_eq_mul,sp x hx]
  simp only [sum_add_distrib] at global
  rw [triangleSum h,fin,const (fun _ => 5),const (fun _ => 15),const (fun x => (back S R x).card),
      tt,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at global
  omega

lemma five (h : Nice S R 3) (sp : ∀ v ∈ S, 5 ≤ (R v).card) :
    5*3 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 5 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 5 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 3 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg


end Tri
namespace Long
lemma expFive (h : Nice S R 7) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 7)
    (small : (ball S R x (i+2)).card ≤ 5*((7+1)/2)) :
    5 ≤ (shell S R x (i+1)).card ∨ 2*5 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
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
  have bd : D.card + Y.card + 1 ≤ 2*5 := by
    have hn : ¬ 2*5 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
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
  have hy : Y.card ≤ 4 := Nat.le_of_not_gt (fun e => no (.inl e))
  by_cases heq : Y.card = 4
  · have dn : D.Nonempty := by
      by_contra he
      have zz := not_nonempty_iff_eq_empty.mp he
      have ll := Shen.High.trimFull (j:=0) (c:=1) h sp sx dx ne pos thin old
        (empty_subset _) rfl (by simp) (by decide) (by decide) (by decide)
        (shen (by decide) (by decide))
      rw [zz,card_empty] at ll
      omega
    obtain ⟨U,us,nu,free⟩ := High.shave (j:=1) h (dx.trans sx) (by omega) (card_pos.mpr dn)
    have ll := High.trimFull (j:=1) (c:=1) h sp sx dx ne pos thin old
      us nu free (by decide) (by decide) (by decide) (shen (by decide) (by decide))
    rw [heq] at ll
    omega
  have ll := High.trimFull (j:=0) (c:=1) h sp sx dx ne pos thin old
    (empty_subset _) rfl (by simp) (by decide) (by decide) (by decide)
    (shen (by decide) (by decide))
  have hy' : Y.card = 0 ∨ Y.card = 1 ∨ Y.card = 2 ∨ Y.card = 3 := by omega
  rcases hy' with t|t|t|t <;> rw [t] at ll <;> omega

lemma layerFive (h : Nice S R 7) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ 7)
    (small : (ball S R x (i+1)).card ≤ 5*((7+1)/2)) :
    1 + 5*(i+1) + ((shell S R x i).card-5) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 5 (i+1)]
    rcases expFive h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFive (h : Nice S R 7) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (7+1)/2) :
    1 + 5*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 5*((7+1)/2)
  · have := layerFive h sp hx (by omega) small; omega
  omega

lemma pairsFive (h : Nice S R 7) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (du : i+1+(j+1) = 7) (qi : i+1 ≤ (7+1)/2) (qj : j+1 ≤ (7+1)/2) :
    5 * 7 < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverFive h sp hx qi) (coverFive h sp hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma five (h : Nice S R 7) (od : ∀ v ∈ S, 5 ≤ (R v).card) :
    5 * 7 < S.card := by
  exact pairsFive (i:=7/2-1) (j:=7-(7/2)-1) h od (by omega) (by omega) (by omega)


end Long
namespace Middle
lemma trimFee (h : Nice S R 5) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (us : U ⊆ D) (nu : U.card = j)
    (hc : fee R D U ≤ 4-Y.card) (hy : Y.card ≤ 4) (jc : j ≤ 2) :
    15 < X.card - j + ((D.card-j)*(Y.card-2) + fee R D U - 1) := by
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
  have outer : ∀ v ∈ A, v ∉ B → 3 ≤ (T v).card := by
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
  have inner : ∀ v ∈ B, 5 ≤ (T v).card + (R v ∩ U).card + Y.card := by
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
  have dc : debt A T 3 ≤ (D.card-j)*(Y.card-2) + fee R D U := by
    have eq : ∑ v ∈ B, (3-(T v).card) = debt A T 3 :=
      sum_subset ba (fun v hv nv => Nat.sub_eq_zero_of_le (outer _ hv nv))
    have le : ∀ v ∈ B, 3-(T v).card ≤ (Y.card-2) + (R v ∩ U).card := by
      intro v hv
      have := inner v hv;omega
    have t := sum_le_sum le
    rw [eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nd] at t
    exact t
  have bound := shen (k:=3) (L:=5) (by decide) (by decide) A T subN
  unfold rank at bound
  omega

lemma expFive (h : Nice S R 5) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 5)
    (small : (ball S R x (i+2)).card ≤ 5*((5+1)/2)) :
    5 ≤ (shell S R x (i+1)).card ∨ 2*5 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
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
  have bd : D.card + Y.card + 1 ≤ 2*5 := by
    have hn : ¬ 2*5 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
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
  have hy : Y.card ≤ 4 := Nat.le_of_not_gt (fun e => no (.inl e))
  have ll := High.trimFull (j:=0) (c:=2) h sp sx dx ne pos thin old
    (empty_subset _) rfl (by simp) (by decide) (by decide) (by decide)
    (shen (by decide) (by decide))
  have yd : (Y.card = 4 ∧ D.card ≤ 5 ∧ 2 ≤ D.card) ∨ (Y.card = 3 ∧ D.card = 6) := by
    have zz : Y.card = 0 ∨ Y.card = 1 ∨ Y.card = 2 ∨ Y.card = 3 ∨ Y.card = 4 := by omega
    rcases zz with t|t|t|t|t <;> rw [t] at ll <;> omega
  rcases yd with ⟨ye,dd,dn⟩|⟨ye,dd⟩
  · obtain ⟨U,us,nu,free⟩ := High.shave (j:=2) h (dx.trans sx) dd dn
    have l := High.trimFull (j:=2) (c:=2) h sp sx dx ne pos thin old
      us nu free (by decide) (by decide) (by decide) (shen (by decide) (by decide))
    rw [ye] at l
    omega
  · obtain ⟨u,ud,uc⟩ := Five.secondSource h (dx.trans sx) (by omega) (card_pos.mp (by omega))
    have ft := Mid.feeAdd R D ∅ u
    have z : Mid.fee R D ∅ = 0 := by simp [Mid.fee]
    rw [z,sdiff_empty,Nat.zero_add] at ft
    change Mid.fee R D {u} ≤ _ at ft
    have l := trimFee (j:=1) h sp sx dx ne pos thin old
      (singleton_subset_iff.mpr ud) (card_singleton _) (by omega) (by omega) (by decide)
    rw [ye,dd] at l
    omega

lemma layerFive (h : Nice S R 5) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ 5)
    (small : (ball S R x (i+1)).card ≤ 5*((5+1)/2)) :
    1 + 5*(i+1) + ((shell S R x i).card-5) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 5 (i+1)]
    rcases expFive h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFive (h : Nice S R 5) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (5+1)/2) :
    1 + 5*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 5*((5+1)/2)
  · have := layerFive h sp hx (by omega) small; omega
  omega

lemma pairsFive (h : Nice S R 5) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (du : i+1+(j+1) = 5) (qi : i+1 ≤ (5+1)/2) (qj : j+1 ≤ (5+1)/2) :
    5 * 5 < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverFive h sp hx qi) (coverFive h sp hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma five (h : Nice S R 5) (od : ∀ v ∈ S, 5 ≤ (R v).card) :
    5 * 5 < S.card := by
  exact pairsFive (i:=5/2-1) (j:=5-(5/2)-1) h od (by omega) (by omega) (by omega)


end Middle

namespace Short
/- A vertex with a two-ball of size ten has a cyclic neighborhood of
   order five. All five successors see the same four vertices outside the cycle. -/
lemma patch (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 5)
    (hx : x ∈ S) (bad : (ball S R x 2).card = 10) :
    ∃ Y : Finset V, Y ⊆ S ∧ Y.card = 4 ∧ Disjoint (R x) Y ∧
      (∀ v ∈ R x, Y ⊆ R v) ∧ Nice (R x) (fun v => R v ∩ R x) 4 := by
  let Y := ball S R x 2 \ insert x (R x)
  have ds := h.2.2.1 x hx
  have dc := sp x hx
  have dn := h.2.1 x hx
  have df : x ∉ R x := fun t => h.2.2.2 x hx 1 (by decide) (by decide) (edge t)
  have sub : insert x (R x) ⊆ ball S R x 2 :=
    insert_subset (ballX _ hx _) fun v hv => mem_filter.mpr ⟨ds hv,1,by decide,edge hv⟩
  have yc : Y.card = 4 := by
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
  have pos : ∀ v ∈ R x, (R v ∩ R x).Nonempty := by
    intro v hv
    have t := (card_le_card (small v hv)).trans (card_union_le _ _)
    rw [sp v (ds hv),yc] at t
    exact card_pos.mp (by omega)
  have nh := h.subset ds dn pos
  have inc : ∀ v ∈ R x, (back (R x) R v).Nonempty := by
    intro v hv
    by_contra m
    have ec := card_erase_of_mem hv
    have e := h.subset ((erase_subset v (R x)).trans ds)
      (card_pos.mp (by omega)) (by
        intro u hu
        obtain ⟨z,hz⟩ := pos u (mem_erase.mp hu).2
        obtain ⟨uz,zx⟩ := mem_inter.mp hz
        have nv : z ≠ v := by
          rintro rfl
          exact m ⟨u,mem_filter.mpr ⟨(mem_erase.mp hu).2,uz⟩⟩
        exact ⟨z,mem_inter.mpr ⟨uz,mem_erase.mpr ⟨nv,zx⟩⟩⟩)
    have := e.growth
    omega
  have rev := Six.revNice h ds dn inc
  refine ⟨Y,sdiff_subset.trans (filter_subset _ _),yc,?_,?_,nh⟩
  · exact disjoint_left.mpr fun v hv vy => (mem_sdiff.mp vy).2 (mem_insert_of_mem hv)
  intro v hv
  let B := ball (R x) (back (R x) R) v 3
  have bc : 4 ≤ B.card := Six.volumes rev hv (by decide : 3 ≤ 4)
  have dis : Disjoint (R v ∩ R x) B := by
    apply disjoint_left.mpr
    intro u hu ub
    obtain ⟨l,hl,w⟩ := Six.revNear (mem_filter.mp ub).2
    exact h.2.2.2 v (ds hv) (1+l) (by omega) (by omega) ((edge (mem_inter.mp hu).1).join w)
  have c := card_le_card (show (R v ∩ R x) ∪ B ⊆ R x from
    union_subset inter_subset_right (filter_subset _ _))
  rw [card_union_of_disjoint dis] at c
  have eq := eq_of_subset_of_card_le (small v hv)
    ((card_union_le _ _).trans (by rw [sp v (ds hv)]; omega))
  exact (show Y ⊆ (R v ∩ R x) ∪ Y from subset_union_right).trans eq.ge


lemma reward (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 5)
    (hx : x ∈ S) (bad : (ball S R x 2).card = 10) :
    ∀ v ∈ R x, 12 ≤ (ball S R v 2).card := by
  obtain ⟨Y,ys,yc,dis,reach,nh⟩ := patch h sp hx bad
  obtain ⟨w,wy,wsink⟩ : ∃ w ∈ Y, Disjoint (R w) Y := by
    by_contra no
    have g := h.subset ys (card_pos.mp (by omega)) (by
      intro w hw
      by_contra nn
      exact no ⟨w,hw,disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp nn)⟩)
    have := g.growth
    omega
  intro v hv
  let B := ball (R x) (fun i => R i ∩ R x) v 2
  have bc : 3 ≤ B.card := Six.volumes nh hv (by decide : 2 ≤ 4)
  have bs : B ⊆ R x := filter_subset _ _
  have yv := reach v hv
  have wv := yv wy
  have d : Disjoint B (Y ∪ R w) := by
    apply disjoint_union_right.mpr
    refine ⟨dis.mono_left bs,disjoint_left.mpr ?_⟩
    intro a ha hw
    exact h.2.2.2 w (ys wy) 2 (by decide) (by decide)
      ((edge hw).join (edge (reach a (bs ha) wy)))
  have sub : B ∪ (Y ∪ R w) ⊆ ball S R v 2 := by
    intro u hu
    rcases mem_union.mp hu with t|t
    · obtain ⟨l,hl,walk⟩ := (mem_filter.mp t).2
      exact mem_filter.mpr ⟨h.2.2.1 _ hx (bs t),l,hl,walk.map id (fun _ _ hm => (mem_inter.mp hm).1)⟩
    rcases mem_union.mp t with a|a
    · exact mem_filter.mpr ⟨ys a,1,by decide,edge (yv a)⟩
    exact mem_filter.mpr ⟨h.2.2.1 _ (ys wy) a,2,le_rfl,(edge wv).join (edge a)⟩
  have t := card_le_card sub
  rw [card_union_of_disjoint d,card_union_of_disjoint wsink.symm,sp w (ys wy),yc] at t
  omega

noncomputable def needy (S : Finset V) (R : V → Finset V) (v : V) :=
  (back S R v).filter fun x => (ball S R x 2).card = 10

lemma capacity (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 5)
    (sm : S.card ≤ 20) (v : V) (hv : (needy S R v).Nonempty) :
    (needy S R v).card ≤ 5 ∧ 12 ≤ (ball S R v 2).card := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨xb,bad⟩ := mem_filter.mp hx
  obtain ⟨xs,vx⟩ := mem_filter.mp xb
  obtain ⟨Y,ys,yc,_,reach,_⟩ := patch h sp xs bad
  have hi := reward h sp xs bad
  refine ⟨?_,hi v vx⟩
  obtain ⟨w,wy⟩ := card_pos.mp (show 0 < Y.card by omega)
  let B := ball S R w 2
  have bc : 10 ≤ B.card :=
    Four.base2 h (k:=5) (fun u hu => (sp u hu).ge) (ys wy) (by decide)
  have d : Disjoint (R x) B := by
    apply disjoint_left.mpr
    intro t tx tb
    obtain ⟨l,hl,p⟩ := (mem_filter.mp tb).2
    exact h.2.2.2 w (ys wy) (l+1) (by omega) (by omega) (p.join (edge (reach t tx wy)))
  have ds : Disjoint (needy S R v) (R x ∪ B) := by
    apply disjoint_left.mpr
    intro t tn tt
    obtain ⟨a,b⟩ := mem_filter.mp tn
    rcases mem_union.mp tt with tx|tb
    · have := hi t tx
      omega
    obtain ⟨l,hl,p⟩ := (mem_filter.mp tb).2
    exact h.2.2.2 w (ys wy) (l+2) (by omega) (by omega)
      ((p.join (edge (mem_filter.mp a).2)).join (edge (reach v vx wy)))
  have t := card_le_card (show needy S R v ∪ (R x ∪ B) ⊆ S from
    union_subset ((filter_subset _ _).trans (filter_subset _ _))
      (union_subset (h.2.2.1 _ xs) (filter_subset _ _)))
  rw [card_union_of_disjoint ds,card_union_of_disjoint d,sp _ xs] at t
  omega


lemma regular (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 5) : 5*4 < S.card := by
  by_contra! sm
  let f (x : V) := if (ball S R x 2).card = 10 then 1 else (0:ℕ)
  have h3 : Nice S R 3 := ⟨h.1,h.2.1,h.2.2.1,
    fun a ha l p dl w => h.2.2.2 a ha l p (by omega) w⟩
  have eq : ∑ v ∈ S, (needy S R v).card = ∑ x ∈ S, 5 * f x := by
    have he := Three.interchange h3 (fun x _ => f x)
    simp only [sum_const,Nat.nsmul_eq_mul] at he
    rw [← sum_congr (s₁:=S) (s₂:=S) (f:=fun x => (R x).card * f x)
      (g:=fun x => 5 * f x) rfl (fun x hx => by rw [sp x hx]),he]
    simp only [needy,card_filter,f]
  have per (v) (hv : v ∈ S) :
      55 + (needy S R v).card ≤ 5 * (ball S R v 2).card + 5 * f v := by
    by_cases hn : (needy S R v).Nonempty
    · obtain ⟨c,g⟩ := capacity h sp sm v hn
      omega
    have e := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have a := Four.base2 h (k:=5) (fun u hu => (sp u hu).ge) hv (by decide)
    unfold f
    split <;> omega
  have total := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,eq,sum_const,Nat.nsmul_eq_mul,← mul_sum,← mul_sum] at total
  have up := sum_le_sum (s:=S) (fun v hv =>
    (cross (p:=2) (q:=2) h hv (by decide)).trans (show S.card + 1 ≤ 21 by omega))
  rw [sum_add_distrib,← sums,sum_const,Nat.nsmul_eq_mul] at up
  have := card_pos.mpr h.1
  omega

lemma five (h : Nice S R 4) (sp : ∀ v ∈ S, 5 ≤ (R v).card) :
    5*4 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 5 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 5 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 4 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg


end Short
end Shen.DegreeFive

open Shen Shen.DegreeFive Finset



theorem Conjectures.CaccettaHaggkvist.HoangReedOutdegreeFive : (by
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
    ∀ A, Prem A 5 → Target A 5) := by
  classical
  intro V inst ne
  dsimp only
  rintro A ⟨_,nl,od⟩
  let R := fun v => univ.filter (A v)
  let L := (Fintype.card V+5-1)/5
  have upper : (univ : Finset V).card ≤ 5*L := by rw [card_univ]; dsimp [L]; omega
  have sp : ∀ v ∈ (univ : Finset V), 5 ≤ (R v).card := fun v _ => od v
  have b : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
    by_cases large : 8 ≤ L
    · exact shortWalk univ R univ_nonempty (fun _ _ => subset_univ _) sp (by decide) large upper
    by_contra no
    have good : Nice univ R L := by
      refine ⟨univ_nonempty,fun x _ => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (od x)),
        fun _ _ => subset_univ _,?_⟩
      intro x _ d hd dl w
      exact no ⟨d,hd,dl,x,w⟩
    obtain ⟨x,hx⟩ := good.1
    have hl : 2 ≤ L := by
      have f : x ∉ R x := fun a => nl x (mem_filter.mp a).2
      have t := card_le_card (subset_univ (insert x (R x)))
      rw [card_insert_of_notMem f] at t
      have := sp x hx
      omega
    have h3 : 3 ≤ L := by
      have low := sum_le_sum (s := univ) (fun v hv =>
        (show 6 ≤ (ball univ R v 1).card by
          obtain ⟨h0,h1⟩ := headBall good hv (by omega)
          rw [numShell _ _ v 0,h1,h0]
          have := sp v hv
          omega))
      have high := sum_le_sum (s := univ) (fun v hv => cross (p:=1) (q:=1) good hv hl)
      rw [sum_add_distrib,← sums,sum_const,Nat.nsmul_eq_mul] at high
      rw [sum_const,Nat.nsmul_eq_mul] at low
      have ml := (Nat.add_le_add low low).trans high
      rw [← Nat.mul_add] at ml
      have := Nat.le_of_mul_le_mul_left ml (card_pos.mpr good.1)
      omega
    apply Nat.not_lt_of_ge upper
    rcases show L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 by omega with e|e|e|e|e
    · rw [e] at good ⊢
      exact Tri.five good sp
    · rw [e] at good ⊢
      exact Short.five good sp
    · rw [e] at good ⊢
      exact Middle.five good sp
    · rw [e] at good ⊢
      exact Six.five good sp
    · rw [e] at good ⊢
      exact Long.five good sp
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R b (fun x hx => nl x (mem_filter.mp hx).2)
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩

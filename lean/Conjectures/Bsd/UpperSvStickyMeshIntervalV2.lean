import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1



theorem Conjectures.Bsd.UpperSvStickyMeshIntervalV2 : (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.AmSvStickyMeshIntervalV2) := by
  classical
  unfold Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.AmSvStickyMeshIntervalV2
  refine ⟨?_,?_,?_⟩
  · intro r K hr hk
    obtain ⟨T,_,fin,cover⟩ := (isCompact_Icc (a := -(K/r)) (b := K/r)).finite_cover_balls
      (div_pos hr hk)
    refine ⟨insert 0 fin.toFinset, Finset.insert_nonempty _ _, fun w => ?_⟩
    by_cases h : |w| ≤ K/r
    · obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (cover (abs_le.mp h))
      obtain ⟨ht,hh⟩ := Set.mem_iUnion.mp hv
      refine ⟨v,Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ht),?_⟩
      rw [Metric.mem_ball,Real.dist_eq,lt_div_iff₀ hk] at hh
      nlinarith [mul_nonneg hr.le (sq_nonneg w)]
    · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      rw [sub_zero]
      have u := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp (le_of_not_ge h)) (abs_nonneg w)
      rw [mul_right_comm _ r, ← sq, sq_abs] at u
      linarith
  · intro P _ S l u x y a b c d
    have e := S.nested l (x ⊓ y) (x ⊔ y) (le_inf a c) (inf_le_left.trans le_sup_left)
    have f := S.nested l (x ⊔ y) u (a.trans le_sup_left) (sup_le b d)
    rw [S.sort_eq] at e
    linarith [S.nonneg l (x ⊓ y),S.nonneg (x ⊔ y) u]
  · intro c A _ h0 hb hclosed hstep
    have hn : A.Nonempty := ⟨0,h0⟩
    have ub : BddAbove A := ⟨c, hb⟩
    have up := csSup_le hn hb
    have hm : sSup A ∈ A := by
      refine hclosed _ (le_csSup ub h0) up ?_
      intro δ hδ
      obtain ⟨u,hu,e⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup A) hδ)
      exact ⟨u,hu,le_csSup ub hu,e⟩
    exact up.eq_or_lt.elim id fun hu => by
      obtain ⟨d,hd,_,h⟩ := hstep _ hm hu
      linarith [le_csSup ub h]

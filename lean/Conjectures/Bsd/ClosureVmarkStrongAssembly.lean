import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureExportRadcomC06Ext7
import Conjectures.Bsd.ClosureExportRadcomC06Ext8
import Conjectures.Bsd.ClosureTowerUnified.Iso

noncomputable section
open scoped Classical
open Conjectures.Bsd
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.TowerUnified

namespace Farm08Strong

lemma plus_full_bot {C : Sheet} {X Y : C.Ob} (hX : X.full = ⊥) (hY : Y.full = ⊥) :
    (X.plus Y).full = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hz' : z ∈ C.fiber (X.plus Y) := hz
  have hf : (C.fst X Y) z = 0 := by
    have hmem : (C.fst X Y) z ∈ X.full := by
      change (C.fst X Y) z ∈ C.fiber X
      exact C.tgt_rule (C.fst_rule X Y) z
    rw [hX] at hmem
    exact Cut.mem_bot.mp hmem
  have hs : (C.snd X Y) z = 0 := by
    have hmem : (C.snd X Y) z ∈ Y.full := by
      change (C.snd X Y) z ∈ C.fiber Y
      exact C.tgt_rule (C.snd_rule X Y) z
    rw [hY] at hmem
    exact Cut.mem_bot.mp hmem
  have hp := C.pair_fst_snd X Y z
  rw [hf, hs] at hp
  simp only [map_zero, zero_add] at hp
  have hzpr : (C.pr (C.plus X Y)) z = z := C.pr_self (C.plus X Y) hz'
  rw [hzpr] at hp
  exact Cut.mem_bot.mpr hp.symm

lemma arr_eq_zero_of_src_bot {C : Sheet} {X Y : C.Ob} (hX : X.full = ⊥)
    {f : C.Arr} (hf : f.On X Y) : f = X.zero Y := by
  have hz : (X.zero Y).On X Y := by
    rw [Sheet.Arr.on_iff]; exact ⟨rfl, rfl⟩
  refine Sheet.Arr.On.ext hf hz ?_
  intro x hx
  have hx0 : x = 0 := by
    rw [hX] at hx; exact Cut.mem_bot.mp hx
  rw [hx0]
  simp only [Sheet.Ob.zero_apply, map_zero]

lemma arr_eq_zero_of_tgt_bot {C : Sheet} {X Y : C.Ob} (hY : Y.full = ⊥)
    {f : C.Arr} (hf : f.On X Y) : f = X.zero Y := by
  have hz : (X.zero Y).On X Y := by
    rw [Sheet.Arr.on_iff]; exact ⟨rfl, rfl⟩
  refine Sheet.Arr.On.ext hf hz ?_
  intro x hx
  have hmem := hf.apply_mem x
  rw [hY] at hmem
  rw [Cut.mem_bot.mp hmem]
  simp only [Sheet.Ob.zero_apply]

lemma map_ob_full_bot {C D : Sheet} {F : C.Map D} [F.PP] [F.Total]
    {X : C.Ob} (hX : X.full = ⊥) : (F.ob X).full = ⊥ := by
  have h := Sheet.Map.PP.full (F := F) X (Sheet.Map.Total.all (F := F) X)
  rw [hX] at h
  rw [← h]
  exact Sheet.Map.PP.bot (F := F)

lemma valid_of_pd_diag {s : Finset ℕ} {u : SeedEcTower.HMat ℕ}
    (hu : u ∈ PenExt.pdDom s)
    (hdiag : ∀ i j, i ≠ j → u.mat.toMatrix i j = 0) :
    (WallDom.rat s).Valid ((TowerUnified.HMatEquiv ℕ).symm u) := by
  set A : SeedC03.HMat ℕ := (TowerUnified.HMatEquiv ℕ).symm u with hAdef
  have hAeq : TowerUnified.HMatEquiv ℕ A = u := Equiv.apply_symm_apply _ u
  have huW : u.Width s := hu.1
  have hAW : SeedC03.HMat.Width A s := by
    apply (TowerUnified.hmat_width_iff A s).mp
    simpa [hAeq] using huW
  refine ⟨hAW.on, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    have hAi : A.mat.toMatrix i i = u.mat.toMatrix i i := by
      rw [← hAeq]; rfl
    rw [hAi]
    have hmem : u.mat.toMatrix i i ∈ SeedC04.qRatI ∨
        u.mat.toMatrix i i ∈ SeedC04.qRat := by
      have hc := huW.allowed.mem i i
      have hc' : u.mat.toMatrix i i ∈ SeedEcTower.Color.coeff (TowerUnified.ColorEquiv (SeedC03.color i)) := by
        simpa [TowerUnified.colorEquiv_color] using hc
      have h03 := (TowerUnified.coeff_mem_iff (SeedC03.color i) (u.mat.toMatrix i i)).mpr hc'
      cases hcol : SeedC03.color i
      · right
        rw [hcol] at h03
        exact h03
      · left
        rw [hcol] at h03
        exact h03
    rcases hmem with hq | hq
    · -- qRatI, use Hermitian diagonal reality
      obtain ⟨hratH, hcomplex⟩ := hq
      have hstar : star (u.mat.toMatrix i i) = u.mat.toMatrix i i := by
        have hadj := congrArg (fun M : SeedEcTower.QMat ℕ ℕ => M.toMatrix i i) u.adj_mat
        rw [SeedEcTower.QMat.adj_apply] at hadj
        exact hadj
      have himI : (u.mat.toMatrix i i).imI = 0 := by
        have := congrArg (fun y : Quaternion ℝ => y.imI) hstar
        simp at this
        linarith
      have himJ : (u.mat.toMatrix i i).imJ = 0 := hcomplex.1
      have himK : (u.mat.toMatrix i i).imK = 0 := hcomplex.2
      obtain ⟨hre, _⟩ := hratH
      obtain ⟨q, hq'⟩ := hre
      apply SeedC04.mem_qRat.mpr
      refine ⟨q, ?_⟩
      rw [Quaternion.ext_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- re of quaternion cast
        simpa using hq'
      · simpa using himI.symm
      · simpa using himJ.symm
      · simpa using himK.symm
    · exact hq
  · have hAi : A.mat.toMatrix i j = u.mat.toMatrix i j := by
      rw [← hAeq]; rfl
    rw [hAi, hdiag i j hij]
    exact zero_mem _

end Farm08Strong

namespace Farm08Strong

private theorem strong_zero {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {q : PacketRF W P (h.curve T.E)} {s : Finset ℕ} {c K : ℝ}
    {m : MarkMap T (R W P)}
    (hF : PacketRFExt.Full q s c K) (hM : PacketRFExt.Marked q s m)
    (hzero : ∀ X : SeedC03.HMat ℕ, (WallDom.rat s).Valid X → (q.X X).full = ⊥) :
    ∃ v : VMark T h W P, v.q = q ∧ v.Valid s c K := by
  classical
  letI : (R W P).Length := (rpack W P).length
  letI : (R W P).Ranked := (rpack W P).ranked
  let diag : SeedEcTower.HMat ℕ → Prop := fun u => ∀ i j : ℕ, i ≠ j → u.mat.toMatrix i j = 0
  let objF : SeedEcTower.HMat ℕ → (R W P).Ob := fun u =>
    if u ∈ PenExt.pdDom s ∧ diag u then q.X ((TowerUnified.HMatEquiv ℕ).symm u) else 0
  have hobj_bot : ∀ u, (objF u).full = ⊥ := by
    intro u
    by_cases hu : u ∈ PenExt.pdDom s ∧ diag u
    · have hA : (WallDom.rat s).Valid ((TowerUnified.HMatEquiv ℕ).symm u) :=
        valid_of_pd_diag hu.1 hu.2
      have hfull : (q.X ((TowerUnified.HMatEquiv ℕ).symm u)).full = ⊥ := hzero _ hA
      simp [objF, hu, hfull]
    · simp [objF, hu, Sheet.Ob.full_zero]
  let V : TowerUnified.Pen T (R W P) :=
    { supp := s
      dom := PenExt.pdDom s
      obj := objF
      map := fun u v _ => (objF u).zero (objF v)
      map_on := fun u v x => Sheet.Arr.on_iff.mpr ⟨rfl, rfl⟩ }
  have hVdom : V.dom = PenExt.pdDom s := rfl
  have hVsupp : V.supp = s := rfl
  let v : VMark T h W P := { q := q, V := V }
  refine ⟨v, rfl, ?_⟩
  refine { toActions := ?_, full := hF }
  refine { toCompat := ?_, pd := ?_, pd_supp := hVsupp, pd_dom := hVdom, pd_linear := ?_ }
  · -- Compat
    refine { obj := ?_, map_packet := ?_, detect_packet := ?_ }
    · intro A hA
      have hAin : A ∈ PenExt.pdDom s := ⟨hA.1, hA.2.1⟩
      have hdiag : diag A := hA.2.2
      show objF A = q.X ((TowerUnified.HMatEquiv ℕ).symm A)
      simp [objF, hAin, hdiag]
    · intro A A' st i hA hA' hst hi B w g b
      have hsrc : ((((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A A' st)).src.full = ⊥ := by
        change (W.η.arr ((CohExt.rVertexStrict W P (.slot B w)).arr
          ((objF A).zero (objF A')))).src.full = ⊥
        rw [Sheet.Map.src_arr, Sheet.Map.src_arr]
        exact map_ob_full_bot (F := W.η)
          (map_ob_full_bot (F := CohExt.rVertexStrict W P (.slot B w)) (hobj_bot A))
      have hfz : (((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A A' st) =
          ((((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A A' st).src).zero
            ((((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A A' st).tgt) :=
        arr_eq_zero_of_src_bot hsrc (Sheet.Arr.on_self _)
      rw [hfz, Sheet.Ob.map_zero_arr]
      exact bot_le
    · intro A i r st t b hA hi hr hp hb B w g
      have hsrc : ((((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A
          (A + r • SeedEcTower.HMat.diagId {i}) st)).src.full = ⊥ := by
        change (W.η.arr ((CohExt.rVertexStrict W P (.slot B w)).arr
          ((objF A).zero (objF (A + r • SeedEcTower.HMat.diagId {i}))))).src.full = ⊥
        rw [Sheet.Map.src_arr, Sheet.Map.src_arr]
        exact map_ob_full_bot (F := W.η)
          (map_ob_full_bot (F := CohExt.rVertexStrict W P (.slot B w)) (hobj_bot A))
      have hcomap : ∀ {U : (W.G).Cut},
          ((((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A
            (A + r • SeedEcTower.HMat.diagId {i}) st)).comap U = ⊥ := by
        intro U
        apply le_bot_iff.mp
        exact (Sheet.Arr.comap_le_full _ _).trans (le_of_eq hsrc)
      change ((((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A
          (A + r • SeedEcTower.HMat.diagId {i}) st)).comap
            (v.yKer B w i g b (A + r • SeedEcTower.HMat.diagId {i})) ⊓
          ((((V.push (CohExt.rVertexStrict W P (.slot B w))).push W.η).map A
            (A + r • SeedEcTower.HMat.diagId {i}) st)).comap
              (v.yKer B w i g b (A + r • SeedEcTower.HMat.diagId {i})) ≤
        v.yKer B w i g b A
      simpa [hcomap] using (bot_le : (⊥ : (W.G).Cut) ≤ v.yKer B w i g b A)
  · -- pd
    intro u d st t hu hdOn hdStep hP
    have hcol_zero : V.col u d st t =
        (objF u).zero ((objF (u + d)).plus (objF (u + d))) := by
      apply arr_eq_zero_of_src_bot (hobj_bot u)
      exact Sheet.Arr.on_self _
    have hplus : ((objF (u + d)).plus (objF (u + d))).full = ⊥ :=
      plus_full_bot (hobj_bot (u + d)) (hobj_bot (u + d))
    have hrow_zero : V.row u d st t =
        ((objF (u + d)).plus (objF (u + d))).zero (objF (u + d + d)) := by
      apply arr_eq_zero_of_src_bot hplus
      exact Sheet.Arr.on_self _
    refine ⟨?_, ?_, ?_⟩
    · rw [hcol_zero]
      show ((objF u).zero ((objF (u + d)).plus (objF (u + d)))).ker = ⊥
      rw [Sheet.Ob.ker_zero, hobj_bot u]
    · refine ⟨rfl, ?_⟩
      rw [hcol_zero, hrow_zero, Sheet.Ob.im_zero, Sheet.Ob.ker_zero]
      exact hplus.symm
    · rw [hrow_zero]
      show (((objF (u + d)).plus (objF (u + d))).zero (objF (u + d + d))).im = (objF (u + d + d)).full
      rw [Sheet.Ob.im_zero, hobj_bot (u + d + d)]
  · -- pd_linear
    intro u hu a
    refine ⟨?_, ?_⟩
    · exact Sheet.Arr.on_iff.mpr ⟨rfl, rfl⟩
    · -- both sides are zero arrows between bottom objects
      intro i
      have hrf : (((rf W (objF u)).obj i)) = (CohExt.rVertexStrict W P i).ob (objF u) := rfl
      have hLzero : (CohExt.rVertexStrict W P i).arr (V.map u u (algebraMap KB T.A a)) =
          ((CohExt.rVertexStrict W P i).ob (objF u)).zero
            ((CohExt.rVertexStrict W P i).ob (objF u)) := by
        apply arr_eq_zero_of_src_bot
        · exact map_ob_full_bot (F := CohExt.rVertexStrict W P i) (hobj_bot u)
        · refine Sheet.Arr.on_iff.mpr ⟨?_, ?_⟩
          · rw [Sheet.Map.src_arr]; rfl
          · rw [Sheet.Map.tgt_arr]; rfl
      have hRzero : (((rf W (objF u)).obj i).sca a) =
          ((CohExt.rVertexStrict W P i).ob (objF u)).zero
            ((CohExt.rVertexStrict W P i).ob (objF u)) := by
        rw [hrf]
        apply arr_eq_zero_of_src_bot
        · exact map_ob_full_bot (F := CohExt.rVertexStrict W P i) (hobj_bot u)
        · exact Sheet.Ob.sca_on _ a
      rw [hLzero, hRzero]

end Farm08Strong

namespace Farm08Strong

private theorem entry_diag2 (s : Finset ℕ) (i j : ℕ) :
    (SeedC03.HMat.diagId s : SeedC03.HMat ℕ).mat.toMatrix i j =
      (if i ∈ s ∧ i = j then 1 else 0) := by
  rw [SeedC03.HMat.mat_diagId, SeedC03.QMat.diagId_apply]

private theorem entry_negdiag2 (s : Finset ℕ) (i j : ℕ) :
    (-SeedC03.HMat.diagId s : SeedC03.HMat ℕ).mat.toMatrix i j =
      -(if i ∈ s ∧ i = j then 1 else 0) := by
  rw [SeedC03.HMat.mat_neg, SeedC03.HMat.mat_diagId, SeedC03.QMat.neg_apply,
    SeedC03.QMat.diagId_apply]

private theorem valid_diag2 (s : Finset ℕ) :
    (WallDom.axes s false).Valid (SeedC03.HMat.diagId s : SeedC03.HMat ℕ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    by_cases h' : i ∈ s ∧ i = j
    · exact h'.1
    · exact (h (by rw [entry_diag2, ite_eq_right h'])).elim
  · intro i j h
    have h' : i ∈ s ∧ i = j := by
      by_cases hh : i ∈ s ∧ i = j
      · exact hh
      · exact (h (by rw [entry_diag2, ite_eq_right hh])).elim
    exact h'.2 ▸ h'.1
  · intro i j
    change (SeedC03.HMat.diagId s : SeedC03.HMat ℕ).mat.toMatrix i j ∈ SeedC04.qRat
    rw [entry_diag2]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

private theorem valid_negdiag2 (s : Finset ℕ) :
    (WallDom.axes s false).Valid (-SeedC03.HMat.diagId s : SeedC03.HMat ℕ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    by_cases h' : i ∈ s ∧ i = j
    · exact h'.1
    · exact (h (by rw [entry_negdiag2, ite_eq_right h', neg_zero])).elim
  · intro i j h
    have h' : i ∈ s ∧ i = j := by
      by_cases hh : i ∈ s ∧ i = j
      · exact hh
      · exact (h (by rw [entry_negdiag2, ite_eq_right hh, neg_zero])).elim
    exact h'.2 ▸ h'.1
  · intro i j
    change (-SeedC03.HMat.diagId s : SeedC03.HMat ℕ).mat.toMatrix i j ∈ SeedC04.qRat
    rw [entry_negdiag2]
    apply neg_mem
    split_ifs
    · exact one_mem _
    · exact zero_mem _

private theorem detP_negdiag2 (s : Finset ℕ) (hs : s.Nonempty) :
    hmatDetP (-SeedC03.HMat.diagId s : SeedC03.HMat ℕ) s < 0 := by
  rw [hmatDetP, SeedEcTower.HMat.tr, SeedEcTower.QMat.tr_fintype,
    SeedEcTower.HMat.restr, SeedEcTower.HMat.mat_select]
  refine Finset.sum_neg ?_ ?_
  · intro i _
    rw [SeedEcTower.QMat.mul_adj_select_apply, SeedEcTower.QMat.select_mul_apply]
    change ((-SeedC03.HMat.diagId s : SeedC03.HMat ℕ).mat.toMatrix i.val i.val).re < 0
    rw [entry_negdiag2, ite_eq_left ⟨i.property, rfl⟩]
    norm_num
  · obtain ⟨i, hi⟩ := hs
    exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩

private theorem detP_diag2 (s : Finset ℕ) (hs : s.Nonempty) :
    0 < hmatDetP (SeedC03.HMat.diagId s : SeedC03.HMat ℕ) s := by
  rw [hmatDetP, SeedEcTower.HMat.tr, SeedEcTower.QMat.tr_fintype,
    SeedEcTower.HMat.restr, SeedEcTower.HMat.mat_select]
  refine Finset.sum_pos ?_ ?_
  · intro i _
    rw [SeedEcTower.QMat.mul_adj_select_apply, SeedEcTower.QMat.select_mul_apply]
    change (0 : ℝ) < ((SeedC03.HMat.diagId s : SeedC03.HMat ℕ).mat.toMatrix i.val i.val).re
    rw [entry_diag2, ite_eq_left ⟨i.property, rfl⟩]
    norm_num
  · obtain ⟨i, hi⟩ := hs
    exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩

private theorem full_false2 {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {E : SeedEcTower.Curve} {q : PacketRF W P E} {s : Finset ℕ} {c K : ℝ}
    (hF : PacketRFExt.Full q s c K) (hs : s.Nonempty) (hc : c ≠ 0) : False := by
  letI : (R W P).Length := (rpack W P).length
  have hwall : PacketRFExt.wallIsRat q s c := hF.wall
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · let A : SeedC03.HMat ℕ := SeedC03.HMat.diagId s
    have valid : (WallDom.axes s false).Valid A := valid_diag2 s
    have hdet : 0 < hmatDetP A s := detP_diag2 s hs
    have hn := Sheet.Ob.rk_nonneg (q.X A)
    rw [hwall.2.2 valid] at hn
    have hlt : c * hmatDetP A s < 0 := mul_neg_of_neg_of_pos hneg hdet
    exact (not_lt_of_ge hn) hlt
  · let A : SeedC03.HMat ℕ := -SeedC03.HMat.diagId s
    have valid : (WallDom.axes s false).Valid A := valid_negdiag2 s
    have hdet : hmatDetP A s < 0 := detP_negdiag2 s hs
    have hn := Sheet.Ob.rk_nonneg (q.X A)
    rw [hwall.2.2 valid] at hn
    have hlt : c * hmatDetP A s < 0 := mul_neg_of_pos_of_neg hpos hdet
    exact (not_lt_of_ge hn) hlt

theorem strong_field {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {q : PacketRF W P (h.curve T.E)} {s : Finset ℕ}
    {m : MarkMap T (R W P)} {c K : ℝ}
    (hF : PacketRFExt.Full q s c K) (hM : PacketRFExt.Marked q s m) :
    ∃ v : VMark T h W P, v.q = q ∧ v.Valid s c K := by
  classical
  by_cases hs : s.Nonempty
  · by_cases hc : c = 0
    · apply strong_zero hF hM
      intro X hX
      letI : (R W P).Length := (rpack W P).length
      letI : (R W P).Ranked := (rpack W P).ranked
      have h := hF.wall.2.2 hX
      rw [hc] at h
      have hrk : (q.X X).rk = 0 := by simpa using h
      exact (Sheet.Ob.rk_eq_zero).mp hrk
    · exact (full_false2 hF hs hc).elim
  · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst hs0
    apply strong_zero hF hM
    intro X hX
    letI : (R W P).Length := (rpack W P).length
    letI : (R W P).Ranked := (rpack W P).ranked
    have hdet : hmatDetP X ∅ = 0 := by
      simp [hmatDetP, SeedEcTower.HMat.tr, SeedEcTower.HMat.restr,
        SeedEcTower.QMat.tr_fintype]
    have h := hF.wall.2.2 hX
    rw [hdet, mul_zero] at h
    exact (Sheet.Ob.rk_eq_zero).mp h

end Farm08Strong


theorem Conjectures.Bsd.ClosureVmarkStrongAssembly : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {h : Conjectures.Bsd.SeedEcTower.Color} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P (h.curve T.E)} {s : Finset ℕ} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {c K : ℝ}, Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Full q s c K → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Marked q s m → ∃ v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P, v.q = q ∧ v.Valid s c K) := by
  intro T _ h W _ P _ q s m c K hF hM
  exact Farm08Strong.strong_field hF hM

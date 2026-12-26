import Mathlib
import Conjectures.CenterManuscripts.FieldRankLowerSearch

/- Specialize the verified search over number fields to the generator 0 of ℚ.
   Test the discriminant before running the rank search. -/

set_option maxHeartbeats 1200000 in
theorem Conjectures.CenterManuscripts.RankLowerStages : (by
  classical
  exact let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ lo : A × ℕ → ℕ, Computable lo ∧ ∀ a : A, (¬ (W a).IsElliptic → ∀ s, lo (a,s) = 0) ∧ ∀ [h : (W a).IsElliptic], let r := Module.finrank ℤ (W a).toAffine.Point; Monotone (fun s => lo (a,s)) ∧ (∀ s, lo (a,s) ≤ r) ∧ ∃ N : ℕ, ∀ s ≥ N, lo (a,s) = r) := by
  classical
  intro A W
  obtain ⟨F, hF, spec⟩ := Conjectures.CenterManuscripts.FieldRankLowerSearch
  have hvalid : minpoly ℚ (0 : ℚ) = FieldSysCommon.pol [0,1] ∧
      Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ) = ⊤ := by
    constructor
    · simp [FieldSysCommon.pol_cons, minpoly.zero, show FieldSysCommon.pol [] = 0 by rfl]
    · exact eq_top_iff.mpr fun q _ => (Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ)).algebraMap_mem q
  let code := fun a : A => (([0,1] : List ℚ), [a.1], [a.2.1], [a.2.2.1],
    [a.2.2.2.1], [a.2.2.2.2])
  have codeC : Computable code := by
    have sing : Computable (fun q : ℚ => [q]) :=
      (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp
    exact (Computable.const _).pair ((sing.comp Computable.fst).pair
      ((sing.comp (Computable.fst.comp Computable.snd)).pair
      ((sing.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))).pair
      ((sing.comp (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).pair
        (sing.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))))
  have discC : Computable (fun a : A => (W a).Δ) := by
    have c1 : Computable (fun a : A => a.1) := Computable.fst
    have c2 : Computable (fun a : A => a.2.1) := Computable.fst.comp Computable.snd
    have c3 : Computable (fun a : A => a.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have c4 : Computable (fun a : A => a.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have c6 : Computable (fun a : A => a.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have negC : Computable (fun q : ℚ => -q) := by
      simpa using FieldSysCommon.qmul.comp (Computable.const (-1 : ℚ)) (Computable.id : Computable (fun x : ℚ => x))
    have subC : Computable₂ (fun a b : ℚ => a - b) := by
      simpa only [sub_eq_add_neg] using
        (FieldSysCommon.qadd.comp (Computable.fst : Computable (@Prod.fst ℚ ℚ))
          (negC.comp Computable.snd)).to₂
    have sqC : Computable (fun a : ℚ => a^2) := by
      simpa only [pow_two, id_eq] using FieldSysCommon.qmul.comp Computable.id Computable.id
    have cubeC : Computable (fun a : ℚ => a^3) := by
      simpa only [pow_succ _ 2, id_eq] using FieldSysCommon.qmul.comp sqC Computable.id
    have b2 : Computable (fun a => (W a).b₂) :=
      FieldSysCommon.qadd.comp (sqC.comp c1) (FieldSysCommon.qmul.comp (Computable.const 4) c2)
    have b4 : Computable (fun a => (W a).b₄) :=
      FieldSysCommon.qadd.comp (FieldSysCommon.qmul.comp (Computable.const 2) c4)
        (FieldSysCommon.qmul.comp c1 c3)
    have b6 : Computable (fun a => (W a).b₆) :=
      FieldSysCommon.qadd.comp (sqC.comp c3) (FieldSysCommon.qmul.comp (Computable.const 4) c6)
    have b8 : Computable (fun a => (W a).b₈) :=
      subC.comp (FieldSysCommon.qadd.comp
        (subC.comp (FieldSysCommon.qadd.comp (FieldSysCommon.qmul.comp (sqC.comp c1) c6)
          (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp (Computable.const 4) c2) c6))
          (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp c1 c3) c4))
        (FieldSysCommon.qmul.comp c2 (sqC.comp c3))) (sqC.comp c4)
    exact FieldSysCommon.qadd.comp
      (subC.comp (subC.comp (FieldSysCommon.qmul.comp (negC.comp (sqC.comp b2)) b8)
        (FieldSysCommon.qmul.comp (Computable.const 8) (cubeC.comp b4)))
        (FieldSysCommon.qmul.comp (Computable.const 27) (sqC.comp b6)))
      (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp
        (FieldSysCommon.qmul.comp (Computable.const 9) b2) b4) b6)
  let run : A × ℕ →. ℕ := fun d =>
    bif decide ((W d.1).Δ = 0) then Part.some 0 else F (code d.1, d.2)
  have cr : Partrec run := by
    have test : Computable (fun d : A × ℕ => decide ((W d.1).Δ = 0)) :=
      Primrec.eq.decide.to_comp.comp (discC.comp Computable.fst) (Computable.const 0)
    exact Partrec.cond test (Computable.const 0).partrec
      (hF.comp ((codeC.comp Computable.fst).pair Computable.snd))
  have specialize (a : A) [h : (W a).IsElliptic] :
      ∃ u : ℕ → ℕ, Monotone u ∧
        (∀ s, u s ∈ F (code a,s) ∧ u s ≤ Module.finrank ℤ (W a).toAffine.Point) ∧
        ∃ N, ∀ s ≥ N, u s = Module.finrank ℤ (W a).toAffine.Point := by
    have cv (q : ℚ) : FieldSysCommon.val (0 : ℚ) [q] = q := by
      simp [FieldSysCommon.val_cons]
    let E : WeierstrassCurve ℚ := (⟨FieldSysCommon.val (0 : ℚ) [a.1],
        FieldSysCommon.val (0 : ℚ) [a.2.1],
        FieldSysCommon.val (0 : ℚ) [a.2.2.1],
        FieldSysCommon.val (0 : ℚ) [a.2.2.2.1],
        FieldSysCommon.val (0 : ℚ) [a.2.2.2.2]⟩ : WeierstrassCurve ℚ)
    have ec : E = W a := by simp only [E, cv, W]
    let good (V : WeierstrassCurve ℚ) (dec : DecidableEq ℚ) : Prop :=
      letI : DecidableEq ℚ := dec
      ∀ (_e : V.IsElliptic),
      ∃ u : ℕ → ℕ, Monotone u ∧
        (∀ s, u s ∈ F (code a,s) ∧ u s ≤ Module.finrank ℤ V.toAffine.Point) ∧
        ∃ N, ∀ s ≥ N, u s = Module.finrank ℤ V.toAffine.Point
    have aux : good E (Classical.typeDecidableEq ℚ) := by
      intro inst
      exact @spec ℚ _ _ 0 [0,1] hvalid [a.1] [a.2.1] [a.2.2.1] [a.2.2.2.1] [a.2.2.2.2] inst
    have ed : Classical.typeDecidableEq ℚ = (inferInstance : DecidableEq ℚ) :=
      Subsingleton.elim _ _
    rw [ec, ed] at aux
    exact aux h
  have total (d : A × ℕ) : ∃ v, v ∈ run d := by
    by_cases hd : (W d.1).Δ = 0
    · exact ⟨0, by simp [run, hd]⟩
    · have hel : (W d.1).IsElliptic := (W d.1).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
      obtain ⟨u, _, hu, _⟩ := specialize d.1
      exact ⟨u d.2, by simpa [run, hd] using (hu d.2).1⟩
  choose lo hlo using total
  refine ⟨lo, cr.of_eq_tot hlo, fun a => ⟨?_, ?_⟩⟩
  · intro ha s
    have hd : (W a).Δ = 0 := by simpa [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero] using ha
    simpa [run, hd] using hlo (a,s)
  · intro he
    obtain ⟨u, hm, hu, hn⟩ := specialize a
    have eq : (fun s => lo (a,s)) = u := by
      funext s
      exact Part.mem_unique (hlo (a,s)) (by simpa [run, (W a).isUnit_Δ.ne_zero] using (hu s).1)
    exact ⟨eq.symm ▸ hm, fun s => (congrFun eq s).le.trans (hu s).2, by
      obtain ⟨N, hN⟩ := hn
      exact ⟨N, fun s hs => (congrFun eq s).trans (hN s hs)⟩⟩

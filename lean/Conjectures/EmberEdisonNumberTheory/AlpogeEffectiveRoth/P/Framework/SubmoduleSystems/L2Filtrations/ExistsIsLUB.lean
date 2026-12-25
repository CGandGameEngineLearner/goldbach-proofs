module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.NcardEqAlgebraMap

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace CofiniteLatticeTheory
open RealValuedLattice
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem sGt (S : M.Sub Unit) : SubmonoidEndOnePointCondition Λ fun _ => S := by
  have e : (SaturatedFamily.const S).at Λ 0 = fun _ => S := funext fun s => SaturatedFamily.constEqS S _
  exact e ▸ submonoidEnd_2.genSubmonoidEnd (SaturatedFamily.constEqZero S).1 0

theorem strictMonoSubmonoidEnd : StrictMono (submonoidEnd_2.finrankLeMinpoly : submonoidEnd_2 Λ M → ℝ) := fun x y h => by
  have hle : x.finrankLeMinpoly ≤ y.finrankLeMinpoly := strictMonotoneLe (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (submonoidEnd_2.ext fun s => aEqB_3 (h.le s) ?_)
  rw [aevalEqEval_2, aevalEqEval_2, e]

theorem tendstoOnePoint {g : OnePoint K → M.Sub Unit} {a : ℕ → submonoidEnd_2 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 (val (g s))))
    (h : ∀ n s, rankDistance (g s) ((a n).1 s) = |val (g s) - (a n).finrankLeMinpoly|) : SubmonoidEndOnePointCondition Λ g := halfPos fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).finrankLeMinpoly|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem tendstoBound_5 (a : ℕ → submonoidEnd_2 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 b.finrankLeMinpoly) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [aevalEqEval_2] using CompleteRankLattice.tendstoGtAtTop_7 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, tendstoOnePoint lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [supCommInfCommEq, subIdentity_3 (le n s), ← aevalEqEval_2 (a n) s, abs_of_nonneg (sub_nonneg.2 (strictMonotoneLe (le n s)))]

theorem tendstoBound_13 (a : ℕ → submonoidEnd_2 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 b.finrankLeMinpoly) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [aevalEqEval_2] using CompleteRankLattice.tendstoGtAtTop_6 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, tendstoOnePoint lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [subIdentity_3 (le n s), ← aevalEqEval_2 (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (strictMonotoneLe (le n s)))]

theorem tendstoGtCofinite_5 {c : submonoidEnd_2 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => rankDistance (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.finrankLeMinpoly) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← aevalEqEval_2 c s]
    exact subBound _ _) h)

private theorem relBound_10 {L : Type*} [Lattice L] [RealValuedLattice L] (a b : L) : rel a b ≤ rankDistance a b := by
  linarith [relIdentity_2 a b, relNonneg b a]

variable [Infinite K]

section GenusConditionSubmoduleCondition
variable {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ)
include ha hb

theorem tendstoGtCofinite :
    Tendsto (fun s => rankDistance ((𝔞.degreeOfLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.degreeOfLeN 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (SaturatedFamily.iSupMonoSubmoduleSystemLe (SaturatedFamily.iffIffConst.2 fun _ => inf_le_left) _) (SaturatedFamily.iSupMonoSubmoduleSystemLe (SaturatedFamily.iffIffConst.2 fun _ => inf_le_right) _)
  simpa only [subIdentity_3 (le _), cofiniteEq, sub_self] using
    (tendstoGtCofinite_4 (Λ := Λ) ha hb f).sub_const (𝔞.degreeOfLeN 𝔟).rank

theorem tendstoGtCofinite_3 :
    Tendsto (fun s => rankDistance ((𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s := fun s =>
    sup_le (SaturatedFamily.iSupMonoSubmoduleSystemLe SaturatedFamily.leSupLeftLeSupRightLe _) (SaturatedFamily.iSupMonoSubmoduleSystemLe SaturatedFamily.leSupRightLe_2 _)
  have e : ∀ s, rankDistance ((𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.degreeOfLeN 𝔟).rank := fun s => by
    have := val_sup_add_val_inf (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [cofiniteEq, cofiniteEq] at this
    rw [supCommInfCommEq, subIdentity_3 (le s), cofiniteEq]
    linarith [SaturatedFamily.addIdentity_132 ha hb]
  simpa only [e, sub_self] using (tendstoGtCofinite_4 (Λ := Λ) ha hb f).sub_const (𝔞.degreeOfLeN 𝔟).rank
end GenusConditionSubmoduleCondition

theorem tendstoGtCofinite_11 (x y : submonoidEnd_2 Λ M) : ∃ m : submonoidEnd_2 Λ M, Tendsto (fun s => rankDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  ncardEqAlgebraMap fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := existsHaLeMaxLeft x y (ε := ε / 3) (by positivity)
    refine ⟨submonoidEnd_2.gen Λ f _ (ha.1.degreeOfLeN hb.1), ?_⟩
    filter_upwards [(tendstoGtCofinite (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := relBound_4 ((𝔞.degreeOfLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := addBound_31 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [supCommInfCommEq] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem grpOverEqENNReal (x y : submonoidEnd_2 Λ M) : ∃ j : submonoidEnd_2 Λ M, Tendsto (fun s => rankDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  ncardEqAlgebraMap fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := existsHaLeMaxLeft x y (ε := ε / 3) (by positivity)
    refine ⟨submonoidEnd_2.gen Λ f _ (ha.1.algebraicIndependentAlgebraic hb.1), ?_⟩
    filter_upwards [(tendstoGtCofinite_3 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := relBound_4 ((𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := addBound_39 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [supCommInfCommEq] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem isGLBInProof {x y m : submonoidEnd_2 Λ M} (h : Tendsto (fun s => rankDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => xLeY_3 h fun s => (relBound _ ?_).trans (relBound_10 _ _),
    fun w hw => xLeY_3 h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [supCommInfCommEq]
    exact (relBound_3 (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (relBound_10 _ _)

theorem isLUBInProof {x y j : submonoidEnd_2 Λ M} (h : Tendsto (fun s => rankDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => xLeY_3 h fun s => ?_,
    fun w hw => xLeY_3 h fun s => (relBound _ ?_).trans (relBound_10 _ _)⟩
  · rw [supCommInfCommEq]
    refine (relBound_3 ?_ _).trans (relBound_10 _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem tendstoGtCofinite_8 {x y m : submonoidEnd_2 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => rankDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := tendstoGtCofinite_11 x y
  rwa [h.unique (isGLBInProof hm)]

theorem tendstoGtCofinite_10 {x y j : submonoidEnd_2 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => rankDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := grpOverEqENNReal x y
  rwa [h.unique (isLUBInProof hj)]

theorem addIdentity_152 {x y j m : submonoidEnd_2 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.finrankLeMinpoly + m.finrankLeMinpoly = x.finrankLeMinpoly + y.finrankLeMinpoly := by
  have h := (tendstoGtCofinite_5 (tendstoGtCofinite_10 hj)).add (tendstoGtCofinite_5 (tendstoGtCofinite_8 hm))
  simp only [val_sup_add_val_inf, aevalEqEval_2] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem existsIsLUB (S : Set (submonoidEnd_2 Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : submonoidEnd_2 Λ M => (grpOverEqENNReal x y).imp fun _ => isLUBInProof
  choose m hm using fun x y : submonoidEnd_2 Λ M => (tendstoGtCofinite_11 x y).imp fun _ => isGLBInProof
  let : Lattice (submonoidEnd_2 Λ M) :=
    { (inferInstance : PartialOrder (submonoidEnd_2 Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (submonoidEnd_2 Λ M) :=
    { top := ⟨_, sGt ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, sGt ⊥⟩, bot_le := fun _ _ => bot_le }
  let : RealValuedLattice (submonoidEnd_2 Λ M) :=
    ⟨submonoidEnd_2.finrankLeMinpoly, fun x y => addIdentity_152 (hj x y) (hm x y), strictMonoSubmonoidEnd, fun a h _ => tendstoBound_5 a h, fun a h _ => tendstoBound_13 a h⟩
  exact existsIsLUB_2 S

end CofiniteLatticeTheory
end BinaryForms
end ArithmeticProofFramework

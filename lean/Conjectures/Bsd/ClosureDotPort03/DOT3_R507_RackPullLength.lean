import Conjectures.Bsd.ClosureP15RKernelBalanced
/-! Private actual finite cover length pull receiver: Cat/Length/Build.lean 44932fce93575dd5d4ae27efc12973dfe2faafbb and Pull.lean f070b9de13dbf880025e5adcedc6209d5d5a3830. Uses true C03V2 finite-cover projections. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet.Map.Total ClosureP15RKernelBalancedAux

private noncomputable def finiteCover {C : Sheet} (U : C.Cut) : Finset C.Ob :=
  (C.adm_finite U.adm).choose

private theorem outsideCover {C : Sheet} (U : C.Cut) (s : Finset C.Ob)
    (hs : ∀ x ∈ U, ∑ X ∈ s, C.pr X x = x) {X : C.Ob} (hx : X ∉ s) :
    U ⊓ X.full = ⊥ := by
  classical
  apply bot_unique
  intro x h
  change x ∈ U.sg ⊓ C.fiber X at h
  have hz : ∑ Y ∈ s, C.pr Y x = 0 := by
    apply Finset.sum_eq_zero
    intro Y hY
    exact C.pr_ne (fun e : Y = X => hx (e ▸ hY)) h.2
  exact AddSubgroup.mem_bot.mpr ((hs x h.1).symm.trans hz)

private theorem infFullSup {C : Sheet} (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · intro x hx
    change x ∈ (U.sg ⊔ V.sg) ⊓ C.fiber X at hx
    obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp hx.1
    have hy' : C.pr X y ∈ (U ⊓ X.full) := ⟨C.adm_closed U.adm X y hy,C.pr_mem X y⟩
    have hz' : C.pr X z ∈ (V ⊓ X.full) := ⟨C.adm_closed V.adm X z hz,C.pr_mem X z⟩
    have he : C.pr X y + C.pr X z = x := by
      rw [← map_add,e,C.pr_self X hx.2]
    exact AddSubgroup.mem_sup.mpr ⟨_,hy',_,hz',he⟩
  · exact sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      (le_inf (inf_le_left.trans le_sup_right) inf_le_right)

private noncomputable def coverEval {C : Sheet} (e : C.Cut → ℝ) (U : C.Cut) : ℝ :=
  ∑ X ∈ finiteCover U, e (U ⊓ X.full)

private theorem coverEvalExpand {C : Sheet} (e : C.Cut → ℝ) (ez : e ⊥ = 0)
    (U : C.Cut) (s : Finset C.Ob) (hs : finiteCover U ⊆ s) :
    coverEval e U = ∑ X ∈ s, e (U ⊓ X.full) := by
  classical
  unfold coverEval
  apply Finset.sum_subset hs
  intro X _ hx
  rw [outsideCover U (finiteCover U) (C.adm_finite U.adm).choose_spec hx,ez]

private theorem coverEvalOnFiber {C : Sheet} (e : C.Cut → ℝ) (ez : e ⊥ = 0)
    {U : C.Cut} {X : C.Ob} (hu : U ≤ X.full) : coverEval e U = e U := by
  classical
  let s := finiteCover U ∪ {X}
  rw [coverEvalExpand e ez U s (Finset.subset_union_left)]
  have hcov : ∀ x ∈ U, ∑ Y ∈ ({X} : Finset C.Ob), C.pr Y x = x := by
    intro x hx
    simpa using C.pr_self X (hu hx)
  have he : (∑ Y ∈ ({X} : Finset C.Ob), e (U ⊓ Y.full)) = ∑ Y ∈ s, e (U ⊓ Y.full) := by
    apply Finset.sum_subset (Finset.subset_union_right)
    intro Y _ hy
    rw [outsideCover U {X} hcov hy,ez]
  rw [← he, Finset.sum_singleton, inf_eq_left.mpr hu]

noncomputable def lengthFromLocalR507 {C : Sheet}
    (e : C.Cut → ℝ) (ez : e ⊥ = 0) (emon : Monotone e)
    (ev : ∀ (X : C.Ob) U V, U ≤ X.full → V ≤ X.full →
       e (U ⊓ V) + e (U ⊔ V) = e U + e V)
    (em : ∀ (f : C.Arr) U, U ≤ f.src.full →
      e (f.map U) + e (U ⊓ f.ker) = e U) : C.Length := by
  classical
  refine { toCharge := { eval := coverEval e, zero := ?_, val := ?_, map := ?_ }, mono := ?_ }
  · exact (coverEvalOnFiber e ez (X := 0) bot_le).trans ez
  · intro U V
    let s := finiteCover U ∪ finiteCover V ∪ finiteCover (U ⊓ V) ∪ finiteCover (U ⊔ V)
    have hU : finiteCover U ⊆ s := by intro x hx; simp [s,hx]
    have hV : finiteCover V ⊆ s := by intro x hx; simp [s,hx]
    have hI : finiteCover (U ⊓ V) ⊆ s := by intro x hx; simp [s,hx]
    have hS : finiteCover (U ⊔ V) ⊆ s := by intro x hx; simp [s,hx]
    rw [coverEvalExpand e ez _ _ hI,coverEvalExpand e ez _ _ hS,
      coverEvalExpand e ez _ _ hU,coverEvalExpand e ez _ _ hV,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro X _
    rw [infFullSup, show (U ⊓ V) ⊓ X.full = (U ⊓ X.full) ⊓ (V ⊓ X.full) from
      le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
        (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right))]
    exact ev X _ _ inf_le_right inf_le_right
  · intro f U h
    rw [coverEvalOnFiber e ez (mapLeFull f U),
      coverEvalOnFiber e ez (inf_le_left.trans h),coverEvalOnFiber e ez h]
    exact em f U h
  · intro U V h
    let s := finiteCover U ∪ finiteCover V
    rw [coverEvalExpand e ez U s Finset.subset_union_left,
      coverEvalExpand e ez V s Finset.subset_union_right]
    exact Finset.sum_le_sum fun X _ => emon (inf_le_inf_right _ h)

noncomputable def pullLengthActualR507 {C D : Sheet} [D.Length]
    (F : C.Map D) [F.Total] [F.PP] : C.Length := by
  refine lengthFromLocalR507 (fun U => len (F.cut U)) ?_ ?_ ?_ ?_
  · change (Length.charge D).eval (F.cut ⊥)=0
    rw [F.cut_bot,(Length.charge D).zero]
  · intro U V h
    apply len_mono
    have e := F.cut_sup U V
    rw [sup_eq_right.mpr h] at e
    exact sup_eq_right.mp e.symm
  · intro X U V hu hv
    rw [F.cut_inf (all _) hu hv,F.cut_sup]
    exact len_val _ _
  · intro f U h
    rw [F.cut_map f U (all _) (all _) h,
      F.cut_inf (all _) h f.ker_le_full,cutKer F f]
    have hb := F.cut_le_full (all _) h
    rw [← F.src_arr] at hb
    exact (Length.charge D).map (F.arr f) hb

theorem pullLengthFiberActualR507 {C D : Sheet} [D.Length]
    (F : C.Map D) [F.Total] [F.PP] {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := pullLengthActualR507 F
    len U = len (F.cut U) := by
  change coverEval (fun T => len (F.cut T)) U = len (F.cut U)
  exact coverEvalOnFiber _ (by rw [F.cut_bot,Cut.len_bot]) hu

open Conjectures.Bsd.SeedC04
noncomputable def rackPullLengthActualR507 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) : r.cat.Length := by
  letI : W.C.Length := pullLengthActualR507 W.η
  exact pullLengthActualR507 (r.pt (.tape 1))

theorem rackPullRankActualR507 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) :
    letI := rackPullLengthActualR507 r
    ∀ X : r.cat.Ob, W.r ((r.pt (.tape 1)).ob X) = X.rk := by
  letI : W.C.Length := pullLengthActualR507 W.η
  letI : r.cat.Length := pullLengthActualR507 (r.pt (.tape 1))
  intro X
  have h1 := pullLengthFiberActualR507 (r.pt (.tape 1)) (U := X.full) le_rfl
  change len X.full = len ((r.pt (.tape 1)).cut X.full) at h1
  rw [(r.pt (.tape 1)).cut_full (all _)] at h1
  have h2 := pullLengthFiberActualR507 W.η
    (U := ((r.pt (.tape 1)).ob X).full) le_rfl
  change len (((r.pt (.tape 1)).ob X).full) =
    len (W.η.cut (((r.pt (.tape 1)).ob X).full)) at h2
  rw [W.η.cut_full (all _)] at h2
  exact (h1.trans h2).symm

/-! R513: global strictness via the actual finite-cover decomposition, original Build 44932fce93575dd5d4ae27efc12973dfe2faafbb. -/
theorem rankedPullFromFiberStrictR513 {C D : Sheet} [D.Length]
    (F : C.Map D) [F.Total] [F.PP] :
    letI := pullLengthActualR507 F
    (∀ (X : C.Ob) (U V : C.Cut), U < V → V ≤ X.full → len U < len V) →
      C.Ranked := by
  classical
  letI : C.Length := pullLengthActualR507 F
  intro hs
  refine ⟨?_⟩
  intro U V huv
  let e := fun T : C.Cut => len (F.cut T)
  have ez : e ⊥ = 0 := by
    change len (F.cut ⊥) = 0
    rw [F.cut_bot,Cut.len_bot]
  let s := finiteCover U ∪ finiteCover V
  have hex : ∃ X ∈ s, U ⊓ X.full < V ⊓ X.full := by
    by_contra hno
    have heq (X : C.Ob) (hx : X ∈ s) : U ⊓ X.full = V ⊓ X.full := by
      by_contra hne
      exact hno ⟨X,hx,lt_of_le_of_ne (inf_le_inf_right _ huv.le) hne⟩
    have hVU : V ≤ U := by
      intro x hx
      rw [← (C.adm_finite V.adm).choose_spec x hx]
      apply U.sg.sum_mem
      intro Y hY
      have hy : C.pr Y x ∈ V ⊓ Y.full :=
        ⟨C.adm_closed V.adm Y x hx,C.pr_mem Y x⟩
      have hY' : Y ∈ finiteCover V := by
        change Y ∈ (C.adm_finite V.adm).choose
        exact hY
      have hYs : Y ∈ s := by
        change Y ∈ finiteCover U ∪ finiteCover V
        exact Finset.mem_union_right _ hY'
      rw [← heq Y hYs] at hy
      exact hy.1
    exact huv.not_ge hVU
  change coverEval e U < coverEval e V
  rw [coverEvalExpand e ez U s Finset.subset_union_left,
    coverEvalExpand e ez V s Finset.subset_union_right]
  apply Finset.sum_lt_sum
  · intro X _
    have hh := len_mono (inf_le_inf_right X.full huv.le)
    rw [pullLengthFiberActualR507 F (show U ⊓ X.full ≤ X.full from inf_le_right),
      pullLengthFiberActualR507 F (show V ⊓ X.full ≤ X.full from inf_le_right)] at hh
    exact hh
  · obtain ⟨X,hX,hlt⟩ := hex
    have hh := hs X (U ⊓ X.full) (V ⊓ X.full) hlt inf_le_right
    rw [pullLengthFiberActualR507 F (show U ⊓ X.full ≤ X.full from inf_le_right),
      pullLengthFiberActualR507 F (show V ⊓ X.full ≤ X.full from inf_le_right)] at hh
    exact ⟨X,hX,hh⟩

end Dot3Private

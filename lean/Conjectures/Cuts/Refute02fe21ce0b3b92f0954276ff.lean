import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureLowerWaveEV1
import Conjectures.Cuts.Refutea6fec08df7e001086334a16f.UpTheory
import Conjectures.Cuts.Refute02fe21ce0b3b92f0954276ff.VecSheet
import Conjectures.Cuts.Refute02fe21ce0b3b92f0954276ff.UpLift

/-!
Refutation of Conjectures.Bsd.LowerWaveEV1.DiagonalSecondTransferTheory.

DiagonalSecondTransferTheory.transfer quantifies over an independent KB-linear
structure on UPP.upSheet U (fun _ => C) without requiring compatibility with the
KB-linear structure on C. Taking l = r = empty, CSheet (split KB-vector spaces
with standard KB-action on CSheet and Galois-twisted KB-action on the ultrapower),
DSheet (ordinary KB-vector spaces), and the exact rank-preserving forgetful
functor forgetMap : CSheet -> DSheet yields a contradiction via preserves on
the diagonal subobject diagArr.im.
-/

noncomputable section

namespace Conjectures.Cuts.DiagSecondRefute

open Filter
open scoped Topology Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep)
open Conjectures.Bsd.SeedC06
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1

private def freeUl : Ultrafilter ℕ :=
  Ultrafilter.of (Filter.atTop : Filter ℕ)

private lemma freeUl_inst : FreeUl freeUl :=
  ⟨id, by
    change Filter.map id (freeUl : Filter ℕ) ≤ Filter.atTop
    rw [Filter.map_id]
    exact Ultrafilter.of_le Filter.atTop⟩

private lemma pairable_empty : Diagonal.Pairable ∅ ∅ where
  disj := Finset.disjoint_empty_left ∅
  card := rfl
  color i _ hi := absurd hi (Finset.notMem_empty i)

private lemma scale_empty (i : ℕ) : Diagonal.scale ∅ i = 1 := by
  simp [Diagonal.scale]

private lemma detP_restr_empty (A : HMat ℕ) : (A.restr ∅).detP = 1 := by
  have hsub : Subsingleton (QMat (∅ : Finset ℕ) Unit) :=
    ⟨fun a b => QMat.ext fun i _ => absurd i.2 (Finset.notMem_empty i.1)⟩
  have hpos : (A.restr ∅).PosDef := fun x hx =>
    absurd (Subsingleton.elim x 0) hx
  rw [HMat.PosDef.detP_eq hpos]
  change Real.sqrt (Real.sqrt |LinearMap.det (QMat.colMap (A.restr ∅).mat)|) = 1
  have hid : QMat.colMap (A.restr ∅).mat = LinearMap.id :=
    LinearMap.ext fun x => Subsingleton.elim _ _
  rw [hid, LinearMap.det_id, abs_one, Real.sqrt_one, Real.sqrt_one]

private lemma valid_rat_empty_zero : (WallDom.rat ∅).Valid 0 :=
  ⟨⟨fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩, fun _ _ => zero_mem _⟩

private lemma not_step_rat_empty {J : Type} (p : Wall J) : ¬ (WallDom.rat ∅).Step p := by
  intro hp
  apply hp.ray.2.2
  apply QMat.ext
  intro i j
  by_contra hne
  exact Finset.notMem_empty j (hp.ray.1 hne)

private lemma stdSca_im_eq_full {a : KB} (ha : a ≠ 0) :
    (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a).im = Sheet.Ob.full (C := CSheet) ob11 := by
  apply Cut.sg_injective; ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    exact CSheet.tgt_rule (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a).good x
  · intro hy
    refine ⟨(@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a⁻¹) y,
      CSheet.tgt_rule (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a⁻¹).good y, ?_⟩
    have hmul := @Sheet.Linear.mul CSheet KB _ stdLinearC ob11 a a⁻¹
    have hone := @Sheet.Linear.one CSheet KB _ stdLinearC ob11
    have hcomp : ((@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a).comp
        (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a⁻¹)) y =
        (Sheet.Ob.id (C := CSheet) ob11) y := by
      change ((@Sheet.Linear.scalar CSheet KB _ stdLinearC a).app ob11 |>.comp
        ((@Sheet.Linear.scalar CSheet KB _ stdLinearC a⁻¹).app ob11)) y =
        (Sheet.Ob.id (C := CSheet) ob11) y
      rw [← hmul, mul_inv_cancel₀ ha, hone]
    exact hcomp.trans (CSheet.pr_self ob11 hy)

private lemma sup_sca_im_eq_full (a b : KB) (h : a ≠ 0 ∨ b ≠ 0) :
    (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a).im ⊔
      (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 b).im =
      Sheet.Ob.full (C := CSheet) ob11 := by
  apply le_antisymm
  · exact sup_le (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a).im_le_full
      (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 b).im_le_full
  · rcases h with ha | hb
    · exact le_sup_of_le_left (le_of_eq (stdSca_im_eq_full ha).symm)
    · exact le_sup_of_le_right (le_of_eq (stdSca_im_eq_full hb).symm)

private lemma mem_H_zero_algebraMap {T : Tower} [hL : T.Laws] (a : KB) :
    algebraMap KB T.A a ∈ T.H 0 := by
  rw [hL.H_zero]
  exact Submodule.mem_one.mpr ⟨a, rfl⟩

private lemma fits_const {U : Ultrafilter ℕ} {C : Sheet} [C.Length] (X : C.Ob) :
    UP.Fits U (fun _ : ℕ => X) :=
  ⟨X.rk, .of_forall fun _ => le_rfl⟩

private lemma fitsArr_const {U : Ultrafilter ℕ} {C : Sheet} [C.Length] (f : C.Arr) :
    UP.FitsArr U (fun _ : ℕ => f) :=
  ⟨fits_const f.src, fits_const f.tgt⟩

private lemma fitsCut_const_le {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {X : C.Ob} {A : C.Cut} (hA : A ≤ X.full) :
    UP.FitsCut U (fun _ : ℕ => A) :=
  UP.FitsCut.mono (UP.FitsCut.full (fits_const X)) (.of_forall fun _ => hA)

private theorem diagonalSecondTransfer_false : ¬ DiagonalSecondTransferTheory := by
  intro hTheory
  let _ : UPTheory := Conjectures.Cuts.Refutea6fec08df7e001086334a16f.upTheory
  let _ : FreeUl freeUl := freeUl_inst
  let _ : CSheet.Linear KB := stdLinearC
  obtain ⟨T, hTLaws, ⟨p, hp⟩⟩ := exists_seedC06_tower
  let _ : T.Laws := hTLaws
  obtain ⟨σ, α, hα, hne⟩ := exists_kb_endo
  let linU : (UPP.upSheet freeUl (fun _ => CSheet)).Linear KB :=
    instUPLinearOf freeUl CSheet (twistLinearC σ)
  let W : ℕ → WallRep CSheet ℤ :=
    fun _ => ⟨fun _ => ob11, fun _ _ => Sheet.Ob.id (C := CSheet) ob11⟩
  let m : ℕ → MarkMap T CSheet :=
    fun _ _ _ s => @Sheet.Ob.sca CSheet KB _ stdLinearC ob11 (p s)
  have hWrat : ∀ i, (W i).IsRat (∅ ∪ ∅) (Diagonal.scale ∅ i) := fun i =>
    { laws :=
        { on := fun _ hstep => (not_step_rat_empty _ hstep).elim
          zero := fun _ hstep _ => (not_step_rat_empty _ hstep).elim
          add := fun _ hstep _ _ => (not_step_rat_empty _ hstep).elim
          comm := fun _ hstep _ => (not_step_rat_empty _ hstep).elim }
      cover := fun _ _ _ _ hstep _ _ _ => (not_step_rat_empty _ hstep).elim
      rk := fun {A} _ => by
        change Sheet.Ob.rk (C := CSheet) ob11 = Diagonal.scale ∅ i * (A.restr (∅ ∪ ∅)).detP
        rw [Finset.empty_union, ob11_rk_C, scale_empty, detP_restr_empty, mul_one] }
  have hActs : ∀ i, @DiagActs T CSheet stdLinearC (∅ ∪ ∅) ∅ (W i) (m i) := fun i =>
    { laws :=
        { on := fun _ _ _ => ⟨rfl, rfl⟩
          one := fun _ => by
            change @Sheet.Ob.sca CSheet KB _ stdLinearC ob11 (p 1) = Sheet.Ob.id (C := CSheet) ob11
            rw [map_one]
            exact @Sheet.Linear.one CSheet KB _ stdLinearC ob11
          add := fun _ _ _ _ => by
            change @Sheet.Ob.sca CSheet KB _ stdLinearC ob11 (p (_ + _)) = _
            rw [map_add]
            exact @Sheet.Linear.add CSheet KB _ stdLinearC ob11 _ _
          mul := fun _ _ _ _ _ => by
            change @Sheet.Ob.sca CSheet KB _ stdLinearC ob11 (p (_ * _)) = _
            rw [map_mul]
            exact @Sheet.Linear.mul CSheet KB _ stdLinearC ob11 _ _
          comm := fun _ _ _ hstep => (not_step_rat_empty _ hstep).elim }
      linear := fun _ _ a => by
        change @Sheet.Ob.sca CSheet KB _ stdLinearC ob11 (p (algebraMap KB T.A a)) =
          @Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a
        rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      cover := fun _ _ s t _ _ _ hpen _ =>
        sup_sca_im_eq_full (p t) (p s) (hpen.bpf p hp).symm }
  obtain ⟨n, hTr⟩ := @DiagonalSecondTransferTheory.transfer hTheory _ T hTLaws
    CSheet _ _ _ stdLinearC freeUl freeUl_inst linU ∅ ∅ W m pairable_empty hWrat hActs
  obtain ⟨G, hLift⟩ := exists_diagLift freeUl forgetMap forgetCut_len
  let N : ℕ → WallRep DSheet ℤ :=
    fun _ => ⟨fun _ => ob10, fun _ _ => Sheet.Ob.id (C := DSheet) ob10⟩
  let f : ℕ → HMat ℕ → DSheet.Arr := fun _ _ => diagArr
  have hStdN : ∀ i, DiagShifted (N i) (∅ ∪ ∅) (Diagonal.scale ∅ i * (1 / 2 : ℝ)) 0 := fun i =>
    { laws :=
        { on := fun _ hstep => (not_step_rat_empty _ hstep).elim
          zero := fun _ hstep _ => (not_step_rat_empty _ hstep).elim
          add := fun _ hstep _ _ => (not_step_rat_empty _ hstep).elim
          comm := fun _ hstep _ => (not_step_rat_empty _ hstep).elim }
      cover := fun _ _ _ _ hstep _ _ _ => (not_step_rat_empty _ hstep).elim
      rk := fun {A} _ => by
        change Sheet.Ob.rk (C := DSheet) ob10 =
          Diagonal.scale ∅ i * (1 / 2 : ℝ) * ((0 + A).restr (∅ ∪ ∅)).detP
        rw [Finset.empty_union, ob10_rk_D, scale_empty, detP_restr_empty, one_mul, mul_one] }
  have hHom : ∀ i, (N i).Hom (WallDom.rat (∅ ∪ ∅))
      ⟨fun A => forgetMap.ob ((W i).X A), fun p A => forgetMap.arr ((W i).d p A)⟩ (f i) := fun _ =>
    { on := fun _ => diagArr_on
      comm := fun _ hstep => (not_step_rat_empty _ hstep).elim }
  have hKept : ∀ i ⦃A H : HMat ℕ⦄ ⦃u : T.A⦄,
      (WallDom.rat ∅).Valid A → (WallDom.rat ∅).Valid H → u ∈ T.H H →
      (forgetMap.arr (m i H (Diagonal.thin ∅ i + A) u)).map (f i (Diagonal.thin ∅ i + A)).im ≤
        (f i (Diagonal.thin ∅ i + A + H)).im := fun _ _ _ u _ _ _ =>
    stdSca_keeps_diag (p u)
  have hPres := hTr.preserves forgetMap G hLift valid_rat_empty_zero (c := (1 / 2 : ℝ))
    (by norm_num) hStdN hHom hKept valid_rat_empty_zero valid_rat_empty_zero
    (mem_H_zero_algebraMap α)
  have hn_eq : n 0 0 (algebraMap KB T.A α) =
      (UPP.model freeUl (fun _ => CSheet)).data.arr
        (fun _ => @Sheet.Ob.sca CSheet KB _ (twistLinearC σ) ob11 α) := by
    have hlin := hTr.acts.linear valid_rat_empty_zero α
    rw [hlin]
    exact upLinearOf_sca_eq freeUl CSheet (twistLinearC σ) α (fits_const (C := CSheet) ob11)
  have hGn : G.arr (n 0 0 (algebraMap KB T.A α)) =
      (UPP.model freeUl (fun _ => DSheet)).data.arr
        (fun _ => forgetMap.arr (@Sheet.Ob.sca CSheet KB _ (twistLinearC σ) ob11 α)) := by
    rw [hn_eq]
    exact hLift.arr (fitsArr_const (@Sheet.Ob.sca CSheet KB _ (twistLinearC σ) ob11 α))
  rw [hGn] at hPres
  let P : DSheet.Cut :=
    (forgetMap.arr (@Sheet.Ob.sca CSheet KB _ (twistLinearC σ) ob11 α)).map diagArr.im
  let Q : DSheet.Cut := diagArr.im
  have hQ_le : Q ≤ Sheet.Ob.full (C := DSheet) ob11 := diagArr.im_le_full
  have hP_le : P ≤ Sheet.Ob.full (C := DSheet) ob11 := Arr.map_le_full _ _
  have hPfits : UP.FitsCut freeUl (C := fun _ => DSheet) (fun _ => P) := fitsCut_const_le hP_le
  have hQfits : UP.FitsCut freeUl (C := fun _ => DSheet) (fun _ => Q) := fitsCut_const_le hQ_le
  have hPQfits : UP.FitsCut freeUl (C := fun _ => DSheet) (fun _ => P ⊓ Q) :=
    fitsCut_const_le (inf_le_left.trans hP_le)
  have hle_u : (UPP.model freeUl (fun _ => DSheet)).data.cut (fun _ => P) ≤
      (UPP.model freeUl (fun _ => DSheet)).data.cut (fun _ => Q) := by
    have hmap := (UPP.model freeUl (fun _ => DSheet)).data.cut_map
      (fitsArr_const (forgetMap.arr (@Sheet.Ob.sca CSheet KB _ (twistLinearC σ) ob11 α))) hQfits
    change (UPP.model freeUl (fun _ => DSheet)).data.cut (fun _ => P) = _ at hmap
    rw [hmap]
    exact hPres
  have hinf_u : (UPP.model freeUl (fun _ => DSheet)).data.cut (fun _ => P ⊓ Q) =
      (UPP.model freeUl (fun _ => DSheet)).data.cut (fun _ => P) := by
    rw [(UPP.model freeUl (fun _ => DSheet)).data.cut_inf hPfits hQfits]
    exact inf_eq_left.mpr hle_u
  have hlen_P : len P = len ((UPP.model freeUl (fun _ => DSheet)).data.cut (fun _ => P)) :=
    tendsto_nhds_unique tendsto_const_nhds ((UPP.model freeUl (fun _ => DSheet)).data.cut_len hPfits)
  have hlen_PQ : len (P ⊓ Q) =
      len ((UPP.model freeUl (fun _ => DSheet)).data.cut (fun _ => P ⊓ Q)) :=
    tendsto_nhds_unique tendsto_const_nhds ((UPP.model freeUl (fun _ => DSheet)).data.cut_len hPQfits)
  have hlen_eq : len (P ⊓ Q) = len P := by
    rw [hlen_PQ, hinf_u, ← hlen_P]
  have hP_le_Q : P ≤ Q := by
    by_contra hnot
    have hlt : P ⊓ Q < P := lt_of_le_of_ne inf_le_left (fun heq => hnot (heq ▸ inf_le_right))
    exact (Ranked.strict hlt).ne hlen_eq
  exact twistSca_breaks_diag σ α hα hne hP_le_Q

end Conjectures.Cuts.DiagSecondRefute

theorem Conjectures.Cuts.Refute02fe21ce0b3b92f0954276ff : ¬ (Conjectures.Bsd.LowerWaveEV1.DiagonalSecondTransferTheory) :=
  Conjectures.Cuts.DiagSecondRefute.diagonalSecondTransfer_false

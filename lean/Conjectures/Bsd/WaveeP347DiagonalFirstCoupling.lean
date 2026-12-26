import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.DiagCoupled

noncomputable section

namespace Conjectures.Bsd.WaveeP347DiagonalFirstCouplingAux

open Filter
open scoped Classical Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep TensorWalls qRat RatReal)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC06.Diagonal
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1
open Conjectures.Bsd.DiagFirst

/-! ## 1. Compatible-free whisker scaling via `unitSumPos` (`C05/Coupling/Whisker.lean` + `First.lean`) -/

section WhiskerScale

variable {T : SeedC06.Tower} {C : Sheet}
  [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB]

private lemma whisker_square (R : C.Ob) {f g f' g' : C.Arr} {x y z x' y' z' : C.Ob}
    (a : g.On x y) (b : f.On y z) (a' : g'.On x' y') (b' : f'.On y' z')
    (h : f.comp g = f'.comp g') :
    (R.id * f).comp (R.id * g) = (R.id * f').comp (R.id * g') := by
  rw [arr_id_mul_comp R (a.tgt.trans b.src.symm),
    arr_id_mul_comp R (a'.tgt.trans b'.src.symm), h]

private lemma whisker_unitSumPos_laws {g : Chart} {Y : TensorWalls C} {W : SeedC06.Padded T C}
    (hy : Y.IsStd g.env false) (h : W.IsExtension g.l g.env Y) (n : ℕ) :
    (W.map (tensorLeft (unitSumPos C n))).Laws g.env g.dom WallDom.rat
      (fun _ => (WallDom.rat g.l).Valid) Y := by
  let R := unitSumPos C n
  have hun {s t : Finset ℕ} (a : (s : Set ℕ) ⊆ g.env) (b : (t : Set ℕ) ⊆ g.env) :
      ((s ∪ t : Finset ℕ) : Set ℕ) ⊆ g.env := by
    push_cast; exact Set.union_subset a b
  have hident (x : C.Ob) : x.id.On x x := ⟨rfl, rfl⟩
  have hact : (W.map (tensorLeft R)).toTensorWalls.RightAction g.env g.dom WallDom.rat Y :=
    { on := fun hs ht st ha hb => by
        change (R.id * W.mul _ _ _ _).On ((R * W.X _ _) * Y.X _ _) (R * W.X _ _)
        rw [mul_assoc]
        exact map_arr_on (tensorLeft R) (h.action.on hs ht st ha hb)
      iso := fun hs ht st ha hb => map_iso_arrT (tensorLeft R) (h.action.iso hs ht st ha hb)
      mul_unit := fun hs ha => by
        change R.id * W.mul _ ∅ _ 0 = (R * W.X _ _).id
        rw [h.action.mul_unit hs ha, Tensor.id_mul]
      assoc := fun hs ht hu st su tu ha hb hc => by
        change (R.id * W.mul _ _ _ _).comp ((R.id * W.mul _ _ _ _) * (Y.X _ _).id) =
          (R.id * W.mul _ _ _ _).comp ((R * W.X _ _).id * Y.mul _ _ _ _)
        simp only [Tensor.id_mul, mul_assoc]
        have hab : (g.dom (_ ∪ _)).Valid (_ + _) :=
          WallDom.valid_add (WallDom.valid_mono (Finset.union_subset_union_right Finset.subset_union_left) ha)
            (WallDom.valid_mono (Finset.subset_union_right.trans
              (Finset.union_subset_union_right Finset.subset_union_right)) hb)
        have hbc : (WallDom.rat (_ ∪ _)).Valid (_ + _) :=
          WallDom.valid_add (WallDom.valid_mono Finset.subset_union_left hb)
            (WallDom.valid_mono Finset.subset_union_right hc)
        exact whisker_square R
          (arr_on_mul (h.action.on hs ht st ha hb) (hident _))
          (h.action.on (hun hs ht) hu (Finset.disjoint_union_left.mpr ⟨su, tu⟩) hab hc)
          (arr_on_mul (hident _) (hy.coherent.on ht hu tu hb hc))
          (h.action.on hs (hun ht hu) (Finset.disjoint_union_right.mpr ⟨st, su⟩) ha hbc)
          (h.action.assoc hs ht hu st su tu ha hb hc)
      d_left := fun hs ht st ha hb hp => by
        change (R.id * W.mul _ _ _ _).comp ((R.id * W.d _ _ _) * (Y.X _ _).id) =
          (R.id * W.d _ _ _).comp (R.id * W.mul _ _ _ _)
        simp only [mul_assoc]
        have hab : (g.dom (_ ∪ _)).Valid (_ + _) :=
          WallDom.valid_add (WallDom.valid_mono (Finset.union_subset_union_right Finset.subset_union_left) ha)
            (WallDom.valid_mono (Finset.subset_union_right.trans
              (Finset.union_subset_union_right Finset.subset_union_right)) hb)
        exact whisker_square R
          (arr_on_mul ((h.laws hs).on ha hp) (hident _))
          (h.action.on hs ht st ((chart_dom_closed g _).step ha hp) hb)
          (h.action.on hs ht st ha hb)
          ((h.laws (hun hs ht)).on hab
            (WallDom.step_mono_finset (Finset.union_subset_union_right Finset.subset_union_left) hp))
          (h.action.d_left hs ht st ha hb hp)
      d_right := fun hs ht st ha hb hp => by
        change (R.id * W.mul _ _ _ _).comp ((R * W.X _ _).id * Y.d _ _ _) =
          (R.id * W.d _ _ _).comp (R.id * W.mul _ _ _ _)
        simp only [Tensor.id_mul, mul_assoc]
        have hab : (g.dom (_ ∪ _)).Valid (_ + _) :=
          WallDom.valid_add (WallDom.valid_mono (Finset.union_subset_union_right Finset.subset_union_left) ha)
            (WallDom.valid_mono (Finset.subset_union_right.trans
              (Finset.union_subset_union_right Finset.subset_union_right)) hb)
        exact whisker_square R
          (arr_on_mul (hident _) ((hy.std ht).laws.on hb hp))
          (h.action.on hs ht st ha ((WallDom.rat_closed _).step hb hp))
          (h.action.on hs ht st ha hb)
          ((h.laws (hun hs ht)).on hab
            (WallDom.step_mono_finset (Finset.subset_union_right.trans
              (Finset.union_subset_union_right Finset.subset_union_right)) hp))
          (h.action.d_right hs ht st ha hb hp) }
  refine ⟨hact, ?_, fun hs => WallLaws.map (tensorLeft R) (h.laws hs) (chart_dom_closed g _),
    fun hs => WallMarkLaws.map (tensorLeft R) (h.markLaws hs) (chart_dom_closed g _)
      (chart_dom_leftClosed g _) (WallLaws.typed (h.laws hs)), ?_⟩
  · intro s t A B H u hs ht st ha hb hH hu
    change (R.id * W.mul _ _ _ _).comp ((R.id * W.mark _ _ _ _) * (Y.X _ _).id) =
      (R.id * W.mark _ _ _ _).comp (R.id * W.mul _ _ _ _)
    simp only [mul_assoc]
    have hab : (g.dom (s ∪ t)).Valid (A + B) :=
      WallDom.valid_add (WallDom.valid_mono (Finset.union_subset_union_right Finset.subset_union_left) ha)
        (WallDom.valid_mono (Finset.subset_union_right.trans
          (Finset.union_subset_union_right Finset.subset_union_right)) hb)
    exact whisker_square R
      (arr_on_mul ((h.markLaws hs).on ha hH hu) (hident _))
      (h.action.on hs ht st ((chart_dom_leftClosed g s).valid ha hH) hb)
      (h.action.on hs ht st ha hb)
      ((h.markLaws (hun hs ht)).on hab hH hu)
      (h.compat hs ht st ha hb hH hu)
  · intro s hs A ha a
    change R.id * W.mark s 0 A (algebraMap KB T.A a) = (R * W.X s A).sca a
    rw [h.linear hs ha a, unitSumPos_sca_left n (W.X s A) a]

private lemma build_stages (g : Chart) {Y : TensorWalls C} {W : SeedC06.Padded T C}
    (hy : Y.IsStd g.env false) (h : W.IsExtension g.l g.env Y) :
    Nonempty (Stages T g Y) := by
  let n : ℕ → ℕ := fun i => (i + 1) ^ g.l.card - 1
  have hrk (i : ℕ) : (unitSumPos C (n i)).rk = scale g.l i := by
    rw [unitSumPos_rk]
    have h1rk : (1 : C.Ob).rk = 1 := by
      change len (1 : C.Ob).full = 1
      rw [Rectangle.full_one, ProductLength.len_one]
    have hpos : 1 ≤ (i + 1) ^ g.l.card := Nat.one_le_pow _ _ (Nat.succ_pos i)
    have hadd : n i + 1 = (i + 1) ^ g.l.card := Nat.sub_add_cancel hpos
    rw [h1rk, mul_one, hadd]
    unfold scale eps
    rw [inv_pow, inv_inv]
    push_cast
    rfl
  refine ⟨⟨fun i => W.map (tensorLeft (unitSumPos C (n i))), hy,
    fun i => whisker_unitSumPos_laws hy h (n i),
    fun i p hp => wallMarkCover_map (tensorLeft (unitSumPos C (n i)))
      (h.markCover (Finset.coe_subset.mpr hp)), ?_⟩⟩
  intro i p hp
  refine ⟨(whisker_unitSumPos_laws hy h (n i)).laws (Finset.coe_subset.mpr hp),
    wallCover_map (tensorLeft (unitSumPos C (n i))) (h.cover (Finset.coe_subset.mpr hp)), ?_⟩
  intro A ha
  change (unitSumPos C (n i) * W.X p A).rk = _
  have hmul_rk (X Z : C.Ob) : (X * Z).rk = X.rk * Z.rk := by
    change len (X * Z).full = len X.full * len Z.full
    rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
  rw [hmul_rk, hrk i, h.rk hp ha]

end WhiskerScale

/-! ## 2. Transport of `DiagSpectator` across `unfubiniMap` (`First.lean`) -/

section Flatten

variable [UPTheory] {T : SeedC06.Tower} {C : Sheet}
  [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB]

private lemma transport_acts_unfubini (V U : Ultrafilter ℕ)
    [lin2 : (SheetVU V U C).Linear KB] {p r : Finset ℕ} {Y : TensorWalls (SheetVU V U C)}
    {S : (SheetVU V U C).Ob} {m : MarkMap T (SheetVU V U C)}
    (h : letI : (SheetU U C).Tensor := UPP.instUPTensor
      letI : (SheetVU V U C).Tensor := UPP.instUPTensor
      DiagActs p r (diagTensor S (Y.wall p)) m) :
    letI : (SheetProd V U C).Tensor := UPP.instUPTensor
    letI : (SheetProd V U C).Linear KB := unfubiniLinear V U C
    DiagActs p r
      (diagTensor ((unfubiniMap V U C).ob S) ((Y.map (unfubiniMap V U C)).wall p))
      (m.map (unfubiniMap V U C)) := by
  letI : (SheetU U C).Tensor := UPP.instUPTensor
  letI : (SheetVU V U C).Tensor := UPP.instUPTensor
  letI : (SheetProd V U C).Tensor := UPP.instUPTensor
  letI : (SheetProd V U C).Linear KB := unfubiniLinear V U C
  let F := unfubiniMap V U C
  have hi : Function.Injective F.ob := fun x y e => by
    have := congrArg (fubiniMap V U C).ob e
    simpa only [show (fubiniMap V U C).ob (F.ob x) = x from fubini_unfubiniOb V U C x,
      show (fubiniMap V U C).ob (F.ob y) = y from fubini_unfubiniOb V U C y] using this
  have hX : (fun A => F.ob (S * Y.X p A)) = (fun A => F.ob S * F.ob (Y.X p A)) :=
    funext fun A => unfubiniMap_ob_mul V U C S (Y.X p A)
  have hd : (fun w A => F.arr (S.id * Y.d p w A)) =
      (fun w A => (F.ob S).id * F.arr (Y.d p w A)) :=
    funext fun w => funext fun A => by rw [unfubiniMap_arr_mul V U C, map_arr_idT F]
  have heq : (diagTensor S (Y.wall p)).map F = diagTensor (F.ob S) ((Y.map F).wall p) :=
    congrArg₂ WallRep.mk hX hd
  rw [← heq]
  refine ⟨wallMarkLaws_map_of_inj F h.laws hi, ?_, wallMarkCover_map F h.cover⟩
  intro A ha a
  change F.arr (m 0 A (algebraMap KB T.A a)) = (F.ob (S * Y.X p A)).sca a
  rw [h.linear ha a, unfubiniMap_sca V U C]
  rfl

private lemma flatten_spectator {r t : Finset ℕ} {Y : TensorWalls C}
    (U V : Ultrafilter ℕ) [FreeUl V] [lin2 : (SheetVU V U C).Linear KB]
    (h : letI : (SheetU U C).Tensor := UPP.instUPTensor
      letI : (SheetVU V U C).Tensor := UPP.instUPTensor
      ∃ S m n, DiagSpectator (T := T) r t
        ((Y.map (upConstMap U C)).map (upConstMap V (SheetU U C))) S m n) :
    HasDiagSpectator T r t Y := by
  letI : (SheetU U C).Tensor := UPP.instUPTensor
  letI : (SheetVU V U C).Tensor := UPP.instUPTensor
  letI : (SheetProd V U C).Tensor := UPP.instUPTensor
  obtain ⟨S, m, n, sp⟩ := h
  let F := unfubiniMap V U C
  have hi : Function.Injective F.ob := fun x y e => by
    have := congrArg (fubiniMap V U C).ob e
    simpa only [show (fubiniMap V U C).ob (F.ob x) = x from fubini_unfubiniOb V U C x,
      show (fubiniMap V U C).ob (F.ob y) = y from fubini_unfubiniOb V U C y] using this
  have hwall : (fun s => (((Y.map (upConstMap U C)).map (upConstMap V (SheetU U C))).map F).wall s) =
      (fun s => (Y.map (upConstMap (prodUl V U) C)).wall s) :=
    funext fun s => congrArg₂ WallRep.mk
      (funext fun A => unfubiniMap_const_ob V U C _)
      (funext fun w => funext fun A => unfubiniMap_const_arr V U C _)
  have hmul : (fun s t A B => (((Y.map (upConstMap U C)).map (upConstMap V (SheetU U C))).map F).mul s t A B) =
      (fun s t A B => (Y.map (upConstMap (prodUl V U) C)).mul s t A B) :=
    funext fun s => funext fun t => funext fun A => funext fun B => unfubiniMap_const_arr V U C _
  have hYeq : ((Y.map (upConstMap U C)).map (upConstMap V (SheetU U C))).map F =
      Y.map (upConstMap (prodUl V U) C) :=
    congrArg₂ TensorWalls.mk hwall hmul
  letI : (SheetProd V U C).Linear KB := unfubiniLinear V U C
  refine ⟨prodUl V U, prodUl_free V U, unfubiniLinear V U C, F.ob S, m.map F, n.map F, ?_⟩
  rw [← hYeq]
  refine ⟨(unfubiniMap_rk V U C S).trans sp.rk,
    transport_acts_unfubini V U sp.short,
    transport_acts_unfubini V U sp.long, ?_⟩
  intro A B H u ha hb hH hu
  have e := congrArg F.arr (sp.split ha hb hH hu)
  rw [arr_comp_of_inj F hi, arr_comp_of_inj F hi,
    unfubiniMap_arr_mul V U C, unfubiniMap_arr_mul V U C, unfubiniMap_arr_mul V U C,
    map_arr_idT F, map_arr_idT F] at e
  exact e

end Flatten

end Conjectures.Bsd.WaveeP347DiagonalFirstCouplingAux

theorem Conjectures.Bsd.WaveeP347DiagonalFirstCoupling :
    Conjectures.Bsd.LowerWaveEV1.DiagonalFirstCouplingTheory := by
  constructor
  intro _ T _ C _ _ _ _ _ _ _ _ l r t Y pool U linU W pair lt rt sub hy h
  obtain ⟨g, rfl, rfl, e⟩ := Conjectures.Bsd.WaveeP347DiagonalChartRefl.pairable_chart pair
    Finset.subset_union_left (Finset.disjoint_union_right.mpr ⟨pair.disj, lt⟩)
  rw [← e] at sub h
  letI : (Conjectures.Bsd.DiagFirst.SheetU U C).Tensor :=
    Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor
  have hy1 := Conjectures.Bsd.DiagFirst.tensorWalls_isStd_map_upConst U
    (Conjectures.Bsd.DiagFirst.tensorWalls_isStd_mono hy sub)
  obtain ⟨s⟩ := Conjectures.Bsd.WaveeP347DiagonalFirstCouplingAux.build_stages g hy1 h
  have ht : t ⊆ g.env := by rw [e]; exact Finset.subset_union_right
  haveI : Conjectures.Bsd.RadcomMegaC07C08.FreeUl (Filter.hyperfilter ℕ) :=
    Conjectures.Bsd.DiagFirst.freeUl_hyperfilter_nat
  exact Conjectures.Bsd.WaveeP347DiagonalFirstCouplingAux.flatten_spectator U (Filter.hyperfilter ℕ)
    (Conjectures.Bsd.DiagFirst.stages_spectator (Filter.hyperfilter ℕ) s ht rt)

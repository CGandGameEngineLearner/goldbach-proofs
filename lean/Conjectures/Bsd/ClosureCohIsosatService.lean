import Mathlib
import Conjectures.Bsd.ClosureExportRadcomIsosat
import Conjectures.Bsd.ClosureC08OptimizerTheory.M15_Wave
import Conjectures.Goldbach.BsdClosureGoodufDiag
import Conjectures.Goldbach.BsdClosureGoodufMono

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/IsoSat/{Diagonal,Transfer,Conclusion}.lean
   and C03/SpecArrow/Basic.lean. The link calculations below use the
   exported UP.Data and PassLaw directly. On a reduction we descend
   the two projections by the square law, then use the graph formula. -/

noncomputable section
namespace Conjectures.Bsd.Simultaneous
open Filter Set Topology
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR
open RadcomIsoSat RadcomIsoSat.Coh RadcomIsoSat.Coh.Ultra
open scoped Classical

local instance {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] (up : UPBundle U C) : up.D.Length := up.length
local instance {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] (up : UPBundle U C) : up.D.Tensor := up.tensor
local instance {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up) : L.g.Total := L.total
local instance {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up) : L.g.PP := L.pp
local instance {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up) : L.g.IsEquiv := L.isEquiv
local instance {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up) : LengthPreserving L.g := L.lp
local instance {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up) : L.g.Sym := L.sym

/- A diagonal selector for every small collection of eventual conditions. -/

section
variable {I J K : Type*} {U : Ultrafilter I}
def diagonalFilter (l : Filter I) (m : Filter J) : Filter (I → J) where
  sets := {s | ∃ (A : Type) (p : A → I → J → Prop),
           (∀ a, ∀ᶠ j in m, ∀ᶠ i in l, p a i j) ∧
           ∀ f, (∀ a, ∀ᶠ i in l, p a i (f i)) → f ∈ s}
  univ_sets := ⟨Empty, Empty.elim, fun e => e.elim, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨A, p, h, h'⟩ he
    exact ⟨A, p, h, fun f hf => he (h' f hf)⟩
  inter_sets := by
    rintro _ _ ⟨A, p, h, h'⟩ ⟨B, q, g, g'⟩
    exact ⟨A ⊕ B, Sum.elim p q, Sum.rec h g, fun f hf =>
      ⟨h' f (fun a => hf (.inl a)), g' f (fun b => hf (.inr b))⟩⟩

variable {l : Filter I} {m : Filter J}

theorem selectorExists (h : IsGoodUl U) (m : Filter J) [m.NeBot] :
    (diagonalFilter (U : Filter I) m).NeBot := by
  rw [neBot_iff, ne_eq, ← empty_mem_iff_bot]
  rintro ⟨A, p, hp, hf⟩
  let e : A → GoodSize := fun a => ⟨A,a⟩
  have hi : Function.Injective e := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have good : GoodUF U A := Conjectures.Goldbach.BsdClosureGoodufMono U h e hi
  obtain ⟨f, hf'⟩ := Conjectures.Goldbach.BsdClosureGoodufDiag (α := Unit) U (Ultrafilter.of m) good (fun a j i => p a i j)
    (fun a => (hp a).filter_mono (Ultrafilter.of_le _))
  exact hf f hf'

namespace diagonalFilter

theorem single {p : I → J → Prop} (h : ∀ᶠ j in m, ∀ᶠ i in l, p i j) :
    ∀ᶠ f in diagonalFilter l m, ∀ᶠ i in l, p i (f i) :=
  ⟨Unit, fun _ => p, fun _ => h, fun _ h => h ()⟩

theorem all_small {K : Type*} [Small.{0} K] {p : K → (I → J) → Prop}
    (h : ∀ k, ∀ᶠ f in diagonalFilter l m, p k f) :
    ∀ᶠ f in diagonalFilter l m, ∀ k, p k f := by
  change ∀ k, ∃ (A : Type) (q : A → I → J → Prop),
    (∀ a, ∀ᶠ j in m, ∀ᶠ i in l, q a i j) ∧
     ∀ f, (∀ a, ∀ᶠ i in l, q a i (f i)) → p k f at h
  choose A q hmem hall using h
  let e := equivShrink.{0} K
  refine ⟨(i : Shrink.{0} K) × A (e.symm i), fun x => q _ x.2, fun x => hmem _ _, ?_⟩
  intro f hf k
  obtain ⟨i, rfl⟩ := e.symm.surjective k
  exact hall _ f (fun a => hf ⟨i, a⟩)

theorem tendsto_small {X : Type*} [Small.{0} (Set X)]
    {x : I → J → X} {z : Filter X}
    (h : ∀ s ∈ z, ∀ᶠ j in m, ∀ᶠ i in l, x i j ∈ s) :
    ∀ᶠ f in diagonalFilter l m, Tendsto (fun i => x i (f i)) l z := by
  simp only [tendsto_iff_forall_eventually_mem]
  exact all_small fun s => eventually_all.mpr fun hs => single (h s hs)

theorem tendsto_of_tendsto {X : Type*} [Small.{0} (Set X)] [TopologicalSpace X]
    {x : I → J → X} {y : J → X} {a : X}
    (hy : ∀ᶠ j in m, Tendsto (fun i => x i j) l (𝓝 (y j)))
    (ha : Tendsto y m (𝓝 a)) :
    ∀ᶠ f in diagonalFilter l m, Tendsto (fun i => x i (f i)) l (𝓝 a) := by
  apply tendsto_small
  intro s hs
  filter_upwards [hy, ha.eventually (eventually_eventually_nhds.2 hs)] with j hj hmem
  exact hj.eventually hmem

theorem observable [l.NeBot]
    {X : Type*} [Small.{0} (Set X)] [TopologicalSpace X] [T2Space X]
    (x : I → J → X) {z : (I → J) → X} {a : X}
    (hz : ∀ f, Tendsto (fun i => x i (f i)) l (𝓝 (z f)))
    (ha : Tendsto (fun j => z (fun _ => j)) m (𝓝 a)) :
    ∀ᶠ f in diagonalFilter l m, z f = a := by
  filter_upwards [tendsto_of_tendsto (x := x)
    (Eventually.of_forall (fun j => hz (fun _ => j))) ha] with f hf
  exact tendsto_nhds_unique (hz f) hf

end diagonalFilter
end

/- Pass equalities and inequalities of real observables to selectors. -/

section
variable {ι : Type*} {U : Ultrafilter ι}

abbrev df (U : Ultrafilter ι) : Filter (ι → ℕ) := diagonalFilter U atTop

def K (n : ℕ) (_ : ι) := n

theorem all_small {A : Type*} [Small.{0} A] {p : (ι → ℕ) → A → Prop}
    (h : ∀ a, ∀ᶠ s in df U, p s a) : ∀ᶠ s in df U, ∀ a, p s a := by
  exact diagonalFilter.all_small h

theorem imp {A : Prop} {p : (ι → ℕ) → Prop}
    (h : A → ∀ᶠ s in df U, p s) : ∀ᶠ s in df U, A → p s := by
  by_cases a : A
  · exact (h a).mono fun _ hs _ => hs
  · exact Eventually.of_forall fun _ b => (a b).elim

def Obs (U : Ultrafilter ι) (z : (ι → ℕ) → ℝ) : Prop :=
  ∃ x : ι → ℕ → ℝ, ∀ s, Tendsto (fun i => x i (s i)) U (𝓝 (z s))

variable {z w : (ι → ℕ) → ℝ}

theorem Obs.sub (h : Obs U z) (k : Obs U w) : Obs U (fun s => z s - w s) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨fun i n => x i n - y i n, fun s => (hx s).sub (hy s)⟩

theorem Obs.eq (h : Obs U z) {a : ℝ}
    (hz : Tendsto (fun n => z (K n)) atTop (𝓝 a)) :
    ∀ᶠ s in df U, z s = a := by
  obtain ⟨x,hx⟩ := h
  exact diagonalFilter.observable x hx hz

theorem Obs.ge (h : Obs U z) {a : ℝ}
    (hz : ∀ c < a, ∀ᶠ n in atTop, c ≤ z (K n)) :
    ∀ᶠ s in df U, a ≤ z s := by
  obtain ⟨x,hx⟩ := h
  suffices ∀ᶠ s in df U, ∀ c < a, c ≤ z s from
    this.mono fun _ hs => le_of_forall_lt_imp_le_of_dense hs
  refine all_small fun c => imp fun hc => ?_
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have h : ∀ᶠ n in atTop, ∀ᶠ i in U, c < x i n :=
    (hz d hd').mono fun n hn => (hx (K n)).eventually (lt_mem_nhds (hd.trans_le hn))
  filter_upwards [diagonalFilter.single h] with s hs
  exact ge_of_tendsto (hx s) (hs.mono fun _ hi => le_of_lt hi)

variable {C : Sheet}

theorem transfer_le (ℓ : C.LocLen) [ℓ.Strict] {X Y : (ι → ℕ) → C.Cut}
    (hl : ∀ s, ℓ.Local (X s))
    (hx : Obs U (fun s => ℓ (X s))) (hi : Obs U (fun s => ℓ (X s ⊓ Y s)))
    (hxy : ∀ᶠ n in atTop, X (K n) ≤ Y (K n)) :
    ∀ᶠ s in df U, X s ≤ Y s := by
  have h : Obs U (fun s => ℓ.gap (X s) (Y s)) := hx.sub hi
  refine (h.eq (a := 0) (tendsto_const_nhds.congr' ?_)).mono fun s hs =>
    (ℓ.gap_eq_zero (hl s)).mp hs
  exact hxy.mono fun n hn => ((ℓ.gap_eq_zero (hl (K n))).mpr hn).symm
end

/- A relation of the correct length with full projections is an isomorphism graph. -/

section
variable {C : Sheet}
open Arr Ob

theorem cutZero (ℓ : C.LocLen) [ℓ.Strict] {X : C.Cut} (hx : ℓ.Local X) (h : ℓ X = 0) :
    X = ⊥ :=
  (ℓ.eq_of_le hx bot_le (by rw [h,LocLen.eval_bot])).symm

theorem exists_iso (ℓ : C.LocLen) [ℓ.Strict] {A B : C.Ob}
    (ha : ℓ.Local A.full) (hb : ℓ.Local B.full)
    (hab : ℓ.obj A = ℓ.obj B)
    {R : C.Cut} (hr : R ≤ (A.plus B).full)
    (hlen : ℓ R = ℓ.obj A) (hfst : ℓ ((A.fst B).map R) = ℓ.obj A)
    (hsnd : ℓ ((A.snd B).map R) = ℓ.obj B) :
    ∃ f : C.Arr, f.On A B ∧ f.graph = R ∧ f.Iso := by
  have hl : ℓ.Local R := by
    rw [← Ob.sup_im_inl_inr] at hr
    exact ((ha.map (A.inl B)).sup (hb.map (A.inr B))).of_le hr
  have hg : A.IsGraph B R := by
    refine ⟨hr,ℓ.eq_of_le ha ((A.fst B).map_le_full _) hfst.ge,?_⟩
    have hk : R ⊓ (A.fst B).ker = ⊥ := by
      apply cutZero ℓ hl.inf_left
      have h := ℓ.map (A.fst B) hl hr
      rw [hlen,hfst] at h
      exact add_eq_left.mp h
    have hz : (A.inr B).map ((A.inr B).comap R) = ⊥ := by
      rw [Arr.map_comap,im_inr,← ker_fst,inf_comm,hk]
    rw [Arr.map_eq_bot_iff ((A.inr B).comap_le_full R),ker_inr] at hz
    exact le_bot_iff.mp hz
  obtain ⟨f,hf,hg⟩ := hg.exists_arr
  refine ⟨f,hf,hg,?_⟩
  have he : ℓ f.im = ℓ.obj B := by
    rw [im_via_graph,hg,hf.src,hf.tgt]
    exact hsnd
  have hs : ℓ.Local f.src.full := by rwa [hf.src]
  have ht : ℓ.Local f.tgt.full := by rwa [hf.tgt]
  refine ⟨?_,ℓ.eq_of_le ht f.im_le_full (by rw [hf.tgt]; exact he.ge)⟩
  apply cutZero ℓ (hs.of_le f.ker_le_full)
  have h := ℓ.map f hs le_rfl
  rw [Arr.map_full rfl,inf_eq_right.mpr f.ker_le_full,hf.src,he,← hab] at h
  exact add_eq_left.mp h

theorem map_eq [C.Length] [C.Ranked] {A B : C.Ob} {f : C.Arr}
    (hf : f.On A B) (hi : f.Iso)
    {X Y : C.Cut} (hx : X ≤ A.full)
    (hl : len X = len Y) (h : len X ≤ len (f.graph ⊓ A.box B X Y)) :
    f.map X = Y := by
  rw [graph, ← Arr.map_comap] at h
  have hm := (Ob.mono_id f.src).pair_left f
  rw [hm.len_map (Arr.comap_le_full ..),comap_pair_box (f := f.src.id) (g := f) (by rw [Ob.tgt_id,hf.src]) hf.tgt rfl,
    Ob.comap_id,hf.src,inf_eq_left.mpr hx] at h
  have he : X ⊓ f.comap Y = X := (Length.loc C).eq_of_le trivial inf_le_left h
  have hs : X ≤ f.src.full := by rwa [hf.src]
  apply (Length.loc C).eq_of_le trivial
  · exact (Arr.map_le_iff_le_comap hs).mpr (inf_eq_left.mp he)
  · change len Y ≤ len (f.map X)
    rw [hi.mono.len_map hs,hl]
end

/- Transport cuts along the comparison with the ultraproduct. -/

section
variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] {up : UPBundle U C} {E : Sheet} {F : up.D.Map E}
variable [F.PP] {l m : UPLink up F} {A B : ∀ i, (C i).Cut} {Y Z : E.Cut}

theorem fitsCut (c : l.Cut A Y) : UP.FitsCut U A := .mono (.full l.fits) c.host

theorem mkCut (h : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full)
    (e : l.link.cut (up.data.cut A) = Y) : l.Cut A Y := by
  refine ⟨h, ?_⟩
  unfold UPLink.cut
  rw [up.data.cut_congr (B := A) (h.mono fun i hi => inf_eq_left.mpr hi), e]

theorem cutEq (c : l.Cut A Y) : l.link.cut (up.data.cut A) = Y := by
  rw [← c.eq]
  unfold UPLink.cut
  rw [up.data.cut_congr (A := A) (B := fun i => A i ⊓ (l.src i).full)
    (c.host.mono fun i hi => (inf_eq_left.mpr hi).symm)]

theorem cutLe (c : l.Cut A Y) : Y ≤ l.tgt.full := by
  rw [← l.link_tgt, ← cutEq c]
  exact l.link.cut_le_full _

theorem cutInf (a : l.Cut A Y) (b : l.Cut B Z) :
    l.Cut (fun i => A i ⊓ B i) (Y ⊓ Z) := by
  apply mkCut (a.host.mono fun _ ha => inf_le_left.trans ha)
  rw [up.data.cut_inf (fitsCut a) (fitsCut b), l.link.cut_inf, cutEq a, cutEq b]

theorem cutSurj [F.CutSurj] (l : UPLink up F) {Y : E.Cut} (hy : Y ≤ l.tgt.full) :
    ∃ A, l.Cut A Y := by
  rw [← l.link_tgt] at hy
  obtain ⟨A,hA,rfl⟩ := l.link.cut_surj hy
  obtain ⟨B,hB,rfl⟩ := up.data.cut_lift A
  refine ⟨fun i => B i ⊓ (l.src i).full, mkCut (.of_forall fun _ => inf_le_right) ?_⟩
  rw [up.data.cut_inf hB (.full l.fits), up.data.cut_full l.fits, ← l.link_src, inf_eq_left.mpr hA]

theorem cutLen [E.Length] [LengthPreserving F] (c : l.Cut A Y) :
    Tendsto (fun i => len (A i)) U (𝓝 (len Y)) := by
  have h : up.data.cut A ≤ l.link.src.full := by
    rw [l.link_src, ← up.data.cut_full l.fits, ← inf_eq_left,
      ← up.data.cut_inf (fitsCut c) (.full l.fits)]
    exact up.data.cut_congr (c.host.mono fun _ hi => inf_eq_left.mpr hi)
  rw [← cutEq c, Sheet.Map.Link.cut, inf_eq_left.mpr h,
    l.link.isIso.1.len_map (by rw [l.link.iso_on.src]; exact F.cut_le_full l.link.dom h),
    LengthPreserving.len_cut (F := F) l.link.dom h]
  exact up.data.cut_len (fitsCut c)
end

section
variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] {up : UPBundle U C} {E : Sheet} {F : up.D.Map E}
variable [F.PP] {l m : UPLink up F} {A B : ∀ i, (C i).Cut} {Y Z : E.Cut}

variable {f : ∀ i, (C i).Arr} {g : E.Arr}

theorem arrOn (t : l.Arr m f g) : (up.data.arr f).On l.link.src m.link.src := by
  rw [Arr.on_iff, up.data.src_arr, up.data.tgt_arr, l.link_src, m.link_src]
  exact ⟨up.data.ob_congr (t.host.mono fun _ hi => hi.src),
    up.data.ob_congr (t.host.mono fun _ hi => hi.tgt)⟩

theorem arrEq (t : l.Arr m f g) : l.link.arr m.link (up.data.arr f) = g := by
  rw [← t.eq, UPLink.arr, Sheet.Map.Link.arr, Arr.comp_assoc]

theorem fitsArr (t : l.Arr m f g) : UP.FitsArr U f := by
  obtain ⟨x,hx⟩ := l.fits
  obtain ⟨y,hy⟩ := m.fits
  constructor
  · exact ⟨x, (t.host.and hx).mono fun i h => by dsimp only; rw [h.1.src]; exact h.2⟩
  · exact ⟨y, (t.host.and hy).mono fun i h => by dsimp only; rw [h.1.tgt]; exact h.2⟩

theorem arrMap (t : l.Arr m f g) (c : l.Cut A Y) :
    m.Cut (fun i => (f i).map (A i)) (g.map Y) := by
  apply mkCut (t.host.mono fun i hi => by rw [← hi.tgt]; exact Arr.map_le_full _ _)
  rw [up.data.cut_map (fitsArr t) (fitsCut c), l.link.cut_map m.link _ (arrOn t),
    arrEq t, cutEq c]

theorem arrComap (t : l.Arr m f g) (c : m.Cut A Y) :
    l.Cut (fun i => (f i).comap (A i)) (g.comap Y) := by
  apply mkCut (t.host.mono fun i hi => by rw [← hi.src]; exact Arr.comap_le_full _ _)
  rw [up.data.cut_comap (fitsArr t) (fitsCut c), l.link.cut_comap m.link _ (arrOn t),
    arrEq t, cutEq c]
end

section
variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] {up : UPBundle U C} {E : Sheet} {F : up.D.Map E}

def sumLink (l m : UPLink up F) : UPLink up F where
  src i := (l.src i).plus (m.src i)
  tgt := l.tgt.plus m.tgt
  fits := (up.fits_laws.2.2 l.fits m.fits).2
  link := HasPlus.plus l.link m.link
  link_src := by
    rw [Sheet.Map.Link.src_plus, l.link_src, m.link_src, (up.ob_laws.2 l.fits m.fits).2]
    rfl
  link_tgt := by rw [Sheet.Map.Link.tgt_plus, l.link_tgt, m.link_tgt]; rfl

theorem sumLink_isPlus (l m : UPLink up F) : l.IsPlus m (sumLink l m) := by
  refine ⟨rfl, rfl, ?_⟩
  change (HasPlus.plus l.link m.link).iso = _
  rw [Sheet.Map.Link.iso_plus, Sheet.Map.addator, l.link_src, m.link_src,
    up.data.arr_fst l.fits m.fits, up.data.arr_snd l.fits m.fits]
  rfl

theorem proj_fst (l m : UPLink up F) :
    (sumLink l m).Arr l (fun i => (l.src i).fst (m.src i)) (l.tgt.fst m.tgt) := by
  refine ⟨.of_forall fun i => ⟨Ob.src_fst _ _, Ob.tgt_fst _ _⟩, ?_⟩
  unfold UPLink.arr
  rw [← Arr.comp_assoc, up.data.arr_fst l.fits m.fits, ← l.link_src, ← m.link_src]
  change (HasPlus.plus l.link m.link).arr l.link (l.link.src.fst m.link.src) = _
  rw [Sheet.Map.Link.arr_fst, l.link_tgt, m.link_tgt]

theorem proj_snd (l m : UPLink up F) :
    (sumLink l m).Arr m (fun i => (l.src i).snd (m.src i)) (l.tgt.snd m.tgt) := by
  refine ⟨.of_forall fun i => ⟨Ob.src_snd _ _, Ob.tgt_snd _ _⟩, ?_⟩
  unfold UPLink.arr
  rw [← Arr.comp_assoc, up.data.arr_snd l.fits m.fits, ← l.link_src, ← m.link_src]
  change (HasPlus.plus l.link m.link).arr m.link (l.link.src.snd m.link.src) = _
  rw [Sheet.Map.Link.arr_snd, l.link_tgt, m.link_tgt]
end

/- Generic plots are closed under images by fixed arrows. -/

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {a b : L.BLink}

theorem etaTgt (a : L.BLink) : V.η.ob a.tgt = a.g.tgt :=
  (L.passLaw.typed a.pass).2.2.2

def sumB (a b : L.BLink) : L.BLink where
  src i := (a.src i).plus (b.src i)
  tgt := a.tgt.plus b.tgt
  g := sumLink a.g b.g
  pass := L.passLaw.pass_plus _ a.pass b.pass (sumLink_isPlus a.g b.g)

theorem sumB_isPlus (a b : L.BLink) : BLink.IsPlus L a b (sumB a b) :=
  ⟨rfl, rfl, sumLink_isPlus a.g b.g⟩

def Plot (a : L.BLink) (X : (ι → ℕ) → V.G.Cut) : Prop :=
  ∃ x : ∀ i, ℕ → (W i).G.Cut, ∀ s, a.g.Cut (fun i => x i (s i)) (X s)

namespace Plot

variable {X Y : (ι → ℕ) → V.G.Cut}

theorem le (hx : Plot a X) (s : ι → ℕ) : X s ≤ (V.η.ob a.tgt).full := by
  obtain ⟨x,hx⟩ := hx
  rw [etaTgt a]
  exact cutLe (hx s)

theorem obs (hx : Plot a X) : Obs U (fun s => len (X s)) := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨fun i n => len (x i n), fun s => cutLen (hx s)⟩

theorem const (a : L.BLink) {Z : V.G.Cut} (hz : Z ≤ (V.η.ob a.tgt).full) :
    Plot a (fun _ => Z) := by
  rw [etaTgt a] at hz
  obtain ⟨z,hz⟩ := cutSurj a.g hz
  exact ⟨fun i _ => z i, fun _ => hz⟩

theorem inf (hx : Plot a X) (hy : Plot a Y) : Plot a (fun s => X s ⊓ Y s) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact ⟨fun i n => x i n ⊓ y i n, fun s => cutInf (hx s) (hy s)⟩

theorem distribute (hx : Plot a X) (hy : Plot a Y)
    (h : ∀ᶠ n in atTop, X (K n) ≤ Y (K n)) :
    ∀ᶠ s in df U, X s ≤ Y s :=
  transfer_le (Length.loc V.G) (fun _ => trivial) hx.obs (hx.inf hy).obs h

theorem map (hx : Plot a X) (b : L.BLink) {f : V.G.Arr}
    (hf : f.On (V.η.ob a.tgt) (V.η.ob b.tgt)) :
    Plot b (fun s => f.map (X s)) := by
  obtain ⟨x,hx⟩ := hx
  rw [etaTgt a, etaTgt b] at hf
  obtain ⟨g,hg⟩ := cutSurj (sumLink a.g b.g) hf.graph_le_full
  refine ⟨fun i n => ((a.g.src i).snd (b.g.src i)).map
    (g i ⊓ ((a.g.src i).fst (b.g.src i)).comap (x i n)), fun s => ?_⟩
  dsimp only
  rw [f.map_via_graph, hf.src, hf.tgt]
  exact arrMap (proj_snd a.g b.g) (cutInf hg (arrComap (proj_fst a.g b.g) (hx s)))

end Plot
end

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {a b : L.BLink}

theorem arrCongr {l m : UPLink up L.g} {f f' : ∀ i, (W i).G.Arr} {g : V.G.Arr}
    (p : l.Arr m f g) (e : ∀ᶠ i in (U : Filter ι), f' i = f i) : l.Arr m f' g := by
  refine ⟨(e.and p.host).mono fun i h => h.1.symm ▸ h.2, ?_⟩
  rw [← p.eq, UPLink.arr, UPLink.arr, up.data.arr_congr e]

theorem bundle_fst (a b : L.BLink) :
    BLink.Arr L (sumB a b) a (fun i => (a.src i).fst (b.src i)) (a.tgt.fst b.tgt) := by
  refine ⟨.of_forall fun i => ⟨Ob.src_fst _ _, Ob.tgt_fst _ _⟩,
    ⟨Ob.src_fst _ _, Ob.tgt_fst _ _⟩, ?_⟩
  rw [V.η.arr_fstT, etaTgt a, etaTgt b]
  refine arrCongr (proj_fst a.g b.g) ?_
  filter_upwards [(L.passLaw.typed a.pass).2.1, (L.passLaw.typed b.pass).2.1] with i ha hb
  rw [(W i).η.arr_fstT, ha, hb]

theorem bundle_snd (a b : L.BLink) :
    BLink.Arr L (sumB a b) b (fun i => (a.src i).snd (b.src i)) (a.tgt.snd b.tgt) := by
  refine ⟨.of_forall fun i => ⟨Ob.src_snd _ _, Ob.tgt_snd _ _⟩,
    ⟨Ob.src_snd _ _, Ob.tgt_snd _ _⟩, ?_⟩
  rw [V.η.arr_sndT, etaTgt a, etaTgt b]
  refine arrCongr (proj_snd a.g b.g) ?_
  filter_upwards [(L.passLaw.typed a.pass).2.1, (L.passLaw.typed b.pass).2.1] with i ha hb
  rw [(W i).η.arr_sndT, ha, hb]
end

/- Reduction of a square with given numerator arrows. -/

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {a b : L.BLink}
variable [L.FractionLaws] {v : ∀ i, (W i).Place} {w : V.Place} {h : ℝ}

def reduceLink (p : L.Lines v w) (hh : 0 ≤ h) (a : L.BLink) : L.TLink :=
  ⟨a, _, _, _, _, FractionLaws.red p hh a⟩

theorem redArr [L.CutLaws] (p : L.Lines v w) (hh : 0 ≤ h)
    {f : ∀ i, (W i).C.Arr} {g : V.C.Arr} (e : BLink.Arr L a b f g) :
    TLink.Arr L (reduceLink p hh a) (reduceLink p hh b)
      (fun i => (v i).redArr h (f i)) (w.redArr h g) :=
  CutLaws.square e (e.host.mono fun i hi =>
    ⟨(v i).redArr_on h hi, (v i).redArr_reduce h hi⟩)
    (w.redArr_on h e.on) (w.redArr_reduce h e.on)

theorem bundleTgt (a : L.BLink) : V.Bundle a.tgt :=
  (L.passLaw.typed a.pass).2.2.1

theorem liveTgt (a : L.BLink) (w : V.Place) : w.Live a.tgt :=
  (bundleTgt a).live w

def LocalPlot (p : L.Specializes v w) (hh : 0 ≤ h) (a : L.BLink)
    (X : (ι → ℕ) → V.C.Cut) : Prop :=
  ∃ x : ∀ i, ℕ → (W i).C.Cut, ∀ s, TLink.Cut L (reduceLink p.toLines hh a)
    (fun i => x i (s i)) (X s)

theorem Plot.spec {X : (ι → ℕ) → V.G.Cut} (hx : Plot a X)
    (p : L.Specializes v w) (hh : 0 ≤ h) :
    LocalPlot p hh a (fun s => w.spec h a.tgt (X s)) := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨fun i n => (v i).spec h (a.src i) (x i n),
    fun s => p.spec hh a (hx s) _ rfl rfl rfl rfl rfl⟩
end

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {a b : L.BLink}
variable [L.FractionLaws] {v : ∀ i, (W i).Place} {w : V.Place} {h : ℝ}

namespace LocalPlot

variable {p : L.Specializes v w} {hh : 0 ≤ h} {X Y : (ι → ℕ) → V.C.Cut}

theorem le (hx : LocalPlot p hh a X) (s : ι → ℕ) : X s ≤ (w.red h a.tgt).full := by
  obtain ⟨x,hx⟩ := hx
  exact (hx s).le

variable [L.CutLaws]

theorem obs (hx : LocalPlot p hh a X) : Obs U (fun s => V.charge (X s)) := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨fun i n => (W i).charge (x i n), fun s => CutLaws.charge (hx s)⟩

theorem inf (hx : LocalPlot p hh a X) (hy : LocalPlot p hh a Y) :
    LocalPlot p hh a (fun s => X s ⊓ Y s) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact ⟨fun i n => x i n ⊓ y i n, fun s => CutLaws.inf (hx s) (hy s)⟩

theorem distribute (hx : LocalPlot p hh a X) (hy : LocalPlot p hh a Y)
    (h : ∀ᶠ n in atTop, X (K n) ≤ Y (K n)) :
    ∀ᶠ s in df U, X s ≤ Y s :=
  transfer_le V.charge.loc
    (fun s => V.charge.loc.local_mono (w.tor_red hh _).strict (hx.le s))
    hx.obs (hx.inf hy).obs h

variable [L.ArrowLaws] [L.PlaceLaws]

theorem map (hx : LocalPlot p hh a X) (b : L.BLink) {f : V.C.Arr}
    (hf : f.On (w.red h a.tgt) (w.red h b.tgt)) :
    LocalPlot p hh b (fun s => f.map (X s)) := by
  obtain ⟨x,hx⟩ := hx
  have hle : f.graph ≤ (w.red h (sumB a b).tgt).full := by
    change f.graph ≤ (w.red h (HasPlus.plus a.tgt b.tgt)).full
    rw [w.red_plus h (liveTgt a w) (liveTgt b w)]
    exact hf.graph_le_full
  obtain ⟨g,hg⟩ := PlaceLaws.red_surj p.toLines hh (sumB a b)
    (reduceLink p.toLines hh (sumB a b)) ⟨rfl,rfl,rfl,rfl,rfl⟩ hle
  have t := redArr p.toLines hh (bundle_fst a b)
  have u := redArr p.toLines hh (bundle_snd a b)
  rw [w.redArr_fst h (liveTgt a w) (liveTgt b w)] at t
  rw [w.redArr_snd h (liveTgt a w) (liveTgt b w)] at u
  refine ⟨fun i n => ((v i).redArr h ((a.src i).snd (b.src i))).map
    (g i ⊓ ((v i).redArr h ((a.src i).fst (b.src i))).comap (x i n)), fun s => ?_⟩
  dsimp only
  rw [f.map_via_graph, hf.src, hf.tgt]
  exact ArrowLaws.map u (CutLaws.inf hg (ArrowLaws.comap t (hx s)))

end LocalPlot
end

/- Compact intervals provide the missing limit for the lower degree bound. -/

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {a b : L.BLink}

theorem boundedLower {x : ∀ i, (W i).G.Cut} {Y : V.G.Cut} {c : ℝ}
    (cut : a.g.Cut x Y) (reg : ∀ᶠ i in U, (W i).Reg (a.src i) (x i))
    (ge : ∀ᶠ i in U, c ≤ (W i).deg (a.src i) (x i)) :
    V.Reg a.tgt Y ∧ c ≤ V.deg a.tgt Y := by
  have law := L.passLaw.relax a.pass
  obtain ⟨C,hC⟩ := law.bdd
  let f (i : ι) := (W i).deg (a.src i) (x i)
  have hb : Set.Icc c C ∈ Ultrafilter.map f U := by
    apply Ultrafilter.mem_map.mpr
    exact (ge.and (hC.and reg)).mono fun i hi => ⟨hi.1, hi.2.1 hi.2.2⟩
  obtain ⟨s,hs,lim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
  rw [Ultrafilter.coe_map] at lim
  obtain ⟨r,d⟩ := law.lower cut reg (s := s) lim
  exact ⟨r,hs.1.trans d⟩

theorem cutRestrict (a : L.BLink) (x : ∀ i, (W i).G.Cut) :
    a.g.Cut (fun i => x i ⊓ (a.g.src i).full) (a.g.cut x) := by
  refine ⟨.of_forall fun _ => inf_le_right, ?_⟩
  unfold UPLink.cut
  simp only [inf_assoc, inf_idem]

theorem recover (a : L.BLink) {Y : V.G.Cut} (h : V.Reg a.tgt Y) :
    ∃ x, BLink.Recover L a x Y :=
  (L.passLaw.relax a.pass).upper h
end

/- Choose representatives that also preserve regularity and degree bounds. -/

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {a b : L.BLink}

theorem exists_plot (a : L.BLink) {r : ℕ → V.G.Cut}
    (hr : ∀ᶠ n in atTop, V.Host a.tgt (r n)) (d : ℝ) :
    ∃ X, Plot a X ∧ (∀ᶠ n in atTop, X (K n) = r n) ∧
    ∀ᶠ s in df U,
      (∀ᶠ n in atTop, V.Reg a.tgt (r n)) →
      (∀ c < d, ∀ᶠ n in atTop, c ≤ V.deg a.tgt (r n)) →
      V.Reg a.tgt (X s) ∧ d ≤ V.deg a.tgt (X s) := by
  have h (n : ℕ) :
      ∃ x, (V.Host a.tgt (r n) → a.g.Cut x (r n)) ∧
        (V.Reg a.tgt (r n) → BLink.Recover L a x (r n)) := by
    by_cases e : V.Reg a.tgt (r n)
    · obtain ⟨x,hx⟩ := recover a e
      exact ⟨x, fun _ => hx.1, fun _ => hx⟩
    by_cases e' : V.Host a.tgt (r n)
    · have le := e'.le
      rw [etaTgt a] at le
      obtain ⟨x,hx⟩ := cutSurj a.g le
      exact ⟨x, fun _ => hx, fun h => (e h).elim⟩
    exact ⟨⊥, fun h => (e' h).elim, fun h => (e h).elim⟩
  choose x cut recov using h
  let X (s : ι → ℕ) := a.g.cut (fun i => x (s i) i)
  refine ⟨X, ⟨fun i n => x n i ⊓ (a.g.src i).full, fun s => cutRestrict a (fun i => x (s i) i)⟩, ?_, ?_⟩
  · filter_upwards [hr] with n hn
    exact (cut n hn).eq
  refine imp fun reg => imp fun ge => ?_
  suffices ∀ᶠ s in df U, ∀ c < d, V.Reg a.tgt (X s) ∧ c ≤ V.deg a.tgt (X s) from
    this.mono fun _ hs => ⟨(hs _ (sub_one_lt d)).1,
      le_of_forall_lt_imp_le_of_dense fun c hc => (hs c hc).2⟩
  refine all_small fun c => imp fun hc => ?_
  obtain ⟨z,hc,hz⟩ := exists_between hc
  have aux : ∀ᶠ n in atTop, ∀ᶠ i in U,
      x n i ≤ (a.g.src i).full ∧ (W i).Reg (a.src i) (x n i) ∧
      c < (W i).deg (a.src i) (x n i) := by
    filter_upwards [reg, ge z hz] with n hreg hdeg
    have h := recov n hreg
    exact h.1.host.and (h.2.2.1.and (h.2.2.2.eventually (lt_mem_nhds (hc.trans_le hdeg))))
  filter_upwards [diagonalFilter.single aux] with s hs
  have cut : a.g.Cut (fun i => x (s i) i) (X s) := ⟨hs.mono fun _ => And.left,rfl⟩
  exact boundedLower (a := a) cut (hs.mono fun _ h => h.2.1)
    (hs.mono fun _ h => h.2.2.le)



theorem obs_eq {T : Type*} {X : (ι → ℕ) → T} {r : ℕ → T} {z : ℝ}
    (h : ∀ᶠ n in atTop, X (K n) = r n) (f : T → ℝ)
    (obs : Obs U (fun s => f (X s))) (lim : Tendsto (fun n => f (r n)) atTop (𝓝 z)) :
    ∀ᶠ s in df U, f (X s) = z :=
  obs.eq (lim.congr' (h.mono fun _ hn => congrArg f hn.symm))
end

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {a b : L.BLink}

theorem shadowSpec {w : V.Place} {h : ℝ} {A B : V.C.Ob} {f : V.G.Arr}
    (s : w.Specializable h A B f) : w.Specializes h A B f (w.shadow h A B f) := by
  unfold Coh.Place.shadow
  unfold Coh.Place.Specializable at s
  rw [dif_pos s]
  exact s.choose_spec

theorem shadowEq {w : V.Place} {h : ℝ} {A B : V.C.Ob} {f : V.G.Arr} {g : V.C.Arr}
    (s : w.Specializes h A B f g) : w.shadow h A B f = g := by
  have t := shadowSpec (show w.Specializable h A B f from ⟨g,s⟩)
  exact (Arr.graph_inj (t.on'.par s.on')).mp (t.graph.symm.trans s.graph)

theorem etaSum (a b : L.BLink) :
    V.η.ob (sumB a b).tgt = Ob.plus (V.η.ob a.tgt) (V.η.ob b.tgt) :=
  V.η.ob_plusT _ _

theorem redSum [L.FractionLaws] (w : V.Place) (h : ℝ) (a b : L.BLink) :
    w.red h (sumB a b).tgt = Ob.plus (w.red h a.tgt) (w.red h b.tgt) :=
  w.red_plus h (liveTgt a w) (liveTgt b w)

theorem specLen {w : V.Place} {h : ℝ} {A B : V.C.Ob} {f : V.G.Arr}
    (e : w.Extended) (p : 0 ≤ h) (a : V.Bundle A) (b : V.Bundle B)
    (hf : f.On (V.η.ob A) (V.η.ob B)) :
    V.charge (w.spec h (Ob.plus A B) f.graph) = V.d (w.red h A) := by
  have host : V.Host (Ob.plus A B) f.graph := by
    refine ⟨a.plus b, ?_⟩
    change f.graph ≤ (V.η.ob (HasPlus.plus A B)).full
    rw [V.η.ob_plusT]
    exact hf.graph_le_full
  rw [e.charge_spec p host, Arr.len_graph, hf.src]
  exact (w.d_red p a).symm
end

/- Compare the graph on the generic fiber and on every reduction. -/

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {α : Type} {vs : α → V.Place}
variable [L.FractionLaws] [L.CutLaws] [L.ArrowLaws] [L.PlaceLaws]

theorem extract (places : ∀ k, ∃ v, L.Specializes v (vs k))
    (a b : L.BLink)
    {r : ℕ → V.G.Cut} (h : ApproxSpecIso V vs a.tgt b.tgt r)
    {X} (hx : Plot (sumB a b) X) (agree : ∀ᶠ n in atTop, X (K n) = r n) :
    ∀ᶠ s in df U, ∃ f, SpecIso V vs a.tgt b.tgt f ∧ f.graph = X s := by
  let A := V.η.ob a.tgt
  let B := V.η.ob b.tgt
  have red : ∀ᶠ s in df U, ∀ k t, 0 ≤ t →
      ∀ f : V.G.Arr, f.On A B → f.graph = X s →
      (vs k).Specializable t a.tgt b.tgt f ∧ ((vs k).shadow t a.tgt b.tgt f).Iso := by
    refine all_small fun k => all_small fun t => imp fun ht => ?_
    obtain ⟨v,p⟩ := places k
    have hp := hx.spec p ht
    let A' := (vs k).red t a.tgt
    let B' := (vs k).red t b.tgt
    let spec := (vs k).spec t (Ob.plus a.tgt b.tgt)
    filter_upwards [
      obs_eq agree (fun x => V.charge ((A'.fst B').map (spec x)))
        (hp.map a (f := A'.fst B') (by rw [redSum]; exact ⟨rfl,rfl⟩)).obs (h.red_fst k ht),
      obs_eq agree (fun x => V.charge ((A'.snd B').map (spec x)))
        (hp.map b (f := A'.snd B') (by rw [redSum]; exact ⟨rfl,rfl⟩)).obs (h.red_snd k ht)
      ] with s hf hs f on graph
    have hd : V.d A' = V.d B' := by
      unfold A' B'
      rw [(vs k).d_red ht h.left, (vs k).d_red ht h.right, h.rk]
    have host := hp.le s
    rw [redSum] at host
    have l := specLen p.right ht h.left h.right on
    rw [graph] at l
    obtain ⟨g,ong,grg,iso⟩ := exists_iso V.charge.loc ((vs k).tor_red ht _).strict
      ((vs k).tor_red ht _).strict hd host l hf hs
    have hg : (vs k).Specializes t a.tgt b.tgt f g :=
      ⟨ht,h.left,h.right,on,ong,by rw [grg, graph]; rfl⟩
    rw [shadowEq hg]
    exact ⟨⟨g,hg⟩, iso⟩
  filter_upwards [
    red,
    obs_eq agree len hx.obs h.length,
    obs_eq agree (fun x => len ((A.fst B).map x)) (hx.map a (f := A.fst B) (by rw [etaSum]; exact ⟨rfl,rfl⟩)).obs h.fst,
    obs_eq agree (fun x => len ((A.snd B).map x)) (hx.map b (f := A.snd B) (by rw [etaSum]; exact ⟨rfl,rfl⟩)).obs h.snd
    ] with s red l hf hs
  have host := hx.le s
  rw [etaSum] at host
  obtain ⟨f,on,graph,iso⟩ := exists_iso (Length.loc V.G) trivial trivial h.rk host l hf hs
  exact ⟨f, ⟨h.left, h.right, on, iso,
    fun k _ ht => (red k _ ht f on graph).1, fun k _ ht => (red k _ ht f on graph).2⟩,
    graph⟩
end

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}

theorem surjTgt (L : Ultra U W V up) {T : V.C.Ob} (b : V.Bundle T) :
    ∃ a : L.BLink, a.tgt = T := by
  obtain ⟨A,l,t⟩ := L.passLaw.exists_src b
  exact ⟨⟨A,T,l,t⟩,rfl⟩

theorem natural {C : Sheet} {A B A' B' : C.Ob} {a b f g : C.Arr}
    (ha : a.On A B) (hb : b.On A' B') (hf : f.On A A') (hg : g.On B B')
    (h : (HasPlus.plus f g).map a.graph ≤ b.graph) : b.comp f = g.comp a := by
  have u : f.On a.src b.src := by rw [ha.src,hb.src]; exact hf
  have v : g.On a.tgt b.tgt := by rw [ha.tgt,hb.tgt]; exact hg
  exact ((Arr.map_graph_le_iff u v).mp h).symm
end

/- Use one selector for all indices, places, parameters, and incidence tests. -/

section
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} {L : Ultra U W V up}
variable {α : Type} {vs : α → V.Place}
variable [L.FractionLaws] [L.CutLaws] [L.ArrowLaws] [L.PlaceLaws]

theorem sat (good : IsGoodUl U) (places : ∀ k, ∃ v, L.Specializes v (vs k)) :
    IsoSat V vs := by
  constructor
  intro p I A B r h
  letI : Small.{0} p.ga := p.ga_small
  letI : Small.{0} p.ca := p.ca_small
  letI : Small.{0} p.gc := p.gc_small
  -- Represent both families.
  choose a ha using fun i => surjTgt L (h i).left
  choose b hb using fun i => surjTgt L (h i).right
  replace ha := funext ha
  replace hb := funext hb
  subst A
  subst B
  -- Plot the approximating relations.
  let ab (i) := sumB (a i) (b i)
  choose X hx agree reg using fun i => exists_plot (ab i) (h i).host (V.d (a i).tgt)
  -- Transfer naturality hypotheses.
  let A (i) := V.η.ob (a i).tgt
  let B (i) := V.η.ob (b i).tgt
  have nat : ∀ᶠ s in df U, ∀ i j (f g : p.ga),
      f.val.On (A i) (A j) →
      g.val.On (B i) (B j) →
      (∀ᶠ n in atTop, (HasPlus.plus f.val g.val).map (r i n) ≤ r j n) →
      (HasPlus.plus f.val g.val).map (X i s) ≤ X j s := by
    refine all_small fun i => all_small fun j => all_small fun f => all_small fun g =>
      imp fun hf => imp fun hg => imp fun he => ?_
    refine ((hx i).map (ab j) (f := HasPlus.plus f.val g.val)
      (by dsimp only [ab]; rw [etaSum, etaSum]; exact hf.plus hg)).distribute (hx j) ?_
    filter_upwards [agree i, agree j, he] with n hi hj hn
    rw [hi,hj]; exact hn
  let spec (k) (t) (i) := (vs k).spec t (ab i).tgt
  have red : ∀ᶠ s in df U, ∀ k t, 0 ≤ t → ∀ i j (f g : p.ca),
      f.val.On ((vs k).red t (a i).tgt) ((vs k).red t (a j).tgt) →
      g.val.On ((vs k).red t (b i).tgt) ((vs k).red t (b j).tgt) →
      (∀ᶠ n in atTop, (HasPlus.plus f.val g.val).map (spec k t i (r i n)) ≤ spec k t j (r j n)) →
      (HasPlus.plus f.val g.val).map (spec k t i (X i s)) ≤ spec k t j (X j s) := by
    refine all_small fun k => all_small fun t => imp fun ht =>
      all_small fun i => all_small fun j => all_small fun f => all_small fun g =>
      imp fun hf => imp fun hg => imp fun he => ?_
    obtain ⟨v,hv⟩ := places k
    refine (((hx i).spec hv ht).map (ab j) (f := HasPlus.plus f.val g.val)
      (by dsimp only [ab]; rw [redSum, redSum]; exact hf.plus hg)).distribute ((hx j).spec hv ht) ?_
    filter_upwards [agree i, agree j, he] with n hi hj hn
    rw [hi,hj]; exact hn
  -- Transfer incidence hypotheses.
  have inc : ∀ᶠ s in df U, ∀ i (x y : p.gc),
      (∀ c < len x.val, ∀ᶠ n in atTop, c ≤ len (r i n ⊓ (A i).box (B i) x y)) →
      len x.val ≤ len (X i s ⊓ (A i).box (B i) x y) := by
    refine all_small fun i => all_small fun x => all_small fun y => imp fun he => ?_
    have host : (A i).box (B i) x y ≤ (V.η.ob (ab i).tgt).full := by
      dsimp only [ab]
      rw [etaSum]
      exact Ob.box_le_full _ _
    refine ((hx i).inf (Plot.const _ host)).obs.ge fun c hc => ?_
    filter_upwards [agree i, he c hc] with n hi hn
    rw [hi]; exact hn
  -- Select!
  have iso : ∀ᶠ s in df U, ∀ i, ∃ f, SpecIso V vs (a i).tgt (b i).tgt f ∧ f.graph = X i s :=
    all_small fun i => extract places _ _ (h i) (hx i) (agree i)
  have : (df U).NeBot := selectorExists good _
  obtain ⟨s,iso,nat,red,inc,reg⟩ :=
    (iso.and (nat.and (red.and (inc.and (diagonalFilter.all_small reg))))).exists
  choose e iso graph using iso
  refine ⟨e, ⟨iso, ?_, ?_, ?_, ?_⟩⟩
  · intro i j f g mf mg hf hg he
    have hi := (iso i).on
    have hj := (iso j).on
    apply natural hi hj hf hg
    rw [graph i, graph j]
    exact nat i j ⟨f,mf⟩ ⟨g,mg⟩ hf hg he
  · intro i j k t f g ht mf mg hf hg he
    have si := shadowSpec ((iso i).specializable k ht)
    have sj := shadowSpec ((iso j).specializable k ht)
    apply natural si.on' sj.on' hf hg
    rw [← si.graph, ← sj.graph, graph i, graph j]
    exact red k t ht i j ⟨f,mf⟩ ⟨g,mg⟩ hf hg he
  · intro i x y mx my hx _ hl he
    apply map_eq (iso i).on (iso i).iso hx.le hl
    rw [graph i]
    exact inc i ⟨x,mx⟩ ⟨y,my⟩ he
  · intro i hd hr hge
    obtain ⟨r',ge⟩ := reg i hr hge
    rw [← graph i] at r' ge
    have rat : V.Rational _ _ _ := ⟨(iso i).left, (iso i).right, (iso i).on, r'⟩
    have int := rat.pole_le_iff.mp (sub_nonpos.mpr ge)
    exact ⟨int, (int.isom (iso i).iso hd.ge).iso_lift⟩
end

section
theorem service : IsoSatService.{1} where
  sat up L good _ vs places := by
    letI := L.fractionLaws
    letI := L.cutLaws
    letI := L.arrowLaws
    letI := L.placeLaws
    exact sat (L := L.toUltra) good places
end

end Conjectures.Bsd.Simultaneous
end

theorem Conjectures.Bsd.ClosureCohIsosatService : (Conjectures.Bsd.RadcomIsoSat.Coh.IsoSatService.{1}) := by
  exact Conjectures.Bsd.Simultaneous.service

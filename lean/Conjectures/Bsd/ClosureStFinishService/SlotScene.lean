import Conjectures.Bsd.ClosureStFinishService.SlotBase
import Conjectures.Bsd.ClosureStFinishService.Engine

/-
Binary slot split, crossing payment, MaxEval (via EngineThm + PNT),
Scene lattice, rectangles, and capped triangles.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/E/Bin, C04/Slot/{Pay,MaxRank,Scene,Rect,Cap}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.ClosureStFinishService.SlotAux
open Conjectures.Bsd.ClosureStFinishService.PNT
open Conjectures.Bsd.ClosureStFinishService.Engine

/-! ### Local helpers (avoiding CatStack collision) -/

private theorem epi_of_epi_comp' {C : Sheet} {g f : C.Arr} (h : (Arr.comp g f).Epi) : g.Epi :=
  le_antisymm g.im_le_full (by
    rw [← show (Arr.comp g f).tgt = g.tgt from rfl, ← h]
    exact Arr.im_comp_le_im g f)

private theorem map_valid' {C D : Sheet} (φ : C.Map D) [φ.Total] {X : C.Radial} (hx : X.Valid) :
    (φ.table X).Valid :=
  fun e => ⟨(φ.src_arr _).trans (congrArg φ.ob (hx e).src),
            (φ.tgt_arr _).trans (congrArg φ.ob (hx e).tgt)⟩

private theorem map_isHom' {C D : Sheet} (φ : C.Map D) [φ.Total] {X Y : C.Radial} {f : ℝ → C.Arr}
    (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid) :
    (φ.table X).IsHom (φ.table Y) (fun w => φ.arr (f w)) :=
  Table.isHom_radial
    (fun w => ⟨(φ.src_arr _).trans (congrArg φ.ob (hf.on w).src),
      (φ.tgt_arr _).trans (congrArg φ.ob (hf.on w).tgt)⟩)
    fun p u v => by
      change Arr.comp (φ.arr (f v)) (φ.arr (X.rad p u v)) =
        Arr.comp (φ.arr (Y.rad p u v)) (φ.arr (f u))
      rw [← arr_compT φ ((hx.rad p u v).tgt.trans (hf.on v).src.symm),
          ← arr_compT φ ((hf.on u).tgt.trans (hy.rad p u v).src.symm), hf.rad p u v]

private theorem ob_sum_apply' {C : Sheet} {ι : Type*} (X Y : C.Ob) (t : Finset ι)
    (f : ι → C.Arr) (x : C.El) :
    X.sum Y t f x = ∑ i ∈ t, Y.id (f i (X.id x)) := by
  change (∑ i ∈ t, (Arr.comp Y.id (Arr.comp (f i) X.id)).run) x = _
  rw [AddMonoidHom.finsetSum_apply]; rfl

private theorem ob_sumAll_apply' {C : Sheet} {ι : Type*} [Fintype ι] (X Y : C.Ob)
    (f : ι → C.Arr) (x : C.El) :
    X.sumAll Y f x = ∑ i, Y.id (f i (X.id x)) := by
  have heq : X.sumAll Y f = X.sum Y Finset.univ f :=
    congrArg (fun s : Finset ι => X.sum Y s f) (Finset.ext fun i => by simp)
  rw [heq]; exact ob_sum_apply' X Y Finset.univ f x

private theorem stack_el_ext' {C : Sheet} {ι : Type*} [Fintype ι] (s : C.Stack ι)
    {x y : C.El} (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (h : ∀ i, s.pr i x = s.pr i y) : x = y := by
  have aux : ∀ z ∈ s.total.full, ∑ i : ι, s.inc i (s.pr i z) = z := fun z hz => by
    have := congrArg (fun a : C.Arr => a z) s.sum_inc_pr
    rw [Ob.id_apply hz] at this
    rw [ob_sumAll_apply'] at this
    refine (Finset.sum_congr rfl fun i _ => ?_).trans this
    rw [Arr.comp_apply, Ob.id_apply hz, Ob.id_apply ((s.inc_on i).tgt ▸ (s.inc i).apply_mem _)]
  rw [← aux x hx, ← aux y hy]
  exact Finset.sum_congr rfl fun i _ => congrArg (s.inc i).run (h i)

private theorem stack_pr_lift_apply' {C : Sheet} {ι : Type*} [Fintype ι] (s : C.Stack ι)
    {X : C.Ob} {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) X (s.part i)) (i : ι) (x : C.El) :
    s.pr i (s.lift X f x) = f i (X.id x) := by
  change s.pr i (X.sumAll s.total (fun j => Arr.comp (s.inc j) (f j)) x) = f i (X.id x)
  rw [ob_sumAll_apply', map_sum (s.pr i).run, Finset.sum_eq_single i]
  · rw [Ob.id_apply ((s.inc_on i).tgt ▸ (s.inc i).apply_mem _)]
    have hpi := congrArg (fun a : C.Arr => a (f i (X.id x))) (s.pr_inc i)
    rw [Arr.comp_apply] at hpi
    exact hpi.trans (Ob.id_apply ((hf i).tgt ▸ (f i).apply_mem _))
  · intro j _ hji
    rw [Ob.id_apply ((s.inc_on j).tgt ▸ (s.inc j).apply_mem _)]
    have hpi := congrArg (fun a : C.Arr => a (f j (X.id x))) (s.pr_inc_ne hji.symm)
    rw [Arr.comp_apply, Ob.zero_apply] at hpi
    exact hpi
  · intro hni; exact False.elim (hni (Finset.mem_univ i))

private def stackPair {C : Sheet} (X Y : C.Ob) : C.Stack Bool where
  part b := cond b Y X
  total := X.plus Y
  inc b := cond b (X.inr Y) (X.inl Y)
  pr b := cond b (X.snd Y) (X.fst Y)
  inc_on b := by cases b <;> exact ⟨rfl, rfl⟩
  pr_on b := by cases b <;> exact ⟨rfl, rfl⟩
  pr_inc b := by
    cases b with
    | false => exact fst_comp_inl X Y
    | true => exact snd_comp_inr X Y
  pr_inc_ne {i j} hne := by
    cases i <;> cases j
    · exact False.elim (hne rfl)
    · exact fst_comp_inr X Y
    · exact snd_comp_inl X Y
    · exact False.elim (hne rfl)
  sum_inc_pr := by
    refine Arr.ext rfl rfl fun z => ?_
    rw [ob_sumAll_apply']
    have he : ∑ b : Bool, (X.plus Y).id ((Arr.comp (cond b (X.inr Y) (X.inl Y)) (cond b (X.snd Y) (X.fst Y))) ((X.plus Y).id z)) =
        (Arr.comp (X.inl Y) (X.fst Y)) z + (Arr.comp (X.inr Y) (X.snd Y)) z := by
      simp only [Fintype.sum_bool, cond_true, cond_false, add_comm]
      rw [Arr.comp_apply, Arr.comp_apply, Arr.comp_apply, Arr.comp_apply,
          show (X.plus Y).id ((X.inl Y) ((X.fst Y) ((X.plus Y).id z))) =
            (X.inl Y) ((X.fst Y) ((X.plus Y).id z)) from Ob.id_apply ((X.inl Y).apply_mem _),
          show (X.plus Y).id ((X.inr Y) ((X.snd Y) ((X.plus Y).id z))) =
            (X.inr Y) ((X.snd Y) ((X.plus Y).id z)) from Ob.id_apply ((X.inr Y).apply_mem _),
          Arr.apply_id (src_fst X Y), Arr.apply_id (src_snd X Y)]
    rw [he, ← Arr.add_apply (f := Arr.comp (X.inl Y) (X.fst Y)) (g := Arr.comp (X.inr Y) (X.snd Y)) ⟨rfl, rfl⟩,
        inl_fst_add_inr_snd]

private def stackCompare {C : Sheet} {ι : Type*} [Fintype ι] (s t : C.Stack ι) : C.Arr :=
  t.lift s.total s.pr

private theorem stack_compare_on {C : Sheet} {ι : Type*} [Fintype ι] (s t : C.Stack ι) :
    Arr.On (stackCompare s t) s.total t.total := ⟨rfl, rfl⟩

private theorem stack_pr_compare {C : Sheet} {ι : Type*} [Fintype ι] (s t : C.Stack ι)
    (ht : s.part = t.part) (i : ι) :
    Arr.comp (t.pr i) (stackCompare s t) = s.pr i := by
  have hf : ∀ j, Arr.On (s.pr j) s.total (t.part j) := fun j =>
    ⟨(s.pr_on j).src, (s.pr_on j).tgt.trans (congrFun ht j)⟩
  refine Arr.ext (by rw [Arr.src_comp]; exact (s.pr_on i).src.symm)
    (by rw [Arr.tgt_comp, (t.pr_on i).tgt, (s.pr_on i).tgt, congrFun ht i]) fun x => ?_
  rw [Arr.comp_apply, stackCompare, stack_pr_lift_apply' t hf i x, Arr.apply_id (s.pr_on i).src x]

private theorem stack_iso_compare {C : Sheet} {ι : Type*} [Fintype ι] (s t : C.Stack ι)
    (ht : s.part = t.part) : (stackCompare s t).Iso := by
  have hL : Arr.comp (stackCompare t s) (stackCompare s t) = s.total.id := by
    refine Arr.ext rfl rfl fun x => ?_
    refine stack_el_ext' s ((stackCompare t s).apply_mem _) (s.total.id.apply_mem _) fun i => ?_
    have h1 := congrArg (fun a : C.Arr => a (stackCompare s t x)) (stack_pr_compare t s ht.symm i)
    have h2 := congrArg (fun a : C.Arr => a x) (stack_pr_compare s t ht i)
    rw [Arr.comp_apply] at h1 h2
    rw [Arr.comp_apply, h1, h2]
    exact (Arr.apply_id (s.pr_on i).src x).symm
  have hR : Arr.comp (stackCompare s t) (stackCompare t s) = t.total.id := by
    refine Arr.ext rfl rfl fun y => ?_
    refine stack_el_ext' t ((stackCompare s t).apply_mem _) (t.total.id.apply_mem _) fun i => ?_
    have h1 := congrArg (fun a : C.Arr => a (stackCompare t s y)) (stack_pr_compare s t ht i)
    have h2 := congrArg (fun a : C.Arr => a y) (stack_pr_compare t s ht.symm i)
    rw [Arr.comp_apply] at h1 h2
    rw [Arr.comp_apply, h1, h2]
    exact (Arr.apply_id (t.pr_on i).src y).symm
  exact ⟨by
    rw [Arr.Mono, ← le_bot_iff]
    intro x hx
    have hx' := Arr.mem_ker.mp hx
    have hxfull : x ∈ s.total.full := hx'.1
    have := congrArg (fun a : C.Arr => a x) hL
    rw [Arr.comp_apply, hx'.2, map_zero, Ob.id_apply hxfull] at this
    exact mem_cut_bot.mpr this.symm,
  le_antisymm (stackCompare s t).im_le_full fun y hy => by
    have hyfull : y ∈ t.total.full := hy
    have := congrArg (fun a : C.Arr => a y) hR
    rw [Arr.comp_apply, Ob.id_apply hyfull] at this
    exact Arr.mem_im.mpr ⟨stackCompare t s y, (stackCompare t s).apply_mem y, this⟩⟩

private theorem stack_pr_ext {C : Sheet} {ι : Type*} [Fintype ι] (s : C.Stack ι)
    {X : C.Ob} {f g : C.Arr} (hf : Arr.On f X s.total) (hg : Arr.On g X s.total)
    (h : ∀ i, Arr.comp (s.pr i) f = Arr.comp (s.pr i) g) : f = g := by
  refine Arr.ext (hf.src.trans hg.src.symm) (hf.tgt.trans hg.tgt.symm) fun x => ?_
  refine stack_el_ext' s (hf.tgt ▸ f.apply_mem x) (hg.tgt ▸ g.apply_mem x) fun i => ?_
  have := congrArg (fun a : C.Arr => a x) (h i)
  rwa [Arr.comp_apply, Arr.comp_apply] at this

private theorem epi_im_eq_tgt' {C : Sheet} {f : C.Arr} (he : f.Epi) : f.im = f.tgt.full := he

private theorem epi_im_comp' {C : Sheet} {g f : C.Arr} (he : f.Epi) (mid : f.tgt = g.src) :
    (Arr.comp g f).im = g.im := by
  rw [Arr.im_comp, show f.im = f.tgt.full from he, mid, Arr.map_full rfl]

private theorem map_power_of_epi' {W : Coh} [W.Strict] (v : W.Place) (h : ℝ)
    {A B : W.C.Ob} {f : W.C.Arr} (hf : Arr.On f A B) (he : f.Epi) :
    f.map (v.power h A) = v.power h B := by
  rw [Coh.Place.power, ← Arr.im_comp, ← incoming_nat v hf]
  exact epi_im_comp' (epi_id_mul he (v.line (-h)))
    (by unfold Coh.Place.shiftArr Coh.Place.incoming
        rw [tgt_mul, src_mul, Ob.tgt_id, Ob.src_id, (incl_on W _ 1).src, hf.tgt])

private theorem down_self' {W : Coh} [W.Strict] (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) :
    v.down h h A = (v.red h A).id :=
  killed_reduce_eq v (killed_red v hp A)

private theorem power_zero' {W : Coh} [W.Strict] (v : W.Place) (A : W.C.Ob) :
    v.power 0 A = A.full := by
  have heq : v.power 0 A = (v.reduce 0 A).ker := (exact_reduce v 0 A).eq
  rw [heq]
  have hkl := (v.reduce 0 A).ker_le_full
  rw [src_reduce] at hkl
  refine le_antisymm hkl fun x hx => ?_
  refine Arr.mem_ker.mpr ⟨by rwa [src_reduce], ?_⟩
  have hmem := (v.reduce 0 A).apply_mem x
  rw [tgt_reduce, red_zero, Ob.full_zero, mem_cut_bot] at hmem
  exact hmem

private theorem shiftArr_zero_arr' {W : Coh} [W.Strict] (v : W.Place) (t : ℝ) (A B : W.C.Ob) :
    v.shiftArr t (A.zero B) = (v.shift t A).zero (v.shift t B) := by
  unfold Coh.Place.shiftArr Coh.Place.shift
  rw [mul_zero_arr, Ob.src_id, Ob.tgt_id]

/-! ### Binary slot split (C07/E/Bin) -/

section BinSplit
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {B L R : Box} {p : Nat.Primes}

theorem periodRF_localIso_jointRes (h : F.PeriodRF P) (hp : p ∈ P)
    {ι : Type} [Finite ι] {A : ι → Box} (part : B.Split A) (w : ℝ) :
    (W.place (some p)).LocalIso (F.jointRes B A w) := by
  cases nonempty_fintype ι
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  obtain ⟨κ, _, X, hX, i0, hi0⟩ := box_exists_period_mem B p
  obtain ⟨x0, hx0⟩ := hX.exists_part
  let Z : ι ⊕ {j : κ // j ≠ i0} → Box := Sum.elim A (fun j => X j.val)
  have hY : Box.Period p B.h Z := by
    refine ⟨⟨x0, {
      disj := fun k1 k2 hne => by
        cases k1 with
        | inl i1 =>
          cases k2 with
          | inl i2 => exact part.part.disj (fun he => hne (congrArg Sum.inl he))
          | inr j2 =>
            have hd := hx0.disj j2.property.symm
            dsimp only at hd; rw [hi0] at hd
            exact band_disj_mono_left hd (band_oc_subset_oc.mp (part_subset part.part i1))
        | inr j1 =>
          cases k2 with
          | inl i2 =>
            have hd := hx0.disj j1.property
            dsimp only at hd; rw [hi0] at hd
            exact band_disj_mono_right hd (band_oc_subset_oc.mp (part_subset part.part i2))
          | inr j2 => exact hx0.disj (fun he => hne (congrArg Sum.inr (Subtype.ext he)))
      union_oc := by
        ext t
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, ht⟩
          cases k with
          | inl i => exact hx0.union_oc ▸ Set.mem_iUnion.mpr ⟨i0, hi0.symm ▸ part_subset part.part i ht⟩
          | inr j => exact hx0.union_oc ▸ Set.mem_iUnion.mpr ⟨j.val, ht⟩
        · intro ht
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hx0.union_oc.symm ▸ ht)
          by_cases hji : j = i0
          · subst j; rw [hi0] at hj
            obtain ⟨i, hi⟩ := part_cover part.part hj
            exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
          · exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨j, hji⟩, hj⟩
    }⟩, fun k => by
      cases k with
      | inl i => exact part.thick i
      | inr j => exact hX.thick j.val⟩
  have hle : ∀ i, A i ≤ B := fun i =>
    ⟨band_oc_subset_oc.mp (part_subset part.part i), (part.thick i).le⟩
  have hloc : (W.place (some p)).LocalEpi (F.jointRes B A w) := by
    intro d hd
    let Rm := tapeLeftMap ((W.place (some p)).tape d)
    have vb := h.valid.slot B
    have va := valid_slotsRadial F A
    refine isHom_epi_of_tail (map_isHom' Rm (jointRes_hom h.toRFLaws B A) vb va)
      (map_valid' Rm vb) (map_valid' Rm va)
      (periodRF_isoRad h hp B hq ne.symm hd)
      (slots_isoRad h.valid Rm A q (fun i => periodRF_isoRad h hp (A i) hq ne.symm hd)) ?_ w
    refine (eventually_ge_atTop (B.h * logPrime p)).mono fun u hu => ?_
    have heq : Arr.comp (Rm.arr (F.jointRes B A u)) (Rm.arr (F.eval B u)) = Rm.arr (F.joint A u) := by
      rw [← arr_compT Rm ((h.valid.eval B u).tgt.trans (F.jointRes_on B A u).src.symm),
          jointRes_eval h.toRFLaws hle u]
    exact epi_of_epi_comp' (show (Arr.comp (Rm.arr (F.jointRes B A u)) (Rm.arr (F.eval B u))).Epi by
      rw [heq]
      exact epi_arr_joint_sub h.valid Rm
        (periodRF_localEpi_joint h hp hY hu d hd) Sum.inl Sum.inl_injective)
  exact localEpi_localIso hloc (F.jointRes_on B A w) (h.bundle_S B w)
    (baseRF_bundle_slots h.toBaseRF A w)
    (by rw [h.rank_S, baseRF_rank_slots h.toBaseRF, box_split_sum_mass part])

theorem periodRF_localIso_res_pair (h : F.PeriodRF P) (hp : p ∈ P)
    (s : BoxBin B L R) (w : ℝ) :
    (W.place (some p)).LocalIso ((F.res B L w).pair (F.res B R w)) := by
  let A : Bool → Box := fun i => cond i R L
  let t : W.C.Stack Bool := stackPair (F.S L w) (F.S R w)
  have ht : (F.slots A w).part = t.part := by funext i; cases i <;> rfl
  have e : (F.res B L w).pair (F.res B R w) =
      Arr.comp (stackCompare (F.slots A w) t) (F.jointRes B A w) := by
    refine stack_pr_ext t (pair_on (h.valid.res B L w) (h.valid.res B R w))
      ((stack_compare_on (F.slots A w) t).comp (F.jointRes_on B A w)) ?_
    intro i
    rw [← Arr.comp_assoc, stack_pr_compare (F.slots A w) t ht i, pr_jointRes h.valid B A w i]
    have hsrc : (F.res B L w).src = (F.res B R w).src :=
      (h.valid.res B L w).src.trans (h.valid.res B R w).src.symm
    cases i with
    | false =>
      change Arr.comp ((F.S L w).fst (F.S R w)) ((F.res B L w).pair (F.res B R w)) = F.res B L w
      rw [← (h.valid.res B L w).tgt, ← (h.valid.res B R w).tgt]
      exact fst_comp_pair hsrc
    | true =>
      change Arr.comp ((F.S L w).snd (F.S R w)) ((F.res B L w).pair (F.res B R w)) = F.res B R w
      rw [← (h.valid.res B L w).tgt, ← (h.valid.res B R w).tgt]
      exact snd_comp_pair hsrc
  rw [e]
  exact localIso_comp (localIso_of_iso _ (stack_iso_compare (F.slots A w) t ht))
    (periodRF_localIso_jointRes h hp s.split w)
    ((F.jointRes_on B A w).tgt.trans (stack_compare_on (F.slots A w) t).src.symm)

end BinSplit

/-! ### Crossing payment and MaxEval (C04/Slot/{Pay,MaxRank}) -/

section PayMaxRank
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

theorem sharpRF_deg_cut_le_period (h : F.SharpRF P) {p : Nat.Primes} (hp : p ∈ P)
    {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) {Y : W.G.Cut}
    (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤ W.d (F.S B (B.h * logPrime p)) + w * B.nuHi * len Y := by
  let u := B.h * logPrime p
  have he : (W.η.arr (F.eval B u)).Epi :=
    localEpi_generic (periodRF_localEpi_eval h.toPeriodRF hp (le_refl u)) (h.valid.eval B u).tgt (h.bundle_S B u)
  have s := h.sharp B hp hw
  have hy' := isogeny_reg_comap s.toIsogeny hy
  have move' : (W.η.arr ((F.slot B).rad p u w)).map ((W.η.arr ((F.slot B).rad p u w)).comap Y) = Y :=
    arr_map_comap_of_le _ (s.generic.2.symm ▸ by rw [W.η.tgt_arr, ((h.valid.slot B).rad p u w).tgt]; exact hy.le)
  have hi := (sharp_deg_interval s (bundle_reg_bot (h.bundle_S B u)) hy' bot_le
    (Arr.map_bot _) move').2
  rw [W.place_weight, one_mul, bundle_deg_bot (h.bundle_S B u),
      bundle_deg_bot (h.bundle_S B w), sub_zero, sub_zero, Cut.len_bot, sub_zero,
      ← Arr.Mono.len_map s.generic.1 (by rw [W.η.src_arr, s.on.src]; exact hy'.le),
      move'] at hi
  have hle := baseRF_deg_S_le h.toBaseRF he hy'
  have hd : B.highDepth p (w - u) = w * B.nuHi := by
    rw [Box.highDepth]; dsimp [u]; ring
  rw [hd] at hi
  linarith

theorem weakRF_pay_cross (h : F.WeakRF P) {w : ℝ} {X : W.G.Cut}
    (hx : W.Reg (F.T w) X) {B A : Box} (le : X ≤ F.evalKer B w)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) (c : Box.Cross p d B A) :
    d * len ((W.η.arr (F.eval A w)).map X) ≤
      placeTotalCutDefect (W.place (some p)) (F.eval A w) X ⊥ := by
  have hzero : (W.η.arr (F.eval B w)).map X = ⊥ :=
    (Arr.map_eq_bot_iff (by rw [W.η.src_arr, (h.valid.eval B w).src]; exact hx.le)).mpr le
  have hvan := dom_map_spec (v := W.place (some p)) ⟨hx.toHost, Or.inr hx⟩ hd
    ⟨(bundle_reg_bot (h.bundle_S B w)).toHost, Or.inr (bundle_reg_bot (h.bundle_S B w))⟩
    (h.valid.eval B w) (show (W.η.arr (F.eval B w)).map X ≤ ⊥ from hzero.le)
  rw [place_spec_bot (W.place (some p)) hd (h.bundle_S B w), le_bot_iff] at hvan
  refine le_trans ?_ (cutDefect_le_total (W.place (some p)) (h.valid.eval A w) hx
    (bundle_reg_bot (h.bundle_S A w)) hd)
  rw [placeCutDefect_eq (W.place (some p)) d (h.valid.eval A w), W.place_weight, one_mul,
      ← (weakRF_isCross h hp hd c).eval w,
      Arr.map_comp, hvan, Arr.map_bot,
      place_spec_bot (W.place (some p)) hd (h.bundle_S A w)]
  simp only [gap, Charge.gap, inf_bot_eq, Cut.len_bot, W.charge.zero, sub_zero, le_rfl]

theorem weakRF_eval_cutLoss_le (h : F.WeakRF P) {w : ℝ} {X : W.G.Cut}
    (hx : W.Reg (F.T w) X) (A : Box) :
    cohCutLoss W (F.eval A w) X ⊥ ≤
      -W.deg (F.T w) X + W.deg (F.S A w) ((W.η.arr (F.eval A w)).map X) := by
  rw [cohCutLoss_eq W (h.valid.eval A w), sup_bot_eq, Arr.comap_bot,
      bundle_deg_bot (h.bundle_S A w)]
  have k := (h.tape.neutral w).le (reg_inf hx (bundle_reg_ker (h.bundle_T w) (h.valid.eval A w).src))
  linarith

theorem weakRF_thin_cut (h : F.WeakRF P) {w : ℝ} (hw : 0 < w) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, ∀ A : Box, A.h < h₀ →
      ∀ Y, W.Reg (F.S A w) Y →
      W.deg (F.S A w) Y ≤ A.nuLo * (w * len Y + C * A.mass * (A.ell + A.allowance)) := by
  obtain ⟨p, hp⟩ := P.exists_mem
  obtain ⟨K, hK, hb⟩ := weakRF_bound_pos h
  have lp := SeedC04.logPrime_pos p
  have nn := rf_ρ_nonneg F
  let M := max w (logPrime p + K)
  have wM : w ≤ M := le_max_left _ _
  have lM : logPrime p + K ≤ M := le_max_right _ _
  refine ⟨w / logPrime p, by positivity, 2 * F.ρ * M, fun A ha Y y => ?_⟩
  have hy : len Y ≤ F.ρ * A.mass := by
    rw [← h.rank_S A w]; exact len_mono y.le
  have yn := Cut.len_nonneg Y
  have an := A.allowance_nonneg
  have hMnn : 0 ≤ M := hw.le.trans wM
  have hnuLo_nn : 0 ≤ A.nuLo := A.nuLo_pos.le
  have hell_nn : 0 ≤ A.ell := A.band.ell_pos.le
  have e : A.h * logPrime p + K * A.allowance ≤ A.allowance * M := calc
    A.h * logPrime p + K * A.allowance ≤ A.allowance * logPrime p + K * A.allowance := by
      gcongr; exact A.h_le_allowance
    _ = A.allowance * (logPrime p + K) := by ring
    _ ≤ A.allowance * M := by gcongr
  refine (sharpRF_deg_cut_le_period h.toSharpRF hp ((lt_div_iff₀ lp).mp ha).le y).trans ?_
  calc W.d (F.S A (A.h * logPrime p)) + w * A.nuHi * len Y
      ≤ F.ρ * (2 * A.nuLo * A.mass) * (A.allowance * M) +
          w * (A.nuLo * (1 + 2 * A.ell)) * len Y := by
        apply add_le_add
        · refine (hb A _).trans ?_
          have hvol := box_vol_le_two_mul A
          have h1 : F.ρ * A.vol ≤ F.ρ * (2 * A.nuLo * A.mass) :=
            mul_le_mul_of_nonneg_left hvol nn
          have h2 : 0 ≤ A.h * logPrime p + K * A.allowance := by
            have := A.h_nonneg; nlinarith [lp, hK, an]
          have h3 : 0 ≤ F.ρ * (2 * A.nuLo * A.mass) := by
            have := A.mass_nonneg; nlinarith [nn, hnuLo_nn]
          exact mul_le_mul h1 e h2 h3
        · have hnh := (band_nuHi_lt A.band).le
          have hw_nn : 0 ≤ w := hw.le
          gcongr
    _ = A.nuLo * (w * len Y + 2 * A.ell * w * len Y +
          2 * F.ρ * A.mass * A.allowance * M) := by ring
    _ ≤ A.nuLo * (w * len Y + 2 * A.ell * M * (F.ρ * A.mass) +
          2 * F.ρ * A.mass * A.allowance * M) := by gcongr
    _ = A.nuLo * (w * len Y + 2 * F.ρ * M * A.mass * (A.ell + A.allowance)) := by ring

open Classical in
private def mrPlaces (P : GoodSet) : Places Nat.Primes Unit where
  P := logPrime
  price p := if p ∈ P then pWeight p else 0
  step _ := id

private theorem mrWindows (P : GoodSet) : Windows (mrPlaces P) := by
  intro a b L U r h hr
  have lt : r < (U - L) * 1 := by
    simp only [Fintype.card_unit, Nat.cast_one, div_one] at hr
    linarith
  filter_upwards [(logDensity_pWeight.tendsto_Icc h.le).eventually (le_mem_nhds lt),
    eventually_logWindow (s := Set.Icc L U) bddBelow_Icc P.eventually_mem] with X sum good
  refine ⟨logWindow X (Set.Icc L U), fun p hp => ?_, sum.trans ?_⟩
  · obtain ⟨l, u⟩ := (mem_logWindow bddAbove_Icc).mp hp
    have hl : X + L ≤ logPrime p := by linarith [show L ≤ logPrime p - X from l]
    have hu : logPrime p ≤ X + U := by linarith [show logPrime p - X ≤ U from u]
    exact ⟨Subsingleton.elim _ _, hl, hu⟩
  · exact (Finset.sum_congr rfl fun p hp => by simp [mrPlaces, good p hp]).le

private abbrev MrSpace (F : W.C.RF) (w : ℝ) := OrderDual (Set.Iic (W.η.ob (F.T w)).full)
private def mrVal {F : W.C.RF} {w : ℝ} (x : MrSpace F w) : W.G.Cut := (OrderDual.ofDual x).val
private def mrSize (F : W.C.RF) (w : ℝ) (x : MrSpace F w) : ℝ := W.r (F.T w) - len (mrVal x)

private theorem mrGain {F : W.C.RF} {w : ℝ} (x y : MrSpace F w) :
    mrSize F w (x ⊔ y) - mrSize F w y = gap (mrVal y) (mrVal x) := by
  rw [mrSize, mrSize, gap, inf_comm, show mrVal (x ⊔ y) = mrVal x ⊓ mrVal y from rfl]; ring

private def mrPkt (h : F.WeakRF P) (w : ℝ) (A : Box) (_ : Unit) : MrSpace F w :=
  OrderDual.toDual ⟨F.evalKer A w, (bundle_reg_ker (h.bundle_T w) (h.valid.eval A w).src).le⟩

private theorem mrSpan_val {ι : Type} [Fintype ι] (h : F.WeakRF P) (w : ℝ)
    (B : ι → Box) (b : ι → Unit) :
    mrVal (Finset.univ.sup fun i => mrPkt h w (B i) (b i)) = (W.η.arr (F.joint B w)).ker := by
  let y := Finset.univ.sup fun i => mrPkt h w (B i) (b i)
  have iff := ker_arr_joint_iff h.valid W.η B w
  obtain ⟨hy, sub⟩ := (iff _).mp le_rfl
  apply le_antisymm
  · exact (iff _).mpr ⟨(OrderDual.ofDual y).property, fun i =>
      show mrPkt h w (B i) (b i) ≤ y from
        Finset.le_sup (f := fun j => mrPkt h w (B j) (b j)) (Finset.mem_univ i)⟩
  · exact show y ≤ OrderDual.toDual ⟨_, hy⟩ from Finset.sup_le fun i _ => sub i

private theorem mrSpan_size {ι : Type} [Fintype ι] (h : F.WeakRF P) (w : ℝ)
    (B : ι → Box) (b : ι → Unit) :
    mrSize F w (Finset.univ.sup fun i => mrPkt h w (B i) (b i)) =
      len (W.η.arr (F.joint B w)) := by
  rw [mrSize, mrSpan_val, sub_eq_iff_eq_add, Arr.len_add_ker, W.η.src_arr, (F.joint_on B w).src]; rfl

private theorem mrSup_unit {κ : Type} {L : Type*} [Fintype κ] [SemilatticeSup L] [OrderBot L]
    (g : κ → Unit → L) :
    (Finset.univ.sup fun q : κ × Unit => g q.1 q.2) = (Finset.univ.sup fun i => g i ()) :=
  le_antisymm
    (Finset.sup_le fun q _ => Finset.le_sup (f := fun i => g i ()) (Finset.mem_univ q.1))
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun q : κ × Unit => g q.1 q.2) (Finset.mem_univ (i, ())))

structure MaxEval (F : W.C.RF) : Prop where
  joint_epi {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j => (B i).band.Disj (B j).band)
    (mass : ∑ i, (B i).mass ≤ w) : (W.η.arr (F.joint B w)).Epi
  joint_mono {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j => (B i).band.Disj (B j).band)
    (mass : w ≤ ∑ i, (B i).mass) : (W.η.arr (F.joint B w)).Mono
  eval_epi {B : Box} {w : ℝ} (mass : B.mass ≤ w) : (W.η.arr (F.eval B w)).Epi
  eval_mono {B : Box} {w : ℝ} (mass : w ≤ B.mass) : (W.η.arr (F.eval B w)).Mono

theorem weakRF_maxEval (h : F.WeakRF P) : MaxEval F := by
  have jlen : ∀ {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box},
      Pairwise (fun i j => (B i).band.Disj (B j).band) →
      len (W.η.arr (F.joint B w)) = F.ρ * min (max w 0) (∑ i, (B i).mass) := by
    intro w ι _ B disj
    rcases le_or_gt w 0 with hw | hw
    · have hi := (W.η.arr (F.joint B w)).len_le_src
      rw [W.η.src_arr, (F.joint_on B w).src,
          show (W.η.ob (F.T w)).rk = W.r (F.T w) from rfl, h.rank_T, max_eq_right hw, mul_zero] at hi
      rw [max_eq_right hw, min_eq_left (Finset.sum_nonneg fun _ _ => Box.mass_nonneg _), mul_zero]
      exact le_antisymm hi (Cut.len_nonneg _)
    · rw [← mrSpan_size h w B (fun _ => ()), max_eq_left hw.le]
      have paid : Paid (mrPlaces P) F.ρ w (mrSize F w) (mrPkt h w) := {
        rho_nonneg := rf_ρ_nonneg F
        width_pos := hw
        bot := sub_self _
        mono := fun _ _ e => sub_le_sub_left (len_mono e) _
        diminishing := fun x y z e => by
          rw [mrGain, mrGain, gap_eq_sup, gap_eq_sup]
          exact sub_le_sub (len_mono (sup_le_sup e le_rfl)) le_rfl
        bound := fun x => by
          rw [mrSize, h.rank_T, max_eq_left hw.le]
          simpa using sub_le_self (F.ρ * w) (Cut.len_nonneg (mrVal x))
        packet_le := fun A _ => by
          let f := W.η.arr (F.eval A w)
          change W.r (F.T w) - len f.ker ≤ _
          rw [show W.r (F.T w) = f.src.rk by rw [W.η.src_arr, (h.valid.eval A w).src]; rfl,
              ← f.len_add_ker, add_sub_cancel_right, ← h.rank_S A w,
              show W.r (F.S A w) = f.tgt.rk by rw [W.η.tgt_arr, (h.valid.eval A w).tgt]; rfl]
          exact f.len_le_tgt
        periods := fun r => by
          have htend : Tendsto logPrime cofinite atTop :=
            tendsto_atTop.mpr fun B => by
              filter_upwards [(finite_logPrime_le B).compl_mem_cofinite] with p hp
              exact le_of_not_ge hp
          obtain ⟨p, hp, gt⟩ := (P.eventually_mem.and (htend.eventually (eventually_ge_atTop r))).exists
          refine ⟨logPrime p, gt, fun x κ _ f part => ?_⟩
          let Bs : κ → Box := fun i => (f i).box (w / logPrime p)
          have hp' := SeedC04.logPrime_pos p
          have pr : Box.Period p (w / logPrime p) Bs :=
            ⟨⟨x, part⟩, fun _ => max_eq_left (by positivity)⟩
          have iso := periodRF_iso_period h.toBaseRF hp pr
          rw [div_mul_cancel₀ _ hp'.ne'] at iso
          rw [mrSup_unit (fun i => mrPkt h w (Bs i)), mrSpan_size h w Bs (fun _ => ()),
              Arr.Mono.len_eq iso.1, W.η.src_arr, (F.joint_on Bs w).src,
              show (W.η.ob (F.T w)).rk = W.r (F.T w) from rfl, h.rank_T, max_eq_left hw.le]
          simp
        pays := fun {κ} _ Bs bs => by
          let Y := Finset.univ.sup fun i => mrPkt h w (Bs i) (bs i)
          have hy : W.Reg (F.T w) (mrVal Y) := by
            unfold Y; rw [mrSpan_val]
            exact bundle_reg_ker (h.bundle_T w) (F.joint_on Bs w).src
          obtain ⟨h₀, pos, C, thin⟩ := weakRF_thin_cut h hw
          refine ⟨h₀, pos, C, -W.deg (F.T w) (mrVal Y), fun A _ hA s H matchings => ?_⟩
          have gain_eq : mrSize F w (mrPkt h w A () ⊔ Y) - mrSize F w Y =
              len ((W.η.arr (F.eval A w)).map (mrVal Y)) := by
            rw [mrGain, gap, Arr.len_map (by rw [W.η.src_arr, (h.valid.eval A w).src]; exact hy.le)]
            rfl
          dsimp only
          rw [gain_eq, Finset.mul_sum]
          refine le_trans ?_ ((weakRF_eval_cutLoss_le h hy A).trans
            (add_le_add le_rfl (thin A hA _ (reg_map hy (h.bundle_S A w) (h.valid.eval A w)))))
          have cop : Pairwise fun p q : Nat.Primes => (W.place (some p)).Coprime (W.place (some q)) :=
            fun _ _ ne => W.coprime (by simpa)
          refine le_trans (Finset.sum_le_sum fun p hp => ?_)
            (sum_totalCutDefect_le (fun p : Nat.Primes => W.place (some p)) cop
              (h.valid.eval A w) hy (bundle_reg_bot (h.bundle_S A w)) s)
          by_cases good : p ∈ P
          · obtain ⟨i, ⟨cross, lt, _⟩, hei⟩ := matchings p hp
            have incl : mrVal Y ≤ F.evalKer (Bs i) w :=
              show mrPkt h w (Bs i) (bs i) ≤ Y from
                Finset.le_sup (f := fun j => mrPkt h w (Bs j) (bs j)) (Finset.mem_univ i)
            refine le_trans ?_ (weakRF_pay_cross h hy incl good (boxWindowDepth_nonneg lt.le p)
              (cross_boxWindow lt.le (mem_boxWindow.mpr cross)))
            rw [hei, show (mrPlaces P).price p = pWeight p by simp [mrPlaces, good], boxWindowDepth]
            exact le_of_eq (by ring)
          · rw [show (mrPlaces P).price p = 0 by simp [mrPlaces, good], mul_zero, mul_zero]
            exact totalCutDefect_nonneg (W.place (some p)) (h.valid.eval A w) hy (bundle_reg_bot (h.bundle_S A w))
      }
      simpa using engineThm.full (mrWindows P) paid B (fun _ => ()) (fun _ _ ne _ => disj ne)
  have jepi : ∀ {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box},
      Pairwise (fun i j => (B i).band.Disj (B j).band) →
      ∑ i, (B i).mass ≤ w → (W.η.arr (F.joint B w)).Epi := fun {w ι _ B} disj hw => by
    apply Arr.epi_of_le
    rw [jlen disj, min_eq_right (hw.trans (le_max_left _ _)),
        W.η.tgt_arr, (F.joint_on B w).tgt,
        show (W.η.ob (F.slots B w).total).rk = W.r (F.slots B w).total from rfl,
        baseRF_rank_slots h.toBaseRF]
  have jmono : ∀ {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box},
      Pairwise (fun i j => (B i).band.Disj (B j).band) →
      w ≤ ∑ i, (B i).mass → (W.η.arr (F.joint B w)).Mono := fun {w ι _ B} disj hw => by
    apply Arr.mono_of_le
    rw [jlen disj, min_eq_left (max_le hw (Finset.sum_nonneg fun _ _ => Box.mass_nonneg _)),
        W.η.src_arr, (F.joint_on B w).src,
        show (W.η.ob (F.T w)).rk = W.r (F.T w) from rfl, h.rank_T]
  exact {
    joint_epi := jepi
    joint_mono := jmono
    eval_epi := fun {B w} hw => epi_arr_eval h.valid W.η
      (jepi (B := fun _ : Unit => B) (by simp [Pairwise]) (by simpa)) ()
    eval_mono := fun {B w} hw => by
      have m := jmono (w := w) (B := fun _ : Unit => B) (by simp [Pairwise]) (by simpa)
      rw [Arr.Mono, ← le_bot_iff, ← m, ker_arr_joint_iff h.valid W.η]
      exact ⟨(bundle_reg_ker (h.bundle_T w) (h.valid.eval B w).src).le, fun _ => le_rfl⟩
  }

end PayMaxRank

/-! ### Overlap area, Mask, Scene, Rect, Cap -/

namespace Overlap

def area (t a : ℝ) : ℝ := t * a - a ^ 2 / 2

theorem area_nonneg {t a : ℝ} (ha : 0 ≤ a) (h : a ≤ t) : 0 ≤ area t a := by
  unfold area; nlinarith

private theorem squeeze {a K : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ a → g y - g x ≤ K * (y - x) ^ 2) :
    g a - g 0 ≤ 0 := by
  have step : ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ a →
      g y - g x ≤ K * (y - x) ^ 2 * (1 / 2) ^ n := by
    intro n; induction n with
    | zero => intro x y hx xy hy; simpa using h x y hx xy hy
    | succ n ih =>
      intro x y hx xy hy
      have p := ih x ((x + y) / 2) hx (by linarith) (by linarith)
      have q := ih ((x + y) / 2) y (by linarith) (by linarith) hy
      rw [pow_succ _ n]; linarith
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (K * (a - 0) ^ 2)
  rw [mul_zero] at lim
  exact ge_of_tendsto' lim fun n => step n _ _ le_rfl ha le_rfl

theorem area_upper {a k t : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ a → f y - f x ≤ k * (t - x) * (y - x)) :
    f a - f 0 ≤ k * area t a := by
  have step := squeeze (K := k / 2) ha (fun x => f x - k * area t x)
    fun x y hx xy hy => by unfold area; linarith [h x y hx xy hy]
  unfold area at *; linarith

theorem area_lower {a k t : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ a → k * (t - y) * (y - x) ≤ f y - f x) :
    k * area t a ≤ f a - f 0 := by
  have step := squeeze (K := k / 2) ha (fun x => k * area t x - f x)
    fun x y hx xy hy => by unfold area; linarith [h x y hx xy hy]
  unfold area at *; linarith

structure Mask (α : Type*) [Lattice α] where
  low : α → ℝ
  high : α → ℝ
  le (x) : low x ≤ high x
  mono_low : Monotone low
  mono_high : Monotone high
  sup_low (x y) : low x + low y ≤ low (x ⊔ y) + low (x ⊓ y)
  sup_high (x y) : high (x ⊔ y) + high (x ⊓ y) ≤ high x + high y

namespace Mask
variable {α : Type*} [Lattice α] (m : Mask α)
def Has (x : α) (a : ℝ) : Prop := m.low x = a ∧ m.high x = a
def Tight (x : α) : Prop := m.low x = m.high x
theorem has {x : α} {a : ℝ} (l : a ≤ m.low x) (u : m.high x ≤ a) : m.Has x a :=
  ⟨le_antisymm ((m.le x).trans u) l, le_antisymm u (l.trans (m.le x))⟩
theorem Has.tight {m : Mask α} {x : α} {a : ℝ} (h : m.Has x a) : m.Tight x := h.1.trans h.2.symm
theorem Tight.val {m : Mask α} {x y : α} (hx : m.Tight x) (hy : m.Tight y) :
    m.low x + m.low y = m.low (x ⊔ y) + m.low (x ⊓ y) :=
  le_antisymm (m.sup_low x y)
    ((add_le_add (m.le _) (m.le _)).trans (by rw [hx, hy]; exact m.sup_high x y))
end Mask

structure Scene (W : Coh) [W.Here] where
  complete : W.TorComplete
  F : W.C.RF
  P : GoodSet
  ok : F.PeriodRF P
  p : Nat.Primes
  good : p ∈ P
  lower : LowerDepth F p
  slope (B : Box) (u v : ℝ) : u ≤ v → W.d (F.S B v) - W.d (F.S B u) ≤ F.ρ * B.vol * (v - u)
  M : Box
  D : ℝ
  nn : 0 ≤ D

namespace Scene
variable {W : Coh} [W.Here] (s : Scene W)

abbrev lip : ℝ := logPrime s.p
abbrev pl : W.Place := W.place (some s.p)
abbrev room (w : ℝ) : W.C.Ob := s.pl.red s.D (s.F.S s.M w)
theorem pos : 0 < s.lip := SeedC04.logPrime_pos s.p
theorem tor (w : ℝ) : W.Tor (s.room w) := tor_red s.pl s.nn _

abbrev L (w : ℝ) := OrderDual (Set.Iic (s.room w).full)

private theorem charge_gap_eq_sup {C : Sheet} (q : C.Charge) (a b : C.Cut) :
    q.gap a b = q (a ⊔ b) - q b := by
  have hv := q.val a b
  change q a - q (a ⊓ b) = q (a ⊔ b) - q b
  linarith

private theorem charge_gap_of_le {C : Sheet} (q : C.Charge) {a b : C.Cut}
    (hab : a ≤ b) : q.gap a b = 0 ∧ q.gap b a = q b - q a :=
  ⟨by rw [charge_gap_eq_sup, sup_eq_right.mpr hab, sub_self],
   by rw [charge_gap_eq_sup, sup_eq_left.mpr hab]⟩

private theorem charge_d1_of_le {C : Sheet} (q : C.Charge) {a b : C.Cut}
    (hab : a ≤ b) : q.d1 a b = q b - q a := by
  have ⟨h1, h2⟩ := charge_gap_of_le q hab
  change q.gap a b + q.gap b a = q b - q a
  rw [h1, h2, zero_add]

private theorem charge_gap_nn {C : Sheet} (q : C.Charge) {top a b : C.Cut}
    (hs : q.Strict top) (ha : a ≤ top) (hb : b ≤ top) : 0 ≤ q.gap a b := by
  rw [charge_gap_eq_sup]
  exact sub_nonneg.mpr (charge_strict_mono_le hs (sup_le ha hb) le_sup_right)

private theorem charge_gap_le_d1 {C : Sheet} (q : C.Charge) {top a b : C.Cut}
    (hs : q.Strict top) (ha : a ≤ top) (hb : b ≤ top) : q.gap a b ≤ q.d1 a b := by
  have := charge_gap_nn q hs hb ha
  change q.gap a b ≤ q.gap a b + q.gap b a; linarith

private theorem charge_d1_comm {C : Sheet} (q : C.Charge) (a b : C.Cut) :
    q.d1 a b = q.d1 b a := by
  change q.gap a b + q.gap b a = q.gap b a + q.gap a b; ring

private theorem charge_val_diff {C : Sheet} (q : C.Charge) {top a b : C.Cut}
    (hs : q.Strict top) (ha : a ≤ top) (hb : b ≤ top) : q a - q b ≤ q.d1 a b := by
  have hv := q.val a b
  have h1 := charge_gap_le_d1 q hs ha hb
  have h2 : q (a ⊓ b) ≤ q b := charge_strict_mono_le hs hb inf_le_right
  rw [charge_gap_eq_sup] at h1
  linarith

private theorem exists_glb {w : ℝ} (S : Set (s.L w)) : ∃ x, IsGLB S x := by
  have hcomp : W.charge.CompleteOn (s.room w).full := s.complete.completeOn (s.tor w)
  have hstrict : W.charge.Strict (s.room w).full := hcomp.strict
  let top : W.C.Cut := (s.room w).full
  let valOf : S → W.C.Cut := fun a => (OrderDual.ofDual a.val).val
  have hval_le : ∀ a : S, valOf a ≤ top := fun a => (OrderDual.ofDual a.val).property
  let Fset : Set ℝ := (fun t : Finset S => W.charge (t.sup valOf)) '' Set.univ
  have hFne : Fset.Nonempty := ⟨W.charge ⊥, ∅, trivial, by simp⟩
  have hFbdd : BddAbove Fset := ⟨W.charge top, by
    rintro _ ⟨t, _, rfl⟩
    exact charge_strict_mono_le hstrict le_rfl (Finset.sup_le fun a _ => hval_le a)⟩
  let M : ℝ := sSup Fset
  have hchain : ∀ n : ℕ, ∃ t : Finset S, M - 1 / ((n : ℝ) + 1) < W.charge (t.sup valOf) := fun n => by
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨t, _, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hFne hlt
    exact ⟨t, ht⟩
  classical
  let seqT : ℕ → Finset S := fun n =>
    Nat.rec (hchain 0).choose (fun k prev => prev ∪ (hchain (k + 1)).choose) n
  let seq : ℕ → W.C.Cut := fun n => (seqT n).sup valOf
  have hseq_le : ∀ n : ℕ, seq n ≤ top := fun n => Finset.sup_le fun a _ => hval_le a
  have hmono : Monotone seq := monotone_nat_of_le_succ fun n =>
    Finset.sup_mono Finset.subset_union_left
  have hbound : ∀ n : ℕ, M - 1 / ((n : ℝ) + 1) < W.charge (seq n) := by
    intro n
    induction n with
    | zero => exact (hchain 0).choose_spec
    | succ k _ =>
      refine lt_of_lt_of_le (hchain (k + 1)).choose_spec ?_
      exact charge_strict_mono_le hstrict (hseq_le (k + 1))
        (Finset.sup_mono Finset.subset_union_right)
  have hleM : ∀ n : ℕ, W.charge (seq n) ≤ M := fun n => le_csSup hFbdd ⟨seqT n, trivial, rfl⟩
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, W.charge.d1 (seq m) (seq n) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hltN : 1 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hN
      nlinarith
    have hNa : M - 1 / ((N : ℝ) + 1) < W.charge (seq N) := hbound N
    rcases le_total m n with hmn | hnm
    · rw [charge_d1_of_le W.charge (hmono hmn)]
      have h1 := charge_strict_mono_le hstrict (hseq_le m) (hmono hm)
      have h2 := hleM n
      linarith
    · rw [charge_d1_comm, charge_d1_of_le W.charge (hmono hnm)]
      have h1 := charge_strict_mono_le hstrict (hseq_le n) (hmono hn)
      have h2 := hleM m
      linarith
  obtain ⟨z, hz_le, hz⟩ := hcomp.complete seq hseq_le hcauchy
  have hd1_nn : ∀ n : ℕ, 0 ≤ W.charge.d1 (seq n) z := fun n => by
    have h1 := charge_gap_nn W.charge hstrict (hseq_le n) hz_le
    have h2 := charge_gap_nn W.charge hstrict hz_le (hseq_le n)
    change 0 ≤ W.charge.gap (seq n) z + W.charge.gap z (seq n); linarith
  have hcz : W.charge z = M := by
    have hlim : Tendsto (fun n : ℕ => W.charge (seq n)) atTop (𝓝 (W.charge z)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hz) ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hd : W.charge.d1 (seq n) z < ε := by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd1_nn n)] at this
      rw [Real.dist_eq, abs_lt]
      have h1 := charge_val_diff W.charge hstrict (hseq_le n) hz_le
      have h2 := charge_val_diff W.charge hstrict hz_le (hseq_le n)
      rw [charge_d1_comm] at h2
      exact ⟨by linarith, by linarith⟩
    have hlimM : Tendsto (fun n : ℕ => W.charge (seq n)) atTop (𝓝 M) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by
          have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using h0.const_sub M)
        tendsto_const_nhds (fun n => (hbound n).le) hleM
    exact tendsto_nhds_unique hlim hlimM
  have hupper : ∀ a ∈ S, (OrderDual.ofDual a).val ≤ z := fun a ha => by
    let xa : W.C.Cut := (OrderDual.ofDual a).val
    have hxa_le : xa ≤ top := (OrderDual.ofDual a).property
    have hsup_le : ∀ n : ℕ, W.charge (seq n ⊔ xa) ≤ M := fun n => by
      have heq : seq n ⊔ xa = (insert ⟨a, ha⟩ (seqT n)).sup valOf := by
        change (seqT n).sup valOf ⊔ valOf ⟨a, ha⟩ = _
        rw [Finset.sup_insert, sup_comm]
      exact le_csSup hFbdd ⟨insert ⟨a, ha⟩ (seqT n), trivial, congrArg W.charge heq.symm⟩
    have hgap_sup : ∀ n : ℕ, W.charge (z ⊔ xa) - W.charge (seq n ⊔ xa) ≤ W.charge.gap z (seq n) := fun n => by
      have h1 : W.charge (z ⊔ xa) ≤ W.charge ((z ⊔ seq n) ⊔ xa) :=
        charge_strict_mono_le hstrict (sup_le (sup_le hz_le (hseq_le n)) hxa_le) (sup_le_sup le_sup_left le_rfl)
      have hv := W.charge.val (seq n ⊔ xa) (z ⊔ seq n)
      have hsup_eq : (seq n ⊔ xa) ⊔ (z ⊔ seq n) = (z ⊔ seq n) ⊔ xa := by ac_rfl
      have hinf_ge : seq n ≤ (seq n ⊔ xa) ⊓ (z ⊔ seq n) := le_inf le_sup_left le_sup_right
      have h2 := charge_strict_mono_le hstrict (inf_le_left.trans (sup_le (hseq_le n) hxa_le)) hinf_ge
      rw [hsup_eq] at hv
      rw [charge_gap_eq_sup]
      linarith
    have hcz_sup : W.charge (z ⊔ xa) ≤ W.charge z := by
      rw [hcz]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hz) ε hε
      have hd : W.charge.d1 (seq N) z < ε := by
        have := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd1_nn N)] at this
      have hg : W.charge.gap z (seq N) ≤ W.charge.d1 (seq N) z := by
        rw [charge_d1_comm]; exact charge_gap_le_d1 W.charge hstrict hz_le (hseq_le N)
      linarith [hsup_le N, hgap_sup N]
    by_contra hnot
    have hlt : z < z ⊔ xa := lt_of_le_of_ne le_sup_left (fun e => hnot (le_sup_right.trans_eq e.symm))
    exact (charge_strict_mono_lt hstrict (sup_le hz_le hxa_le) hlt).not_ge hcz_sup
  have hleast : ∀ y : s.L w, (∀ a ∈ S, y ≤ a) → z ≤ (OrderDual.ofDual y).val := fun y hy => by
    let uy : W.C.Cut := (OrderDual.ofDual y).val
    have huy_le : uy ≤ top := (OrderDual.ofDual y).property
    have hsn : ∀ n : ℕ, seq n ≤ uy := fun n => Finset.sup_le fun a _ => hy a.val a.property
    have hgap0 : W.charge.gap z uy ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hz) ε hε
      have hd : W.charge.d1 (seq N) z < ε := by
        have := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd1_nn N)] at this
      have hv := W.charge.val (z ⊔ seq N) uy
      have hsup_eq : (z ⊔ seq N) ⊔ uy = z ⊔ uy := by rw [sup_assoc, sup_eq_right.mpr (hsn N)]
      have hinf_ge : seq N ≤ (z ⊔ seq N) ⊓ uy := le_inf le_sup_right (hsn N)
      have h2 := charge_strict_mono_le hstrict (inf_le_right.trans huy_le) hinf_ge
      rw [hsup_eq] at hv
      have hg : W.charge.gap z (seq N) ≤ W.charge.d1 (seq N) z := by
        rw [charge_d1_comm]; exact charge_gap_le_d1 W.charge hstrict hz_le (hseq_le N)
      rw [charge_gap_eq_sup] at hg ⊢
      linarith
    by_contra hnot
    have hlt : uy < z ⊔ uy := lt_of_le_of_ne le_sup_right (fun e => hnot (le_sup_left.trans_eq e.symm))
    have hpos : 0 < W.charge.gap z uy := by
      rw [charge_gap_eq_sup]
      exact sub_pos.mpr (charge_strict_mono_lt hstrict (sup_le hz_le huy_le) hlt)
    linarith
  exact ⟨OrderDual.toDual ⟨z, hz_le⟩,
    fun a ha => hupper a ha,
    fun y hy => hleast y hy⟩

instance instCompleteLattice (w : ℝ) : CompleteLattice (s.L w) where
  sSup S := (exists_glb s (upperBounds S)).choose
  sInf S := (exists_glb s S).choose
  isLUB_sSup S := isGLB_upperBounds.mp (exists_glb s (upperBounds S)).choose_spec
  isGLB_sInf S := (exists_glb s S).choose_spec

def L.of {s : Scene W} {w : ℝ} (U : W.C.Cut) (le : U ≤ (s.room w).full) : s.L w := OrderDual.toDual ⟨U, le⟩
def L.cut {s : Scene W} {w : ℝ} (x : s.L w) : W.C.Cut := (OrderDual.ofDual x).val
theorem L.le {s : Scene W} {w : ℝ} (x : s.L w) : x.cut ≤ (s.room w).full := (OrderDual.ofDual x).property
theorem L.ext {s : Scene W} {w : ℝ} {x y : s.L w} (eq : x.cut = y.cut) : x = y := Subtype.ext eq
theorem L.le_iff {s : Scene W} {w : ℝ} {x y : s.L w} : x ≤ y ↔ y.cut ≤ x.cut := Iff.rfl
theorem L.cut_inf {s : Scene W} {w : ℝ} (x y : s.L w) : (x ⊓ y).cut = x.cut ⊔ y.cut := rfl
theorem L.cut_sup {s : Scene W} {w : ℝ} (x y : s.L w) : (x ⊔ y).cut = x.cut ⊓ y.cut := rfl
theorem L.cut_bot {s : Scene W} {w : ℝ} : (⊥ : s.L w).cut = (s.room w).full := rfl

def wtL {w : ℝ} (x : s.L w) : ℝ := W.d (s.room w) - W.charge x.cut
theorem strict {w : ℝ} : StrictMono (s.wtL (w := w)) :=
  fun x _ h => sub_lt_sub_left (charge_strict_mono_lt (tor_strict (s.tor w)) x.le h) _
theorem wtL_bot {w : ℝ} : s.wtL (⊥ : s.L w) = 0 := sub_self _
theorem wtL_val {w : ℝ} (x y : s.L w) :
    s.wtL (x ⊔ y) + s.wtL (x ⊓ y) = s.wtL x + s.wtL y := by
  unfold wtL; rw [L.cut_sup, L.cut_inf]; linarith [W.charge.val x.cut y.cut]
theorem wtL_of_ker {w : ℝ} {f : W.C.Arr} (t : f.src = s.room w)
    {x : s.L w} (eq : x.cut = f.ker) : s.wtL x = W.charge f.im := by
  have hadd : W.charge f.im + W.charge f.ker = W.charge.obj f.src := charge_arr_add_ker W.charge f
  change W.charge.obj (s.room w) - W.charge x.cut = W.charge f.im
  rw [eq, ← t]
  linarith
theorem eq_of_ge {s : Scene W} {w : ℝ} {x y : s.L w}
    (le : x ≤ y) (ge : s.wtL y ≤ s.wtL x) : x = y :=
  by_contra fun ne => (s.strict (le.lt_of_ne ne)).not_ge ge

abbrev slopeArr (u v : ℝ) : W.C.Arr := s.pl.redArr s.D ((s.F.slot s.M).rad s.p u v)
theorem slopeArr_on (u v : ℝ) : Arr.On (s.slopeArr u v) (s.room u) (s.room v) :=
  redArr_on s.pl ((s.ok.valid.slot s.M).rad s.p u v)
def move (u : ℝ) {w : ℝ} (x : s.L w) : s.L u :=
  L.of ((s.slopeArr u w).comap x.cut) ((s.slopeArr_on u w).src ▸ (s.slopeArr u w).comap_le_full _)
theorem cut_move (u : ℝ) {w : ℝ} (x : s.L w) : (s.move u x).cut = (s.slopeArr u w).comap x.cut := rfl

theorem gc (u w : ℝ) :
    GaloisConnection (s.move u (w := w))
      (fun y => L.of ((s.slopeArr u w).map y.cut) ((s.slopeArr_on u w).tgt ▸ (s.slopeArr u w).map_le_full _)) := by
  intro x y
  change y.cut ≤ (s.slopeArr u w).comap x.cut ↔ (s.slopeArr u w).map y.cut ≤ x.cut
  exact (arr_map_le_iff_le_comap (s.slopeArr u w) ((s.slopeArr_on u w).src.symm ▸ y.le)).symm

theorem move_mono (u : ℝ) {w : ℝ} {x y : s.L w} (le : x ≤ y) : s.move u x ≤ s.move u y :=
  (s.gc u w).monotone_l le
theorem move_sup (u : ℝ) {w : ℝ} (x y : s.L w) : s.move u (x ⊔ y) = s.move u x ⊔ s.move u y :=
  (s.gc u w).l_sup
theorem move_bot (u : ℝ) {w : ℝ} : s.move u (⊥ : s.L w) = ⊥ := (s.gc u w).l_bot
theorem move_self {w : ℝ} (x : s.L w) : s.move w x = x := by
  apply L.ext
  rw [cut_move, slopeArr, (s.ok.slot_laws s.M).rad_self s.good, redArr_id, Ob.comap_id,
      inf_eq_left.mpr x.le]
theorem move_move {u v w : ℝ} (uv : u ≤ v) (vw : v ≤ w) (x : s.L w) :
    s.move u (s.move v x) = s.move u x := by
  apply L.ext
  simp only [cut_move, slopeArr]
  have hcomp : Arr.comp (s.pl.redArr s.D ((s.F.slot s.M).rad s.p v w))
      (s.pl.redArr s.D ((s.F.slot s.M).rad s.p u v)) =
      s.pl.redArr s.D ((s.F.slot s.M).rad s.p u w) := by
    rw [← redArr_comp s.pl s.D (((s.ok.valid.slot s.M).rad s.p u v).tgt.trans
          ((s.ok.valid.slot s.M).rad s.p v w).src.symm),
        (s.ok.slot_laws s.M).rad_comp s.p uv vw]
  have hmid : (s.pl.redArr s.D ((s.F.slot s.M).rad s.p u v)).tgt =
      (s.pl.redArr s.D ((s.F.slot s.M).rad s.p v w)).src := by
    rw [tgt_redArr, src_redArr, ((s.ok.valid.slot s.M).rad s.p u v).tgt,
        ((s.ok.valid.slot s.M).rad s.p v w).src]
  rw [← Arr.comap_comp hmid, hcomp]

theorem drop_mono {w : ℝ} {x y : s.L w} (h : x ≤ y) (u : ℝ) :
    s.wtL x - s.wtL (s.move u x) ≤ s.wtL y - s.wtL (s.move u y) := by
  simp only [wtL, cut_move]
  have hx := charge_comap W.charge ((s.slopeArr_on u w).tgt.symm ▸ x.le)
  have hy := charge_comap W.charge ((s.slopeArr_on u w).tgt.symm ▸ y.le)
  have vx := W.charge.val (s.slopeArr u w).im x.cut
  have vy := W.charge.val (s.slopeArr u w).im y.cut
  have le : (s.slopeArr u w).im ⊔ y.cut ≤ (s.slopeArr u w).im ⊔ x.cut := sup_le_sup le_rfl h
  have hm := charge_strict_mono_le (tor_strict (s.tor w))
    (sup_le ((s.slopeArr_on u w).tgt ▸ (s.slopeArr u w).im_le_full) x.le) le
  rw [inf_comm _ (s.slopeArr u w).im] at hx hy
  linarith

def Sees (B : Box) : Prop := B ≤ s.M ∨ (s.F.WeakRF s.P ∧ Box.Cross s.p s.D s.M B)
theorem sees_self : s.Sees s.M := Or.inl le_rfl

def readout (B : Box) (d w : ℝ) : W.C.Arr :=
  Arr.comp (s.F.cross s.p d s.M B w) (s.pl.down s.D d (s.F.S s.M w))
theorem src_readout (B : Box) (d w : ℝ) : (s.readout B d w).src = s.room w := by
  rw [readout, Arr.src_comp, down_src]
theorem tgt_readout (B : Box) (d w : ℝ) : (s.readout B d w).tgt = s.pl.red d (s.F.S B w) := by
  rw [readout, Arr.tgt_comp, (s.F.cross_on s.p d s.M B w).tgt]
def rect (B : Box) (d w : ℝ) : s.L w :=
  L.of (s.readout B d w).ker (s.src_readout B d w ▸ (s.readout B d w).ker_le_full)
abbrev pref (d w : ℝ) : s.L w := s.rect s.M d w
theorem cut_rect (B : Box) (d w : ℝ) : (s.rect B d w).cut = (s.readout B d w).ker := rfl

theorem cut_pref {d : ℝ} (p : 0 ≤ d) (h : d ≤ s.D) (w : ℝ) :
    (s.pref d w).cut = s.pl.power d (s.room w) := by
  rw [pref, cut_rect, readout, periodRF_cross_self s.ok s.good p,
      Arr.id_comp (by rw [tgt_down s.pl p h]), ker_down]

theorem pref_mono {d e : ℝ} (p : 0 ≤ d) (de : d ≤ e) (h : e ≤ s.D) (w : ℝ) :
    s.pref d w ≤ s.pref e w := by
  rw [L.le_iff, cut_pref s p (de.trans h), cut_pref s (p.trans de) h]
  exact power_anti s.pl p de _

theorem pref_zero (w : ℝ) : s.pref 0 w = ⊥ :=
  L.ext (by rw [cut_pref s le_rfl s.nn, power_zero', L.cut_bot])

theorem sees_mono {B A : Box} (b : s.Sees B) (ha : A ≤ B) : s.Sees A :=
  b.elim (fun le => Or.inl (ha.trans le)) (fun h => Or.inr ⟨h.1, box_cross_right h.2 ha⟩)

theorem sees_seen {B : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D) :
    s.F.IsCross s.p d s.M B (s.F.cross s.p d s.M B) ∧ ∀ w, (s.F.cross s.p d s.M B w).Epi := by
  rcases b with h | ⟨g, h⟩
  · rw [periodRF_cross_unique s.ok s.good p (rfLaws_isCross_res s.ok.toRFLaws s.p d h)]
    exact ⟨rfLaws_isCross_res s.ok.toRFLaws s.p d h, fun w => periodRF_localEpi_res s.ok s.good h w d p⟩
  · exact ⟨weakRF_isCross g s.good p (box_cross_mono h le), weakRF_epi_cross g s.good p (box_cross_mono h le)⟩

theorem sees_epi_readout {B : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D) (w : ℝ) :
    (s.readout B d w).Epi :=
  epi_comp ((sees_seen s b p le).2 w) (epi_down s.pl s.D d (s.F.S s.M w))
    (by rw [tgt_down s.pl p le, ((sees_seen s b p le).1.on w).src])

theorem sees_rect_eq {B : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D) (w : ℝ) :
    s.rect B d w = s.rect B s.D w ⊓ s.pref d w := by
  have h := sees_seen s b s.nn le_rfl
  have red := congrFun (periodRF_cross_unique s.ok s.good p (isCross_red h.1 s.ok.valid p le)) w
  have hdown_comm : Arr.comp (s.pl.redArr d (s.F.cross s.p s.D s.M B w)) (s.pl.down s.D d (s.F.S s.M w)) =
      Arr.comp (s.pl.down s.D d (s.F.S B w)) (s.F.cross s.p s.D s.M B w) := by
    have hcomm := down_redArr s.pl p le (h.1.on w)
    rw [killed_redArr_eq s.pl (killed_red s.pl s.nn _) (killed_red s.pl s.nn _) (h.1.on w)] at hcomm
    have h1 : s.pl.down s.D d (s.pl.red s.D (s.F.S B w)) = s.pl.down s.D d (s.F.S B w) := by
      change s.pl.reduce d (s.pl.red s.D (s.pl.red s.D (s.F.S B w))) =
        s.pl.reduce d (s.pl.red s.D (s.F.S B w))
      rw [red_red_of_le s.pl s.nn le_rfl]
    have h2 : s.pl.down s.D d (s.pl.red s.D (s.F.S s.M w)) = s.pl.down s.D d (s.F.S s.M w) := by
      change s.pl.reduce d (s.pl.red s.D (s.pl.red s.D (s.F.S s.M w))) =
        s.pl.reduce d (s.pl.red s.D (s.F.S s.M w))
      rw [red_red_of_le s.pl s.nn le_rfl]
    rw [h1, h2] at hcomm
    exact hcomm.symm
  apply L.ext
  rw [L.cut_inf, cut_pref s p le, cut_rect, cut_rect, readout, readout,
      down_self' s.pl s.nn, Arr.comp_id (s.F.cross_on _ _ _ _ _).src, red,
      hdown_comm,
      Arr.ker_comp (by rw [(h.1.on w).tgt, down_src]), ker_down,
      ← map_power_of_epi' s.pl d (h.1.on w) (h.2 w),
      Arr.comap_map, inf_eq_left.mpr (by rw [(h.1.on w).src]; exact power_le_full s.pl d (s.room w))]

theorem sees_wtL_rect {B : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D) (w : ℝ) :
    s.wtL (s.rect B d w) = s.F.ρ * B.mass * d := by
  rw [s.wtL_of_ker (s.src_readout B d w) (s.cut_rect B d w),
      epi_im_eq_tgt' (sees_epi_readout s b p le w), tgt_readout,
      show W.charge (s.pl.red d (s.F.S B w)).full = W.d (s.pl.red d (s.F.S B w)) from rfl,
      d_red s.pl p (s.ok.bundle_S B w), W.place_weight, s.ok.rank_S]
  ring

theorem sees_rect_nest {B A : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D)
    (ha : A ≤ B) (w : ℝ) : s.rect A d w ≤ s.rect B d w := by
  have heq : s.readout A d w = Arr.comp (s.pl.redArr d (s.F.res B A w)) (s.readout B d w) := by
    rw [readout, readout,
        congrFun (periodRF_cross_unique s.ok s.good p
          (isCross_comp (rfLaws_isCross_res s.ok.toRFLaws s.p d ha) (sees_seen s b p le).1)) w,
        Arr.comp_assoc]
  rw [L.le_iff, cut_rect, cut_rect, heq]
  exact Arr.ker_le_ker_comp _ _

theorem sees_rect_cross {B A : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D)
    (g : s.F.WeakRF s.P) (ha : Box.Cross s.p d B A) (w : ℝ) : s.rect A d w ≤ s.rect B d w := by
  have heq : s.readout A d w = Arr.comp (s.F.cross s.p d B A w) (s.readout B d w) := by
    rw [readout, readout,
        congrFun (periodRF_cross_unique s.ok s.good p
          (isCross_comp (weakRF_isCross g s.good p ha) (sees_seen s b p le).1)) w,
        Arr.comp_assoc]
  rw [L.le_iff, cut_rect, cut_rect, heq]
  exact Arr.ker_le_ker_comp _ _

theorem sees_rect_longer {B : Box} {d e : ℝ} (b : s.Sees B) (pd : 0 ≤ d) (de : d ≤ e)
    (le : e ≤ s.D) (w : ℝ) : s.rect B d w ≤ s.rect B e w := by
  rw [sees_rect_eq s b pd (de.trans le), sees_rect_eq s b (pd.trans de) le]
  exact inf_le_inf le_rfl (pref_mono s pd de le w)

theorem sees_rect_mono {B A : Box} {d e : ℝ} (b : s.Sees B) (ha : A ≤ B)
    (pd : 0 ≤ d) (de : d ≤ e) (le : e ≤ s.D) (w : ℝ) : s.rect A d w ≤ s.rect B e w :=
  (sees_rect_nest s b pd (de.trans le) ha w).trans (sees_rect_longer s b pd de le w)

theorem sees_rect_bin {B X Y : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D)
    (bin : BoxBin B X Y) (w : ℝ) :
    s.rect B d w = s.rect X d w ⊔ s.rect Y d w ∧ s.rect X d w ⊓ s.rect Y d w = ⊥ := by
  have ker0 : (s.pl.redArr d (s.F.res B X w)).ker ⊓ (s.pl.redArr d (s.F.res B Y w)).ker = ⊥ := by
    have hm := (periodRF_localIso_res_pair s.ok s.good bin w d p).1
    have hp := redArr_pair s.pl p
      ((s.ok.valid.res B X w).tgt.symm ▸ s.ok.bundle_S X w)
      ((s.ok.valid.res B Y w).tgt.symm ▸ s.ok.bundle_S Y w)
      ((s.ok.valid.res B X w).src.trans (s.ok.valid.res B Y w).src.symm)
    have hker : (Arr.pair (s.pl.redArr d (s.F.res B X w)) (s.pl.redArr d (s.F.res B Y w))).ker = ⊥ := by
      rw [← hp]; exact hm
    rwa [ker_pair (by rw [src_redArr, src_redArr, (s.ok.valid.res B X w).src, (s.ok.valid.res B Y w).src])] at hker
  have hcomp : ∀ {A : Box} (ha : A ≤ B),
      s.readout A d w = Arr.comp (s.pl.redArr d (s.F.res B A w)) (s.readout B d w) := fun {A} ha => by
    rw [readout, readout,
        congrFun (periodRF_cross_unique s.ok s.good p
          (isCross_comp (rfLaws_isCross_res s.ok.toRFLaws s.p d ha) (sees_seen s b p le).1)) w,
        Arr.comp_assoc]
  have split : s.rect B d w = s.rect X d w ⊔ s.rect Y d w := by
    apply L.ext
    have hmid : ∀ {A : Box} (ha : A ≤ B), (s.readout B d w).tgt = (s.pl.redArr d (s.F.res B A w)).src :=
      fun {A} _ => by rw [tgt_readout, src_redArr, (s.ok.valid.res B A w).src]
    rw [L.cut_sup, cut_rect, cut_rect, cut_rect, hcomp bin.left, hcomp bin.right,
        Arr.ker_comp (hmid bin.left), Arr.ker_comp (hmid bin.right),
        ← Arr.comap_inf, ker0, Arr.comap_bot]
  refine ⟨split, (eq_of_ge bot_le ?_).symm⟩
  have k := s.wtL_val (s.rect X d w) (s.rect Y d w)
  rw [← split, sees_wtL_rect s b p le, sees_wtL_rect s (sees_mono s b bin.left) p le,
      sees_wtL_rect s (sees_mono s b bin.right) p le, bin.mass] at k
  rw [wtL_bot]; linarith

theorem sees_cut_move_rect {B : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D) (u v : ℝ) :
    (s.move u (s.rect B d v)).cut =
      (Arr.comp (s.pl.redArr d ((s.F.slot B).rad s.p u v)) (s.readout B d u)).ker := by
  have hsq : Arr.comp (s.readout B d v) (s.slopeArr u v) =
      Arr.comp (s.pl.redArr d ((s.F.slot B).rad s.p u v)) (s.readout B d u) := by
    rw [readout, readout, slopeArr,
        Arr.comp_assoc,
        down_redArr s.pl p le ((s.ok.valid.slot s.M).rad s.p u v),
        ← Arr.comp_assoc,
        (sees_seen s b p le).1.rad s.p u v,
        Arr.comp_assoc]
  rw [cut_move, cut_rect, ← Arr.ker_comp (by rw [(s.slopeArr_on u v).tgt, s.src_readout]), hsq]

theorem sees_drop_rect {B : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D) (u v : ℝ) :
    s.wtL (s.rect B d v) - s.wtL (s.move u (s.rect B d v)) =
      placeShortfall s.pl d ((s.F.slot B).rad s.p u v) := by
  rw [s.wtL_of_ker (f := Arr.comp (s.pl.redArr d ((s.F.slot B).rad s.p u v)) (s.readout B d u))
        (s.src_readout B d u) (sees_cut_move_rect s b p le u v),
      epi_im_comp' (sees_epi_readout s b p le u)
        (by rw [tgt_readout, src_redArr, ((s.ok.valid.slot B).rad s.p u v).src]),
      s.wtL_of_ker (s.src_readout B d v) (s.cut_rect B d v),
      epi_im_eq_tgt' (sees_epi_readout s b p le v), tgt_readout,
      show W.charge (s.pl.red d (s.F.S B v)).full = W.d (s.pl.red d (s.F.S B v)) from rfl,
      placeShortfall_eq s.pl ((s.ok.valid.slot B).rad s.p u v).tgt]

theorem sees_move_rect {B : Box} {d : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D) (u v : ℝ) :
    s.move u (s.rect B d v) ≤ s.rect B d u := by
  rw [L.le_iff, sees_cut_move_rect s b p le u v, cut_rect]
  exact Arr.ker_le_ker_comp _ _

theorem sees_move_rect_pref {B : Box} {d e u v : ℝ} (b : s.Sees B) (p : 0 ≤ d) (le : d ≤ s.D)
    (uv : u ≤ v) (q : 0 ≤ e) (eD : e ≤ s.D) (depth : d - e ≤ B.lowDepth s.p (v - u)) :
    s.move u (s.rect B d v) ≤ s.pref e u := by
  rcases le_total d e with de | ed
  · refine (sees_move_rect s b p le u v).trans ?_
    rw [sees_rect_eq s b p le]
    exact inf_le_right.trans (pref_mono s p de eD u)
  · have pow := im_up s.pl (sub_nonneg.mpr ed) (sub_le_self d q) (s.F.S B u)
    rw [sub_sub_cancel] at pow
    have hmid_u : (s.readout B d u).tgt = (s.pl.redArr d ((s.F.slot B).rad s.p u v)).src := by
      rw [tgt_readout, src_redArr, ((s.ok.valid.slot B).rad s.p u v).src]
    rw [L.le_iff, cut_pref s q eD, sees_cut_move_rect s b p le u v, Arr.ker_comp hmid_u,
        ← arr_map_le_iff_le_comap (s.readout B d u) (by rw [src_readout]; exact power_le_full s.pl e (s.room u)),
        map_power_of_epi' s.pl e (by exact ⟨s.src_readout B d u, s.tgt_readout B d u⟩) (sees_epi_readout s b p le u),
        ← pow, ← Arr.map_eq_bot_iff (by rw [src_redArr, ((s.ok.valid.slot B).rad s.p u v).src, ← (up_rule s.pl (sub_nonneg.mpr ed) (sub_le_self d q) (s.F.S B u)).1.tgt]; exact (s.pl.up (d - e) d (s.F.S B u)).im_le_full),
        ← Arr.im_comp,
        ← up_redArr s.pl (sub_nonneg.mpr ed) (sub_le_self d q) ((s.ok.valid.slot B).rad s.p u v),
        lowerDepth_red_zero s.lower s.ok.valid uv (sub_nonneg.mpr ed) depth,
        shiftArr_zero_arr', Arr.comp_zero, Ob.im_zero]

/-! ### Capped triangles (C04/Slot/Cap) -/

def standard (w : ℝ) : Mask (s.L w) where
  low := s.wtL
  high := s.wtL
  le _ := le_rfl
  mono_low := s.strict.monotone
  mono_high := s.strict.monotone
  sup_low x y := (s.wtL_val x y).ge
  sup_high x y := (s.wtL_val x y).le

abbrev pkt (I : Band) (y w : ℝ) : s.L w := s.rect (I.box y) s.D w
def cap (I : Band) (q t a w : ℝ) : s.L w :=
  ⨆ y, ⨆ (_ : 0 ≤ y), ⨆ (_ : y ≤ a), ⨆ (_ : y ≤ t), s.rect (I.box y) (q * (t - y)) w
def AreaLaw {w : ℝ} (m : Mask (s.L w)) (k : ℝ) (I : Band) (H : ℝ) : Prop :=
  ∀ ⦃y⦄, 0 ≤ y → y ≤ H → ∀ ⦃d⦄, 0 ≤ d → d ≤ s.D → m.Has (s.rect (I.box y) d w) (k * y * d)

theorem cap_le_iff {I : Band} {q t a w : ℝ} {X : s.L w} :
    s.cap I q t a w ≤ X ↔
      ∀ y, 0 ≤ y → y ≤ a → y ≤ t → s.rect (I.box y) (q * (t - y)) w ≤ X := by
  unfold cap
  constructor
  · intro h y hy ya yt
    have h1 : s.rect (I.box y) (q * (t - y)) w ≤
        ⨆ (_ : y ≤ t), s.rect (I.box y) (q * (t - y)) w := le_iSup (fun _ : y ≤ t => _) yt
    have h2 : (⨆ (_ : y ≤ t), s.rect (I.box y) (q * (t - y)) w) ≤
        ⨆ (_ : y ≤ a), ⨆ (_ : y ≤ t), s.rect (I.box y) (q * (t - y)) w :=
      le_iSup (fun _ : y ≤ a => _) ya
    have h3 : (⨆ (_ : y ≤ a), ⨆ (_ : y ≤ t), s.rect (I.box y) (q * (t - y)) w) ≤
        ⨆ (_ : 0 ≤ y), ⨆ (_ : y ≤ a), ⨆ (_ : y ≤ t), s.rect (I.box y) (q * (t - y)) w :=
      le_iSup (fun _ : 0 ≤ y => _) hy
    have h4 : (⨆ (_ : 0 ≤ y), ⨆ (_ : y ≤ a), ⨆ (_ : y ≤ t), s.rect (I.box y) (q * (t - y)) w) ≤
        ⨆ y', ⨆ (_ : 0 ≤ y'), ⨆ (_ : y' ≤ a), ⨆ (_ : y' ≤ t), s.rect (I.box y') (q * (t - y')) w :=
      le_iSup (fun y' => ⨆ (_ : 0 ≤ y'), ⨆ (_ : y' ≤ a), ⨆ (_ : y' ≤ t), s.rect (I.box y') (q * (t - y')) w) y
    exact ((h1.trans h2).trans (h3.trans h4)).trans h
  · intro h
    exact iSup_le fun y => iSup_le fun hy => iSup_le fun ya => iSup_le fun yt => h y hy ya yt

theorem rect_le_cap {I : Band} {q t a w y : ℝ} (hy : 0 ≤ y) (ya : y ≤ a) (yt : y ≤ t) :
    s.rect (I.box y) (q * (t - y)) w ≤ s.cap I q t a w :=
  s.cap_le_iff.mp le_rfl y hy ya yt

theorem cap_mono_width {I : Band} {q t a b w : ℝ} (le : b ≤ a) :
    s.cap I q t b w ≤ s.cap I q t a w :=
  s.cap_le_iff.mpr fun _ hy yb yt => s.rect_le_cap hy (yb.trans le) yt

theorem dur_nonneg {q t y : ℝ} (hq : 0 ≤ q) (yt : y ≤ t) : 0 ≤ q * (t - y) :=
  mul_nonneg hq (sub_nonneg.mpr yt)
theorem dur_mono {q t a b : ℝ} (hq : 0 ≤ q) (le : a ≤ b) : q * (t - b) ≤ q * (t - a) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left le t) hq
theorem dur_le {q t y : ℝ} (hq : 0 ≤ q) (fit : q * t ≤ s.D) (hy : 0 ≤ y) : q * (t - y) ≤ s.D :=
  (mul_le_mul_of_nonneg_left (sub_le_self _ hy) hq).trans fit

theorem sees_thinner {I : Band} {a H : ℝ} (h : s.Sees (I.box H)) (le : a ≤ H) :
    s.Sees (I.box a) := sees_mono s h ⟨le_rfl, max_le_max le le_rfl⟩

theorem sees_standard_law {I : Band} {H w : ℝ} (h : s.Sees (I.box H)) :
    s.AreaLaw (s.standard w) (s.F.ρ * I.ell) I H := by
  intro y hy le d hd ld
  have e := sees_wtL_rect s (sees_thinner s h le) hd ld w
  rw [Box.mass, band_box_eq, band_h_box_of_nonneg I hy, mul_comm y I.ell, ← mul_assoc] at e
  exact ⟨e, e⟩

theorem sees_pkt_mono {I : Band} {a b w : ℝ} (h : s.Sees (I.box a)) (le : b ≤ a) :
    s.pkt I b w ≤ s.pkt I a w :=
  sees_rect_nest (B := I.box a) (A := I.box b) s h s.nn le_rfl ⟨le_rfl, max_le_max le le_rfl⟩ w

theorem sees_rect_inf_pkt {I : Band} {a b d w : ℝ} (h : s.Sees (I.box a)) (le : b ≤ a)
    (pd : 0 ≤ d) (ld : d ≤ s.D) : s.rect (I.box a) d w ⊓ s.pkt I b w = s.rect (I.box b) d w := by
  rw [sees_rect_eq s h pd ld, sees_rect_eq s (sees_thinner s h le) pd ld,
      inf_right_comm, inf_eq_right.mpr (sees_pkt_mono s h le)]

theorem sees_cap_le_pkt {I : Band} {q t a w : ℝ} (h : s.Sees (I.box a))
    (hq : 0 ≤ q) (fit : q * t ≤ s.D) : s.cap I q t a w ≤ s.pkt I a w :=
  s.cap_le_iff.mpr fun y hy ya yt =>
    sees_rect_mono (B := I.box a) (A := I.box y) s h ⟨le_rfl, max_le_max ya le_rfl⟩
      (dur_nonneg hq yt) (dur_le s hq fit hy) le_rfl w

theorem sees_cap_strip {I : Band} {q t a b w : ℝ} (h : s.Sees (I.box a))
    (hq : 0 ≤ q) (fit : q * t ≤ s.D) (hb : 0 ≤ b) :
    s.cap I q t a w ≤ s.cap I q t b w ⊔ s.rect (I.box a) (q * (t - b)) w :=
  s.cap_le_iff.mpr fun y hy ya yt => by
    rcases le_total y b with yb | by'
    · exact (s.rect_le_cap hy yb yt).trans le_sup_left
    · exact (sees_rect_mono (B := I.box a) (A := I.box y) s h ⟨le_rfl, max_le_max ya le_rfl⟩
        (dur_nonneg hq yt) (dur_mono hq by') (dur_le s hq fit hb) w).trans le_sup_right

theorem sees_cap_inf_pkt {I : Band} {q t a b w : ℝ} (h : s.Sees (I.box a))
    (hq : 0 ≤ q) (fit : q * t ≤ s.D) (hb : 0 ≤ b) (le : b ≤ a) :
    s.cap I q t a w ⊓ s.pkt I b w = s.cap I q t b w := by
  have inc := sees_cap_le_pkt s (sees_thinner s h le) hq fit (w := w)
  refine le_antisymm ?_ (le_inf (s.cap_mono_width le) inc)
  rcases le_total t b with tb | bt
  · exact inf_le_left.trans (s.cap_le_iff.mpr fun _ hy _ yt => s.rect_le_cap hy (yt.trans tb) yt)
  · refine (inf_le_inf (sees_cap_strip s h hq fit hb) le_rfl).trans ?_
    rw [sup_inf_assoc_of_le _ inc,
        sees_rect_inf_pkt s h le (dur_nonneg hq bt) (dur_le s hq fit hb)]
    exact sup_le le_rfl (s.rect_le_cap hb le_rfl bt)

theorem sees_mask_cap {I : Band} {q t a H w k : ℝ} {m : Mask (s.L w)}
    (h : s.Sees (I.box a)) (hq : 0 ≤ q) (fit : q * t ≤ s.D)
    (law : s.AreaLaw m k I H) (aH : a ≤ H) (ha : 0 ≤ a) (ha' : a ≤ t) :
    m.Has (s.cap I q t a w) (k * q * area t a) := by
  have czero : s.cap I q t 0 w = s.rect (I.box 0) (q * (t - 0)) w :=
    le_antisymm (s.cap_le_iff.mpr fun _ hy hy' _ => by rw [le_antisymm hy' hy])
      (s.rect_le_cap le_rfl le_rfl (ha.trans ha'))
  have z : m.Has (s.cap I q t 0 w) 0 := by
    rw [czero, sub_zero]
    have := law le_rfl (ha.trans aH) (mul_nonneg hq (ha.trans ha')) fit
    rwa [mul_zero, zero_mul] at this
  refine m.has ?_ ?_
  · rw [← sub_zero (m.low _), ← z.1]
    refine area_lower ha (fun b => m.low (s.cap I q t b w)) fun x y hx xy hy => ?_
    have ny := hx.trans xy
    have yt := hy.trans ha'
    have pd := dur_nonneg hq yt
    have ld := dur_le s hq fit ny
    have r := m.sup_low (s.rect (I.box y) (q * (t - y)) w) (s.cap I q t x w)
    have sup := m.mono_low (sup_le (s.rect_le_cap ny le_rfl yt) (s.cap_mono_width xy) : _ ≤ s.cap I q t y w)
    have inf := m.mono_low (inf_le_inf (le_refl (s.rect (I.box y) (q * (t - y)) w))
      (sees_cap_le_pkt s (sees_thinner s h (xy.trans hy)) hq fit))
    rw [sees_rect_inf_pkt s (sees_thinner s h hy) xy pd ld,
        (law hx (xy.trans (hy.trans aH)) pd ld).1] at inf
    rw [(law ny (hy.trans aH) pd ld).1] at r
    linarith
  · rw [← sub_zero (m.high _), ← z.2]
    refine area_upper ha (fun b => m.high (s.cap I q t b w)) fun x y hx xy hy => ?_
    have xt := xy.trans (hy.trans ha')
    have pd := dur_nonneg hq xt
    have ld := dur_le s hq fit hx
    have r := m.sup_high (s.cap I q t x w) (s.rect (I.box y) (q * (t - x)) w)
    have sup := m.mono_high (sees_cap_strip s (sees_thinner s h hy) hq fit hx)
    have inf := m.mono_high (le_inf (s.rect_le_cap hx le_rfl xt)
      (sees_rect_nest (B := I.box y) (A := I.box x) s (sees_thinner s h hy) pd ld ⟨le_rfl, max_le_max xy le_rfl⟩ w))
    rw [(law hx (xy.trans (hy.trans aH)) pd ld).2] at inf
    rw [(law (hx.trans xy) (hy.trans aH) pd ld).2] at r
    linarith

theorem sees_wtL_cap {I : Band} {q t a w : ℝ} (h : s.Sees (I.box a))
    (hq : 0 ≤ q) (fit : q * t ≤ s.D) (ha : 0 ≤ a) (ha' : a ≤ t) :
    s.wtL (s.cap I q t a w) = s.F.ρ * I.ell * q * area t a :=
  (sees_mask_cap s h hq fit (sees_standard_law s h) le_rfl ha ha').1

end Scene
end Overlap
end Conjectures.Bsd.ClosureStFinishService.LocalAux

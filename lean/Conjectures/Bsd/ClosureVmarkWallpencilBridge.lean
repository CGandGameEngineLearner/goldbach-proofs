import Mathlib
import Conjectures.Bsd.ClosureVmarkWallpencilBridge.Represent
import Conjectures.Bsd.ClosureVmarkWallpencilBridge.Total
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAlgebra

/- Rational wall grid and extension of the marker action.
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   BSD/RADCOM/Pencil/Wall and Pencil/Linearity, Apache-2.0.

   First prove short exactness along the rational coordinate pencils.
   Representing cones over the grid gives a left exact action on all widths.
   The graded total group propagates surjectivity to the upper hull, which
   is precisely the positive definite domain. Scalar naturality descends
   from the grid and the representation agrees with the original maps. -/
noncomputable section
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (WallDom WallRep)
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08

namespace WallCompletion

variable {C : Sheet} {J : Type} {T : Tower}
  {W : WallRep C J} {s : Finset ℕ} {m : MarkMap T C}
  {u v w d : HMat ℕ} {x y : T.A}

abbrev back := (HMatEquiv ℕ).symm

def grid (s : Finset ℕ) : Set (HMat ℕ) :=
  {u | u ∈ PenExt.pdDom s ∧ u.EntriesIn qRat}

lemma dom (s : Finset ℕ) : Pen.Domain s (PenExt.pdDom s) where
  width h := h.1
  upper hu hv h := ⟨hv, hu.2.of_le h⟩
  lower {u} hu := by
    obtain ⟨q, hq, h⟩ := hu.2.exists_sub_rat_smul (HMat.diagId s)
    refine ⟨q, hq, ?_⟩
    rw [Rat.cast_smul_eq_qsmul]
    exact ⟨hu.1.sub ((HMat.Width.diagId s).rat_smul q), h⟩

lemma grid_spec (s : Finset ℕ) : Pen.Grid s (grid s) where
  width h := h.1.1
  lower {u} hu := by
    obtain ⟨q, hq, h⟩ := (dom s).lower hu.1
    refine ⟨q, hq, h, ?_⟩
    rw [Rat.cast_smul_eq_qsmul]
    exact hu.2.sub ((HMat.entriesIn_diagId qRat s).rat_smul q)
  step {u i} hu hi q hq := by
    rw [Rat.cast_smul_eq_qsmul]
    have hd := (HMat.Width.diagId {i}).mono (Finset.singleton_subset_iff.mpr hi)
    exact ⟨(dom s).upper hu.1 (hu.1.1.add (hd.rat_smul q))
        (le_add_of_nonneg_right (smul_nonneg hq (HMat.diagId_nonneg _))),
      hu.2.add ((HMat.entriesIn_diagId qRat _).rat_smul _)⟩

lemma hull_grid (s : Finset ℕ) : Pen.hull s (grid s) = PenExt.pdDom s := by
  ext v
  constructor
  · rintro ⟨hv, u, hu, h⟩
    exact (dom s).upper hu.1 hv h
  · intro hv
    obtain ⟨q, hq, h⟩ := hv.2.exists_rat_pos_lower hv.1.on
    exact ⟨hv.1, q • HMat.diagId s, ⟨⟨(HMat.Width.diagId s).rat_smul _,
      (HMat.posDefOn_diagId s).rat_smul hq⟩, (HMat.entriesIn_diagId qRat s).rat_smul _⟩, h⟩

def pen (s : Finset ℕ) (W : WallRep C J) (m : MarkMap T C) : Pen T C :=
  Pen.of s (grid s) (fun u => W.X (back u)) (fun u v => m (back v - back u) (back u))

lemma valid (hu : u.On s) (hr : u.EntriesIn qRat) : (WallDom.rat s).Valid (back u) :=
  ⟨(hmat_on_iff (back u) s).mp hu, hr⟩

variable (hm : MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m)
include hm

lemma map_eq (hu : u ∈ grid s) (hv : v ∈ grid s) (hx : x ∈ T.H (v - u)) :
    (pen s W m).map u v x = m (back v - back u) (back u) x := by
  have hd := valid (hv.1.1.on.sub hu.1.1.on) (hv.2.sub hu.2)
  have he := hm.on (valid hu.1.1.on hu.2) hd (s := x) hx
  change (m (back v - back u) (back u) x).On _ (W.X (back u + (back v - back u))) at he
  rw [add_sub_cancel] at he
  exact Pen.of_map he

lemma act [T.Laws] : (pen s W m).Act where
  width h := h.1.1
  map_one {u} hu := by
    rw [map_eq hm hu hu (by rw [sub_self]; exact T.one_mem), sub_self]
    exact hm.one (valid hu.1.1.on hu.2)
  map_add {u v x y} hu hv hx hy := by
    rw [map_eq hm hu hv (add_mem hx hy), map_eq hm hu hv hx, map_eq hm hu hv hy]
    exact hm.add (valid hu.1.1.on hu.2) (valid (hv.1.1.on.sub hu.1.1.on) (hv.2.sub hu.2)) hx hy
  map_comp {u v w x y} hu hv hw hx hy := by
    have hyx := T.mul_mem hy hx
    rw [sub_add_sub_cancel] at hyx
    rw [map_eq hm hu hv hx, map_eq hm hv hw hy, map_eq hm hu hw hyx]
    have h := hm.mul (valid hu.1.1.on hu.2)
      (valid (hv.1.1.on.sub hu.1.1.on) (hv.2.sub hu.2))
      (valid (hw.1.1.on.sub hv.1.1.on) (hw.2.sub hv.2)) (s := x) (t := y) hx hy
    change m (back v - back u + (back w - back v)) (back u) (y * x) =
      (m (back w - back v) (back u + (back v - back u)) y).comp _ at h
    rw [add_sub_cancel, add_comm, sub_add_sub_cancel] at h
    exact h.symm

lemma linear [T.Laws] [C.Linear SeedC03.KB] (hl : MarkLinear W (WallDom.rat s) m) :
    PenExt.Linear (pen s W m) where
  map_sca {u} hu a := by
    rw [map_eq hm hu hu (by rw [sub_self]; exact T.scalar_mem a),
      sub_self]
    exact hl (valid hu.1.1.on hu.2) a

omit hm in
lemma positive {ι : Type} [Finite ι] (B : SeedC03.HMat ι) (h : B.PosDef) :
    0 < B.detP := by
  have hi : Function.Injective (SeedC03.QMat.colMap B.mat) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x eq
    by_contra hx
    have p := h hx
    change B.mat * x = 0 at eq
    rw [SeedC03.HMat.quad, SeedC03.QMat.mul_assoc, eq, SeedC03.QMat.mul_zero,
      SeedC03.QMat.tr_zero] at p
    exact lt_irrefl _ p
  let e := LinearEquiv.ofBijective (SeedC03.QMat.colMap B.mat)
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  rw [h.detP_eq]
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr e.isUnit_det'.ne_zero))

omit hm in
lemma pos_back (hu : u ∈ grid s) : ((back u).restr s).PosDef := by
  intro x hx
  have hh := hu.1.2.restr (x := QMatEquiv s Unit x) (by
    intro e
    exact hx ((QMatEquiv s Unit).injective e))
  have he : QMatEquiv s s ((back u).restr s).mat = (u.restr s).mat := by
    apply QMat.ext
    intro i j
    rfl
  unfold HMat.quad at hh
  rw [← he, ← qmatEquiv_adj, ← qmatEquiv_mul, ← qmatEquiv_mul] at hh
  exact hh

-- Copair calculation from the verified ClosureVmarkRayMarklex.
omit hm in
private theorem coeval {u w : C.Arr} (h : u.tgt = w.tgt) (z : C.El) :
    u.copair w z = u (u.src.fst w.src z) + w (u.src.snd w.src z) := by
  exact Arr.add_apply (f := u.comp (u.src.fst w.src))
    (g := w.comp (u.src.snd w.src)) ⟨rfl, h⟩ z

omit hm in
private theorem coimage {u w : C.Arr} (h : u.tgt = w.tgt) :
    u.im ⊔ w.im ≤ (u.copair w).im := by
  apply sup_le
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_im.mpr ⟨_, Ob.zip_mem (X := u.src) (Y := w.src) x 0, ?_⟩
    rw [coeval h, Ob.fst_zip, Ob.snd_zip, Ob.id_apply hx, map_zero, map_zero, add_zero]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_im.mpr ⟨_, Ob.zip_mem (X := u.src) (Y := w.src) 0 x, ?_⟩
    rw [coeval h, Ob.fst_zip, Ob.snd_zip, Ob.id_apply hx, map_zero, map_zero, zero_add]

def MarkExact (s : Finset ℕ) (m : MarkMap T C) : Prop :=
  ∀ {A H : SeedC03.HMat ℕ} {x y : T.A}, (WallDom.rat s).Valid A →
    (WallDom.rat s).Valid H → H.Step → towerPencil T H x y →
      ((m H A x).pair (m H A y)).Mono ∧
      Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x))

lemma step_map (hu : u ∈ grid s) (hd : d.On s) (hs : d.Step)
    (hr : d.EntriesIn qRat) (hx : x ∈ T.H d) :
    (pen s W m).map u (u + d) x = m (back d) (back u) x := by
  have hv : u + d ∈ grid s :=
    ⟨(dom s).upper hu.1 (hu.1.1.add (hs.width hd))
      (le_add_of_nonneg_right hs.nonneg), hu.2.add hr⟩
  rw [map_eq hm hu hv (by rw [add_sub_cancel_left]; exact hx)]
  change m (back u + back d - back u) (back u) x = _
  rw [add_sub_cancel_left]

lemma exact_grid [C.Length] [C.Ranked] {c : ℝ} (hw : W.IsRat s c)
    (hc : MarkCover W (WallDom.rat s) (WallDom.rat s).Valid m) (he : MarkExact s m)
    (hu : u ∈ grid s) (hd : d.On s) (hs : d.Step)
    (hr : d.EntriesIn qRat) (hp : T.Pencil d x y) :
    PenExt.ExAt (pen s W m) u d x y := by
  have hv : u + d ∈ grid s :=
    ⟨(dom s).upper hu.1 (hu.1.1.add (hs.width hd))
      (le_add_of_nonneg_right hs.nonneg), hu.2.add hr⟩
  have hv' := valid hv.1.1.on hv.2
  have hu' := valid hu.1.1.on hu.2
  have hd' := valid hd hr
  have hs' := (hmat_step_iff (back d)).mpr hs
  have hp' : towerPencil T (back d) x y := ⟨hp.left, hp.right, hp.bpf⟩
  obtain ⟨hmn, hex⟩ := he hu' hd' hs' hp'
  unfold PenExt.ExAt Pen.col Pen.row
  rw [step_map hm hu hd hs hr hp.left, step_map hm hu hd hs hr hp.right,
      step_map hm hv hd hs hr hp.right, step_map hm hv hd hs hr hp.left]
  refine ⟨hex, hmn, ?_⟩
  have ht := (hm.on hv' hd' (s := y) hp.right).tgt
  have ht' := (hm.on hv' hd' (s := x) hp.left).tgt
  apply le_antisymm (Arr.im_le_full _)
  change (m (back d) (back (u+d)) y).tgt.full ≤ _
  rw [ht]
  by_cases hz : (W.X (back u)).full = ⊥
  · have hzero := Ob.rk_eq_zero.mpr hz
    rw [hw.rk hu', mul_eq_zero, or_iff_left (positive _ (pos_back hu)).ne'] at hzero
    have heq := (Ob.rk_eq_zero (X := W.X (back (u+d) + back d))).mp
      ((hw.rk (valid (hv.1.1.on.add hd) (hv.2.add hr))).trans (by rw [hzero, zero_mul]))
    exact heq.le.trans bot_le
  · have cover := hc hu' hd' hs' hp' hz
    have hsub := coimage (u := -m (back d) (back (u+d)) y)
      (w := m (back d) (back (u+d)) x) (ht.trans ht'.symm)
    rw [Arr.im_neg] at hsub
    exact cover.ge.trans hsub

lemma raw [T.Laws] [C.Length] [C.Ranked] {c : ℝ} (hw : W.IsRat s c)
    (hc : MarkCover W (WallDom.rat s) (WallDom.rat s).Valid m) (he : MarkExact s m) :
    (pen s W m).RawEx := by
  refine { grid_spec s, act hm with exists_ex := ?_ }
  intro i hi
  have hq : (0 : ℚ) < 1 := by decide
  have hs := (HMat.Step.axis i).rat_smul hq.le
  obtain ⟨x,y,hp⟩ := T.exists_pencil hs
  refine ⟨1,x,y,hq,hp,fun u hu => ?_⟩
  have hd := ((HMat.Width.diagId {i}).mono (Finset.singleton_subset_iff.mpr
    (show i ∈ s from hi))).rat_smul 1
  exact exact_grid hm hw hc he hu hd.on hs ((HMat.entriesIn_diagId qRat _).rat_smul _) hp

-- Scalar naturality descends from the cofinal rational grid along two jointly monic maps.
lemma extend_linear [T.Laws] [C.Linear SeedC03.KB] (hl : MarkLinear W (WallDom.rat s) m)
    {G : Pen T C} (hs : G.supp = s) (hg : G.Lex) (e : G.EqOn (pen s W m) (grid s)) :
    G.Linear where
  map_sca {u} hu a := by
    have hne : (grid s).Nonempty := ⟨HMat.diagId s,
      ⟨HMat.Width.diagId s, HMat.posDefOn_diagId s⟩, HMat.entriesIn_diagId qRat s⟩
    obtain ⟨v,hv,hvw,hle⟩ := (grid_spec s).cofinal hne u (hs ▸ hg.width hu)
    have hv' := hg.upper hu (hs.symm ▸ hvw) hle
    let z := algebraMap SeedC03.KB T.A a
    refine hg.toDomain.walk_down (P := fun w => G.map w w z = (G.obj w).sca a)
      hu hv' hle ?_ ?_
    · rw [e.map hv hv (T.scalar_at v a), e.obj hv]
      exact (linear hm hl).map_sca hv a
    intro w hw d hd hstep hwd
    have hnext := hg.toDomain.add_step hw hd hstep
    have eq {r} (hr : r ∈ T.H (w+d-w)) :
        (G.map w (w+d) r).comp (G.map w w z) = (G.map w (w+d) r).comp ((G.obj w).sca a) := by
      rw [hg.map_comp hw hw hnext (T.scalar_at w a) hr, mul_comm,
        ← hg.map_comp hw hnext hnext hr (T.scalar_at (w+d) a), hwd]
      have nat := (Sheet.Linear.scalar (C := C) a).natural (G.map w (w+d) r)
      rw [G.src_map, G.tgt_map] at nat
      exact nat.symm
    obtain ⟨x,y,p⟩ := T.exists_pencil hstep
    exact Pen.Proof.col_cancel (hg.lexAt hw hd hstep p) (G.map_on ..)
      ((Sheet.Linear.scalar (C := C) a).on (G.obj w)) (eq (p.left_at w)) (eq (p.right_at w))

end WallCompletion

open WallCompletion

theorem Conjectures.Bsd.ClosureVmarkWallpencilBridge : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Reg] {J : Type} {W : Conjectures.Bsd.SeedC04.WallRep C J} {s : Finset ℕ} {c : ℝ} {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {m : Conjectures.Bsd.TowerUnified.MarkMap T C}, W.IsRat s c → Conjectures.Bsd.TowerUnified.MarkLaws W (Conjectures.Bsd.SeedC04.WallDom.rat s) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m → Conjectures.Bsd.TowerUnified.MarkCover W (Conjectures.Bsd.SeedC04.WallDom.rat s) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m → Conjectures.Bsd.TowerUnified.MarkLinear W (Conjectures.Bsd.SeedC04.WallDom.rat s) m → (∀ {A H : Conjectures.Bsd.SeedC03.HMat ℕ} {x y : T.A}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid H → H.Step → Conjectures.Bsd.TowerUnified.towerPencil T H x y → ((m H A x).pair (m H A y)).Mono ∧ Conjectures.Bsd.SeedC03.Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x))) → ∃ F : Conjectures.Bsd.TowerUnified.Pen T C, Conjectures.Bsd.RadcomMegaC07C08.PenExt.PD F s ∧ (∀ {A : Conjectures.Bsd.SeedEcTower.HMat ℕ}, A ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s → ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A).EntriesIn Conjectures.Bsd.SeedC04.qRat → F.obj A = W.X ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A)) ∧ (∀ {A B' : Conjectures.Bsd.SeedEcTower.HMat ℕ} {x : T.A}, A ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s → B' ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s → ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A).EntriesIn Conjectures.Bsd.SeedC04.qRat → ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm B').EntriesIn Conjectures.Bsd.SeedC04.qRat → x ∈ T.H (B' - A) → F.map A B' x = m (((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm B') - ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A)) ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A) x)) := by
  intro C _ _ _ _ J W s c T _ m hw hm hc hl he
  have hf := raw hm hw hc he
  obtain ⟨G,hs,hd,e,hg⟩ := Pen.Proof.extension_lex hf.rawLex
  have hx := Pen.Proof.extension_ex hf hs hd e hg
  change (G.restrictTo (Pen.hull s (grid s))).Ex at hx
  rw [hull_grid] at hx
  have lin := (extend_linear hm hl hs hg e).restrictTo
    (D := PenExt.pdDom s) (by rw [hd]; exact fun _ h => h.1)
  refine ⟨G.restrictTo (PenExt.pdDom s), ?_, ?_, ?_⟩
  · exact { hx.toDomain, hx.toAct with
      lexAt := fun hu hon hstep p =>
        ⟨(hx.lexAt hu hon hstep p).mono, (hx.lexAt hu hon hstep p).exact⟩
      epi := hx.epi
      map_sca := lin.map_sca
      supp := hs
      dom := rfl }
  · intro A hA hr
    exact e.obj (u := A) ⟨hA,hr⟩
  · intro A B x hA hB hr hr' hx
    exact (e.map (u := A) (v := B) ⟨hA,hr⟩ ⟨hB,hr'⟩ hx).trans (map_eq hm ⟨hA,hr⟩ ⟨hB,hr'⟩ hx)

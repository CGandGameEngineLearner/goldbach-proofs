import Conjectures.Bsd.ClosureStage3AxisFoundation.Core

/-!
Local form of the shift, pencil and width arguments of
BSD/RADCOM/C15/Endpoint/Descent.lean. Adapted from openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult

section
variable {W : Coh} [W.Strict]

theorem etaObjMul (X Y : W.C.Ob) : W.η.ob (X * Y) = W.η.ob X * W.η.ob Y := by
  have h := W.η.splits.split_on X Y
  rw [show W.η.splits.split X Y = (W.η.ob X * W.η.ob Y).id from
    Map.StrictMul.split_id (F := W.η) X Y (Map.Total.all _) (Map.Total.all _)] at h
  exact h.src.symm

theorem etaArrMul (f g : W.C.Arr) : W.η.arr (f * g) = W.η.arr f * W.η.arr g := by
  have h := Map.Sym.natural (F := W.η) f g (Map.Total.all _) (Map.Total.all _)
    (Map.Total.all _) (Map.Total.all _)
  change Arr.comp (W.η.arr f * W.η.arr g) (W.η.split f.src g.src) =
    Arr.comp (W.η.split f.tgt g.tgt) (W.η.arr (f * g)) at h
  rw [Map.StrictMul.split_id (F := W.η) f.src g.src (Map.Total.all _) (Map.Total.all _),
    Map.StrictMul.split_id (F := W.η) f.tgt g.tgt (Map.Total.all _) (Map.Total.all _),
    Arr.comp_id (by rw [Tensor.src_mul, W.η.src_arr, W.η.src_arr]),
    Arr.id_comp (by rw [W.η.tgt_arr, Tensor.tgt_mul, etaObjMul])] at h
  exact h.symm
end

theorem L.ofAction {T : Tower} {a : ℕ} {W : Coh} [W.Here] (gs : GaugeSpec T.E)
    (M : Mix T W a) [Laws M] [Action M gs] : L.Products M gs where
  unit := Laws.unit
  obj_add ap u v := Laws.obj_add ap u v
  mult ap u v hm hn _ := Action.mult_tensor ap u v hm hn

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
Local form of the shift, pencil and width arguments of
BSD/RADCOM/C15/Endpoint/Descent.lean. Adapted from openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open ClosureP02DomChargeSpecAux

variable {W : Coh} {a : ℕ} {b : Frame a} {A L : HMat ℕ}

theorem etaImage (f : W.C.Arr) : W.η.cut f.im = (W.η.arr f).im := by
  change W.η.cut (f.map f.src.full) = _
  have cm : W.η.cut (f.map f.src.full) = (W.η.arr f).map (W.η.cut f.src.full) :=
    Map.PP.map f f.src.full (Map.Total.all _) (Map.Total.all _) le_rfl
  have cf : W.η.cut f.src.full = (W.η.ob f.src).full := Map.PP.full f.src (Map.Total.all _)
  rw [cm, cf, ← W.η.src_arr]
  rfl

theorem etaEpi {f : W.C.Arr} (e : f.Epi) : (W.η.arr f).Epi := by
  change (W.η.arr f).im = (W.η.arr f).tgt.full
  rw [← etaImage, e.im, W.η.tgt_arr]
  exact Map.PP.full f.tgt (Map.Total.all _)

theorem rowSpan {f g : W.C.Arr} {Y : W.C.Ob} (tgt : f.tgt = Y)
    (e : ((-f).copair g).Epi) : (W.η.ob Y).full ≤ (W.η.arr f).im ⊔ (W.η.arr g).im := by
  have le : Y.full ≤ f.im ⊔ g.im := by
    have h : ((-f).copair g).im = Y.full := e.im.trans (congrArg Ob.full tgt)
    rw [← h, Arr.copair]
    refine (Arr.im_add_le ..).trans (sup_le_sup ?_ (Arr.im_comp_le_im ..))
    exact (Arr.im_comp_le_im ..).trans_eq (Arr.im_neg f)
  have cs : W.η.cut (f.im ⊔ g.im) = W.η.cut f.im ⊔ W.η.cut g.im := Map.PP.sup f.im g.im
  have cf : W.η.cut Y.full = (W.η.ob Y).full := Map.PP.full Y (Map.Total.all _)
  rw [← etaImage, ← etaImage, ← cs, ← cf]
  exact cut_mono W.η le

section
variable [W.Here]

theorem shiftEta (C : ℝ) (X : W.C.Ob) :
    W.η.ob ((W.place none).shift C X) = W.η.ob X := by
  rw [SeedC03.Coh.Place.shift, etaObjMul, ((W.place none).isLine C).eta, one_mul]

theorem shiftRank (C : ℝ) (X : W.C.Ob) :
    W.r ((W.place none).shift C X) = W.r X := by
  unfold SeedC03.Coh.r
  rw [shiftEta]

theorem shiftDegree (C : ℝ) (X : W.C.Ob) :
    W.d ((W.place none).shift C X) = W.d X + C * W.r X := by
  let v := W.place none
  have r : W.r (v.line C) = 1 := by
    change (W.η.ob (v.line C)).rk = 1
    rw [(v.isLine C).eta, Ob.rk_one]
  change W.d (v.line C * X) = _
  rw [W.d_mul (v.isLine C).bundle, r, v.d_line,
    show v.weight = 1 from W.place_weight _, one_mul, one_mul]

theorem shiftIntegral {X Y Z : W.C.Ob} {f : W.G.Arr} {p : W.C.Arr} {C : ℝ}
    (u : W.Integral X ((W.place none).shift C Y) f) (hp : p.On Y Z)
    (hb : W.Bundle Z) : W.Integral X ((W.place none).shift C Z) ((W.η.arr p).comp f) := by
  obtain ⟨g, hg, eq⟩ := u.lift
  let v := W.place none
  let q := (v.line C).id * p
  have on : q.On (v.shift C Y) (v.shift C Z) := by
    unfold q SeedC03.Coh.Place.shift
    constructor
    · rw [Tensor.src_mul, hp.src]; rfl
    · rw [Tensor.tgt_mul, hp.tgt]; rfl
  have gen : W.η.arr q = W.η.arr p := by
    unfold q
    rw [etaArrMul,
      W.η.arr_id' _ (Map.Total.all _), (v.isLine C).eta, Tensor.id_one, one_mul]
  refine ⟨u.left, (v.isLine C).bundle.mul hb, ?_, q.comp g, on.comp hg, ?_⟩
  · constructor
    · exact u.on.src
    · rw [Arr.tgt_comp, W.η.tgt_arr, hp.tgt, shiftEta]
  · rw [W.η.arr_comp' q g (hg.tgt.trans on.src.symm) (Map.Total.all _)
      (Map.Total.all _) (Map.Total.all _), gen, eq]
end

theorem fitsFraction (st : L.Step) (wd : L.Width b.mark) (space : b.Fits A ((4 : ℚ) • L))
    {q : ℚ} (hq : q ≤ 4) : b.Fits A (q • L) := by
  have h := wd.rat_smul q
  refine ⟨space.ok, ⟨space.ok.valid, space.ok.width.sub (h.mono Finset.subset_union_left),
    space.sub.pd.of_le ?_⟩, h.on⟩
  exact sub_le_sub_left (smul_le_smul_of_nonneg_right hq st.nonneg) _

theorem fitParts (st : L.Step) (wd : L.Width b.mark) (space : b.Fits A ((4 : ℚ) • L)) :
    b.Fits A L ∧ b.Fits A (dbl L) ∧ b.Fits A (L + dbl L) ∧ b.Fits (A - L) (dbl L) ∧
    b.OK (A - dbl L - dbl L) ∧ b.OK (A + L) := by
  have one : b.Fits A L := by
    simpa only [one_smul] using fitsFraction st wd space (show (1 : ℚ) ≤ 4 by norm_num)
  have twice : b.Fits A (dbl L) := by
    rw [dbl, ← two_smul ℚ]
    exact fitsFraction st wd space (by norm_num)
  have three : b.Fits A (L + dbl L) := by
    rw [show L + dbl L = (3 : ℚ) • L by unfold dbl; module]
    exact fitsFraction st wd space (by norm_num)
  refine ⟨one, twice, three, ⟨one.sub, ?_, twice.onMark⟩, ?_, space.ok.valid,
    space.ok.width.add (wd.mono Finset.subset_union_left), ?_⟩
  · rw [sub_sub]; exact three.sub
  · rw [sub_sub, show dbl L + dbl L = (4 : ℚ) • L by unfold dbl; module]
    exact space.sub
  · exact space.ok.pd.of_le (le_add_of_nonneg_right st.nonneg)

variable {T : Tower} {M : Mix T W a}

theorem penExact [W.Strict] [Laws M] {f g : T.A} (ok : b.OK A)
    (st : L.Step) (wd : L.Width b.mark) (pen : T.Pencil L f g) :
    PenExt.ExAt (M.pen b) A L f g := by
  have u : A ∈ (M.pen b).dom := by
    rw [Laws.dom ok.valid]
    exact ⟨ok.width, by rw [sub_zero]; exact ok.pd⟩
  have on : L.On (M.pen b).supp := by
    rw [Laws.supp ok.valid]
    exact wd.on.mono Finset.subset_union_left
  have ex := Laws.ex (M := M) ok.valid
  have h := ex.lexAt u on st pen
  exact ⟨h.exact, h.mono, ex.epi u on st pen⟩

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
BSD/RADCOM/C15/Endpoint/Descent.lean (openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
Use the actual chosen gauge, projection and pencil. The arithmetic
conditions only concern closure of the admissible multipliers.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.TowerUnified (Pen)

/-- The two generic-fibre facts and slope bound needed for descent.
No assumption on an arbitrary gauge, no marker realization, and no
finite-place comparison are needed to construct this map. -/
class Fibres {T : Tower} [T.CoreBridge] {W : Coh} [W.Here] {a : ℕ}
    (M : Mix T W a) (gs : GaugeSpec T.E) (bm : BaseMultSpec T) : Prop where
  base {b Q d x} :
    Frame.Fits b Q d → x ∈ T.H d →
    M.mult b Q d (bm.baseMult d x) = W.η.arr ((M.pen b).map (Q - d) Q x)
  image {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    Frame.Fits b Q d → Adm gs d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, Adm gs (e i) (t i)) →
    ImgLE (hmatOnSet (b.mark : Set ℕ) Q) d m e t →
    (M.mult b Q d m).im ≤ Finset.univ.sup fun i => (M.mult b Q (e i) (t i)).im
  semi {b Q} : Frame.OK b Q → W.Semi (M.obj b Q) (b.energy Q)

theorem fibresOfCore {T : Tower} [T.Bridge] {W : Coh} [Coh.Coords W] {a : ℕ}
    {M : Mix T W a} {gs : GaugeSpec T.E} {bm : BaseMultSpec T} (hd : HorizontalData W T.E)
    [core : Core M gs hd bm] [Energy M] [Transfer M gs] : Fibres M gs bm where
  base h hx := core.mult_baseMult h hx
  image h hx u v w := Transfer.im_le h hx u v w
  semi h := Energy.semi h

variable {T : Tower} [T.Bridge] {W : Coh} [W.Here]
  {a : ℕ} {gs : GaugeSpec T.E} {bm : BaseMultSpec T} {M : Mix T W a}
  {b : Frame a} {A L : HMat ℕ} {h C : ℝ} {ι : Type} [Fintype ι]
  {d : ι → HMat ℕ} {m : ι → LitMult T.E}

theorem transferredZero [Action M gs] [Fibres M gs bm]
    (t : Ticket M b A h) (supports : ∀ i, t.Support gs (d i) (m i))
    {x y : LitMult T.E} (fit : b.Fits A L) (hy : Adm gs L y) (hxy : Adm gs L (x-y))
    (hv : ImgLE (hmatOnSet (b.mark : Set ℕ) A) L (x-y) d m) :
    (W.η.arr t.p).comp (M.mult b A L x) = (W.η.arr t.p).comp (M.mult b A L y) := by
  have hl : (M.mult b A L (x-y)).im ≤ (W.η.arr t.p).ker :=
    (Fibres.image (M := M) (bm := bm) fit hxy (fun i => (supports i).fits)
      (fun i => (supports i).adm) hv).trans (Finset.sup_le fun i _ => (supports i).kill)
  have hz := (Arr.comp_eq_zero_iff
    (show (M.mult b A L (x-y)).tgt = (W.η.arr t.p).src by
      rw [W.η.src_arr, t.on.src]
      exact (M.act_typed ..).tgt)).mpr hl
  have par : (M.mult b A L y).Par (M.mult b A L (x-y)) :=
    ⟨(M.act_typed ..).src.trans (M.act_typed ..).src.symm,
      (M.act_typed ..).tgt.trans (M.act_typed ..).tgt.symm⟩
  have eq : M.mult b A L x = M.mult b A L y + M.mult b A L (x-y) := by
    rw [← Action.mult_add fit hy hxy, show y + (x-y) = x by abel]
  rw [eq, Arr.comp_add _ par, hz, Arr.add_zero_arr]

theorem coverPair [Fibres M gs bm] (rules : AdmissibleRules gs bm)
    (t : Ticket M b A h)
    (k : Pair T gs bm (hmatOnSet (b.mark : Set ℕ) A) L d m C)
    (r : Rig gs bm t k) (f1 : b.Fits A L) (f2 : b.Fits A (dbl L))
    (span : (W.η.ob (M.obj b A)).full ≤
      (M.mult b A (dbl L) (rep bm L (k.φ true))).im ⊔
      (M.mult b A (dbl L) (rep bm L (k.φ false))).im) :
    (W.η.ob ((W.place none).shift C t.B)).full ≤
      ((W.η.arr t.p).comp (M.mult b A L (k.τ false))).im ⊔
      ((W.η.arr t.p).comp (M.mult b A L (k.τ true))).im := by
  have one (i : Bool) : (W.η.arr t.p).map
      (M.mult b A (dbl L) (rep bm L (k.φ i))).im ≤
      ((W.η.arr t.p).comp (M.mult b A L (k.τ i))).im := by
    have ff : ∀ j, b.Fits A (also d L j)
      | none => f1
      | some j => (r.support j).fits
    have aa : ∀ j, Adm gs (also d L j) (also m (k.τ i) j)
      | none => ⟨C, k.good i⟩
      | some j => (r.support j).adm
    have mem : k.φ i ∈ T.H (dbl L) := by cases i; exact k.pen.left; exact k.pen.right
    have adm : Adm gs (dbl L) (rep bm L (k.φ i)) :=
      rules.base (r.width.allowed.add r.width.allowed) mem
    have le : (M.mult b A (dbl L) (rep bm L (k.φ i))).im ≤
        (M.mult b A L (k.τ i)).im ⊔ (W.η.arr t.p).ker := by
      refine (Fibres.image (M := M) (bm := bm) f2 adm ff aa (k.cover i)).trans (Finset.sup_le ?_)
      rintro (_|j) _
      · exact le_sup_left
      · exact (r.support j).kill.trans le_sup_right
    apply ((W.η.arr t.p).map_mono le).trans
    rw [Arr.map_sup, Arr.map_ker, sup_bot_eq, Arr.im_comp]
  have img : (W.η.arr t.p).map (W.η.ob (M.obj b A)).full = (W.η.ob t.B).full := by
    rw [Arr.map_full (by rw [W.η.src_arr, t.on.src]), (etaEpi t.epi).im, W.η.tgt_arr, t.on.tgt]
  rw [shiftEta, ← img]
  apply ((W.η.arr t.p).map_mono span).trans
  rw [Arr.map_sup, sup_comm]
  exact sup_le_sup (one false) (one true)

set_option maxHeartbeats 1800000 in
theorem liftPair [Laws M] [Action M gs] [Fibres M gs bm]
    (rules : AdmissibleRules gs bm) (t : Ticket M b A h)
    (k : Pair T gs bm (hmatOnSet (b.mark : Set ℕ) A) L d m C) (r : Rig gs bm t k) :
    ∃ u : W.C.Arr, u.On (M.obj b (A + L)) ((W.place none).shift C t.B) ∧
      (W.η.arr u).Epi := by
  obtain ⟨f1, f2, f3, f12, ok4, _⟩ := fitParts r.step r.width r.space
  have two : (dbl L).Step := by
    rw [dbl, ← two_smul ℚ]
    exact r.step.rat_smul (by norm_num)
  have wd : (dbl L).Width b.mark := r.width.add r.width
  have mem (i) : k.φ i ∈ T.H (dbl L) := by cases i; exact k.pen.left; exact k.pen.right
  let ψ := fun i => rep bm L (k.φ i)
  have adm (i) : Adm gs (dbl L) (ψ i) := rules.base wd.allowed (mem i)
  have admτ (i) : Adm gs L (k.τ i) := ⟨C, k.good i⟩
  let G := fun i => (W.η.arr t.p).comp (M.mult b A L (k.τ i))
  have integral (i) : W.Integral (M.obj b (A-L)) ((W.place none).shift C t.B) (G i) :=
    shiftIntegral (Action.integral f1 (k.good i)) t.on t.bundle
  have span : (W.η.ob (M.obj b A)).full ≤
      (M.mult b A (dbl L) (ψ true)).im ⊔ (M.mult b A (dbl L) (ψ false)).im := by
    have ep := (penExact (M := M) ok4 two wd k.pen).epi
    rw [Pen.row, sub_add_cancel, sub_add_cancel] at ep
    unfold ψ rep
    rw [Fibres.base (M := M) (bm := bm) (gs := gs) f2 (mem true), Fibres.base (M := M) (bm := bm) (gs := gs) f2 (mem false)]
    exact rowSpan ((M.pen b).map_on ..).tgt ep
  let U := A-L-dbl L
  let F := fun i => (M.pen b).map U (A-L) (k.φ i)
  have expand (i j) : (W.η.arr t.p).comp (M.mult b A (L + dbl L) (k.τ i * ψ j)) =
      (G i).comp (W.η.arr (F j)) := by
    rw [Action.mult_mul f1 f12 (admτ i) (adm j)]
    unfold ψ rep
    rw [Fibres.base (M := M) (bm := bm) (gs := gs) f12 (mem j)]
    rfl
  have cross : (G false).comp (W.η.arr (F true)) = (G true).comp (W.η.arr (F false)) := by
    rw [← expand, ← expand]
    exact transferredZero (bm := bm) t r.support f3 (rules.product (admτ true) (adm false))
      (rules.difference (rules.product (admτ false) (adm true))
        (rules.product (admτ true) (adm false))) k.vanish
  let p := (M.pen b).row U (dbl L) (k.φ false) (k.φ true)
  have ex : ShortExact ((F false).pair (F true)) p := by
    have ex' := penExact (M := M) f12.sub two wd k.pen
    rw [PenExt.ExAt, Pen.col, sub_add_cancel] at ex'
    exact ex'
  have e : p.tgt = M.obj b (A + L) := by
    change ((M.pen b).map (U + dbl L) (U + dbl L + dbl L) (k.φ true)).tgt = _
    rw [((M.pen b).map_on ..).tgt, show U + dbl L + dbl L = A + L by unfold U dbl; abel]
  rw [← e]
  exact ClosureMegaEndpointFactor (f₀ := F false) (f₁ := F true) (p := p)
    ((M.pen b).map_on ..) ((M.pen b).map_on ..) ex.mid ex.eq ex.mono ex.epi
    (integral false) (integral true) cross (coverPair rules t k r f1 f2 span)

theorem descentFromRules [Laws M] [Action M gs] [Fibres M gs bm] (rules : AdmissibleRules gs bm) :
    DescentAt gs bm M := by
  intro A L h C x t k r
  obtain ⟨u, on, epi⟩ := liftPair rules t k r
  have ok := (fitParts r.step r.width r.space).2.2.2.2.2
  have bound := ClosureMegaEndpointSlope (Fibres.semi (M := M) (bm := bm) (gs := gs) ok)
    (((W.place none).isLine C).bundle.mul t.bundle) on epi
  change (frame a).energy (A + L) * W.r ((W.place none).shift C t.B) ≤
    W.d ((W.place none).shift C t.B) at bound
  rw [shiftRank, shiftDegree] at bound
  refine (mul_le_mul_iff_left₀ t.pos).mp (bound.trans ?_)
  rw [add_mul]
  exact add_le_add t.low le_rfl

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

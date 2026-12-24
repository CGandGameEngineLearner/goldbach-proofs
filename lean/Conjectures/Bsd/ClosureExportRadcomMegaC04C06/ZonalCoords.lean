import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.LitBase

/-!
Faithful plain-term signature export for `Coh.Zonal`, `Coh.Coords`,
wide subcategories, and the neutral sheet `Coh.N` (`Coh.νη`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C03/Lit/{Zonal,Reading,Lit,Coords}.lean and C03/Slope/{Narrow,NarrowLinear,NarrowTensor,Neutral,NeutralLinear,NeutralTensor}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC04C06

open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Sector projections: `Coh.Zonal` (`C03/Lit/Zonal.lean`) -/

structure ZoneKit (W : Coh) [W.Here] where
  pr {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr
  on {r : RP} (S : Zone r) (A : W.C.Ob) : Arr.On (pr S A) A A
  natural {r : RP} {A B : W.C.Ob} {f : W.C.Arr} (S : Zone r) :
    (W.place r).Local A → (W.place r).Local B →
    Arr.On f A B → Arr.comp (pr S B) f = Arr.comp f (pr S A)
  left {r : RP} {A : W.C.Ob} (S : Zone r) :
    (W.place r).Local A → ∀ B : W.C.Ob, pr S (A * B) = pr S A * B.id
  right {r : RP} {B : W.C.Ob} (S : Zone r) :
    (W.place r).Local B → ∀ A : W.C.Ob, pr S (A * B) = A.id * pr S B
  top {r : RP} {A : W.C.Ob} : (W.place r).Local A → pr (⊤ : Zone r) A = A.id
  bot {r : RP} {A : W.C.Ob} : (W.place r).Local A → pr (⊥ : Zone r) A = A.zero A
  inf {r : RP} {A : W.C.Ob} (S T : Zone r) :
    (W.place r).Local A → pr (S ⊓ T) A = Arr.comp (pr S A) (pr T A)
  sup {r : RP} {A : W.C.Ob} {S T : Zone r} :
    (W.place r).Local A → Disjoint S T → pr (S ⊔ T) A = pr S A + pr T A
  charge_tape {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    W.charge (pr S ((W.place r).tape h)).im = S.weight * h

class Zonal (W : Coh) extends W.Here where
  kit : @ZoneKit W toHere

def project (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr :=
  Zonal.kit.pr S A

def part (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) (U : W.C.Cut) : W.C.Cut :=
  (project W S A).map U

class MapZonal {W V : Coh} [Zonal W] [Zonal V] (F : W.Map V) : Prop extends F.Here where
  pr {r : RP} (S : Zone r) {A : W.C.Ob} : (W.place r).Local A →
    F.c.arr (project W S A) = project V S (F.c.ob A)

/-! ## 2. Readings, twists, literal coordinates: `Coh.Coords` (`C03/Lit/{Reading,Lit,Coords}.lean`) -/

structure Reading (W : Coh) (ob : Mold → Prop)
    (adm : {X Y : Mold} → X.Mat Y → Prop) where
  obj : Mold → W.C.Ob
  obj_one : obj 1 = 1
  obj_add (X Y : Mold) : obj (X + Y) = HasPlus.plus (obj X) (obj Y)
  obj_mul (X Y : Mold) : obj (X * Y) = obj X * obj Y
  neutral {X : Mold} : ob X → W.Neutral (obj X)
  map {X Y : Mold} : X.Mat Y → W.G.Arr
  map_on {X Y : Mold} (A : X.Mat Y) : Arr.On (map A) (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_id {X : Mold} : ob X → map X.id = (W.η.ob (obj X)).id
  map_add {X Y : Mold} {A B : X.Mat Y} : adm A → adm B → map (A + B) = map A + map B
  map_comp {X Y Z : Mold} {B : Y.Mat Z} {A : X.Mat Y} :
    adm B → adm A → map (B.comp A) = Arr.comp (map B) (map A)
  map_ten {X Y Z T : Mold} {A : X.Mat Y} {B : Z.Mat T} :
    adm A → adm B → map (A.ten B) = map A * map B
  map_fst {X Y : Mold} : ob X → ob Y → X.grade = Y.grade →
    map (X.fst Y) = (W.η.ob (obj X)).fst (W.η.ob (obj Y))
  map_snd {X Y : Mold} : ob X → ob Y → X.grade = Y.grade →
    map (X.snd Y) = (W.η.ob (obj X)).snd (W.η.ob (obj Y))
  map_swap {X Y : Mold} : ob X → ob Y →
    map (X.swap Y) = (W.η.ob (obj X)).swap (W.η.ob (obj Y))
  map_lunit {X : Mold} : ob X → map X.lunit = (W.η.ob (obj X)).id
  map_runit {X : Mold} : ob X → map X.runit = (W.η.ob (obj X)).id
  map_assoc {X Y Z : Mold} : ob X → ob Y → ob Z →
    map (X.assoc Y Z) = (W.η.ob (obj X) * W.η.ob (obj Y) * W.η.ob (obj Z)).id
  ultra : Ultrafilter ℕ
  ultra_le : (ultra : Filter ℕ) ≤ divFilter
  rank {X Y : Mold} {A : X.Mat Y} :
    adm A → Tendsto A.rate ultra (𝓝 (len (map A)))

structure Twist (W : Coh) (g : Ground) where
  line : Bill → W.C.Ob
  isLine {d : Bill} : d.Over g → W.Line (line d)
  line_zero : line 0 = 1
  line_add {d e : Bill} : d.Over g → e.Over g → line (d + e) = line d * line e
  monotone {d e : Bill} : d.Over g → e.Over g → d ≤ e → W.Below (line d) (line e)
  d_line {d : Bill} : d.Over g → W.d (line d) = d.deg
  cover {d e : Bill} : d.Over g → e.Over g → d ⊔ e = 0 →
    (W.incl (line d) 1).im ⊔ (W.incl (line e) 1).im = (1 : W.C.Ob).full

structure Lit (W : Coh) (g : Ground) extends
    Reading W (Mold.Good g) (fun A => A.Global g), Twist W g where
  integral {X Y : Mold} {A : X.Mat Y} {d : Bill} :
    A.Good g → d.Over g → Budget.Pays d (Budget.entries A) →
    W.Integral (obj X) (line d * obj Y) (map A)

structure PreservesLit {W V : Coh} [W.Strict] [V.Strict] {g : Ground}
    (F : W.Map V) (L : Lit W g) (M : Lit V g) : Prop where
  ultra : L.ultra = M.ultra
  obj {X : Mold} : X.Good g → F.c.ob (L.obj X) = M.obj X
  map {X Y : Mold} {A : X.Mat Y} : A.Global g → F.g.arr (L.map A) = M.map A
  line {d : Bill} : d.Over g → F.c.ob (L.line d) = M.line d

structure LitAgrees {W : Coh} [Zonal W] [W.Linear KB] (L : Lit W ⊤) : Prop where
  line (r : RP) (t : ℝ) : L.line (t • Bill.atRP r) = (W.place r).line t
  project {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    (project W S ((W.place r).tape h)).im =
      W.bandCut ((W.place r).line (-h)) 1 (L.line ((-h) • (Sᶜ).bill))
  scalar (x : KB) : L.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x

class Coords (W : Coh) extends Zonal W, W.Linear KB where
  coords : Lit W ⊤
  agrees : @LitAgrees W toZonal toLinear coords

def lit (W : Coh) [Coords W] : Lit W ⊤ := Coords.coords

class MapCoords {W V : Coh} [Coords W] [Coords V] (F : W.Map V) : Prop
    extends MapZonal F, F.Linear KB where
  lit : PreservesLit F (lit W) (lit V)

/-! ## 3. Wide subcategories & neutral sheet `Coh.N` (`C03/Slope/{Narrow*,Neutral*}.lean`) -/

class Wide {C : Sheet} [C.Ab] (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y : C.Ob} : P X → P Y → P (HasPlus.plus X Y)
  kernel (f : C.Arr) : P f.src → P f.tgt → P (f.src.sub f.ker)
  cokernel (f : C.Arr) : P f.src → P f.tgt → P (f.tgt.quot f.im)

class WideTensor {C : Sheet} [C.Tensor] (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y : C.Ob} : P X → P Y → P (X * Y)

class WideTag {C : Sheet} [C.Tensor] [C.Tag] (P : C.Ob → Prop) : Prop where
  tag {X : C.Ob} : P X → ∀ r : ℝ, P (X.tag r)

structure CutNarrow {C : Sheet} [C.Ab] (P : C.Ob → Prop) (U : C.Cut) : Prop where
  out (X : C.Ob) : ¬ P X → U ⊓ X.full = ⊥
  sub {X : C.Ob} : P X → P (X.sub U)

section NarrowSheet
variable {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]

private lemma incl_tgt' (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X := Reg.incl_tgt ..
private lemma proj_src' (X : C.Ob) (U : C.Cut) : (X.proj U).src = X := Coker.proj_src ..
private lemma incl_im' (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full := Reg.incl_im ..
private lemma proj_ker' (X : C.Ob) (U : C.Cut) : (X.proj U).ker = U ⊓ X.full := Coker.proj_ker ..

private lemma incl_restrict' (X : C.Ob) (U : C.Cut) : X.incl (U ⊓ X.full) = X.incl U := by
  unfold Ob.incl; congr 1; exact inf_of_le_left inf_le_right

private lemma proj_restrict' (X : C.Ob) (U : C.Cut) : X.proj (U ⊓ X.full) = X.proj U := by
  unfold Ob.proj; congr 1; exact inf_of_le_left inf_le_right

private lemma wide_sub_iff_quot {X : C.Ob} {U : C.Cut} (p : P X) :
    P (X.sub U) ↔ P (X.quot U) := by
  constructor <;> intro h
  · have := Wide.cokernel (X.incl U) h (by rwa [incl_tgt'])
    rwa [incl_tgt', incl_im', Ob.quot, proj_restrict'] at this
  · have := Wide.kernel (X.proj U) (by rwa [proj_src']) h
    rwa [proj_src', proj_ker', Ob.sub, incl_restrict'] at this

private lemma narrow_quot' {U : C.Cut} (h : CutNarrow P U) {X : C.Ob} (p : P X) :
    P (X.quot U) := (wide_sub_iff_quot p).mp (h.sub p)

omit [C.Ab] in
private lemma inf_full_ne' {X Y : C.Ob} {U : C.Cut} (hu : U ≤ X.full) (hne : X ≠ Y) :
    U ⊓ Y.full = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hx1 : x ∈ X.full := hu hx.1
  have hx2 : x ∈ Y.full := hx.2
  have h0 : C.pr Y x = 0 := by
    have hpx : C.pr X x = x := C.pr_self X hx1
    rw [← hpx]
    exact C.pr_ne (Ne.symm hne) (C.pr_mem X x)
  have hpy : C.pr Y x = x := C.pr_self Y hx2
  rw [Cut.mem_bot, ← hpy, h0]

omit [C.Ab] in
private lemma sup_inf_full_distrib' (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Cut.mem_sup.mp hx.1
    have hpx : C.pr X (y + z) = y + z := C.pr_self X hx.2
    rw [← hpx, map_add]
    exact Cut.add_mem_sup
      ⟨C.adm_closed U.adm X y hy, C.pr_mem X y⟩
      ⟨C.adm_closed V.adm X z hz, C.pr_mem X z⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

private lemma narrow_sub_bot' {X : C.Ob} (p : P X) : P (X.sub ⊥) := by
  have hk : X.id.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Cut.mem_bot]
    exact (C.pr_self X hx.1).symm.trans (Cut.mem_bot.mp hx.2)
  have hs : X.id.src = X := rfl
  have := Wide.kernel X.id p p
  rwa [hs, hk] at this

private lemma narrow_bot' : CutNarrow P ⊥ where
  out _ _ := bot_inf_eq _
  sub := narrow_sub_bot'

private lemma narrow_sub_restrict' (X : C.Ob) (U : C.Cut) :
    X.sub (U ⊓ X.full) = X.sub U := congrArg Arr.src (incl_restrict' X U)

private lemma narrow_iff' {X : C.Ob} {U : C.Cut} (p : P X) (hu : U ≤ X.full) :
    CutNarrow P U ↔ P (X.sub U) := by
  refine ⟨fun h => h.sub p, fun h => ⟨?_, ?_⟩⟩
  · intro Y hn
    exact inf_full_ne' hu (by rintro rfl; exact hn p)
  · intro Y q
    by_cases e : X = Y
    · subst Y; exact h
    · rw [← narrow_sub_restrict', inf_full_ne' hu e]
      exact narrow_sub_bot' q

private lemma narrow_full' {X : C.Ob} (p : P X) : CutNarrow P X.full := by
  refine (narrow_iff' p le_rfl).mpr ?_
  have hs : (X.zero X).src = X := rfl
  have hk : (X.zero X).ker = X.full := by
    apply le_antisymm (Arr.ker_le_full (X.zero X))
    intro x hx
    exact ⟨hx, Cut.mem_bot.mpr rfl⟩
  have := Wide.kernel (X.zero X) p p
  rwa [hs, hk] at this

private lemma narrow_im' (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : CutNarrow P f.im := by
  rw [narrow_iff' pt f.im_le_full, wide_sub_iff_quot pt]
  exact Wide.cokernel _ ps pt

private lemma narrow_ker' (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : CutNarrow P f.ker :=
  (narrow_iff' ps f.ker_le_full).mpr (Wide.kernel _ ps pt)

private lemma narrow_map' {U : C.Cut} (h : CutNarrow P U) (f : C.Arr)
    (ps : P f.src) (pt : P f.tgt) : CutNarrow P (f.map U) := by
  have heq : (Arr.comp f (f.src.incl U)).im = f.map U := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hix : f.src.incl U x ∈ U ⊓ f.src.full := by
        rw [← incl_im' f.src U]
        exact ⟨x, hx, rfl⟩
      exact ⟨f.src.incl U x, hix.1, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx' : C.pr f.src x ∈ U ⊓ f.src.full := ⟨C.adm_closed U.adm f.src x hx, C.pr_mem f.src x⟩
      have hix : C.pr f.src x ∈ (f.src.incl U).im := by rw [incl_im']; exact hx'
      obtain ⟨z, hz, hzx⟩ := hix
      refine ⟨z, hz, ?_⟩
      change f ((f.src.incl U) z) = f x
      rw [hzx]
      exact C.src_rule f.good x
  exact heq ▸ narrow_im' (Arr.comp f (f.src.incl U)) (h.sub ps) pt

private lemma narrow_comap' {U : C.Cut} (h : CutNarrow P U) (f : C.Arr)
    (ps : P f.src) (pt : P f.tgt) : CutNarrow P (f.comap U) := by
  have heq : (Arr.comp (f.tgt.proj U) f).ker = f.comap U := by
    apply le_antisymm
    · intro x hx
      have hfx : f x ∈ (f.tgt.proj U).ker := ⟨by rw [proj_src']; exact Arr.apply_mem f x, hx.2⟩
      rw [proj_ker'] at hfx
      exact ⟨hx.1, hfx.1⟩
    · intro x hx
      refine ⟨hx.1, ?_⟩
      have hfx : f x ∈ (f.tgt.proj U).ker := by
        rw [proj_ker']; exact ⟨hx.2, Arr.apply_mem f x⟩
      exact hfx.2
  exact heq ▸ narrow_ker' (Arr.comp (f.tgt.proj U) f) ps (narrow_quot' h pt)

private lemma narrow_inf' {U V : C.Cut} (h : CutNarrow P U) (k : CutNarrow P V) :
    CutNarrow P (U ⊓ V) where
  out X hn := by rw [inf_right_comm, h.out _ hn, bot_inf_eq]
  sub {X} p := by
    have ps : P (X.incl U).src := h.sub p
    have pt : P (X.incl U).tgt := by rwa [incl_tgt']
    have hmc : (X.incl U).map ((X.incl U).comap V) = V ⊓ (U ⊓ X.full) := by
      rw [← incl_im' X U]
      apply le_antisymm
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨hx.2, ⟨x, hx.1, rfl⟩⟩
      · intro y hy
        obtain ⟨x, hx, hxy⟩ := hy.2
        refine ⟨x, ⟨hx, ?_⟩, hxy⟩
        change (X.incl U).run x ∈ V
        rw [hxy]
        exact hy.1
    have hs := (narrow_map' (narrow_comap' k (X.incl U) ps pt) (X.incl U) ps pt).sub p
    rw [hmc] at hs
    have heq : V ⊓ (U ⊓ X.full) = (U ⊓ V) ⊓ X.full := by ac_rfl
    rwa [heq, narrow_sub_restrict'] at hs

private lemma narrow_sup' {U V : C.Cut} (h : CutNarrow P U) (k : CutNarrow P V) :
    CutNarrow P (U ⊔ V) where
  out X hn := by rw [sup_inf_full_distrib', h.out _ hn, k.out _ hn, sup_idem]
  sub {X} p := by
    have ps : P (X.proj U).src := by rwa [proj_src']
    have pt : P (X.proj U).tgt := narrow_quot' h p
    have hcm : (X.proj U).comap ((X.proj U).map V) = (U ⊔ V) ⊓ X.full := by
      apply le_antisymm
      · intro x hx
        obtain ⟨y, hy, hyx⟩ := hx.2
        have hyf : C.pr X y ∈ X.full := C.pr_mem X y
        have hy' : C.pr X y ∈ V := C.adm_closed V.adm X y hy
        have hpy : (X.proj U) (C.pr X y) = (X.proj U) y := by
          have := C.src_rule (X.proj U).good y
          rwa [proj_src'] at this
        have hxf : x ∈ X.full := (proj_src' X U) ▸ hx.1
        have hdiff : x - C.pr X y ∈ (X.proj U).ker := by
          refine ⟨by rw [proj_src']; exact X.full.sub_mem hxf hyf, ?_⟩
          change (X.proj U).run (x - C.pr X y) = 0
          rw [map_sub, hpy, hyx, sub_self]
        rw [proj_ker'] at hdiff
        have hsum : x ∈ U ⊔ V := by
          rw [← sub_add_cancel x (C.pr X y)]; exact Cut.add_mem_sup hdiff.1 hy'
        exact ⟨hsum, hxf⟩
      · intro x hx
        rw [sup_inf_full_distrib'] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Cut.mem_sup.mp hx
        refine ⟨by rw [proj_src']; exact X.full.add_mem ha.2 hb.2, ?_⟩
        have ha0 : (X.proj U) a = 0 := (by rw [proj_ker']; exact ha : a ∈ (X.proj U).ker).2
        change (X.proj U).run (a + b) ∈ (X.proj U).map V
        rw [map_add, ha0, zero_add]
        exact ⟨b, hb.1, rfl⟩
    have hs := (narrow_comap' (narrow_map' k (X.proj U) ps pt) (X.proj U) ps pt).sub p
    rwa [hcm, narrow_sub_restrict'] at hs

omit [Wide P] in
private lemma narrow_finite' {U : C.Cut} (h : CutNarrow P U) :
    ∃ s : Finset (Subtype P), ∀ x ∈ U, ∑ X ∈ s, C.pr X.val x = x := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.subtype P, fun x hx => ?_⟩
  rw [Finset.sum_subtype_eq_sum_filter (fun X => C.pr X x), Finset.sum_filter_of_ne, hs x hx]
  intro X _ ne
  by_contra hn
  have hmem : C.pr X x ∈ U ⊓ X.full := ⟨C.adm_closed U.adm X x hx, C.pr_mem X x⟩
  exact ne (Cut.mem_bot.mp ((h.out X hn).le hmem))

/-- Full exact subcategory sheet on a wide class (`C03/Slope/Narrow.lean:146`). -/
def narrowSheet (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : Sheet where
  Ob := Subtype P
  El := C.El
  adm U := ∃ h : C.adm U, CutNarrow P ⟨U, h⟩
  fiber X := C.fiber X.val
  pr X := C.pr X.val
  arrows X Y := C.arrows X.val Y.val
  zero := ⟨0, Wide.zero⟩
  plus X Y := ⟨HasPlus.plus X.val Y.val, Wide.plus X.property Y.property⟩
  fst X Y := C.fst X.val Y.val
  snd X Y := C.snd X.val Y.val
  inl X Y := C.inl X.val Y.val
  inr X Y := C.inr X.val Y.val
  adm_bot := ⟨C.adm_bot, narrow_bot' (C := C) (P := P)⟩
  adm_inf := fun {U V} hu hv => ⟨C.adm_inf hu.1 hv.1, by
    exact narrow_inf' (C := C) (P := P) (U := ⟨U, hu.1⟩) (V := ⟨V, hv.1⟩) hu.2 hv.2⟩
  adm_sup := fun {U V} hu hv => ⟨C.adm_sup hu.1 hv.1, by
    exact narrow_sup' (C := C) (P := P) (U := ⟨U, hu.1⟩) (V := ⟨V, hv.1⟩) hu.2 hv.2⟩
  adm_fiber X := ⟨C.adm_fiber X.val, narrow_full' (C := C) (P := P) X.property⟩
  pr_mem X := C.pr_mem X.val
  pr_self X := C.pr_self X.val
  pr_ne h := C.pr_ne (fun e => h (Subtype.ext e))
  adm_closed hu X := C.adm_closed hu.1 X.val
  adm_finite hu := narrow_finite' (C := C) (P := P) hu.2
  src_rule := C.src_rule
  tgt_rule := C.tgt_rule
  adm_map := fun {X Y f U} hf hu =>
    ⟨C.adm_map hf hu.1, narrow_map' (C := C) (P := P) hu.2 ⟨X.val, Y.val, f, hf⟩ X.property Y.property⟩
  adm_comap := fun {X Y f V} hf hv =>
    ⟨C.adm_comap hf hv.1, narrow_comap' (C := C) (P := P) hv.2 ⟨X.val, Y.val, f, hf⟩ X.property Y.property⟩
  id_rule _ := C.id_rule _
  comp_rule := C.comp_rule
  fiber_zero := C.fiber_zero
  fst_rule _ _ := C.fst_rule ..
  snd_rule _ _ := C.snd_rule ..
  inl_rule _ _ := C.inl_rule ..
  inr_rule _ _ := C.inr_rule ..
  fst_pair _ _ := C.fst_pair _ _
  snd_pair _ _ := C.snd_pair _ _
  pair_fst_snd _ _ := C.pair_fst_snd _ _
  graph_rule X Y f s t h := C.graph_rule _ _ f s t h.choose

/-- Widening inclusion functor from a narrow sheet (`C03/Slope/NarrowMap.lean`). -/
def narrowIncl (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] :
    (narrowSheet C P).Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso := by intros; trivial
  ob X := X.1
  arr f := ⟨f.src.1, f.tgt.1, f.run, f.good⟩
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

end NarrowSheet

/-- Neutral bundle sheet `W.N` (`C03/Slope/Neutral.lean:20`). -/
def neutralSheet (W : Coh) [Wide W.Neutral] : Sheet :=
  narrowSheet W.C W.Neutral

/-- Generic fiber functor `W.νη : W.N → W.G` (`C03/Slope/Neutral.lean:24`). -/
def neutralEta (W : Coh) [Wide W.Neutral] : (neutralSheet W).Map W.G where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso := by intros; trivial
  ob X := W.η.ob X.1
  arr f := W.η.arr ⟨f.src.1, f.tgt.1, f.run, f.good⟩
  src_arr f := W.η.src_arr _
  tgt_arr f := W.η.tgt_arr _
  arr_id' X _ := W.η.arr_id' X.1 (Map.Total.all _)
  arr_add' f g hp _ _ :=
    W.η.arr_add' ⟨f.src.1, f.tgt.1, f.run, f.good⟩ ⟨g.src.1, g.tgt.1, g.run, g.good⟩
      ⟨congrArg Subtype.val hp.src, congrArg Subtype.val hp.tgt⟩
      (Map.Total.all _) (Map.Total.all _)
  arr_comp' g f hm _ _ _ :=
    W.η.arr_comp' ⟨g.src.1, g.tgt.1, g.run, g.good⟩ ⟨f.src.1, f.tgt.1, f.run, f.good⟩
      (congrArg Subtype.val hm) (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)

end Conjectures.Bsd.RadcomMegaC04C06

import Mathlib
import Conjectures.Bsd.ClosureExportRadcomBookV2

import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureTiltStrongReflect
import Conjectures.Bsd.ClosureP20PageReflect

/-!
# Transport and reflection for the tensor-compatible book

Adapted from OpenAI math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
BSD/RADCOM/C02/Book/TransportBook and Transport (Apache-2.0).
The graph construction and single-cut test follow the verified Goldbach
ClosureRadcomStrongBuildTheory (Step0 and main file), and the page reflection
argument follows ClosureP20PageReflect at the universe used here.

We recover degree from strong pressure, pull back regular filtrations by
isometry, and recover arrows from graphs using the first projection.
All permutation actions below respect the tensor rule of BookV2.
-/

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
variable {A : W.C.Ob} {B : V.C.Ob}
open Conjectures.Bsd.TiltReflection
open scoped Topology
open Set

-- Pull a filtration back from the image by checking its continuity and its moment.
theorem pullFil {L M : Type*} [RankLat L] [RankLat M] {k : L → M}
    (hk : Embed 1 k) {u : ℝ → L} {v : ℝ → M}
    (hv : IsFil v) (he : ∀ s, k (u s) = v s) : IsFil u := by
  have hi : Isometry k := Isometry.of_dist_eq fun x y => by rw [hk.dist_eq,one_mul]
  constructor
  · intro x y h
    apply gap_eq_zero.mp
    have hl : k (u y) ≤ k (u x) := by rw [he,he]; exact hv.anti h
    simpa only [hk.gap_eq,one_mul] using gap_eq_zero.mpr hl
  · intro t
    apply hi.isEmbedding.isInducing.continuousWithinAt_iff.mpr
    rw [show k ∘ u = v from funext he]
    exact hv.left t
  · have ht : total M = total L := by
      simpa only [hk.top,one_mul,total] using hk.len_eq ⊤
    have hz (s : ℝ) : tailLen v s = tailLen u s := by
      rw [tailLen,tailLen,← he,hk.len_eq,one_mul,ht]
    simpa only [hz] using hv.tail

abbrev space (W : Coh) (A : W.C.Ob) := Set.Iic (W.η.ob A).full
def sendCut (A : W.C.Ob) (B : V.C.Ob) (e : F.c.ob A = B)
    (x : space W A) : space V B :=
  ⟨F.g.cut x, by change F.g.cut x ≤ (V.η.ob B).full
                 rw [← e,F.eta_ob,← cutFull]; exact cutMono F.g x.property⟩

theorem emb (e : F.c.ob A = B) : Embed 1 (sendCut F A B e) where
  nonneg := zero_le_one
  top := Subtype.ext (by change F.g.cut (W.η.ob A).full = (V.η.ob B).full
                         rw [← e,F.eta_ob,cutFull])
  mono := fun _ _ h => cutMono F.g h
  len_eq x := by
    rw [one_mul]
    exact cutLen F.g F.rk x.property
  inf x y := Subtype.ext (Sheet.Map.PP.inf _ _ (dom F.g _) x.property y.property)

abbrev send (e : F.c.ob A = B) : (W.η.ob A).Flag → (V.η.ob B).Flag :=
  pushF (sendCut F A B e)

theorem send_at (e : F.c.ob A = B) (x : (W.η.ob A).Flag) (t : ℝ) :
    (send F e x).atCut t = F.g.cut (x.atCut t) :=
  congrArg Subtype.val ((emb F e).toPush.cut_push (Y := (V.η.ob B).Flag) x t)

theorem send_zero (e : F.c.ob A = B) : send F e 0 = 0 :=
  (emb F e).toPush.push_zero

theorem send_dist (e : F.c.ob A = B) (x y : (W.η.ob A).Flag) :
    dist (send F e x) (send F e y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  exact ((emb F e).dist_push_sq x y).trans (one_mul _)

theorem send_law (e : F.c.ob A = B) (x y : (W.η.ob A).Flag) :
    displ (send F e x) (send F e y) = displ x y := by
  exact ((emb F e).displ_push x y).trans (by rw [ENNReal.ofReal_one, one_smul])

theorem send_lift (e : F.c.ob A = B) (y : (V.η.ob B).Flag)
    (h : ∀ t, ∃ X, X ≤ (W.η.ob A).full ∧ F.g.cut X = y.atCut t) :
    ∃ x, send F e x = y := by
  choose u hu he using h
  let w : ℝ → space W A := fun s => ⟨u s,hu s⟩
  have hfil : IsFil w := pullFil (emb F e) (isFil_cut y) (fun s => Subtype.ext (he s))
  refine ⟨assemble (W.η.ob A).Flag w,atCut_ext fun t => ?_⟩
  rw [send_at]
  change F.g.cut (cut (assemble (W.η.ob A).Flag w) t).val = _
  rw [cut_assemble hfil]
  exact he t
end
end KeepBook

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
open Conjectures.Bsd.TiltReflection
-- The single-cut recovery argument below adapts ClosureRadcomStrongBuildTheory.
variable {W : Coh} [W.Metric] {A : W.C.Ob}

-- Weight twice the tilt converts the objective into a distance penalty.
def probe (X : W.G.Cut) (t : ℝ) : Pens (Fin 1) W.G.Cut :=
  ⟨fun _ => 2 * t, fun _ => X⟩

omit [W.Metric] in
theorem probeScore (A : W.C.Ob) (X Y : W.G.Cut) (t : ℝ) :
    ((W.D A).penalize (probe X t)).score (-t) Y =
      W.deg A Y + t * len X - t * dist Y X := by
  rw [Cut.dist_eq]
  simp only [Deg.score, Deg.penalize, D, Pens.loss, probe, Fin.sum_univ_one, d1, gap,
    inf_comm X Y]
  ring

theorem probeBound (a : W.Bundle A) (X : W.G.Cut) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (((W.D A).penalize (probe X t)).score (-t) ''
      {y | ((W.D A).penalize (probe X t)).Reg y}) := by
  obtain ⟨c,hc⟩ := Coh.Metric.bdd a
  refine ⟨c + t * len X, ?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  rw [probeScore]
  exact (sub_le_self _ (mul_nonneg ht dist_nonneg)).trans (add_le_add_left (hc hY) _)

-- Recover the closed hypograph from all one-target pressure tests.
theorem probeRecover (a : W.Bundle A) (X : W.G.Cut) (d : ℝ) :
    (W.Reg A X ∧ d ≤ W.deg A X) ↔
      ∀ t : ℝ, 0 ≤ t → d + t * len X ≤ (W.D A).P (probe X t) t := by
  constructor
  · rintro ⟨r,l⟩ t ht
    apply le_trans _ (le_csSup (probeBound a X ht) (Set.mem_image_of_mem _ (show X ∈
      {y | ((W.D A).penalize (probe X t)).Reg y} from r)))
    rw [probeScore, dist_self, mul_zero, sub_zero]
    exact add_le_add_left l _
  intro h
  by_contra hn
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (Coh.Metric.closed a).isOpen_compl (X,d) hn
  obtain ⟨c,hc⟩ := Coh.Metric.bdd a
  obtain ⟨Y,r⟩ : ∃ Y, W.Reg A Y := by
    exact ⟨⊥, ⟨a,bot_le⟩, ⊥,bot_le,Sheet.Map.PP.bot⟩
  -- Outside the ball the penalty dominates the global degree bound.
  let t := max 0 ((c - d + δ)/δ)
  have ht : 0 ≤ t := le_max_left _ _
  have htδ : c - d + δ ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  have u : (W.D A).P (probe X t) t ≤ d + t * len X - δ / 2 := by
    refine csSup_le ⟨_, Y, r, rfl⟩ ?_
    rintro _ ⟨Z,hZ,rfl⟩
    rw [probeScore]
    by_cases hz : dist Z X < δ
    · have m : W.deg A Z < d - δ / 2 := by
        by_contra! he
        apply hball (a := (Z,d - δ / 2)) _ ⟨hZ,he⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
        exact ⟨hz, by constructor <;> linarith⟩
      linarith [mul_nonneg ht (dist_nonneg (x := Z) (y := X))]
    · linarith [hc (show W.Reg A Z from hZ), mul_le_mul_of_nonneg_left (le_of_not_gt hz) ht]
  linarith [h t ht]

theorem transfer {U V : Coh} [U.Core] [V.Core] (F : U.Strong V)
    {A : U.C.Ob} (a : U.Bundle A) {X : U.G.Cut} (hx : X ≤ (U.η.ob A).full) (d : ℝ) :
    (V.Reg (F.c.ob A) (F.g.cut X) ∧ d ≤ V.deg (F.c.ob A) (F.g.cut X)) ↔
    (U.Reg A X ∧ d ≤ U.deg A X) := by
  rw [probeRecover (F.bundle a), probeRecover a, cutLen F.g F.rk hx]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have z := F.P_fin a (probe X t) t (fun _ => mul_nonneg (by norm_num) ht) (fun _ => hx)
  exact iff_of_eq (congrArg (fun q => d + t * len X ≤ q) z)

theorem toClear {U V : Coh} [U.Core] [V.Core] (F : U.Strong V)
    {A : U.C.Ob} {X : U.G.Cut} (r : U.Reg A X) :
    V.Reg (F.c.ob A) (F.g.cut X) ∧ V.deg (F.c.ob A) (F.g.cut X) = U.deg A X := by
  obtain ⟨hy,h⟩ := (transfer F r.bundle r.le _).mpr ⟨r,le_rfl⟩
  exact ⟨hy,le_antisymm ((transfer F r.bundle r.le _).mp ⟨hy,le_rfl⟩).2 h⟩

theorem pressure0 (W : Coh) (A : W.C.Ob) (p : Pens (Fin 0) W.G.Cut) :
    (W.D A).P p 0 = sSup (W.deg A '' {x | W.Reg A x}) := by
  simp [Deg.P,Deg.H,Deg.score,Deg.penalize,D,Pens.loss]
  congr 2
  funext x
  simp [Deg.score]

theorem neutral_up {U V : Coh} [U.Core] [V.Core] (F : U.Strong V)
    {A : U.C.Ob} (h : U.Neutral A) : V.Neutral (F.c.ob A) := by
  refine neutral_iff.mpr ⟨F.bundle h.bundle,(F.d A).trans h.eq,?_⟩
  have e := F.P_fin h.bundle (n := 0) ⟨Fin.elim0,Fin.elim0⟩ 0 (fun i => i.elim0)
    (fun i => i.elim0)
  rw [pressure0,pressure0] at e
  intro X hx
  obtain ⟨c,hc⟩ := Coh.Metric.bdd (F.bundle h.bundle)
  have b : BddAbove (V.deg (F.c.ob A) '' {x | V.Reg (F.c.ob A) x}) := by
    refine ⟨c,?_⟩
    rintro _ ⟨Y,hY,rfl⟩
    exact hc hY
  refine (le_csSup b ⟨X,hx,rfl⟩).trans (e.le.trans ?_)
  have r : U.Reg A ⊥ := ⟨⟨h.bundle,bot_le⟩,⊥,bot_le,Sheet.Map.PP.bot⟩
  refine csSup_le ⟨_,⊥,r,rfl⟩ ?_
  rintro _ ⟨Y,hY,rfl⟩
  exact h.le hY
end
end KeepBook

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
variable {A : W.C.Ob} {B : V.C.Ob}
open Conjectures.Bsd.TiltReflection
section
variable {C D : Sheet} (G : C.Map D) [G.Total] {X Y : C.Ob} {f g : C.Arr}

omit [G.Total] in
theorem arrOn (h : f.On X Y) : (G.arr f).On (G.ob X) (G.ob Y) :=
  ⟨(G.src_arr f).trans (congrArg _ h.src),(G.tgt_arr f).trans (congrArg _ h.tgt)⟩
theorem arrId (X : C.Ob) : G.arr X.id = (G.ob X).id := G.arr_id' X (dom G _)
theorem arrComp (h : f.tgt = g.src) :
    G.arr (g.comp f) = (G.arr g).comp (G.arr f) :=
  G.arr_comp' g f h (dom G _) (dom G _) (dom G _)
variable [G.PP]
theorem arrIso (h : f.Iso) : (G.arr f).Iso := by
  constructor
  · change (G.arr f).ker = ⊥
    rw [← cutKer,show f.ker = ⊥ from h.1]
    exact Sheet.Map.PP.bot
  · change (G.arr f).im = (G.arr f).tgt.full
    rw [← cutIm,show f.im = f.tgt.full from h.2,cutFull,G.tgt_arr]

theorem cutInj [G.Reflects] {P Q : C.Cut} (p : P ≤ X.full) (q : Q ≤ X.full)
    (he : G.cut P = G.cut Q) : P = Q :=
  le_antisymm (Sheet.Map.Reflects.le_of (dom G X) p q he.le)
    (Sheet.Map.Reflects.le_of (dom G X) q p he.ge)

theorem reflectIso [G.Reflects] (h : (G.arr f).Iso) : f.Iso := by
  constructor
  · apply cutInj G (X := f.src) (P := f.ker) (Q := ⊥) (fun _ hx => hx.1) bot_le
    rw [cutKer,show (G.arr f).ker = ⊥ from h.1]
    exact (show G.cut ⊥ = ⊥ from Sheet.Map.PP.bot).symm
  · apply cutInj G (X := f.tgt) (P := f.im) (Q := f.tgt.full)
      (Arr.map_le_full _ _) le_rfl
    rw [cutIm,show (G.arr f).im = (G.arr f).tgt.full from h.2,G.tgt_arr,cutFull]

variable [C.Tensor] [D.Tensor] [G.Sym] [G.StrictMul]
omit [G.Total] [G.PP] in
theorem obOne : G.ob 1 = 1 := by
  have ht : G.unit = (1 : D.Ob).id :=
    (Sheet.Map.StrictMul.unit_one (F := G)).trans Tensor.id_one.symm
  exact G.splits.unit_on.src.symm.trans (congrArg Arr.src ht)
omit [G.PP] in
theorem power {B : D.Ob} (e : G.ob X = B) (n : ℕ) : G.ob (X ^ n) = B ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,obOne]
  | succ n ih => rw [pow_succ,obMul,ih,e,pow_succ]
omit [G.PP] in
theorem arrSwap (X Y : C.Ob) : G.arr (X.swap Y) = (G.ob X).swap (G.ob Y) := by
  have h : ((G.ob X).swap (G.ob Y)).comp (G.split X Y) =
      (G.split Y X).comp (G.arr (X.swap Y)) :=
    Sheet.Map.Sym.swap X Y (dom G _) (dom G _)
  have hs : ((G.ob X).swap (G.ob Y)).src = G.ob X * G.ob Y := (Tensor.braid_on _ _).src
  have ht : (G.arr (X.swap Y)).tgt = G.ob Y * G.ob X := by
    rw [G.tgt_arr,Ob.swap,(Tensor.braid_on X Y).tgt,obMul]
  rw [splitId,splitId,← hs,← ht,compId,idComp] at h
  exact h.symm
end

theorem eta_cut {U : W.C.Cut} (h : U ≤ A.full) :
    V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  rw [← Sheet.Reg.incl_im A U h,cutIm,cutIm,F.eta_arr,cutIm,cutIm]

theorem rank (A : W.C.Ob) : V.r (F.c.ob A) = W.r A := by
  rw [Coh.r,F.eta_ob,F.rk]
  rfl
section
variable [W.Dense] [W.Trimmed] [F.Trim]
theorem bundleDown (h : V.Bundle (F.c.ob A)) : W.Bundle A := by
  have : F.c.IsEquiv := Strong.Trim.equiv
  rw [W.bundle_iff]
  intro U hu hz
  have he : F.c.cut U = ⊥ := by
    apply (V.bundle_iff _).mp h
    · rw [← cutFull]
      exact cutMono F.c hu
    rw [eta_cut F hu,hz]
    exact Sheet.Map.PP.bot
  exact cutInj F.c hu bot_le (he.trans (show F.c.cut ⊥ = ⊥ from Sheet.Map.PP.bot).symm)
end
end
end KeepBook

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
open Conjectures.Bsd.TiltReflection
variable {C D : Sheet} {X Y : C.Ob} {U : C.Cut} {f g : C.Arr}

-- Graph recognition by totality and injectivity of the first projection.
theorem makeArr (hu : U ≤ (X.plus Y).full) (ht : (X.fst Y).map U = X.full)
    (hs : U ⊓ (X.fst Y).ker = ⊥) : ∃ f : C.Arr, f.On X Y ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    have hm : X.id x ∈ (X.fst Y).map U := by rw [ht]; exact X.id_mem x
    obtain ⟨z,hz,hx⟩ := hm
    have hz' : X.zip Y x (X.snd Y z) = z := by
      rw [← Ob.zip_id_left,← hx,Ob.unzip z (hu hz)]
    refine ⟨_,⟨Ob.snd_mem (X:=X) (Y:=Y) z, by rw [hz']; exact hz⟩,?_⟩
    rintro y ⟨hy,hy'⟩
    have he : X.zip Y x y - z ∈ U ⊓ (X.fst Y).ker := by
      refine ⟨U.sub_mem hy' hz, (X.plus Y).full.sub_mem (hu hy') (hu hz),?_⟩
      change X.fst Y (X.zip Y x y - z) = 0
      rw [map_sub,Ob.fst_zip,hx,sub_self]
    rw [hs,Cut.mem_bot,sub_eq_zero] at he
    rw [← he,Ob.snd_zip,Ob.id_apply hy]
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _,zipval _⟩ ⟨hy,e⟩
  let a : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem _) (by rw [Ob.zip_zero_zero];exact U.zero_mem)
    map_add' := fun x y => uniq (Y.full.add_mem (mem x) (mem y)) (by
      rw [Ob.zip_add]; exact U.add_mem (zipval x) (zipval y)) }
  have hsg : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp a) = U.sg := by
    ext z
    change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
    constructor
    · rintro ⟨x,_,rfl⟩
      exact zipval x
    · intro hz
      refine ⟨_,Ob.fst_mem (X:=X) (Y:=Y) z,?_⟩
      rw [uniq (x:=X.fst Y z) (Ob.snd_mem (X:=X) (Y:=Y) z) (by rw [Ob.unzip z (hu hz)]; exact hz),Ob.unzip z (hu hz)]
  have good : a ∈ C.arrows X Y := by
    refine C.graph_rule X Y a ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [Ob.zip_id_left]; exact zipval x)
    · rw [hsg];exact U.adm
  let b : C.Arr := ⟨X,Y,a,good⟩
  have hb : b.On X Y := ⟨rfl,rfl⟩
  refine ⟨b,hb,Cut.ext fun z => ?_⟩
  rw [hb.mem_graph]
  constructor
  · rintro ⟨hz,he⟩
    have hm := zipval (X.fst Y z)
    change val _ = _ at he
    rwa [he,Ob.unzip z hz] at hm
  · intro hz
    exact ⟨hu hz,uniq (x:=X.fst Y z) (Ob.snd_mem (X:=X) (Y:=Y) z) (by rw [Ob.unzip z (hu hz)]; exact hz)⟩

theorem graph_total (hf : f.On X Y) : (X.fst Y).map f.graph = X.full := by
  refine le_antisymm (Arr.map_le_full _ _) ?_
  intro x hx
  refine ⟨X.zip Y x (f x),(hf.zip_mem_graph (hf.apply_mem x)).mpr rfl,?_⟩
  rw [Ob.fst_zip,Ob.id_apply hx]

theorem graph_single (hf : f.On X Y) : f.graph ⊓ (X.fst Y).ker = ⊥ := by
  apply le_bot_iff.mp
  rintro z ⟨h,hk⟩
  obtain ⟨hz,he⟩ := hf.mem_graph.mp h
  have e := (Arr.mem_ker.mp hk).2
  rw [e,map_zero] at he
  rw [Cut.mem_bot,← Ob.unzip z hz,e,← he,Ob.zip_zero_zero]
end
end KeepBook

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
open Conjectures.Bsd.TiltReflection
variable {C D : Sheet} (G : C.Map D) [G.Total] [G.PP] [G.StrictAdd]
    {X Y : C.Ob} {f g : C.Arr}

omit [G.PP] in
theorem arrFst (X Y : C.Ob) : G.arr (X.fst Y) = (G.ob X).fst (G.ob Y) :=
  Sheet.Map.StrictAdd.fst X Y (dom G _) (dom G _)
omit [G.PP] in
theorem arrSnd (X Y : C.Ob) : G.arr (X.snd Y) = (G.ob X).snd (G.ob Y) :=
  Sheet.Map.StrictAdd.snd X Y (dom G _) (dom G _)
omit [G.PP] in
theorem plus (X Y : C.Ob) : G.ob (X.plus Y) = (G.ob X).plus (G.ob Y) :=
  (G.src_arr (X.fst Y)).symm.trans (congrArg Arr.src (arrFst G X Y))

theorem cutGraph (f : C.Arr) : G.cut f.graph = (G.arr f).graph := by
  let a := f.src.id.pair f
  have h : (f.src.snd f.tgt).comp a = f := by
    refine Arr.ext rfl rfl fun x => ?_
    unfold a
    rw [Arr.comp_apply,Arr.pair_apply_id,Ob.snd_zip,Ob.id_apply (f.apply_mem x)]
  have ha : (G.arr a).tgt = (G.arr f).src.plus (G.arr f).tgt := by
    rw [G.tgt_arr,G.src_arr,G.tgt_arr,← plus]
    rfl
  have hf : ((G.arr f).src.fst (G.arr f).tgt).comp (G.arr a) = (G.arr f).src.id := by
    rw [G.src_arr,G.tgt_arr,← arrFst,← arrComp G (f := a) (g := f.src.fst f.tgt) rfl]
    change G.arr ((f.src.id.tgt.fst f.tgt).comp (f.src.id.pair f)) = _
    rw [Arr.fst_comp_pair,arrId]
  have hs : ((G.arr f).src.snd (G.arr f).tgt).comp (G.arr a) = G.arr f := by
    rw [G.src_arr,G.tgt_arr,← arrSnd,← arrComp G (f := a) (g := f.src.snd f.tgt) rfl,h]
  have he : G.arr a = (G.arr f).src.id.pair (G.arr f) := by
    refine Arr.ext ?_ ha ?_
    · rw [G.src_arr,Arr.src_pair,Ob.src_id,G.src_arr]; rfl
    intro x
    have hm := (G.arr a).apply_mem x
    rw [ha] at hm
    rw [Arr.pair_apply_id,← Arr.congr_apply hf x,← Arr.congr_apply hs x]
    exact (Ob.unzip (G.arr a x) hm).symm
  change G.cut a.im = _
  rw [cutIm,he];rfl

variable [G.Reflects]
theorem arrInj (h : f.Par g) (eq : G.arr f = G.arr g) : f = g := by
  apply (Arr.graph_inj h).mp
  apply cutInj G (Arr.graph_le_full f) ((show g.On f.src f.tgt from
      ⟨h.src.symm,h.tgt.symm⟩).graph_le_full)
  rw [cutGraph,cutGraph,eq]

-- Pull the target graph back as a cut. Both projection tests reflect.
theorem arrSurj [G.CutSurj] {b : D.Arr} (t : b.On (G.ob X) (G.ob Y)) :
    ∃ a : C.Arr, a.On X Y ∧ G.arr a = b := by
  obtain ⟨U,hu,he⟩ := Sheet.Map.CutSurj.cut_surj (X.plus Y) (dom G _) b.graph
    (by rw [plus];exact t.graph_le_full)
  have h1 : (X.fst Y).map U = X.full := by
    apply cutInj G (X := X) (Arr.map_le_full _ _) le_rfl
    have h : G.cut ((X.fst Y).map U) = (G.arr (X.fst Y)).map (G.cut U) :=
      Sheet.Map.PP.map _ _ (dom G _) (dom G _) hu
    rw [h,arrFst,he,graph_total t,cutFull]
  have h2 : U ⊓ (X.fst Y).ker = ⊥ := by
    have hk : (X.fst Y).ker ≤ (X.plus Y).full := fun _ hx => hx.1
    apply cutInj G (inf_le_left.trans hu) bot_le
    have h : G.cut (U ⊓ (X.fst Y).ker) = G.cut U ⊓ G.cut (X.fst Y).ker :=
      Sheet.Map.PP.inf _ _ (dom G _) hu hk
    rw [h,cutKer,arrFst,he,graph_single t]
    exact (show G.cut ⊥ = ⊥ from Sheet.Map.PP.bot).symm
  obtain ⟨a,ha,ha'⟩ := makeArr hu h1 h2
  refine ⟨a,ha,(Arr.graph_inj ((arrOn G ha).par t)).mp ?_⟩
  rw [← cutGraph,ha',he]
end
end KeepBook

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
variable {A : W.C.Ob} {B : V.C.Ob}
open Conjectures.Bsd.TiltReflection
theorem gInj {X : W.G.Ob} {U D : W.G.Cut} (u : U ≤ X.full) (d : D ≤ X.full)
    (e : F.g.cut U = F.g.cut D) : U = D := by
  have hi : F.g.cut (U ⊓ D) = F.g.cut U ⊓ F.g.cut D :=
    Sheet.Map.PP.inf _ _ (dom F.g _) u d
  have hp : len (U ⊓ D) = len U := by
    rw [← cutLen F.g F.rk (inf_le_left.trans u),hi,← e,inf_idem,cutLen F.g F.rk u]
  have hq : len (U ⊓ D) = len D := by
    rw [← cutLen F.g F.rk (inf_le_left.trans u),hi,e,inf_idem,cutLen F.g F.rk d]
  exact (eq_of_len_eq inf_le_left hp).symm.trans (eq_of_len_eq inf_le_right hq)

theorem clearUp (e : F.c.ob A = B) (x) (h : BookClear W A x) :
    BookClear V B (send F e x) := by
  subst B
  intro t
  rw [send_at]
  exact ⟨(toClear F (h t).1).1,(toClear F (h t).1).2.trans (h t).2⟩

theorem mapCutEq (e : F.c.ob A = B) (x y) {g : W.C.Arr} (on : g.On A A) (t : ℝ) :
    (V.η.arr (F.c.arr g)).map ((send F e x).atCut t) = (send F e y).atCut t ↔
    (W.η.arr g).map (x.atCut t) = y.atCut t := by
  have hg := arrOn W.η on
  have l : x.atCut t ≤ (W.η.arr g).src.full := by rw [hg.src]; exact x.atCut_le t
  have k : F.g.cut ((W.η.arr g).map (x.atCut t)) =
      (F.g.arr (W.η.arr g)).map (F.g.cut (x.atCut t)) :=
    Sheet.Map.PP.map _ _ (dom F.g _) (dom F.g _) l
  rw [send_at,send_at,F.eta_arr,← k]
  exact ⟨gInj F ((Arr.map_le_full ..).trans (by rw [hg.tgt])) (y.atCut_le t),
    congrArg F.g.cut⟩

theorem cutFullPow (e : F.c.ob A = B) (m : ℕ) :
    F.g.cut (W.η.ob (A^m)).full = (V.η.ob (B^m)).full := by
  rw [← power F.c e m,F.eta_ob,cutFull]

theorem padCutEq {n m k : ℕ} (h : n + m = k) (e : F.c.ob A = B) (x y) (t : ℝ) :
    (send F (power F.c e k) x).atCut t =
      (send F (power F.c e n) y).atCut t * (V.η.ob (B^m)).full ↔
    x.atCut t = y.atCut t * (W.η.ob (A^m)).full := by
  rw [send_at,send_at,← cutFullPow F e m,← cutMul F.g (y.atCut_le t) le_rfl]
  refine ⟨gInj F (x.atCut_le t) ?_,congrArg F.g.cut⟩
  rw [← h,pow_add,obMul,Rectangle.full_mul]
  exact sup_eq_right.mp ((Rectangle.sup_mul _ _ _).symm.trans
    (congrArg (· * (W.η.ob (A^m)).full) (sup_eq_right.mpr (y.atCut_le t))))

section
variable [W.Dense] [W.Trimmed] [F.Trim]
theorem neutralDown (h : V.Neutral (F.c.ob A)) : W.Neutral A := by
  refine neutral_iff.mpr ⟨bundleDown F h.bundle,(F.d A).symm.trans h.eq,?_⟩
  intro X hx
  rw [← (toClear F hx).2]
  exact h.le (toClear F hx).1

theorem clearDown (e : F.c.ob A = B) (y) (hy : BookClear V B y) :
    ∃ x, BookClear W A x ∧ send F e x = y := by
  subst B
  have : F.c.IsEquiv := Strong.Trim.equiv
  have lift (t : ℝ) : ∃ X, X ≤ (W.η.ob A).full ∧ F.g.cut X = y.atCut t := by
    obtain ⟨Z,hZ,eq⟩ := (hy t).1.lift
    obtain ⟨U,hu,rfl⟩ := Sheet.Map.CutSurj.cut_surj A (dom F.c _) Z hZ
    refine ⟨W.η.cut U,?_,(eta_cut F hu).symm.trans eq⟩
    rw [← cutFull]
    exact cutMono W.η hu
  obtain ⟨x,hx⟩ := send_lift F (A:=A) rfl y lift
  refine ⟨x,fun t => ?_,hx⟩
  have h := hy t
  rw [← hx,send_at] at h
  have a := bundleDown F h.1.bundle
  have r := ((transfer F a (x.atCut_le t) _).mp ⟨h.1,le_rfl⟩).1
  exact ⟨r,(toClear F r).2.symm.trans h.2⟩
end
end
end KeepBook

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
variable {A : W.C.Ob} {B : V.C.Ob}
open ReadLift
-- The verified Page reflection proof is needed here at the universe of sheet flags.
theorem reflectPage : (∀ (A : Type) (X Y : Type 1) [Finite A] [Nonempty A] [BTCone X] [BTCone Y] (p : X → Prop) (q : Y → Prop) (P : Page A Y q) (f : X → Y), f 0 = 0 → (∀ x y : X, dist (f x) (f y) = dist x y) → (∀ x y : X, displ (f x) (f y) = displ x y) → (∀ y : Y, q y → ∃ x : X, p x ∧ f x = y) → ∃ Q : Page A X p, ∀ (α : Type) (r : A → α), Uniform r → f (Q.read r) = P.read r) := by
  intro A X Y _ _ _ _ p q P f hz hd law ok
  have inj := (isometry_iff_dist_eq.mpr hd).injective
  have add := similarity_cadd (c := 1) hz (fun _ _ => by rw [hd, one_mul])
  classical
  let back (y : Y) : X := if h : q y then (ok y h).choose else 0
  have good {y} (h : q y) : p (back y) ∧ f (back y) = y := by
    simpa only [back, dite_eq_left h] using (ok y h).choose_spec
  have read {α : Type} {r : A → α} (hr : Uniform r) :
      f (back (P.read r)) = P.read r := (good (P.read_ok hr)).2
  exact ⟨{
    read r := back (P.read r)
    read_map hr e := congrArg _ (P.read_map hr e)
    read_joint {α β r s} h := by
      apply inj
      rw [read h, add, read (compose (uniform_fst _ _) h), read (compose (uniform_snd _ _) h)]
      exact P.read_joint h
    read_ok hr := (good (P.read_ok hr)).1
    displ_zero hr := by rw [← law, hz, read hr, P.displ_zero hr]
    opp hr := by
      obtain ⟨y,hy,hl,ha⟩ := P.opp hr
      refine ⟨back y, (good hy).1, ?_, ?_⟩
      · rw [← law, hz, (good hy).2, hl]
      · apply inj; rw [add, read hr, (good hy).2, ha, hz]
    displ_read hr hs := by rw [← law, ← hd, read hr, read hs, P.displ_read hr hs]
    dist_le_info hr hs := by
      rw [← hd, read hr, read hs]
      exact P.dist_le_info hr hs
  }, fun _ _ hr => read hr⟩

theorem uniformEquiv {U D : Type} (e : U ≃ D) : Uniform e := by
  intro i
  have h : Unique {u // e u = i} := ⟨⟨⟨e.symm i, e.apply_symm_apply i⟩⟩,
    fun u => Subtype.ext (e.injective (u.property.trans (e.apply_symm_apply i).symm))⟩
  rw [Nat.card_unique,one_mul,Nat.card_congr e]

theorem uniformPad {n m k : ℕ} {α : Type} (h : n + m = k) {f : Wire n → α}
    (hf : Uniform f) : Uniform (Wire.pad h f) :=
  compose (g:=f) (f:=fun w : Wire k => ((Wire.zip h).symm w).1) hf
    (compose (g:=Prod.fst) (f:=(Wire.zip h).symm) (uniform_fst _ _) (uniformEquiv (Wire.zip h).symm))

def sendPage (e : F.c.ob A = B) {n : ℕ}
    (P : Page (Wire n) (W.η.ob A).Flag (BookClear W A)) :
    Page (Wire n) (V.η.ob B).Flag (BookClear V B) where
  read r := send F e (P.read r)
  read_map h k := congrArg _ (P.read_map h k)
  read_joint h := by
    rw [P.read_joint h]
    exact (emb F e).push_cadd _ _
  read_ok h := clearUp F e _ (P.read_ok h)
  displ_zero h := by
    rw [← send_zero F e, send_law, P.displ_zero h]
  opp h := by
    obtain ⟨y,hy,hl,ha⟩ := P.opp h
    refine ⟨send F e y,clearUp F e _ hy,?_,?_⟩
    · rw [← send_zero F e,send_law,hl]
    · have a : ∀ x y, send F e (cadd x y) = cadd (send F e x) (send F e y) :=
        (emb F e).push_cadd
      rw [← a,ha,send_zero]
  displ_read h k := by rw [send_law,send_dist,P.displ_read h k]
  dist_le_info h k := by rw [send_dist]; exact P.dist_le_info h k
end
end KeepBook

namespace KeepBook
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.BookV2
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
noncomputable section
variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
variable {A : W.C.Ob} {B : V.C.Ob}
open Conjectures.Bsd.TiltReflection
include F
theorem extendBook (h : BookableV2 W) : BookableV2 V := by
  obtain ⟨b⟩ := h
  have p := power F.c (X := b.bit) rfl
  refine ⟨{
    bit := F.c.ob b.bit
    neutral := neutral_up F b.neutral
    rank := (rank F _).trans b.rank
    perm g := F.c.arr (b.perm g)
    perm_on g := by rw [← p]; exact arrOn F.c (b.perm_on g)
    perm_iso g := arrIso F.c (b.perm_iso g)
    perm_refl n := by rw [b.perm_refl,arrId,p]
    perm_trans g f := by
      rw [b.perm_trans,arrComp F.c ((b.perm_on g).tgt.trans (b.perm_on f).src.symm)]
    perm_par h g f := by rw [b.perm_par,arrMul]
    perm_swap h h' := by rw [b.perm_swap,arrSwap,p,p]
    page n := sendPage F (p n) (b.page n)
    perm_read g _ hf t := (mapCutEq F (p _) _ _ (b.perm_on g) t).mpr (b.perm_read g hf t)
    read_pad h _ hf t := (padCutEq F h rfl _ _ t).mpr (b.read_pad h hf t)
  }⟩

variable [W.Dense] [W.Trimmed] [F.Trim]
set_option maxHeartbeats 900000 in
theorem trimBook (h : BookableV2 V) : BookableV2 W := by
  have : F.c.IsEquiv := Strong.Trim.equiv
  obtain ⟨b⟩ := h
  obtain ⟨A,e⟩ := Strong.Trim.surj (F := F) b.bit
  have p := power F.c e
  choose perm on act using fun (n : ℕ) (g : Equiv.Perm (Wire n)) =>
    arrSurj F.c (show (b.perm g).On (F.c.ob (A^n)) (F.c.ob (A^n)) by
      rw [p]; exact b.perm_on g)
  choose page read using fun (n : ℕ) => reflectPage (Wire n) _ _ _ _ (b.page n)
    (send F (p n)) (send_zero F (p n)) (send_dist F (p n)) (send_law F (p n))
    (clearDown F (p n))
  refine ⟨{
    bit := A
    neutral := neutralDown F (by rw [e];exact b.neutral)
    rank := by rw [← rank F,e,b.rank]
    perm g := perm _ g
    perm_on g := on _ g
    perm_iso g := reflectIso F.c (by rw [act];exact b.perm_iso g)
    perm_refl := ?_
    perm_trans := ?_
    perm_par := ?_
    perm_swap := ?_
    page := page
    perm_read := ?_
    read_pad := ?_
  }⟩
  · intro n
    apply arrInj F.c ((on n _).par ⟨rfl,rfl⟩)
    rw [act,b.perm_refl,arrId,p]
  · intro n g f
    apply arrInj F.c ((on n _).par ((on n f).comp (on n g)))
    rw [act,b.perm_trans,arrComp F.c ((on n g).tgt.trans (on n f).src.symm),act,act]
  · intro n m k h g f
    have q : A^n * A^m = A^k := by rw [← pow_add,h]
    refine arrInj F.c ((on k _).par ⟨?_,?_⟩) ?_
    · rw [Tensor.src_mul,(on n g).src,(on m f).src,q]
    · rw [Tensor.tgt_mul,(on n g).tgt,(on m f).tgt,q]
    rw [act,b.perm_par,arrMul,act,act]
  · intro n m k h h'
    have l : A^n * A^m = A^k := by rw [← pow_add,h]
    have r : A^m * A^n = A^k := by rw [← pow_add,h']
    have sw : ((A^n).swap (A^m)).On (A^k) (A^k) :=
      ⟨(Tensor.braid_on _ _).src.trans l,(Tensor.braid_on _ _).tgt.trans r⟩
    apply arrInj F.c ((on k _).par sw)
    rw [act,b.perm_swap,arrSwap,p,p]
  · intro n α g f hf t
    apply (mapCutEq F (p n) _ _ (on n g) t).mp
    have hg : Uniform (f ∘ g) := ReadLift.compose (g:=f) (f:=g) hf (uniformEquiv g)
    rw [act,read n _ _ hf,read n _ _ hg,b.perm_read g hf]
  · intro n m k α h f hf t
    apply (padCutEq F h e _ _ t).mp
    rw [read k _ _ (uniformPad h hf),read n _ _ hf,b.read_pad h hf]
end
end KeepBook

theorem Conjectures.Bsd.ClosureP20BookKeepV2 : (Conjectures.Bsd.BookV2.KeepV2) := by
  exact ⟨fun F => KeepBook.extendBook F, fun F _ => KeepBook.trimBook F⟩

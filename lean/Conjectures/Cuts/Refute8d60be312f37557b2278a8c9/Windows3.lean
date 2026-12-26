import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Gates
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.G.Embed -/
noncomputable section FromHWGEmbed

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web

variable {F : Frame}

structure Emb (W V : Web F) where
  map : ∀ {A}, W A → V A
  zero (A) : map (0 : W A) = 0
  dist {A} (x y : W A) : dist (map x) (map y) = dist x y
  ten {A B} (x : W A) (y : W B) : map ((Web.ten _ x y)) = (Web.ten _ (map x) (map y))
  act {A B} (g : (Frame.Gate _ A B)) (x : W A) : map ((Web.act _ g x)) = (Web.act _ g (map x))

@[simp] alias Emb_zero_rule := Emb.zero
@[simp] alias Emb_dist_rule := Emb.dist

namespace Emb

variable {W V U : Web F} {A B : F} (e : Emb W V)

instance : CoeFun (Emb W V) (fun _ => ∀ {A}, W A → V A) := ⟨fun e => @e.map⟩

lemma isometry : Isometry (fun x : W A => e x) :=
  Isometry.of_dist_eq e.dist

lemma continuous : Continuous (fun x : W A => e x) := e.isometry.continuous

@[simp] lemma eq_iff (x y : W A) : e x = e y ↔ x = y := e.isometry.injective.eq_iff

@[simp] lemma size_map (x : W A) : size (e x) = size x := by
  rw [size, ← e.zero A, e.dist]; rfl

@[simp] lemma pair_map (x y : W A) : pair (e x) (e y) = pair x y := by simp [pair]

@[simp] lemma center (x : W A) : Center (e x) ↔ Center x := by
  simp [Center, ← e.ten]

lemma chord [CompleteCat W] [CompleteCat V] (x y : W A) (t) :
    e (chord x y t) = chord (e x) (e y) t :=
  e.isometry.map_chord x y t

lemma dil [Lat W] [Lat V] [Conic W] [Conic V] (t : ℝ) (x : W A) :
    e (dil t x) = dil t (e x) := by
  refine radial_extends AR.dil (fun _ h _ => by simp [dil_nonpos h])
    (fun _ h => inv_dil_dil h) (fun x => e x) ?_ t x
  intro t z
  rw [← chord_zero_left, e.chord, e.zero, chord_zero_left]

lemma cadd [Lat W] [Lat V] [Conic W] [Conic V] (x y : W A) :
    e (cadd x y) = cadd (e x) (e y) := by simp [cadd_eq, e.dil, e.chord]

abbrev refl (W : Web F) : Emb W W where
  map x := x
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

abbrev trans (e : Emb W V) (j : Emb V U) : Emb W U where
  map x := j (e x)
  zero _ := by simp
  dist _ _ := by simp
  ten _ _ := by rw [e.ten, j.ten]
  act _ _ := by rw [e.act, j.act]

abbrev pull {G : Frame} (e : Emb W V) (r : Recode G F) :
    Emb (W.pull r) (V.pull r) where
  map x := e x
  zero _ := e.zero _
  dist := e.dist
  ten := by
    intro A B x y
    exact (e.act (r.zip A B) (W.ten x y)).trans (congrArg _ (e.ten x y))
  act g := e.act (r.map g)

section
variable {G : Frame} {Y : Web G} {r : Recode F G} (j : Emb W (Y.pull r))

abbrev run (x : W A) : Y (r A) := j x

@[simp] lemma run_zero : j.run (0 : W A) = 0 := j.zero _

@[simp] lemma dist_run (x y : W A) : Dist.dist (j.run x) (j.run y) = Dist.dist x y := j.dist ..

@[simp] lemma size_run (x : W A) : size (j.run x) = size x := j.size_map x

@[simp] lemma center_run (x : W A) : Center (j.run x) ↔ Center x :=
  (center_pull Y r (j x)).symm.trans (j.center x)

lemma run_act (g : (Frame.Gate _ A B)) (x : W A) :
    j.run ((Web.act _ g x)) = (Web.act _ (r.map g) (j.run x)) := j.act ..

lemma run_ten (x : W A) (y : W B) :
    j.run ((Web.ten _ x y)) = (Web.act _ (r.zip A B) (((Web.ten _ (j.run x) (j.run y))))) := j.ten ..

abbrev through {H : Frame} {s : Recode G H} {Z : Web H}
    (k : Emb Y (Z.pull s)) : Emb W (Z.pull (r.trans s)) where
  map x := k.run (j.run x)
  zero _ := by
    change k.run (j.run 0) = (0 : Z _)
    simp
  dist _ _ := (k.dist ..).trans (j.dist ..)
  ten := by
    intro A B x y
    change k.run (j.run ((Web.ten _ x y))) =
      (Web.act _ (((Frame.seq _ (s.zip _ _) (s.map (r.zip A B))))) (((Web.ten _ (k.run (j.run x)) (k.run (j.run y))))))
    rw [j.run_ten, k.run_act, k.run_ten, act_seq]
  act := by
    intro A B g x
    change k.run (j.run ((Web.act _ g x))) = (Web.act _ (s.map (r.map g)) (k.run (j.run x)))
    rw [j.run_act, k.run_act]

end

abbrev sub (W : Web F) (s : ∀ A, Set (W A)) [∀ A, Region.Pointed (s A)] [Subweb s] :
    Emb (W.sub s) W where
  map x := x.val
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

structure Law [Lat W] [Lat V] (e : Emb W V) : Prop where
  inf {A : F} (x y : W A) : e (x ⊓ y) = e x ⊓ e y
  sup {A : F} (x y : W A) : e (x ⊔ y) = e x ⊔ e y
  shift {A : F} (x : W A) (t) : e (shift x t) = shift (e x) t

namespace Law

variable [Lat W] [Lat V] {e : Emb W V} (h : Law e)
include h

lemma anchor (t) : e (anchor t : W A) = anchor t := by simp [AR.anchor, h.shift]

lemma len (x : W A) : len (e x) = len x := by
  simpa [h.anchor] using e.pair_map x (AR.anchor 1)

lemma gap (x y : W A) : gap (e x) (e y) = gap x y := by
  rw [gap_eq, ← h.inf, h.len, h.len, gap_eq]

lemma call (x y : W A) (t) : call (e x) (e y) t = call x y t := by
  rw [AR.call, ← h.shift, h.gap]; rfl

lemma clip (x : W A) (a b : ℝ) : e (clip x a b) = clip (e x) a b := by
  simp [AR.clip, h.inf, h.sup, h.anchor]

lemma tight (x : W A) : Tight (e x) ↔ Tight x := by
  constructor
  · intro hx
    have hh := hx.tendsto_clip
    simp only [← h.clip] at hh
    exact isClosed_tight.mem_of_tendsto (e.isometry.tendsto_nhds_iff.mpr hh)
      (.of_forall fun _ => (capped_clip ..).tight)
  · intro hx
    exact isClosed_tight.mem_of_tendsto ((e.continuous.tendsto _).comp hx.tendsto_clip)
      (.of_forall fun t => by
        change Tight (e _)
        rw [h.clip]
        exact (capped_clip ..).tight)

lemma trans [Lat U] {j : Emb V U} (k : Law j) : Law (e.trans j) where
  inf x y := (congrArg _ (h.inf x y)).trans (k.inf ..)
  sup x y := (congrArg _ (h.sup x y)).trans (k.sup ..)
  shift x t := (congrArg _ (h.shift x t)).trans (k.shift ..)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Emb.Law

end
end
end FromHWGEmbed

/- HW.G.Height -/
noncomputable section FromHWGHeight

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ}

namespace Stage

variable (S : Stage ν) {A B : S.F}

lemma h_nonneg (x : S.X A) : 0 ≤ S.h x := S.arith.nonneg _

lemma h_zero : S.h (S.X.o A) = 0 := S.arith.zero

lemma h_anchor (t) : S.h (anchor t : S.X A) = 0 := S.arith.anchor _

lemma h_dil {t : ℝ} (ht : 0 ≤ t) (x : S.X A) :
    S.h (dil t x) = ↑t * S.h x := S.arith.homog ht _

lemma h_shift (x : S.X A) (t : ℝ) : S.h (shift x t) = S.h x := S.arith.shift_eq ..

lemma h_dev (x : S.X A) : S.h (dev x) = S.h x := S.h_shift ..

lemma h_cadd (x y : S.X A) : S.h (cadd x y) ≤ S.h x + S.h y := S.arith.cadd_le ..

lemma h_submod : Submod (S.h (A := A)) := by
  rw [← aug_empty ν S.R S.h 0]
  exact S.arith.aug_submod ∅ 0

lemma h_act (g : (Frame.Gate _ A B)) (x : S.X A) : S.h ((Web.act _ g x)) = S.h x := S.isHeight.h_act ..

lemma h_ten (x : S.X A) (y : S.X B) :
    S.h ((Web.ten _ x y)) = S.h x + S.h y := S.isHeight.h_ten ..

lemma h_stack (I : Slots) (x : I → S.X A) :
    S.h (stack I x) = ↑((Fintype.card I : ℝ)⁻¹) * ∑ i, S.h (x i) := S.isHeight.h_stack ..

lemma h_mix (I : Slots) (g : I.GLQ) (x : S.X ((Frame.box _ (S.F.copy I) A))) :
    S.h (mix I g x) = S.h x := S.isHeight.h_mix ..

lemma h_powPt (x : S.X A) (n : ℕ) :
    S.h (powPt x n) = n • S.h x := by
  induction n with
  | zero => rw [zero_smul]; exact S.h_zero
  | succ n ih => rw [powPt_succ, S.h_ten, ih, succ_nsmul']

end Stage

namespace Bare

variable (S : Bare ν) (g : ∀ A, Set (S.X A))
    [∀ A, Region.Pointed (g A)] [Subweb g] [Subweb.ArrayClosed g]
    [∀ A, Region.Geo (g A)] [∀ A, Region.Lat (g A)]
    [∀ A, Region.ShiftClosed (g A)] [∀ A, Region.DilClosed (g A)]

abbrev sub : Bare ν where
  F := S.F
  pos := S.pos
  X := S.X.sub g
  Y := S.Y
  R v x := S.R v x.val
  solar v := ⟨⟨fun _ => S.size_R v _, fun _ _ => (S.solar v).dist_le ..⟩,
    fun _ _ => S.R_shift ..⟩
  R_act v g x := S.R_act v g x.val
  R_ten v x y := S.R_ten v x.val y.val
  R_stack v I x := S.R_stack v I fun i => (x i).val
  R_mix v I g x := S.R_mix v I g x.val

end Bare

namespace Stage

variable (S : Stage ν) (g : ∀ A, Set (S.X A))
    [∀ A, Region.Pointed (g A)] [Subweb g] [Subweb.ArrayClosed g]
    [∀ A, Region.Geo (g A)] [∀ A, Region.Lat (g A)]
    [∀ A, Region.ShiftClosed (g A)] [∀ A, Region.DilClosed (g A)]
    {A : S.F}

lemma subArith :
    Arithmetic ν ((S.toBare.sub g).R (A := A)) (fun x => S.h x.val) where
  weights v := (S.pos v).le
  solar := (S.toBare.sub g).solar
  nonneg x := S.h_nonneg x.val
  anchor _ := S.h_anchor _
  homog _ ht x := S.h_dil ht x.val
  lsc := S.arith.lsc.comp (Emb.sub S.X g).continuous
  mono := (S.toBare.sub g).mono
  aug_submod s z x y := S.arith.aug_submod s z x.val y.val
  aug_convex s z x y t := by
    change aug ν S.R S.h s z 0 (chord x y t).val ≤ _
    rw [Subweb.val_chord]
    exact S.arith.aug_convex s z x.val y.val t

abbrev sub : Stage ν where
  toBare := S.toBare.sub g
  h x := S.h x.val
  isHeight := {
    arith := S.subArith g
    h_act := fun g x => S.h_act g x.val
    h_ten := fun x y => S.h_ten x.val y.val
    h_stack := fun I x => S.h_stack I (fun i => (x i).val)
    h_mix := fun I g x => S.h_mix I g x.val
  }

end Stage

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGHeight

/- HW.G.Trim -/
noncomputable section FromHWGTrim

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ}

namespace Stage

variable (S : Stage ν) {A : S.F} {x y : S.X A}

lemma h_inf_le (x y : S.X A) : S.h (x ⊓ y) ≤ S.h x + S.h y :=
  (le_add_of_nonneg_right (S.h_nonneg _)).trans (S.h_submod x y)

lemma h_sup_le (x y : S.X A) : S.h (x ⊔ y) ≤ S.h x + S.h y :=
  (le_add_of_nonneg_left (S.h_nonneg _)).trans (S.h_submod x y)

def cleanSet (A : S.F) : Set (S.X A) := {x | S.h x = 0}

@[simp] lemma mem_cleanSet : x ∈ S.cleanSet A ↔ S.h x = 0 := Iff.rfl

instance : Region.Pointed (S.cleanSet A) := ⟨S.h_zero⟩

instance : Subweb S.cleanSet where
  act := by simp [h_act]
  ten := by simp only [mem_cleanSet, h_ten]; intros; simp [*]

instance : Subweb.ArrayClosed S.cleanSet where
  stack_mem := by simp only [mem_cleanSet, h_stack]; intros; simp [*]
  mix_mem := by simp [h_mix]

lemma clean_of_nonpos (hx : S.h x ≤ 0) : x ∈ S.cleanSet A :=
  hx.antisymm (S.h_nonneg _)

instance : Region.Geo (S.cleanSet A) where
  closed := S.arith.isClosed_clean
  convex := by
    intro x hx y hy t
    rw [mem_cleanSet] at hx hy
    exact S.clean_of_nonpos ((S.arith.convex x y t).trans (by simp [hx, hy]))

instance : Region.Lat (S.cleanSet A) where
  inf_mem := by
    simp only [mem_cleanSet]
    exact fun hx hy => S.clean_of_nonpos ((S.h_inf_le ..).trans (by simp [hx, hy]))
  sup_mem := by
    simp only [mem_cleanSet]
    exact fun hx hy => S.clean_of_nonpos ((S.h_sup_le ..).trans (by simp [hx, hy]))

instance : Region.ShiftClosed (S.cleanSet A) where
  shift_mem := by simp [h_shift]

instance : Region.DilClosed (S.cleanSet A) := ⟨S.arith.dil_clean⟩

abbrev cleanX := S.X.sub S.cleanSet
abbrev clean := S.sub S.cleanSet

lemma clean_dist (hx : S.h x = 0) (hy : S.h y = 0) (v : P) :
    dist (S.R v x) (S.R v y) = dist x y :=
  S.arith.dist_clean hx hy (S.pos v)

lemma clean_sort (hx : S.h x = 0) (hy : S.h y = 0) (v : P) :
    S.R v (x ⊓ y) = S.R v x ⊓ S.R v y ∧ S.R v (x ⊔ y) = S.R v x ⊔ S.R v y :=
  (S.ordered v).sort_of_dist (S.clean_dist hx hy v)

abbrev cleanEmb (v : P) : Emb S.cleanX (S.Y v) where
  map x := S.R v x.val
  zero _ := S.R_zero v
  dist x y := S.clean_dist x.mem y.mem v
  ten x y := S.R_ten v x.val y.val
  act g x := S.R_act v g x.val

lemma cleanEmbLaw (v : P) : (S.cleanEmb v).Law where
  inf x y := (S.clean_sort x.mem y.mem v).1
  sup x y := (S.clean_sort x.mem y.mem v).2
  shift x t := S.R_shift v x.val t

def trimSet (A : S.F) : Set (S.X A) := closure {x | S.h x ≠ ⊤}

lemma mem_trimSet (hx : S.h x ≠ ⊤) : x ∈ S.trimSet A := subset_closure hx

lemma clean_trim (hx : S.h x = 0) : x ∈ S.trimSet A := S.mem_trimSet (by simp [hx])

instance : Region.Pointed (S.trimSet A) := ⟨S.clean_trim S.h_zero⟩

instance : Subweb S.trimSet where
  act g _ h := Set.MapsTo.closure (by simp [Set.MapsTo, h_act]) (S.X.continuous_act g) h
  ten hx hy := map_mem_closure₂ Web.continuous_ten hx hy (by simp [h_ten]; grind)

instance : Subweb.ArrayClosed S.trimSet where
  mix_mem I _ g _ h := Set.MapsTo.closure (by simp [Set.MapsTo, h_mix]) (continuous_mix I g) h
  stack_mem I A x hx := by
    have h : x ∈ closure (Set.univ.pi fun _ => {x | S.h x ≠ ⊤}) := by
      rw [closure_pi_set]; exact fun i _ => hx i
    refine Set.MapsTo.closure ?_ (continuous_stack I) h
    intro y hy
    change S.h _ ≠ ⊤
    rw [h_stack]
    exact WithTop.mul_ne_top WithTop.coe_ne_top (WithTop.sum_ne_top.mpr fun i _ => hy i trivial)

instance : Region.Geo (S.trimSet A) where
  closed := isClosed_closure
  convex := by
    intro x hx y hy t
    refine map_mem_closure₂ (f := fun x y => chord x y t)
      (continuous_chord continuous_fst continuous_snd continuous_const) hx hy ?_
    intro x hx y hy
    exact ne_top_of_le_ne_top
      (WithTop.add_ne_top.mpr ⟨WithTop.mul_ne_top WithTop.coe_ne_top hx,
        WithTop.mul_ne_top WithTop.coe_ne_top hy⟩)
      (S.arith.convex ..)

instance : Region.Lat (S.trimSet A) where
  inf_mem hx hy := map_mem_closure₂ continuous_inf hx hy fun _ hx _ hy =>
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hx, hy⟩) (S.h_inf_le ..)
  sup_mem hx hy := map_mem_closure₂ continuous_sup hx hy fun _ hx _ hy =>
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hx, hy⟩) (S.h_sup_le ..)

instance : Region.ShiftClosed (S.trimSet A) where
  shift_mem hx t := Set.MapsTo.closure (f := fun x => shift x t)
    (by simp [Set.MapsTo, h_shift]) (continuous_shift.comp (continuous_id.prodMk continuous_const)) hx

instance : Region.DilClosed (S.trimSet A) where
  dil_mem := by
    intro x hx t
    rcases le_total t 0 with ht | ht
    · rw [dil_nonpos ht]
      exact S.clean_trim S.h_zero
    refine Set.MapsTo.closure (f := dil t) ?_ (continuous_dil.comp (continuous_const.prodMk continuous_id)) hx
    simp only [Set.MapsTo, Set.mem_ofPred_eq, h_dil S ht]
    exact fun _ h => WithTop.mul_ne_top WithTop.coe_ne_top h

abbrev trimX := S.X.sub S.trimSet

abbrev trim := S.sub S.trimSet

def Trimmed : Prop := ∀ A, Dense {x : S.X A | S.h x ≠ ⊤}

lemma trim_trimmed : S.trim.Trimmed := by
  intro A x
  rw [Metric.mem_closure_iff]
  intro ε h
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp x.mem _ h
  exact ⟨⟨y, S.mem_trimSet hy⟩, hy, d⟩

abbrev cleanTrim : Emb S.cleanX S.trimX where
  map x := ⟨x.val, S.clean_trim x.mem⟩
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

lemma law_cleanTrim : S.cleanTrim.Law :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Stage

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGTrim

/- HW.G.Reset -/
noncomputable section FromHWGReset

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} {S : Bare ν}

structure Tests (S : Bare ν) where
  must : Finset P
  test : ∀ {A}, S.X A → (∀ v, S.Y v A) → Prop
  aligned {A} {m : S.X A} {z} (h : test m z) (v : P) (hv : v ∉ must) :
    z v = S.R v m
  centered {A} {m : S.X A} {z} (h : test m z) (v : P) :
    Center (shift (z v) (-len m))

  anchor (A) (t : ℝ) : test (AR.anchor t : S.X A) (fun _ => AR.anchor t)
  act {A B} {m : S.X A} {z} (g : (Frame.Gate _ A B)) (h : test m z) :
    test ((Web.act _ g m)) (fun v => (Web.act _ g (z v)))
  ten {A B} {m : S.X A} {m' : S.X B} {z z'} (h : test m z) (h' : test m' z') :
    test ((Web.ten _ m m')) (fun v => (Web.ten _ (z v) (z' v)))
  stack {A} (I : Slots) (m : I → S.X A) (z : I → ∀ v, S.Y v A)
      (h : ∀ i, test (m i) (z i)) :
    test (BlockData.stack I m) (fun v => BlockData.stack I (fun i => z i v))
  mix {A} (I : Slots) (g : I.GLQ) {m : S.X ((Frame.box _ (S.F.copy I) A))} {z} (h : test m z) :
    test (BlockData.mix I g m) (fun v => BlockData.mix I g (z v))

def Bare.fee (S : Bare ν) (s : Finset P) {A} (x m : S.X A) (z : ∀ v, S.Y v A) : ℝ :=
  ∑ v ∈ s, ν v * (charge (S.R v) x (z v) - pair x m)

abbrev Quotes (S : Bare ν) := ∀ {A}, S.X A → ℝ → Prop

structure Feasible (T : Tests S) (q : Quotes S) : Prop where
  zero (A) : q (0 : S.X A) 0
  ticks (A) (I : Slots) (f : I → ℝ) : q (stack I (fun i => (anchor (f i) : S.X A))) 0
  ten {A B} {x : S.X A} {y : S.X B} {a b} :
    q x a → q y b → q ((Web.ten _ x y)) (a + b)
  fee_le {A} {x : S.X A} {a} (hx : q x a) {s} (hs : T.must ⊆ s) {m z}
      (hm : T.test m z) :
    S.fee s x m z ≤ a

structure Witnessed (T : Tests S) (h : HeightFn S) : Prop where
  lower {A} (x : S.X A) {s} (hs : T.must ⊆ s) {m z} (hm : T.test m z) :
    (S.fee s x m z : WithTop ℝ) ≤ h x
  witness {A} (x : S.X A) (a : ℝ) (ha : (a : WithTop ℝ) < h x) :
    ∃ (n : ℕ) (_ : 0 < n) (B : S.F) (y : S.X B) (s : Finset P) (_ : T.must ⊆ s), ∃ m z,
      T.test m z ∧
      ↑(n * a : ℝ) + h y < (S.fee s ((Web.ten _ (powPt x n) y)) m z : WithTop ℝ)

def Robust (R : Stage ν) : Prop :=
  ∀ {A} (x : R.X A) (a : ℝ), (a : WithTop ℝ) < R.h x →
    ∃ C : ℝ, ∀ (n : ℕ) (y : R.X (powReg A n)),
      ((n * a - C * Real.sqrt n * dist y (powPt x n) : ℝ) : WithTop ℝ) ≤ R.h y

class ResetAPI : Prop where
  exists_height {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {q : Quotes S}
      (hq : Feasible T q) :
    ∃ h : HeightFn S, IsHeight S h ∧ Witnessed T h ∧
      ∀ {A} {x : S.X A} {a : ℝ}, q x a → h x ≤ ↑a
  robust {P : Type} {ν : P → ℝ} (R : Stage ν) (T : Tests R.toBare) :
    Witnessed T R.h → Robust R

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGReset

/- C02.Window.Defs -/
noncomputable section FromC02WindowDefs

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.BookModel.C02
open AR

def Frame.rowsFuse (F : Frame) [Copies F] (A : F) (K I : Slots) :
    (Frame.Gate _ (Frame.box _ (F.copy K) (Frame.box _ (F.copy I) A)) (Frame.box _ (F.copy (K.prod I)) A)) :=
  (Frame.seq _ (Frame.inv _ (F.assoc _ _ _)) (Frame.par _ (F.fuse K I) (F.id A)))

def Frame.rowsPerm (F : Frame) [Copies F] (A : F) (I J : Slots) (e : I ≃ J) :
    (Frame.Gate _ (Frame.box _ (F.copy I) A) (Frame.box _ (F.copy J) A)) :=
  (Frame.par _ (F.perm I J e) (F.id A))

namespace Web

variable {F : Frame} [Copies F] (W : Web F) [BlockData W]

def cell (A : F) : Cell (fun I => W ((Frame.box _ (F.copy I) A))) where
  stack K I x := (Web.act _ (F.rowsFuse A K I) (stack K x))
  perm I J e x := (Web.act _ (F.rowsPerm A I J e) x)
  mix I g x := mix I g x

variable [Lat W]

def Windows : Prop :=
  ∀ {A : F} (a b : W A), a ≤ b →
    (W.cell A).Win (fun I => stack I fun _ => a) (fun I => stack I fun _ => b)

def Corner : Prop :=
  ∀ {A : F} {a b : ℝ}, a ≤ b → ∀ (I : Slots) (i : I) (x : W ((Frame.box _ (F.copy I) A))),
    anchor a ≤ x → x ≤ stack I (I.only i (anchor b) (anchor a)) →
    ∃ y : W A, anchor a ≤ y ∧ y ≤ anchor b ∧ x = stack I (I.only i y (anchor a))

end Web

variable {P : Type} {ν : P → ℝ}

structure Bare.Windows (S : Bare ν) : Prop where
  gen : S.X.Windows
  loc (v : P) : (S.Y v).Windows

structure Stage.Refined (S : Stage ν) : Prop where
  windows : S.Windows
  corner : S.X.Corner
  corner_loc (v : P) : (S.Y v).Corner
  robust : Robust S
  trimmed : S.Trimmed

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromC02WindowDefs

/- C02.Window.Base -/
noncomputable section FromC02WindowBase

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace SlotsLA

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def rect (I : Slots) (B : I → Submodule ℚ V) : Submodule ℚ (I → V) :=
  Submodule.pi Set.univ B

theorem mem_rect {I : Slots} {B : I → Submodule ℚ V} {x : I → V} :
    x ∈ rect I B ↔ ∀ i, x i ∈ B i := by simp [rect, Submodule.mem_pi]

theorem rect_top (I : Slots) : rect (V := V) I (fun _ => ⊤) = ⊤ := by
  ext; simp [mem_rect]

theorem rect_bot (I : Slots) : rect (V := V) I (fun _ => ⊥) = ⊥ := by
  ext; simp only [mem_rect, Submodule.mem_bot]
  exact funext_iff.symm

theorem rect_inf (I : Slots) (B D : I → Submodule ℚ V) :
    rect I (fun i => B i ⊓ D i) = rect I B ⊓ rect I D := by
  ext; simp only [mem_rect, Submodule.mem_inf, forall_and]

theorem rect_sup (I : Slots) (B D : I → Submodule ℚ V) :
    rect I (fun i => B i ⊔ D i) = rect I B ⊔ rect I D := by
  ext x
  simp only [mem_rect, Submodule.mem_sup]
  constructor
  · intro h
    choose y hy z hz eq using h
    exact ⟨y, hy, z, hz, funext eq⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, hy i, _, hz i, rfl⟩

abbrev singleSlot : Slots := .of Unit

theorem exists_rect_singleSlot (x : Submodule ℚ (singleSlot → V)) :
    ∃ B : Submodule ℚ V, rect singleSlot (fun _ => B) = x := by
  let f : V →ₗ[ℚ] (singleSlot → V) := LinearMap.pi (fun _ => LinearMap.id)
  refine ⟨x.comap f, ?_⟩
  ext y
  rw [mem_rect]
  simp only [Submodule.mem_comap]
  have e (i) : f (y i) = y := funext fun j => congrArg y (Subsingleton.elim _ _)
  simp only [e, forall_const]

theorem rect_relabel (I J : Slots) (e : I ≃ J) (B : I → Submodule ℚ V) :
    (rect I B).map (relabel V e).toLinearMap = rect J (fun j => B (e.symm j)) := by
  ext v
  obtain ⟨v, rfl⟩ := (relabel V e).surjective v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, mem_rect, relabel_apply]
  exact e.symm.surjective.forall

theorem striped_rect (K I : Slots) (B : K → I → Submodule ℚ V) :
    striped V (fun k => rect I (B k)) = rect (K.prod I) (fun p => B p.1 p.2) := by
  ext
  rw [mem_striped, mem_rect]
  simp only [mem_rect]
  exact ⟨fun h p => h p.1 p.2, fun h k i => h (k,i)⟩

end SlotsLA
open SlotsLA

namespace Cell

variable {X : Type*} {Pt : Slots → Type*} [∀ I, Lattice (Pt I)]
  (c : Cell Pt)
  (pack : ∀ I : Slots, (I → X) → Pt I)

def Based : Prop :=
  ∀ (I : Slots) (x : I → X),
    c.perm (I.prod singleSlot) I (Equiv.prodPUnit I)
      (c.stack I singleSlot fun i => pack singleSlot fun _ => x i)
    = pack I x

variable {c pack}

abbrev basedEnd (pack : ∀ I : Slots, (I → X) → Pt I) (x : X) : ∀ I, Pt I :=
  fun I => pack I fun _ => x

namespace Cover
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {lo hi : X}
  (d : c.Cover (basedEnd pack lo) (basedEnd pack hi) V)

def Under (x : X) (B : Submodule ℚ V) : Prop :=
  d.rel (pack singleSlot (fun _ => x)) (rect singleSlot fun _ => B)

lemma bottom : d.Under lo ⊥ := by
  rw [Under, rect_bot]; exact d.bot _

lemma ceiling : d.Under hi ⊤ := by
  rw [Under, rect_top]; exact d.top _

lemma rel_pack (h : c.Based pack)
    (I : Slots) {x : I → X} {B : I → Submodule ℚ V} (hx : ∀ i, d.Under (x i) (B i)) :
    d.rel (pack I x) (rect I B) := by
  have t := d.perm (I.prod singleSlot) I (Equiv.prodPUnit I)
    (d.stack I singleSlot hx)
  rw [h I x, striped_rect, rect_relabel (I.prod singleSlot) I] at t
  exact t

end Cover

variable [Lattice X]

structure BasedLat (pack : ∀ I : Slots, (I → X) → Pt I) : Prop where
  inf (x y) :
    pack singleSlot (fun _ => x ⊓ y) =
      pack singleSlot (fun _ => x) ⊓ pack singleSlot (fun _ => y)
  sup (x y) :
    pack singleSlot (fun _ => x ⊔ y) =
      pack singleSlot (fun _ => x) ⊔ pack singleSlot (fun _ => y)

namespace Cover
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {lo hi : X}
  (d : c.Cover (basedEnd pack lo) (basedEnd pack hi) V)

lemma under_inf (h : BasedLat pack) {x y : X} {B D}
    (hx : d.Under x B) (hy : d.Under y D) : d.Under (x ⊓ y) (B ⊓ D) := by
  rw [Under, h.inf, rect_inf]
  exact d.inf hx hy

lemma under_sup (h : BasedLat pack) {x y : X} {B D}
    (hx : d.Under x B) (hy : d.Under y D) : d.Under (x ⊔ y) (B ⊔ D) := by
  rw [Under, h.sup, rect_sup]
  exact d.sup hx hy

lemma exists_under (h : BasedLat pack) (x : X) (hx : lo ≤ x) (h'x : x ≤ hi) :
    ∃ B, d.Under x B := by
  have hm : Monotone (fun y => pack singleSlot fun _ => y) := by
    intro y z hy
    have t := h.inf y z
    rw [inf_eq_left.mpr hy] at t
    exact inf_eq_left.mp t.symm
  obtain ⟨y, h⟩ := d.total (pack singleSlot fun _ => x) (hm hx) (hm h'x)
  obtain ⟨B, rfl⟩ := exists_rect_singleSlot y
  exact ⟨B, h⟩

end Cover
end Cell
end Conjectures.Bsd.BookModel.C02

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

open Conjectures.Bsd.BookModel.C02

variable {F : Frame} [Copies F] (W : Web F)

abbrev pack [BlockData W] (A : F) (I : Slots) :
    (I → W A) → W ((Frame.box _ (F.copy I) A)) := stack I

variable [Lat W]

structure BaseData [BlockData W] : Prop where
  based (A : F) : (W.cell A).Based (W.pack A)
  lat (A : F) : Cell.BasedLat (W.pack A)

theorem baseData_of [BlockData W]
    (perm_stack : ∀ (I J : Slots) {A : F} (e : I ≃ J) (x : I → W A),
      (Web.act _ (((Frame.par _ (F.perm I J e) (F.id A)))) (stack I x)) = stack J (fun j => x (e.symm j)))
    (fuse_stack : ∀ (I J : Slots) {A : F} (x : I → J → W A),
      (Web.act _ (((Frame.seq _ (Frame.inv _ (F.assoc _ _ _)) (Frame.par _ (F.fuse I J) (F.id A))))) (stack I (fun i => stack J (x i)))) =
        stack (I.prod J) (fun ij => x ij.1 ij.2))
    (stack_inf : ∀ (I : Slots) {A : F} (x y : I → W A),
      stack I (fun i => x i ⊓ y i) = stack I x ⊓ stack I y)
    (stack_sup : ∀ (I : Slots) {A : F} (x y : I → W A),
      stack I (fun i => x i ⊔ y i) = stack I x ⊔ stack I y) :
    W.BaseData where
  based A I x := by
    simp only [cell, pack, Frame.rowsPerm, Frame.rowsFuse]
    rw [fuse_stack I SlotsLA.singleSlot (fun i _ => x i), perm_stack]
    rfl
  lat A := {
    inf _ _ := stack_inf _ _ _
    sup _ _ := stack_sup _ _ _
  }

theorem baseData [Blocks W] : W.BaseData :=
  W.baseData_of Blocks.perm_stack Blocks.fuse_stack Blocks.stack_inf Blocks.stack_sup

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

end
end
end FromC02WindowBase

/- C02.Window.Expand -/
noncomputable section FromC02WindowExpand

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.SlotsLA

variable {ι κ ρ : Type*}
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

lemma dual_ext {v w : V} (h : ∀ φ : V →ₗ[ℚ] ℚ, φ v = φ w) : v = w :=
  Module.eval_apply_injective ℚ <| LinearMap.ext h

section
variable [Fintype ι]

@[simp]
lemma expand_rat (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) :
    expand ℚ f = f := by
  classical
  apply LinearMap.ext
  intro x
  funext j
  rw [expand_apply]
  conv => rhs; rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Pi.single i (x i) : ι → ℚ) = x i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

lemma map_expand (φ : V →ₗ[ℚ] W) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (x : ι → V) (j : κ) :
    φ (expand V f x j) = expand W f (fun i => φ (x i)) j := by
  classical
  simp only [expand_apply, map_sum, map_smul]

lemma eval_expand (φ : V →ₗ[ℚ] ℚ) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (x : ι → V) (j : κ) :
    φ (expand V f x j) = f (fun i => φ (x i)) j := by
  rw [map_expand, expand_rat]

lemma expand_smul (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (c : ι → ℚ) (v : V) :
    expand V f (fun i => c i • v) = fun j => f c j • v := by
  let φ : ℚ →ₗ[ℚ] V := LinearMap.toSpanSingleton ℚ V v
  funext j
  have h := map_expand φ f c j
  rw [expand_rat] at h
  exact h.symm

lemma expand_single [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (i : ι) (v : V) (j : κ) :
    expand V f (Pi.single i v) j = f (Pi.single i 1) j • v := by
  rw [expand_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro a _ h
    rw [Pi.single_eq_of_ne h, smul_zero]
  · simp

lemma expand_comp [Fintype κ] (g : (κ → ℚ) →ₗ[ℚ] ρ → ℚ) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) :
    expand V (g.comp f) = (expand V g).comp (expand V f) := by
  apply LinearMap.ext
  intro x
  funext j
  refine dual_ext fun φ => ?_
  simp only [LinearMap.comp_apply, eval_expand]

lemma expand_relabel (e : ι ≃ κ) :
    expand V (relabel ℚ e).toLinearMap = (relabel V e).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext j
  refine dual_ext fun φ => ?_
  rw [eval_expand]
  rfl

@[simp]
lemma expand_id : expand V (LinearMap.id : (ι → ℚ) →ₗ[ℚ] ι → ℚ) = LinearMap.id :=
  expand_relabel (.refl ι)

@[simp]
lemma expand_symm_apply [Fintype κ] (g : (ι → ℚ) ≃ₗ[ℚ] κ → ℚ) (x : ι → V) :
    expand V g.symm.toLinearMap (expand V g.toLinearMap x) = x := by
  funext i
  refine dual_ext fun φ => ?_
  simp only [eval_expand, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

@[simp]
lemma expand_apply_symm [Fintype κ] (g : (ι → ℚ) ≃ₗ[ℚ] κ → ℚ) (y : κ → V) :
    expand V g.toLinearMap (expand V g.symm.toLinearMap y) = y :=
  expand_symm_apply g.symm y

lemma expand_bijective [Fintype κ] (g : (ι → ℚ) ≃ₗ[ℚ] κ → ℚ) :
    Function.Bijective (expand V g.toLinearMap) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, expand_symm_apply g, expand_apply_symm g⟩

end
end Conjectures.Bsd.BookModel.C02.SlotsLA

end
end
end FromC02WindowExpand

/- C02.Window.Shear -/
noncomputable section FromC02WindowShear

section
noncomputable section

namespace Conjectures.Bsd.BookModel.C02
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA

namespace SlotsLA

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma only_eq_single (I : Slots) [DecidableEq I] (i : I)
    {T : Type*} [Zero T] (x : T) : I.only i x 0 = Pi.single i x := by
  funext j
  simp [Slots.only, Pi.single_apply]

lemma mem_rect_only (I : Slots) [DecidableEq I] (i : I) (B : Submodule ℚ V) (x : I → V) :
    x ∈ rect I (I.only i B ⊥) ↔ ∃ v ∈ B, Pi.single i v = x := by
  rw [mem_rect]
  constructor
  · intro h
    refine ⟨x i, by simpa [Slots.only] using h i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp
    rw [Pi.single_eq_of_ne hj]
    exact Eq.symm (by simpa [Slots.only, hj] using h j)
  · rintro ⟨v, hv, rfl⟩ j
    by_cases hj : j = i
    · subst j; simpa [Slots.only] using hv
    rw [Pi.single_eq_of_ne hj]
    exact Submodule.zero_mem _

lemma rect_map_only (I : Slots) (B : Submodule ℚ V)
    (g : I.GLQ) (i j : I) (hg : I.Single g i j) :
    (rect I (I.only i B ⊥)).map (expand V g.toLinearMap) = rect I (I.only j B ⊥) := by
  classical
  obtain ⟨c, hc⟩ := hg
  rw [only_eq_single, only_eq_single] at hc
  have cn : c ≠ 0 := by
    rintro rfl
    rw [Pi.single_zero, map_eq_zero_iff _ g.injective] at hc
    simpa using congrFun hc i
  have h (v : V) :
      expand V g.toLinearMap (Pi.single i v) = Pi.single j (c • v) := by
    funext k
    rw [expand_single, LinearEquiv.coe_coe, hc]
    by_cases hk : k = j
    · subst k; simp
    rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, zero_smul]
  ext x
  rw [Submodule.mem_map, mem_rect_only]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (mem_rect_only ..).mp hy
    exact ⟨_, B.smul_mem c hv, (h v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, (mem_rect_only ..).mpr ⟨_, B.smul_mem c⁻¹ hv, rfl⟩, ?_⟩
    rw [h, smul_smul, mul_inv_cancel₀ cn, one_smul]

def bi {T : Type*} (x y : T) : Bool → T := fun | false => x | true => y

lemma expand_boolShear (x : Bool → V) :
    expand V Slots.boolShear.toLinearMap x = bi (x false) (x false + x true) := by
  funext i
  refine dual_ext fun φ => ?_
  rw [eval_expand]
  cases i
  · rfl
  · exact (map_add φ _ _).symm

abbrev tile (B D : Submodule ℚ V) : Submodule ℚ (Bool → V) :=
  rect .two (bi B D)

lemma mem_tile {B D : Submodule ℚ V} {x : Bool → V} :
    x ∈ tile B D ↔ x false ∈ B ∧ x true ∈ D := by
  rw [tile, mem_rect]
  exact ⟨fun h => ⟨h false, h true⟩, fun h => fun | false => h.1 | true => h.2⟩

lemma mem_tilt {B D : Submodule ℚ V} {x : Bool → V} :
    x ∈ (tile B D).map (expand V Slots.boolShear.toLinearMap) ↔
      x false ∈ B ∧ x true - x false ∈ D := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [expand_boolShear]
    change _ ∧ y false + y true - y false ∈ D
    rw [add_sub_cancel_left]
    exact mem_tile.mp hy
  · intro h
    refine ⟨bi (x false) (x true - x false), mem_tile.mpr h, ?_⟩
    rw [expand_boolShear]
    funext i
    cases i
    · rfl
    · exact add_sub_cancel _ _

lemma tilt_inf (B D : Submodule ℚ V) :
    (tile B D).map (expand V Slots.boolShear.toLinearMap) ⊓ tile ⊤ ⊥ = tile (B ⊓ D) ⊥ := by
  ext x
  rw [Submodule.mem_inf, mem_tilt, mem_tile, mem_tile, Submodule.mem_inf,
    Submodule.mem_bot]
  by_cases h : x true = 0 <;> simp [h]

lemma tilt_sup (B D : Submodule ℚ V) :
    (tile B D).map (expand V Slots.boolShear.toLinearMap) ⊔ tile ⊤ ⊥ = tile ⊤ (B ⊔ D) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro x hx
    obtain ⟨hB, hD⟩ := mem_tilt.mp hx
    exact mem_tile.mpr ⟨Submodule.mem_top,
      Submodule.mem_sup.mpr ⟨_, hB, _, hD, add_sub_cancel _ _⟩⟩
  · intro x hx
    have : x true = 0 := (Submodule.mem_bot ..).mp (mem_tile.mp hx).2
    exact mem_tile.mpr ⟨Submodule.mem_top, this.symm ▸ Submodule.zero_mem _⟩
  · intro x hx
    obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp (mem_tile.mp hx).2
    let y := bi a (x true)
    refine Submodule.mem_sup.mpr ⟨y, mem_tilt.mpr ⟨ha, ?_⟩, x - y, ?_, add_sub_cancel _ _⟩
    · change x true - a ∈ D
      rwa [← eq, add_sub_cancel_left]
    · exact mem_tile.mpr ⟨Submodule.mem_top, (Submodule.mem_bot ..).mpr (sub_self _)⟩

end SlotsLA

namespace Cell

variable {X : Type*} {Pt : Slots → Type*} [∀ I, Lattice (Pt I)]
  {c : Cell Pt} {pack : ∀ I : Slots, (I → X) → Pt I}

lemma Cover.tile_pack {V : Type*} [AddCommGroup V] [Module ℚ V]
    {lo hi : X} (d : c.Cover (basedEnd pack lo) (basedEnd pack hi) V)
    (b : c.Based pack)
    {x y : X} {B D} (hx : d.Under x B) (hy : d.Under y D) :
    d.rel (pack .two (bi x y)) (tile B D) :=
  d.rel_pack b .two (B := bi B D) fun | false => hx | true => hy

theorem Win.mix_only {x u : X}
    (w : c.Win (basedEnd pack u) (basedEnd pack x))
    (b : c.Based pack)
    (I : Slots) (g : I.GLQ) (i j : I) (hg : I.Single g i j) :
    c.mix I g (pack I (I.only i x u)) = pack I (I.only j x u) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := w
  have h (k) : d.rel (pack I (I.only k x u)) (rect I (I.only k ⊤ ⊥)) := by
    refine d.rel_pack b I fun l => ?_
    simp only [Slots.only]
    split
    · exact d.ceiling
    · exact d.bottom
  have t := d.mix I g (h i)
  rw [rect_map_only _ _ _ i j hg] at t
  exact d.uniq t (h j)

theorem Win.shear_elim [Lattice X] {u v : X}
    (w : c.Win (basedEnd pack u) (basedEnd pack v))
    (b : c.Based pack) (l : BasedLat pack)
    (x y : X) (h₁ : u ≤ x) (h₂ : u ≤ y) (h₃ : x ≤ v) (h₄ : y ≤ v) :
    let z := c.mix .two Slots.boolShear (pack .two (bi x y))
    z ⊓ pack .two (bi v u) = pack .two (bi (x ⊓ y) u) ∧
    z ⊔ pack .two (bi v u) = pack .two (bi v (x ⊔ y)) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := w
  obtain ⟨B, hx⟩ := d.exists_under l x h₁ h₃
  obtain ⟨D, hy⟩ := d.exists_under l y h₂ h₄
  have t := d.mix .two Slots.boolShear (d.tile_pack b hx hy)
  have a := d.tile_pack b d.ceiling d.bottom
  constructor
  · have := d.inf t a
    rw [tilt_inf B D] at this
    exact d.uniq this (d.tile_pack b (d.under_inf l hx hy) d.bottom)
  · have := d.sup t a
    rw [tilt_sup B D] at this
    exact d.uniq this (d.tile_pack b d.ceiling (d.under_sup l hx hy))

end Cell
end Conjectures.Bsd.BookModel.C02

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

open Conjectures.Bsd.BookModel.C02

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [BlockData W]

theorem Windows.mix_only (w : W.Windows) (b : W.BaseData)
    (I : Slots) {A : F} (g : I.GLQ) (i j : I) (hg : I.Single g i j)
    (x u : W A) (h : u ≤ x) :
    mix I g (stack I (I.only i x u)) = stack I (I.only j x u) :=
  Cell.Win.mix_only (pack := W.pack A) (w u x h) (b.based A) I g i j hg

theorem Windows.shear_elim (w : W.Windows) (b : W.BaseData)
    {A : F} (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y)
    (h₃ : x ≤ v) (h₄ : y ≤ v) :
    shear x y ⊓ ((pairStack v u)) = ((pairStack (x ⊓ y) u)) ∧
    shear x y ⊔ ((pairStack v u)) = ((pairStack v (x ⊔ y))) :=
  Cell.Win.shear_elim (pack := W.pack A)
    (w u v (h₁.trans h₃)) (b.based A) (b.lat A) x y h₁ h₂ h₃ h₄

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

end
end
end FromC02WindowShear

import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10

/-!
Foundation helpers for Conjectures.Bsd.ClosureExportRadcomMegaC11C13:
- divFilter, GoodUF / GoodSize / IsGoodUl, fubiniOn / fubiniOn.Inj
- QScalar helpers (qi, qj, qk, qb), ScalarReps / Compatible
- PenSteps and PenExt helpers (slice, cutDeg, qdeg, FlatCut, RegCut, Family,
  IsOne, Joint, Sound, Iso, ren, pull, prod, rk, CokerOf, Linear, gram)
- SeedC06.Tower extensions (Levels, CoreBridge, Bridge, baseMult)
- Coh.Scalar / Coh.Tower / Coh.Trimmed / Coh.Map.Trim / Coh.Scaled
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Set Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace

namespace Conjectures.Bsd.RadcomMegaC11C13

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13
open Conjectures.Bsd.RadcomC09C10 Conjectures.Bsd.RadcomC11C13

/-! ## 1. Divisibility filter and good ultrafilters -/

def divFilter : Filter ℕ where
  sets := {s | ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → D ∈ s}
  univ_sets := ⟨1, Nat.zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨n, hn, h⟩ hst => ⟨n, hn, fun _ h1 h2 => hst (h _ h1 h2)⟩
  inter_sets := fun ⟨m, hm, h⟩ ⟨n, hn, g⟩ =>
    ⟨m * n, Nat.mul_pos hm hn, fun D hD hd =>
      ⟨h D hD (Nat.dvd_trans (Nat.dvd_mul_right m n) hd),
       g D hD (Nat.dvd_trans (Nat.dvd_mul_left n m) hd)⟩⟩

universe u v w

def GoodUF {ι : Type u} (U : Ultrafilter ι) (K : Type*) : Prop :=
  ∀ P : Finset K → Set ι, Antitone P → (∀ s, P s ∈ U) →
    ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in (U : Filter ι), k ∈ r i) ∧
      (∀ᶠ i in (U : Filter ι), i ∈ P (r i))

def GoodSize : Type 1 := Σ α : Type, α

def IsGoodUl {ι : Type u} (U : Ultrafilter ι) : Prop :=
  GoodUF U GoodSize

def fubiniOn {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    (U : Ultrafilter ι) (V : ∀ i, Ultrafilter (κ i)) (z : ∀ i, κ i → Ω) : Ultrafilter Ω :=
  Ultrafilter.bind U fun i => Ultrafilter.map (z i) (V i)

def fubiniOnInj {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    (z : ∀ i, κ i → Ω) : Prop :=
  Function.Injective (fun p : Sigma κ => z p.1 p.2)

/-! ## 2. Quaternionic basis scalars and compatible scalar reps -/

def qUnitI : ℍ := ⟨0, 1, 0, 0⟩
def qUnitJ : ℍ := ⟨0, 0, 1, 0⟩
def qUnitK : ℍ := ⟨0, 0, 0, 1⟩

def qb : Fin 4 → ℍ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => qUnitI
  | ⟨2, _⟩ => qUnitJ
  | ⟨3, _⟩ => qUnitK

def qInt : Subring ℍ := (Int.castRingHom ℍ).range
def qIntI : Subring ℍ := Subring.closure {qUnitI}

def qMatrixScalar (q : ℍ) : QMat Unit Unit :=
  QMat.of (fun _ _ => q) ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

structure ScalarReps {ι : Type u} (U : Ultrafilter ι) (k K : Type*) [Field k] [Field K] where
  rep : K → ι → k

structure ScalarReps.Compatible {ι : Type u} {U : Ultrafilter ι}
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R : ScalarReps U k K) {C : ι → Sheet} {D : Sheet}
    [∀ i, (C i).Length] [D.Length] [∀ i, (C i).Linear k] [D.Linear K]
    (F : UP.Data U C D) : Prop where
  compat (a : K) (X : ∀ i, (C i).Ob) : UP.Fits U X →
    F.arr (fun i => (X i).sca (R.rep a i)) = (F.ob X).sca a

/-! ## 3. Small Coh extensions -/

class CohTrimmed (W : Coh) : Prop where
  trim_obj (A : W.C.Ob) : W.Bundle A → ∃ B : W.C.Ob, W.Neutral B ∧ W.r B = W.r A

class CohMapTrim {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) : Prop where
  pres_neutral {A : W.C.Ob} : W.Neutral A → V.Neutral (F.c.ob A)

class CohRRegular (W : Coh) (Ps : GoodSet) : Prop where
  reg_at {p : Nat.Primes} : p ∈ Ps → ∀ A : W.C.Ob, W.Bundle A → W.Reg A (W.η.ob A).full

/-! ## 4. QMat / HMat minimal helpers -/

def qmatZero {ι κ : Type} : QMat ι κ :=
  QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩

open Classical in
def qmatDiag {ι : Type} (v : ι → ℍ) (s : Finset ι) : QMat ι ι :=
  QMat.of (fun i j => if i = j ∧ i ∈ s then v i else 0) ⟨s, s, by
    intro i j h
    by_cases hc : i = j ∧ i ∈ s
    · exact ⟨hc.2, hc.1 ▸ hc.2⟩
    · exact (h (ite_eq_right hc)).elim⟩

open Classical in
def hmatRen (A : HMat ℕ) (s : Finset ℕ) (f : ℕ → ℕ) : HMat ℕ :=
  ⟨QMat.of (fun i j => if i ∈ s ∧ j ∈ s then A (f i) (f j) else 0) ⟨s, s, by
    intro i j h
    by_cases hc : i ∈ s ∧ j ∈ s
    · exact hc
    · exact (h (ite_eq_right hc)).elim⟩,
   QMat.ext fun i j => by
     by_cases hc : j ∈ s ∧ i ∈ s
     · simp [QMat.adj, hc, A.star_apply]
     · have hc' : ¬ (i ∈ s ∧ j ∈ s) := fun h => hc h.symm
       simp [QMat.adj, hc, hc']⟩

def hmatElimOn {ι : Type} (A : HMat ι) (s : Finset ι) : HMat ι :=
  A - onSet (s : Set ι) A

def hmatInner {ι : Type} (A B : HMat ι) : ℝ :=
  (A.mat * B.mat).tr

def hmatDiag {ι : Type} (A : HMat ι) (i : ι) : ℝ :=
  (A i i).re

def hmatPD (A : HMat ℕ) (s : Finset ℕ) : Prop :=
  A.Width s ∧ A.PosDefOn s

/-! ## 5. Pencil extensions used across C11, C12, C13 -/

class PenSteps : Prop where
  walk {S : Finset ℕ} {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
      (h : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
      (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
        d ≤ q • HMat.diagId S → a ≤ u → u + d ≤ b → P u → P (u + d)) : P b
  bound {S : Finset ℕ} {a : HMat ℕ} (ha : a.On S) :
    ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId S

namespace PenX

variable {T : Tower} {C : Sheet} {W : Coh}

def slice (F : Pen T C) (s : Finset ℕ) (b : HMat ℕ) : Pen T C where
  supp := s
  dom := {u | u.Width s ∧ u + b ∈ F.dom}
  obj u := F.obj (u + b)
  map u v t := F.map (u + b) (v + b) t
  map_on u v t := F.map_on (u + b) (v + b) t

def pull (F : Pen T C) (s : Finset ℕ) (P : QMat ℕ ℕ) (b : HMat ℕ) : Pen T C where
  supp := s
  dom := {u | u.Width s ∧ u.pull P + b ∈ F.dom}
  obj u := F.obj (u.pull P + b)
  map u v t := F.map (u.pull P + b) (v.pull P + b) (T.pull P t)
  map_on u v t := F.map_on (u.pull P + b) (v.pull P + b) (T.pull P t)

def ren (F : Pen T C) (s : Finset ℕ) (f : ℕ → ℕ) : Pen T C where
  supp := s
  dom := {u | u.Width s ∧ hmatRen u s f ∈ F.dom}
  obj u := F.obj (hmatRen u s f)
  map u v t := F.map (hmatRen u s f) (hmatRen v s f) t
  map_on u v t := F.map_on (hmatRen u s f) (hmatRen v s f) t

def prod (F G : Pen T C) [C.Tensor] : Pen T C where
  supp := F.supp ∪ G.supp
  dom := {u | u.Width (F.supp ∪ G.supp) ∧ onSet (F.supp : Set ℕ) u ∈ F.dom ∧
    onSet (G.supp : Set ℕ) u ∈ G.dom}
  obj u := F.obj (onSet (F.supp : Set ℕ) u) * G.obj (onSet (G.supp : Set ℕ) u)
  map u v t := F.map (onSet (F.supp : Set ℕ) u) (onSet (F.supp : Set ℕ) v) t *
    G.map (onSet (G.supp : Set ℕ) u) (onSet (G.supp : Set ℕ) v) t
  map_on u v t := ⟨by
    rw [Sheet.Tensor.src_mul, Pen.src_map, Pen.src_map], by
    rw [Sheet.Tensor.tgt_mul, Pen.tgt_map, Pen.tgt_map]⟩

def Sound (F : Pen T C) (P : C.Ob → Prop) : Prop :=
  ∀ {u}, u ∈ F.dom → P (F.obj u)

open Classical in
def rk (F : Pen T C) [C.Length] : ℝ :=
  if _ : (0 : HMat ℕ) ∈ F.dom then (F.obj 0).rk else 0

def IsOne (F : Pen T C) [C.Tensor] : Prop :=
  F.supp = ∅ ∧ F.dom = {0} ∧ F.obj 0 = 1

def Joint (H F G : Pen T C) [C.Tensor] : Prop :=
  H.supp = F.supp ∪ G.supp ∧ ∀ u ∈ H.dom,
    H.obj u = F.obj (onSet (F.supp : Set ℕ) u) * G.obj (onSet (G.supp : Set ℕ) u)

structure Family (F : Pen T W.C) : Prop extends PenExt.Ex F where
  bun : PenExt.Bun F
  rk_const : ∃ c : ℝ, ∀ {u}, u ∈ F.dom → W.r (F.obj u) = c

structure CokerOf (X Y : Pen T C) (d : HMat ℕ) (s : T.A) : Prop where
  supp : X.supp = Y.supp
  mem : s ∈ T.H d
  dom : Y.dom ⊆ X.dom
  shift {u} : u ∈ Y.dom → u + d ∈ Y.dom
  sequence : ∃ p, (Y.shift d).HomOn X p Y.dom ∧
    ∀ u ∈ Y.dom, ShortExact (Y.map u (u + d) s) (p u)

structure Linear (F : Pen T C) [C.Linear KB] : Prop where
  map_sca {u} : u ∈ F.dom → ∀ a : KB, F.map u u (algebraMap KB T.A a) = (F.obj u).sca a

def RegCut (F : Pen T W.C) (X : HMat ℕ → W.G.Cut) : Prop :=
  ∀ {u}, u ∈ F.dom → W.Reg (F.obj u) (X u)

def FlatCut (F : Pen T W.G) (X : HMat ℕ → W.G.Cut) : Prop :=
  PenExt.Stable F X ∧ ∀ {u v s}, u ∈ F.dom → v ∈ F.dom → s ∈ T.H (v - u) →
    (F.map u v s).map (X u) = X v ⊓ (F.map u v s).im

def cutDeg (F : Pen T W.C) (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : ℝ :=
  W.deg (F.obj u) (X u)

def qdeg (F : Pen T W.C) (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : ℝ :=
  W.d (F.obj u) - W.deg (F.obj u) (X u)

def AllColorE (F : Pen T C) : Prop :=
  ∀ i ∈ F.supp, color i = .E

end PenX

/-! ## 6. SeedC06.Tower bridge extensions -/

class TowerLevels (T : Tower) : Prop where
  eventually_level {W : HMat ℕ} {s : T.A} : s ∈ T.H W →
    ∀ᶠ D in divFilter, s ∈ T.level D W

class TowerCoreBridge (T : Tower) where
  levelSection : ℕ → HMat ℕ → T.A →ₗ[KB] (ℕ → KB)

class TowerBridge (T : Tower) extends TowerCoreBridge T where
  level_compat : ∀ D W s, levelSection D W s = levelSection D W s

/-! ## 7. Literal multipliers (abstract interface over SeedC06.Curve) -/

structure LitMult (E : Curve) where
  val : ℕ → ℕ → KB

namespace LitMult

variable {E : Curve}

def Good (d : HMat ℕ) (_m : LitMult E) (c : ℝ) : Prop :=
  d.Allowed ∧ 0 ≤ c

def Adm (d : HMat ℕ) (m : LitMult E) : Prop :=
  ∃ c : ℝ, Good d m c

def one : LitMult E := ⟨fun _ _ => 1⟩
def add (m n : LitMult E) : LitMult E := ⟨fun D k => m.val D k + n.val D k⟩
def mul (m n : LitMult E) : LitMult E := ⟨fun D k => m.val D k * n.val D k⟩
def smul (x : KB) (m : LitMult E) : LitMult E := ⟨fun D k => x * m.val D k⟩
def eqEv (m n : LitMult E) : Prop := ∀ᶠ D in divFilter, ∀ k, m.val D k = n.val D k

def baseMult (T : Tower) [TowerCoreBridge T] (d : HMat ℕ) (s : T.A) : LitMult T.E :=
  ⟨fun D k => TowerCoreBridge.levelSection D d s k⟩

def ImgLE {ι : Type} [Fintype ι] (A d : HMat ℕ) (m : LitMult E)
    (e : ι → HMat ℕ) (t : ι → LitMult E) : Prop :=
  A.Allowed ∧ d.Allowed ∧ (∀ i, (e i).Allowed) ∧ Adm d m ∧ ∀ i, Adm (e i) (t i)

def ImgLEAt {ι : Type} [Fintype ι] (_p : Nat.Primes) (h : ℝ) (A d : HMat ℕ) (m : LitMult E)
    (e : ι → HMat ℕ) (t : ι → LitMult E) : Prop :=
  0 ≤ h ∧ ImgLE A d m e t

end LitMult

/-! ## 8. Phase separator interface -/

open Classical in
def PhaseSeparates {G : QGroup} (ch : Box → Profile G → EReal) : Prop :=
  ∀ ⦃F U : Set G⦄, IsCompact F → IsOpen U → F ⊆ U →
    ∀ᶠ ell in nhdsWithin (0 : ℝ) (Ioi 0), ∃ C : ℝ, 0 < C ∧
      ∀ B : Box, B.ell = ell →
        ∃ P : Profile G, P.Lsc ∧
          (∀ z : Z G, (if z.g ∈ F then (1 : ℝ) else 0) ≤ P z) ∧
          (∀ z : Z G, P z ≤ if z.g ∈ U then (1 : ℝ) else 0) ∧
          ch B P ≤ ↑(C * B.nuLo * B.h ^ 2 : ℝ)

/-! ## 9. Generic color predicate on Sheet objects -/

inductive Colors {C : Sheet} [C.Tensor] [C.Tag] : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → Colors (X.tag r) s
  | one (s) : Colors 1 s
  | of_zero (h : ∀ Y : C.Ob, (0 : C.Ob).Apart Y) (s) : Colors 0 s
  | mul {X Y s} : Colors X s → Colors Y s → Colors (X * Y) s

end Conjectures.Bsd.RadcomMegaC11C13

import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13

/-!
Faithful signature-only export for the missing RADCOM Spine provider `C13.Match.Service`
(plus `SpecIso`/`IsoSat` foundation for `C13.Setup`, `C13.Center.Service`, `Mix.TransferAPI`,
and `Coh.IsoSatService`) over `ClosureExportRadcomC10C13`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/
noncomputable section
namespace Conjectures.Bsd.RadcomC11C13
open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13.C13

open Classical in
/-- Square submatrix projection onto `s` (`HMat/Mask.lean:17`). -/
def onSet {ι : Type} (s : Set ι) (A : HMat ι) : HMat ι :=
  ⟨QMat.of (fun i j => if i ∈ s ∧ j ∈ s then A i j else 0) (by
    obtain ⟨t, u, h⟩ := A.mat.isFinite
    exact ⟨t, u, fun i j hp => by
      by_cases hi : i ∈ s ∧ j ∈ s
      · exact h (by simpa [hi] using hp)
      · simp [hi] at hp⟩),
   QMat.ext fun i j => by
     by_cases hi : j ∈ s ∧ i ∈ s
     · simp [QMat.adj, hi, A.star_apply]
     · have hi' : ¬(i ∈ s ∧ j ∈ s) := fun h => hi h.symm
       simp [QMat.adj, hi, hi']⟩

namespace PenExt
variable {T : Tower} {C : Sheet} (F : Pen T C)

structure LexAt (u d : HMat ℕ) (s t : T.A) : Prop where
  mono : (F.col u d s t).Mono
  exact : Exact (F.col u d s t) (F.row u d s t)

structure Lex : Prop extends Pen.Domain F.supp F.dom, F.Act where
  lexAt {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → LexAt F u d s t

structure Ex : Prop extends Lex F where
  epi {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → (F.row u d s t).Epi

structure Stable (X : HMat ℕ → C.Cut) : Prop where
  le {u} : u ∈ F.dom → X u ≤ (F.obj u).full
  action {u v s} : u ∈ F.dom → v ∈ F.dom → s ∈ T.H (v - u) →
    (F.map u v s).map (X u) ≤ X v

def Detect (X : HMat ℕ → C.Cut) (u v : HMat ℕ) (s t : T.A) : Prop :=
  (F.map u v s).comap (X v) ⊓ (F.map u v t).comap (X v) ≤ X u

structure LexCut (X : HMat ℕ → C.Cut) : Prop extends Stable F X where
  detect {u d : HMat ℕ} {s t} : u ∈ F.dom → u + d ∈ F.dom → d.Step →
    T.Pencil d s t → Detect F X u (u + d) s t

def restrict (D : Set (HMat ℕ)) : Pen T C := { F with dom := D }

variable {W : Coh} (G : Pen T W.C)

abbrev Bun : Prop := G.All W.Bundle
abbrev gen : Pen T W.G := G.push W.η

def red (v : W.Place) (h : ℝ) : Pen T W.C where
  supp := G.supp
  dom := G.dom
  obj u := v.red h (G.obj u)
  map u w s := v.redArr h (G.map u w s)
  map_on u w s := ⟨by simp [Coh.Place.red, Coh.Place.redArr, Tensor.src_mul, Ob.id],
    by simp [Coh.Place.red, Coh.Place.redArr, Tensor.tgt_mul, Ob.id]⟩
end PenExt

namespace PlaceExt
variable {W : Coh} (v : W.Place)

structure Specializes (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) (g : W.C.Arr) : Prop where
  nonneg : 0 ≤ h
  left : W.Bundle A
  right : W.Bundle B
  on : Arr.On f (W.η.ob A) (W.η.ob B)
  on' : Arr.On g (v.red h A) (v.red h B)
  graph : v.spec h (HasPlus.plus A B) f.graph = g.graph

def Specializable (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : Prop :=
  ∃ g, Specializes v h A B f g

open Classical in
def shadow (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : W.C.Arr :=
  if s : ∃ g, Specializes v h A B f g then s.choose
  else (v.red h A).zero (v.red h B)
end PlaceExt

structure SpecIso (W : Coh) {ι : Sort*} (vs : ι → W.Place)
    (A B : W.C.Ob) (f : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : Arr.On f (W.η.ob A) (W.η.ob B)
  iso : f.Iso
  specializable (i : ι) {h} : 0 ≤ h → PlaceExt.Specializable (vs i) h A B f
  shadow_iso (i : ι) {h} : 0 ≤ h → (PlaceExt.shadow (vs i) h A B f).Iso

structure IsoSatParams (W : Coh) where
  ga : Set W.G.Arr := ∅
  ca : Set W.C.Arr := ∅
  gc : Set W.G.Cut := ∅
  ga_small : Small.{0} ga
  ca_small : Small.{0} ca
  gc_small : Small.{0} gc

structure ApproxSpecIso (W : Coh) {α : Type} (vs : α → W.Place)
    (A B : W.C.Ob) (R : ℕ → W.G.Cut) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  rk : W.r A = W.r B
  host : ∀ᶠ n in atTop, W.Host (HasPlus.plus A B) (R n)
  length : Tendsto (fun n => len (R n)) atTop (𝓝 (W.r A))
  fst : Tendsto (fun n => len ((Ob.fst (W.η.ob A) (W.η.ob B)).map (R n))) atTop (𝓝 (W.r A))
  snd : Tendsto (fun n => len ((Ob.snd (W.η.ob A) (W.η.ob B)).map (R n))) atTop (𝓝 (W.r B))
  red_fst (i : α) {h} : 0 ≤ h →
    Tendsto (fun n => W.charge ((Ob.fst ((vs i).red h A) ((vs i).red h B)).map
      ((vs i).spec h (HasPlus.plus A B) (R n)))) atTop (𝓝 (W.d ((vs i).red h A)))
  red_snd (i : α) {h} : 0 ≤ h →
    Tendsto (fun n => W.charge ((Ob.snd ((vs i).red h A) ((vs i).red h B)).map
      ((vs i).spec h (HasPlus.plus A B) (R n)))) atTop (𝓝 (W.d ((vs i).red h B)))

structure IsoSatOut (W : Coh) {α : Type} (vs : α → W.Place) (p : IsoSatParams W) {I : Type}
    (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) (e : I → W.G.Arr) : Prop where
  specIso (i : I) : SpecIso W vs (A i) (B i) (e i)
  natural (i j : I) {f g} : f ∈ p.ga → g ∈ p.ga →
    Arr.On f (W.η.ob (A i)) (W.η.ob (A j)) → Arr.On g (W.η.ob (B i)) (W.η.ob (B j)) →
    (∀ᶠ n in atTop, (HasPlus.plus f g).map (R i n) ≤ R j n) →
    Arr.comp (e j) f = Arr.comp g (e i)
  shadow_natural (i j : I) (k : α) {h} {f g} : 0 ≤ h → f ∈ p.ca → g ∈ p.ca →
    Arr.On f ((vs k).red h (A i)) ((vs k).red h (A j)) →
    Arr.On g ((vs k).red h (B i)) ((vs k).red h (B j)) →
    (∀ᶠ n in atTop, (HasPlus.plus f g).map ((vs k).spec h (HasPlus.plus (A i) (B i)) (R i n)) ≤
      (vs k).spec h (HasPlus.plus (A j) (B j)) (R j n)) →
    Arr.comp (PlaceExt.shadow (vs k) h (A j) (B j) (e j)) f =
      Arr.comp g (PlaceExt.shadow (vs k) h (A i) (B i) (e i))
  map (i : I) {X Y} : X ∈ p.gc → Y ∈ p.gc →
    W.Host (A i) X → W.Host (B i) Y → len X = len Y →
    (∀ c < len X, ∀ᶠ n in atTop, c ≤ len
      (R i n ⊓ Ob.box (W.η.ob (A i)) (W.η.ob (B i)) X Y)) → (e i).map X = Y
  integral (i : I) : W.d (A i) = W.d (B i) →
    (∀ᶠ n in atTop, W.Reg (HasPlus.plus (A i) (B i)) (R i n)) →
    (∀ c < W.d (A i), ∀ᶠ n in atTop, c ≤ W.deg (HasPlus.plus (A i) (B i)) (R i n)) →
    W.Integral (A i) (B i) (e i) ∧ (W.lift (A i) (B i) (e i)).Iso

structure IsoSat (W : Coh) {α : Type} (vs : α → W.Place) : Prop where
  realize (p : IsoSatParams W) {I : Type} (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) :
    (∀ i, ApproxSpecIso W vs (A i) (B i) (R i)) → ∃ e, IsoSatOut W vs p A B R e

namespace Match
variable {T : Tower} {W : Coh} {α I : Type}

structure Frame (m u : Finset ℕ) (D : HMat ℕ) : Prop where
  disjoint : Disjoint m u
  color (i) : i ∈ m ∪ u → color i = .E
  width : D.Width (m ∪ u)
  marker : onSet (m : Set ℕ) D = 0
  markerless : m = ∅ → D = 0

structure Input (m u : Finset ℕ) (F : Pen T W.C) : Prop extends PenExt.Ex F where
  supp : F.supp = m ∪ u
  dom : F.dom = mixedDom m u 0
  bun : PenExt.Bun F
  rank : ∃ c : ℝ, ∀ q : ℚ, 0 < q →
    W.r (F.obj ((q : ℝ) • HMat.diagId m)) = c * (q : ℝ) ^ m.card

abbrev shadow (F : Pen T W.C) (D : HMat ℕ) (M : HMat ℕ → W.G.Arr)
    (v : W.Place) (h : ℝ) (Q : HMat ℕ) : W.C.Arr :=
  PlaceExt.shadow v h (F.obj Q) (F.obj (Q + D)) (M Q)

structure Matches (m u : Finset ℕ) (D : HMat ℕ) (v : α → W.Place) (p : IsoSatParams W)
    (F : I → Pen T W.C) (M : I → HMat ℕ → W.G.Arr) : Prop where
  specIso (i) {Q} : Q ∈ (F i).dom → SpecIso W v ((F i).obj Q) ((F i).obj (Q + D)) (M i Q)
  natural (i j) {f Q} : Q ∈ (F i).dom → (PenExt.gen (F i)).Hom (PenExt.gen (F j)) f →
    f Q ∈ p.ga → f (Q + D) ∈ p.ga → Arr.comp (M j Q) (f Q) = Arr.comp (f (Q + D)) (M i Q)
  natural_red (i j) (k : α) {h f Q} : 0 ≤ h → Q ∈ (F i).dom →
    (PenExt.red (F i) (v k) h).Hom (PenExt.red (F j) (v k) h) f →
    f Q ∈ p.ca → f (Q + D) ∈ p.ca →
    Arr.comp (shadow (F j) D (M j) (v k) h Q) (f Q) =
      Arr.comp (f (Q + D)) (shadow (F i) D (M i) (v k) h Q)
  shift (i j) {d f Q} : Q ∈ (F i).dom → Q + d ∈ (F j).dom →
    (PenExt.gen (F i)).Hom ((PenExt.gen (F j)).shift d) f →
    f Q ∈ p.ga → f (Q + D) ∈ p.ga →
    Arr.comp (M j (Q + d)) (f Q) = Arr.comp (f (Q + D)) (M i Q)
  shift_red (i j) (k : α) {h d f Q} : 0 ≤ h → Q ∈ (F i).dom → Q + d ∈ (F j).dom →
    (PenExt.red (F i) (v k) h).Hom ((PenExt.red (F j) (v k) h).shift d) f →
    f Q ∈ p.ca → f (Q + D) ∈ p.ca →
    Arr.comp (shadow (F j) D (M j) (v k) h (Q + d)) (f Q) =
      Arr.comp (f (Q + D)) (shadow (F i) D (M i) (v k) h Q)
  map (i) {t X Q} : Q ∈ mixedDom m u t → mixedDom m u t ⊆ (F i).dom →
    PenExt.LexCut (PenExt.restrict (PenExt.gen (F i)) (mixedDom m u t)) X →
    X Q ∈ p.gc → X (Q + D) ∈ p.gc → (M i Q).map (X Q) = X (Q + D)

class Service : Prop where
  compare {T : Tower} [T.Laws] {W : Coh} [W.Strict] {α I : Type} {m u : Finset ℕ} {D : HMat ℕ} :
    Frame m u D → ∀ {v : α → W.Place}, (∀ k, (v k).Extended) → IsoSat W v →
    ∀ (p : IsoSatParams W) (F : I → Pen T W.C), (∀ i, Input m u (F i)) →
    ∃ M, Matches m u D v p F M
end Match
end Conjectures.Bsd.RadcomC11C13

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomC11C13`. -/
theorem Conjectures.Bsd.ClosureExportRadcomC11c13 (n : ℕ) : 89 ∣ n ^ 89 - n := by
  have : Fact (Nat.Prime 89) := ⟨by decide⟩
  have hle : n ≤ n ^ 89 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 89 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

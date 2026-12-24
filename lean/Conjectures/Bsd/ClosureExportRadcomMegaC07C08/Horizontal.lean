import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.TestsExt
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.LitCoords
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.CohNeutralInst
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.PacketExt

/-!
Horizontal realizations, unary register, axis jets, literal multipliers,
marker pencil `Coh.marker`, and neutral marker pencil `Coh.nmarker`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
EC/USize.lean, EC/Coord/{Frame,Frames}.lean, LitMult/{Base,Bridge}.lean,
C04/Horizontal/{Block,Setup,Defs,Unary,Jet,HJet,Marker}.lean,
C07/B/VMark/NMarker.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set CategoryTheory
open scoped BigOperators PowerSeries
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.RadcomC06Faithful

/-! ## 1. Unary sizes & literal multipliers (`EC/USize`, `LitMult/*`) -/

def usize (w : ℝ) (D : ℕ) : ℕ := 8 * ⌊w * (D : ℝ) ^ 2 / 8⌋₊

abbrev curveWorld (E : SeedEcTower.Curve) := E.powX SeedEcTower.KB SeedEcTower.color

abbrev LitMult (E : SeedEcTower.Curve) := ℕ → (curveWorld E).Fn

def baseMult (T : SeedEcTower.Tower) [T.CoreBridge] (d : SeedEcTower.HMat ℕ) :
    T.A →ₗ[SeedEcTower.KB] LitMult T.E :=
  LinearMap.pi fun D => T.levelSection D d

/-! ## 2. Frames & width blocks (`EC/Coord/Frame`, `C04/Horizontal/{Block,Setup}`) -/

structure ECFrame (X : AG.Space SeedEcTower.KB) (ι : Type) where
  sec : ι → X.Fn
  coord : X.Fn →ₗ[SeedEcTower.KB] ι → SeedEcTower.KB

structure FinFrame (X : AG.Space SeedEcTower.KB) where
  size : ℕ
  frame : ECFrame X (Fin size)

instance instInhabitedECFrame (X : AG.Space SeedEcTower.KB) (ι : Type) :
    Inhabited (ECFrame X ι) :=
  ⟨⟨fun _ => 0, 0⟩⟩

instance instInhabitedFinFrame (X : AG.Space SeedEcTower.KB) : Inhabited (FinFrame X) :=
  ⟨⟨0, default⟩⟩

namespace ECFrame

variable {X Y : AG.Space SeedEcTower.KB} {ι κ : Type}

def mat (F : ECFrame X ι) (G : ECFrame Y κ) :
    (X.Fn →ₗ[SeedEcTower.KB] Y.Fn) →ₗ[SeedEcTower.KB] Matrix κ ι SeedEcTower.KB where
  toFun f := Matrix.of fun i j => G.coord (f (F.sec j)) i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def proj (F : ECFrame X ι) : Matrix ι ι SeedEcTower.KB := F.mat F LinearMap.id

def synth [Fintype ι] (F : ECFrame X ι) : (ι → SeedEcTower.KB) →ₗ[SeedEcTower.KB] X.Fn where
  toFun x := ∑ i, x i • F.sec i
  map_add' _ _ := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp_rw [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; rfl

structure For [Fintype ι] (F : ECFrame X ι) (L : AG.Line X) : Prop where
  sec_mem (i) : F.sec i ∈ L.sects
  synth_coord ⦃s⦄ : s ∈ L.sects → F.synth (F.coord s) = s

end ECFrame

structure WidthBlocks (C : Sheet) where
  obj : SeedEcTower.HMat ℕ → C.Ob
  join : SeedEcTower.HMat ℕ → SeedEcTower.HMat ℕ → C.Arr
  unit : C.Arr

namespace WidthBlocks

def Whole (A : SeedEcTower.HMat ℕ) : Prop :=
  ∀ ⦃s t B D⦄, B.Width s → B.PosDefOn s → D.Width t → D.PosDefOn t →
    Disjoint s t → B + D = A → s = ∅ ∨ t = ∅

structure Normal {C : Sheet} [C.Tensor] [C.Tag] (P : WidthBlocks C)
    (e : SeedEcTower.HMat ℕ → C.Arr) : Prop where
  unit : Arr.comp (e 0) P.unit = 1
  join {s t A B} : A.Width s → A.PosDefOn s → B.Width t → B.PosDefOn t → Disjoint s t →
    Arr.comp (e (A + B)) (P.join A B) = e A * e B
  whole {s A} : A.Width s → A.PosDefOn s → (h : s.Nonempty) → Whole A →
    e A = (P.obj A).enter ↑(s.min' h)
  src {s A} : A.Width s → A.PosDefOn s → (e A).src = P.obj A

def normalizer {C : Sheet} [C.Tensor] [C.Tag] (P : WidthBlocks C) :
    SeedEcTower.HMat ℕ → C.Arr :=
  have : Nonempty C.Arr := ⟨1⟩
  Classical.epsilon P.Normal

end WidthBlocks

/-! ## 3. Curve frames & horizontal realizations (`C04/Horizontal/{Defs,Unary,Jet,HJet,Marker}`) -/

def kbCast (x : SeedEcTower.KB) : SeedC03.KB :=
  IsAlgClosure.equiv ℚ SeedEcTower.KB SeedC03.KB x

def curveFrame (E : SeedEcTower.Curve) (A : SeedEcTower.HMat ℕ) : ℕ → FinFrame (curveWorld E) :=
  Classical.epsilon fun f : ℕ → FinFrame (curveWorld E) =>
    ∀ s : Finset ℕ, A.Width s → A.PosDefOn s →
      ∀ᶠ D in divFilter, (f D).frame.For (E.width kbI SeedEcTower.color (D ^ 2 • A))

structure WidthFrames (X : AG.Space SeedEcTower.KB) where
  data : SeedEcTower.HMat ℕ → ℕ → FinFrame X

namespace WidthFrames

variable {X : AG.Space SeedEcTower.KB} (F : WidthFrames X)

def grade (A : SeedEcTower.HMat ℕ) : ℕ :=
  (Classical.epsilon fun s : Finset ℕ => A.Width s ∧ A.PosDefOn s).card

def mold (A : SeedEcTower.HMat ℕ) : Mold :=
  .atom (grade A) (fun D => (F.data A D).size) fun D =>
    Matrix.of fun i j => kbCast ((F.data A D).frame.proj i j)

def mat (A B : SeedEcTower.HMat ℕ) (f : ℕ → X.Fn →ₗ[SeedEcTower.KB] X.Fn) :
    (F.mold A).Mat (F.mold B) :=
  fun D => Matrix.of fun i j => kbCast (((F.data A D).frame.mat (F.data B D).frame (f D)) i j)

def join (A B : SeedEcTower.HMat ℕ) : Mold.Mat (F.mold A * F.mold B) (F.mold (A + B)) :=
  fun D => Matrix.of fun k ij =>
    kbCast ((F.data (A + B) D).frame.coord
      ((F.data A D).frame.sec ij.1 * (F.data B D).frame.sec ij.2) k)

def unit : Mold.Mat 1 (F.mold 0) :=
  fun D => Matrix.of fun k _ => kbCast ((F.data 0 D).frame.coord 1 k)

variable (W : Coh) [Coords W]

def raw (A : SeedEcTower.HMat ℕ) : W.C.Ob := (lit W).obj (F.mold A)

def blocks : WidthBlocks W.C where
  obj := F.raw W
  unit := W.lift 1 (F.raw W 0) ((lit W).map F.unit)
  join A B := W.lift (F.raw W A * F.raw W B) (F.raw W (A + B)) ((lit W).map (F.join A B))

def normArr (A : SeedEcTower.HMat ℕ) : W.C.Arr := (F.blocks W).normalizer A

def realize (A : SeedEcTower.HMat ℕ) : W.C.Ob := (F.normArr W A).tgt

def send (A B : SeedEcTower.HMat ℕ) (f : ℕ → X.Fn →ₗ[SeedEcTower.KB] X.Fn) : W.G.Arr := by
  classical
  let g := Classical.epsilon fun h : W.G.Arr =>
    Arr.On h (W.η.ob (F.realize W A)) (W.η.ob (F.realize W B)) ∧
    ∃ ni : W.G.Arr, Arr.On ni (W.η.ob (F.realize W A)) (W.η.ob (F.raw W A)) ∧
      Arr.comp (W.η.arr (F.normArr W A)) ni = (W.η.ob (F.realize W A)).id ∧
      h = Arr.comp (W.η.arr (F.normArr W B)) (Arr.comp ((lit W).map (F.mat A B f)) ni)
  exact if Arr.On g (W.η.ob (F.realize W A)) (W.η.ob (F.realize W B)) then g
    else (W.η.ob (F.realize W A)).zero (W.η.ob (F.realize W B))

lemma send_on (A B : SeedEcTower.HMat ℕ) (f : ℕ → X.Fn →ₗ[SeedEcTower.KB] X.Fn) :
    Arr.On (F.send W A B f) (W.η.ob (F.realize W A)) (W.η.ob (F.realize W B)) := by
  classical
  unfold send; dsimp only; split_ifs with h
  · exact h
  · exact ⟨rfl, rfl⟩

end WidthFrames

def Mold.unary (w : ℝ) : Mold :=
  .atom 1 (usize w) (fun _ => 1)

namespace CohExt

variable (W : Coh) [Coords W]

def unary (t w : ℝ) : W.C.Ob := ((lit W).obj (Mold.unary w)).tag t

def horiz (E : SeedEcTower.Curve) (A : SeedEcTower.HMat ℕ) : W.C.Ob :=
  WidthFrames.realize (X := curveWorld E) ⟨curveFrame E⟩ W A

def hsend (E : SeedEcTower.Curve) (A B : SeedEcTower.HMat ℕ)
    (f : ℕ → (curveWorld E).Fn →ₗ[SeedEcTower.KB] (curveWorld E).Fn) : W.G.Arr :=
  WidthFrames.send ⟨curveFrame E⟩ W A B f

def act (E : SeedEcTower.Curve) (A B : SeedEcTower.HMat ℕ) (m : LitMult E) : W.G.Arr :=
  hsend W E A B (fun D => LinearMap.mulLeft SeedEcTower.KB (m D))

def mark (T : SeedEcTower.Tower) [T.CoreBridge] (A B : SeedEcTower.HMat ℕ) (s : T.A) : W.C.Arr :=
  W.lift (horiz W T.E A) (horiz W T.E B) (act W T.E A B (baseMult T (B - A) s))

def marker (T : SeedEcTower.Tower) [T.CoreBridge] (s : Finset ℕ) : TowerUnified.Pen T W.C where
  supp := s
  dom := PenExt.pdDom s
  obj := horiz W T.E
  map := mark W T
  map_on A B u := by
    dsimp only [mark, SeedC03.Coh.lift]
    split_ifs with h
    · exact h.lift.choose_spec.1
    · exact ⟨rfl, rfl⟩

def nmarker (T : SeedEcTower.Tower) [T.CoreBridge] (s : Finset ℕ) : TowerUnified.Pen T (cohN W) := by
  classical
  let F : TowerUnified.Pen T W.C := marker W T s
  let objF : SeedEcTower.HMat ℕ → (cohN W).Ob := fun u =>
    if h : W.Neutral (F.obj u) then ⟨F.obj u, h⟩ else ⟨0, Wide.zero⟩
  exact
    { supp := F.supp
      dom := F.dom
      obj := objF
      map := fun u v a =>
        if h : W.Neutral (F.obj u) ∧ W.Neutral (F.obj v) then
          let ou : (cohN W).Ob := ⟨F.obj u, h.1⟩
          let ov : (cohN W).Ob := ⟨F.obj v, h.2⟩
          ⟨ou, ov, (F.map u v a).run, by
            have hm := F.map_on u v a
            have hg := (F.map u v a).good
            rw [hm.src, hm.tgt] at hg
            exact hg⟩
        else Ob.zero (C := cohN W) (objF u) (objF v)
      map_on := fun u v a => by
        by_cases h : W.Neutral (F.obj u) ∧ W.Neutral (F.obj v)
        · rw [dif_pos h]
          exact ⟨(dif_pos h.1).symm, (dif_pos h.2).symm⟩
        · rw [dif_neg h]
          exact ⟨rfl, rfl⟩ }

def kbEquiv : SeedC03.KB ≃+* SeedEcTower.KB :=
  (IsAlgClosure.equiv ℚ SeedC03.KB SeedEcTower.KB).toRingEquiv

def toTowerPoint (E : SeedEcTower.Curve) : curvePoint E → E.Point SeedEcTower.KB
  | .zero => 0
  | .some x y h => E.affine (kbEquiv x) (kbEquiv y) (by
      have heq := (WeierstrassCurve.Affine.equation_iff
        (W := (curveWeier E SeedC03.KB).toAffine) x y).mp h.1
      change kbEquiv y ^ 2 = kbEquiv x ^ 3 + E.a * kbEquiv x + E.b
      have h' := congrArg kbEquiv heq
      unfold curveWeier RadcomC06Faithful.curveIntegral at h'
      simpa [WeierstrassCurve.map, map_pow, map_add, map_mul, map_intCast, map_zero, sq] using h')

namespace CurveJet

open IsLocalRing PowerSeries

private def lattesNum {R : Type*} [CommRing R] (E : SeedEcTower.Curve) (x u : R) : R :=
  (x ^ 2 - E.a * u ^ 2) ^ 2 - 8 * E.b * x * u ^ 3

private def lattesDen {R : Type*} [CommRing R] (E : SeedEcTower.Curve) (x u : R) : R :=
  4 * u * (x ^ 3 + E.a * x * u ^ 2 + E.b * u ^ 3)

private def lattesQuad {R : Type*} [CommRing R] (E : SeedEcTower.Curve) (x u : R) : R :=
  4 * (3 * E.a * x ^ 2 + 9 * E.b * x * u - (E.a : R) ^ 2 * u ^ 2)

private def lattesPre {R : Type*} [CommRing R] (E : SeedEcTower.Curve) (d i : ℕ) (x u : R) : R :=
  if i ≤ d % 4 then x ^ i * u ^ (d % 4 - i)
  else x ^ (i - 1) * u ^ (d % 4 + 3 - i) * lattesQuad E x u

private def lattesStep (d i : ℕ) : ℕ := (d - i) / 4

private def lattesRow {R : Type*} [CommRing R] (E : SeedEcTower.Curve)
    (d j : ℕ) (x u : R) : R :=
  if _hd : d = 0 then 1
  else lattesPre E d (j % 4) x u *
    lattesRow E (lattesStep d (j % 4)) (j / 4) (lattesNum E x u) (lattesDen E x u)
termination_by d
decreasing_by unfold lattesStep; omega

private def lattesHalf {R : Type*} [CommRing R] (E : SeedEcTower.Curve)
    (n j : ℕ) (x z : R) : R :=
  z ^ (n % 2) * lattesRow E (n / 2) j x (z ^ 2)

private def lattesForm {R : Type*} [CommRing R] (E : SeedEcTower.Curve)
    (n j : ℕ) (x y z : R) : R :=
  if j ≤ n / 2 then lattesHalf E n j x z
  else y * lattesHalf E (n - 3) (j - (n / 2 + 1)) x z

def band (E : SeedEcTower.Curve) (A : Type) [CommRing A] (n : ℕ) (j : Fin n) : (E.X A).Fn :=
  lattesForm E n j (E.sx A) (E.sy A) (E.sz A)

def bandSec (E : SeedEcTower.Curve) (A : Type) [CommRing A] (n : ℕ) :
    (Fin n → A) →ₗ[A] (E.X A).Fn where
  toFun c := ∑ j, c j • band E A n j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

private local instance instIsLocalHomConstCoeff {R : Type} [Ring R] :
    IsLocalHom (constantCoeff (R := R)) :=
  ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩

private def chartPoly {A : Type} [CommRing A] (E : SeedEcTower.Curve) (z : A) : Polynomial A :=
  Polynomial.X ^ 3 + (-Polynomial.X ^ 2 +
    Polynomial.C (E.a * z ^ 4) * Polynomial.X + Polynomial.C (E.b * z ^ 6))

private theorem chart_eval {A : Type} [CommRing A] (E : SeedEcTower.Curve) (z x : A) :
    (chartPoly E z).eval x = x ^ 3 + E.a * x * z ^ 4 + E.b * z ^ 6 - x ^ 2 := by
  simp only [chartPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private theorem chart_deriv {A : Type} [CommRing A] (E : SeedEcTower.Curve) (z x : A) :
    (Polynomial.derivative (chartPoly E z)).eval x = 3 * x ^ 2 + E.a * z ^ 4 - 2 * x := by
  simp [chartPoly, Polynomial.derivative_pow]
  ring

private theorem chart_monic {A : Type} [CommRing A] (E : SeedEcTower.Curve) (z : A) :
    (chartPoly E z).Monic := by
  apply Polynomial.monic_X_pow_add
  compute_degree!

private theorem residue_x {E : SeedEcTower.Curve} {A : Type} [CommRing A] [IsLocalRing A]
    (P : E.Proj A) (h : ¬ IsUnit P.z) : residue A P.x = 1 := by
  have hz : residue A P.z = 0 := by rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  have hz' : (P.map (residue A)).z = 0 := by rw [P.toRaw_map_of_local (residue A)]; exact hz
  have hx : (P.map (residue A)).x = 1 := by rw [(P.map (residue A)).z_eq_zero.mp hz', SeedEcTower.Curve.Proj.x_zero]
  rw [P.toRaw_map_of_local (residue A)] at hx
  exact hx

private theorem eq_of_z {E : SeedEcTower.Curve} {A : Type} [CommRing A] [IsLocalRing A]
    {P Q : E.Proj A} (h : ¬ IsUnit P.z) (e : P.z = Q.z) : P = Q := by
  have hq : ¬ IsUnit Q.z := e ▸ h
  have hz : residue A P.z = 0 := by rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  have hx : P.x = Q.x := by
    apply eq_of_eval_eq_zero_of_not_isUnit_sub (f := chartPoly E P.z)
    · rw [chart_eval, ← P.eqn, (P.near h).2, sub_self]
    · rw [chart_eval, e, ← Q.eqn, (Q.near hq).2, sub_self]
    · rw [← residue_ne_zero_iff_isUnit, map_sub, residue_x P h, residue_x Q hq, sub_self]
      exact not_not.mpr rfl
    · rw [← residue_ne_zero_iff_isUnit, chart_deriv]
      simp [residue_x P h, hz, map_ofNat, show (3 : ResidueField A) - 2 = 1 by ring]
  exact SeedEcTower.Curve.Proj.ext hx (by rw [(P.near h).2, (Q.near hq).2, hx]) e

private theorem existsUnique_of_constantCoeff (E : SeedEcTower.Curve) {A : Type}
    [CommRing A] [IsLocalRing A] (z : A⟦X⟧) (hz : constantCoeff z = 0) :
    ∃! P : E.Proj A⟦X⟧, P.z = z := by
  have hn : ¬ IsUnit z := by simp [isUnit_iff_constantCoeff, hz]
  let I : Ideal A⟦X⟧ := Ideal.span {PowerSeries.X}
  have hr : (chartPoly E z).eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff, chart_eval]
    simp [hz]
  have hu : IsUnit ((Polynomial.derivative (chartPoly E z)).eval 1) := by
    rw [isUnit_iff_constantCoeff, chart_deriv]
    simp [hz, map_ofNat, show (3 : A) - 2 = 1 by ring]
  obtain ⟨x, e, h⟩ := HenselianRing.is_henselian _ (chart_monic E z) 1 hr (hu.map _)
  rw [Polynomial.IsRoot, chart_eval, sub_eq_zero] at e
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, map_one] at h
  have hx : IsUnit x := by simp [isUnit_iff_constantCoeff, h]
  let P : E.Proj A⟦X⟧ := ⟨⟨x, x, z⟩, e.symm, .inr ⟨hn, hx, rfl⟩⟩
  exact ⟨P, rfl, fun _ e' => (eq_of_z (P := P) hn e'.symm).symm⟩

def originArc (E : SeedEcTower.Curve) (A : Type) [CommRing A] [IsLocalRing A] : E.Proj A⟦X⟧ :=
  (existsUnique_of_constantCoeff E (A := A) PowerSeries.X constantCoeff_X).exists.choose

def arcAt (E : SeedEcTower.Curve) (P : E.Proj SeedEcTower.KB) :
    E.Proj SeedEcTower.KB⟦X⟧ :=
  haveI : E.Smooth SeedEcTower.KB⟦X⟧ := E.smooth_map PowerSeries.C
  originArc E SeedEcTower.KB + P.map PowerSeries.C

def taylor (E : SeedEcTower.Curve) (P : E.Proj SeedEcTower.KB) (s : (E.X SeedEcTower.KB).Fn) :
    SeedEcTower.KB⟦X⟧ :=
  @s (SeedEcTower.AG.LR.of SeedEcTower.KB SeedEcTower.KB⟦X⟧) (arcAt E P)

def Van (E : SeedEcTower.Curve) (P : E.Proj SeedEcTower.KB) (r : ℕ)
    (s : (E.X SeedEcTower.KB).Fn) : Prop :=
  PowerSeries.X ^ r ∣ taylor E P s

def JetSpec (E : SeedEcTower.Curve) (w : ℝ) (P : curvePoint E) (b : ℝ)
    (J : (Mold.unary w).Mat (Mold.unary b)) : Prop :=
  J.Global ⊤ ∧ ∀ D (x : Fin (usize w D) → SeedC03.KB),
    (J D).mulVec x = 0 ↔
      if usize b D < usize w D then
        Van E (toTowerPoint E P).toProj (usize b D)
          (bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))
      else x = 0

end CurveJet

def jet (E : SeedEcTower.Curve) (t w : ℝ) (P : curvePoint E) (b : ℝ) : W.G.Cut :=
  letI : Nonempty ((Mold.unary w).Mat (Mold.unary (min w b))) := ⟨0⟩
  let J : (Mold.unary w).Mat (Mold.unary (min w b)) :=
    Classical.epsilon (CurveJet.JetSpec E w P (min w b))
  (W.η.arr (((lit W).obj (Mold.unary w)).enter t)).map ((lit W).map J).ker

def hjet (E : SeedEcTower.Curve) (a : SeedEcTower.Color) (A : SeedEcTower.HMat ℕ)
    (i : ℕ) (P : curvePoint (a.curve E)) (b : ℝ) : W.G.Cut :=
  jet W (a.curve E) i (A.diagonal i) P b *
    (W.η.ob (horiz W E (A - A.diagonal i • SeedEcTower.HMat.diagId {i}))).full

abbrev hdy (E : SeedEcTower.Curve) (a : SeedEcTower.Color) (A : SeedEcTower.HMat ℕ)
    (i : ℕ) (g : curveDyadic (a.curve E)) : ℝ → W.G.Cut :=
  hjet W E a A i g.val

end CohExt

/-! ## 4. Faithful `PacketDB`, `dbCut`, `dbPrice`, `Full` (`C04/Packet/Full`) -/

def dbAmbientH {W : Coh} [Coords W] (F : W.C.RF) (B : Box) (w c : ℝ) : W.G.Ob :=
  W.η.ob (F.S B w) * W.η.ob (CohExt.unary W 0 c)

def dbPrefH {W : Coh} [Coords W] (F : W.C.RF) (B : Box) (w c h : ℝ) : W.G.Cut :=
  (W.η.arr (F.res B (B.band.box h) w)).ker * (W.η.ob (CohExt.unary W 0 c)).full

def dbRectH {W : Coh} [Coords W] {E : SeedEcTower.Curve} (F : W.C.RF)
    (σ : CohExt.RFPacket W E) (B : Box) (w c h : ℝ) (g : curveDyadic E) (y z : ℝ) : W.G.Cut :=
  obCross (W.η.ob (F.S B w)) (W.η.ob (CohExt.unary W 0 c))
    ((W.η.arr (F.res B (B.band.box h) w)).ker ⊔ σ B w g y)
    (CohExt.jet W E 0 c g.val z)

def PacketDB {W : Coh} [Coords W] {E : SeedEcTower.Curve} (F : W.C.RF)
    (a : ℝ) (σ : CohExt.RFPacket W E) (B : Box) (w c : ℝ) : Prop :=
  DiagBoundProp B a c (fun _ => True) len (dbAmbientH F B w c).full
    (dbPrefH F B w c) (dbRectH F σ B w c)

namespace PacketRFExt

variable {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {E : SeedEcTower.Curve}
variable (q : PacketRF W P E)

def dbCut (r : DBTest E) : W.G.Cut :=
  fmeet (dbPrefH (rf q r.A) r.B r.w r.c r.u) r.tests
    (fun x => dbRectH (rf q r.A) (packet q r.A r.v) r.B r.w r.c x.h x.g x.y x.z)

def dbPrice (r : DBTest E) : ℝ :=
  len (dbAmbientH (rf q r.A) r.B r.w r.c).full - len (dbCut q r)

def price (s : Finset ℕ) : PRTest E → ℝ
  | .grid g => gridPrice q s g
  | .db d => dbPrice q d

def PriceBound (s : Finset ℕ) (c K : ℝ) : Prop :=
  ∀ ⦃r : PRTest E⦄, r.Valid s → price q s r ≤ c * r.target s K

structure Full (s : Finset ℕ) (c K : ℝ) : Prop extends Basic q s c where
  K_nonneg : 0 ≤ K
  priceBound : PriceBound q s c K

end PacketRFExt

end Conjectures.Bsd.RadcomMegaC07C08

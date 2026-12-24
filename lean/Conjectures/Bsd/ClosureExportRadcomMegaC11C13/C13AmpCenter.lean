import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt

/-!
Faithful pure-signature signatures for C13.Amp.Service and C13.Center.Service.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C13/AmpDefs.lean, C13/Amp/Service.lean, C13/CenterDefs.lean, C13/Center/Service.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC11C13.C13

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13.C13
open Conjectures.Bsd.RadcomC11C13
open Conjectures.Bsd.RadcomMegaC11C13

/-! ## 1. C13.Amp (`C13/AmpDefs.lean`, `C13/Amp/Service.lean`) -/

namespace Amp

variable {d : ℕ} {T : Tower} {W : Coh} (M : Marks d) (B : Pen T W.C)

def Energy (nu : ℝ) : Prop :=
  ∀ Q ∈ B.dom,
    let F := PenX.slice B M.free Q
    ∀ {X Y : HMat ℕ → W.G.Cut}, PenX.RegCut F X → PenX.RegCut F Y →
      PenExt.LexCut (PenExt.gen F) X → PenExt.LexCut (PenExt.gen F) Y →
      (∀ u ∈ F.dom, X u ≤ Y u) →
      ∀ (i : Fin d) {a b : ℚ}, 0 ≤ a → 0 ≤ b →
        let r := a • (QMat.unitRow M.vl).sq - b • (QMat.unitRow (M.vr i)).sq
        PenX.cutDeg F Y 0 - PenX.cutDeg F X 0 + (a * nu - b) * (len (Y 0) - len (X 0))
          ≤ PenX.cutDeg F Y r - PenX.cutDeg F X r

def diff2 (f : HMat ℕ → ℝ) (Q Y : HMat ℕ) : ℝ :=
  f Q + f (Q + Y + Y) - 2 * f (Q + Y)

def Second (X : HMat ℕ → W.G.Cut) : Prop :=
  ∀ Q ∈ B.dom, ∀ R ∈ B.dom, onSet (M.markers : Set ℕ) Q = onSet (M.markers : Set ℕ) R →
    ∀ (i : Fin d) {q : ℚ}, 0 < q →
      let Y := q • (QMat.unitRow (M.Y i)).sq
      diff2 (PenX.cutDeg B X) Q Y = diff2 (PenX.cutDeg B X) R Y

def Conserved (ta tw : ℚ) (f : HMat ℕ → ℝ) : Prop :=
  ∀ {a w : Fin d → ℚ}, (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ t, f (M.center a w t) = f (M.diag a w)

structure Primary (ta tw : ℚ) (X : HMat ℕ → W.G.Cut) : Prop where
  reg : PenX.RegCut B X
  flat : PenX.FlatCut (PenExt.gen B) X
  conserved : Conserved M ta tw (PenX.cutDeg B X)
  second : Second M B X

def JointCut (ta tw : ℚ) (N : HMat ℕ → W.G.Cut) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (X : ι → HMat ℕ → W.G.Cut),
    (∀ i, Primary M B ta tw (X i)) ∧
    ∀ u ∈ B.dom, N u = ⨅ i : ι, X i u

structure Background (ta tw : ℚ) (nu rho : ℝ) : Prop extends PenExt.Ex B where
  marks : M.Valid
  supp : B.supp = M.all
  dom_eq : B.dom = M.dom ta tw
  ta_nonneg : 0 ≤ ta
  tw_nonneg : 0 ≤ tw
  bun : PenExt.Bun B
  pos : 0 < rho
  rank {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    W.r (B.obj (M.diag a w)) = rho * (∏ i, (a i : ℝ)) * (∏ i, (w i : ℝ))
  put {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ t, (W.slope (B.obj (M.center a w t))).put 0 = 0
  conserved : Conserved M ta tw (fun u => W.d (B.obj u))
  energy : Energy M B nu

def cost (N : HMat ℕ → W.G.Cut) (V A : ℚ) : ℝ :=
  PenX.qdeg B N (M.tail V A) / W.r (B.obj (M.tail V A))

def threshold (d : ℕ) (A : ℚ) (nu : ℝ) : ℝ :=
  10 ^ 8 * (d : ℝ) ^ 2 * A / nu

structure Choice (d : ℕ) (nu : ℝ) (V A a w : ℚ) : Prop where
  v_lo : threshold d A nu ≤ a
  v_hi : a ≤ 3 * threshold d A nu
  h_lo : A ≤ w
  h_hi : w ≤ (1 + 1 / (20 * d)) * A
  compare {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
    {M : Marks d} {B : Pen T W.C} {ta tw : ℚ} {rho : ℝ} {N} :
    Background M B ta tw nu rho →
    (ta : ℝ) ≤ 2 * A / nu → tw < A →
    JointCut M B ta tw N →
    Conserved M ta tw (PenX.cutDeg B N) →
    cost M B N V A ≤ 2 * cost M B N a w

class Service : Prop where
  exists_choice {d : ℕ} {nu : ℝ} {V A : ℚ} :
    0 < d → 0 < nu → 0 < A → threshold d A nu ≤ V →
    ∃ a w, Choice d nu V A a w

end Amp

/-! ## 2. C13.Center (`C13/CenterDefs.lean`, `C13/Center/Service.lean`) -/

namespace Center

variable {T : Tower} {W : Coh} {d : ℕ}
variable (Y : Fin d → ℕ) (l : ℕ)

abbrev dom : Set (HMat ℕ) :=
  mixedDom (Finset.univ.image Y) {l} 0

abbrev width (a t : Fin d → ℚ) (r : ℚ) : HMat ℕ :=
  centerWidth Y (fun _ => l) a t + r • (QMat.unitRow l).sq

structure Vertical (F : Pen T W.C) (rho D c : ℝ) : Prop extends PenExt.Ex F where
  inj : Function.Injective Y
  ne (i) : Y i ≠ l
  color_y (i) : color (Y i) = .E
  color_l : color l = .E
  supp : F.supp = Finset.univ.image Y ∪ {l}
  dom_eq : F.dom = dom Y l
  bun : PenExt.Bun F
  rank {a} : (∀ i, 0 < a i) → W.r (F.obj (diagWidth Y a)) = (∏ i, (a i : ℝ)) * rho
  deg {a} : (∀ i, 0 < a i) → ∀ r : ℚ,
    W.d (F.obj (diagWidth Y a + r • (QMat.unitRow l).sq)) =
      (∏ i, (a i : ℝ)) * (D + c * r)

structure Straight {α I : Type} (v : α → W.Place) (p : IsoSatParams W)
    (F : I → Pen T W.C) (u w : HMat ℕ) (S : I → W.C.Arr) : Prop where
  on (i) : Arr.On (S i) ((F i).obj u) ((F i).obj w)
  iso (i) : (S i).Iso
  natural (i j : I) {f} : (PenExt.gen (F i)).Hom (PenExt.gen (F j)) f →
    f u ∈ p.ga → f w ∈ p.ga →
    Arr.comp (W.η.arr (S j)) (f u) = Arr.comp (f w) (W.η.arr (S i))
  natural_red (i j : I) (k : α) {h f} : 0 ≤ h →
    (PenExt.red (F i) (v k) h).Hom (PenExt.red (F j) (v k) h) f →
    f u ∈ p.ca → f w ∈ p.ca →
    Arr.comp ((v k).redArr h (S j)) (f u) = Arr.comp (f w) ((v k).redArr h (S i))

class Service : Prop where
  degree {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
      {d : ℕ} {Y : Fin d → ℕ} {l : ℕ} {F : Pen T W.C} {rho D c} :
      Vertical Y l F rho D c →
      ∀ {a}, (∀ i, 0 < a i) → ∀ t r,
      W.d (F.obj (width Y l a t r)) = (∏ i, (a i : ℝ)) * (D + c * r)
  straight {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
      {d : ℕ} (Y : Fin d → ℕ) (l : ℕ)
      {α : Type} {v : α → W.Place} :
      (∀ k, (v k).Extended) → IsoSat W v →
      ∀ (p : IsoSatParams W) {I : Type} (F : I → Pen T W.C),
        (∀ i, ∃ rho D c, Vertical Y l (F i) rho D c) →
        ∀ {a}, (∀ i, 0 < a i) → ∀ t,
        ∃ S, Straight v p F (diagWidth Y a) (centerWidth Y (fun _ => l) a t) S
  cost {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
      {d : ℕ} {Y : Fin d → ℕ} {l : ℕ} {F : Pen T W.C} {rho D c} :
      Vertical Y l F rho D c →
      ∀ {X}, PenX.RegCut F X → PenExt.LexCut (PenExt.gen F) X →
      ∀ {a}, (∀ i, 0 < a i) →
      (W.slope (F.obj (diagWidth Y (fun i => 2 * a i)))).put 0 = 0 →
      ∀ t, PenX.qdeg F X (centerWidth Y (fun _ => l) a t) ≤
        PenX.qdeg F X (diagWidth Y (fun i => 2 * a i)) +
          (∏ i, 2 * (a i : ℝ)) * c * (∑ i, 2 * (a i : ℝ) * (t i : ℝ) ^ 2)

end Center

end Conjectures.Bsd.RadcomMegaC11C13.C13

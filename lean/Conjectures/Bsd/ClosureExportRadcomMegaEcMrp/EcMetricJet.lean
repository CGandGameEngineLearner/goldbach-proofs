import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.EcBase

/-!
Faithful plain-term signature export for RADCOM EC/Metric, EC/Jet, and EC/Sand subtrees
(EC/Metric/*.lean 27 files, 4,529 lines; EC/Jet/*.lean 35 files, 4,350 lines;
EC/Sand/*.lean 18 files, 2,865 lines).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

namespace Curve

/-- Cost clipping to one at good primes (mirrors OAI EC/Metric/BandAPI.lean). -/
def clip (E : Curve) (r : RP) (x : ℝ) : ℝ := by
  classical
  exact match r with
  | none => x
  | some p => if E.Good p then 1 else x

/-- Conditioning bound with factor `K` in both directions (EC/Metric/BandAPI.lean). -/
structure BandBound (E : Curve) (n : ℕ) {r : RP} (v : Abs r) (K : ℝ) : Prop where
  upper {H : ℝ} {c : Fin n → KB} (hH : 0 ≤ H) (h : ∀ i, v.abs (c i) ≤ H) (P : E.Point KB) :
    E.theta.size v (E.bandSec n c) (fun _ => P) ≤ K * H
  lower {H : ℝ} {c : Fin n → KB}
      (h : ∀ P : E.Point KB, E.theta.size v (E.bandSec n c) (fun _ => P) ≤ H) (i : Fin n) :
      v.abs (c i) ≤ K * H

/-- Band conditioning API (mirrors OAI EC/Metric/BandAPI.lean class BandAPI). -/
class BandAPI : Prop where
  bound (E : Curve) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (r : RP) (v : Abs r),
    E.BandBound n v (E.clip r (Real.exp (C * Real.sqrt n)))

/-- Unary peak basis API at archimedean embeddings (mirrors OAI EC/Metric/PeakAPI.lean class PeakAPI). -/
class PeakAPI : Prop where
  exists_peak (E : Curve) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
    ∀ n : ℕ, 8 ∣ n → ∀ (σ : Emb KB none) (F : NF),
    ∃ (A B : Matrix (Fin n) (Fin n) KB) (a : Fin n → ℂ),
      A * B = 1 ∧
      B * A = 1 ∧
      (∀ i j, A i j ∈ F) ∧
      (∀ i j, B i j ∈ F) ∧
      (∀ i j, σ.av.abs (A i j) ≤ Real.exp (C * Real.sqrt n)) ∧
      (∀ i j, σ.av.abs (B i j) ≤ Real.exp (C * Real.sqrt n)) ∧
      ∀ i (P : E.Point KB),
        E.theta.size σ.av (E.bandSec n (fun j => A j i)) (fun _ => P) ≤
          10 * Real.exp (-c * (n : ℝ) * dist (E.arch σ P) (a i) ^ 2)

/-- Combined EC/Metric + EC/Sand stage milestone. -/
class MetricPeakStage : Prop where
  band : BandAPI
  peak : PeakAPI
  sand_bound (E : Curve) {p : Nat.Primes} (hp : E.Good p) (v : Abs (some p)) (n : ℕ) :
    E.BandBound n v 1

/-- Width-kernel Koszul surjectivity and triangle lifting (mirrors OAI EC/Jet/WidthAPI.lean). -/
class WidthKernel : Prop where
  bpf {E : Curve} {A : Type} [CommRing A] [Algebra ℚ A] (_ : E.Smooth A)
      {I : OptI A} {ι : Type} {c : ι → Color} {s : Finset ι}
      {T L M : HMat ι}
      (hT : T.Standard I.isSome c) (hL : L.Standard I.isSome c) (hM : M.Standard I.isSome c)
      (hTs : T.On s) (hLs : L.On s) (hMs : M.On s) (hpos : (T - L - M).PosDefOn s)
      {u v x : (E.powX A c).Fn}
      (hu : u ∈ (E.width A I c L).sects) (hv : v ∈ (E.width A I c M).sects)
      (hb : AG.Bpf u v) (hx : x ∈ (E.width A I c T).sects) :
      letI := (E.powX A c).commRing
      ∃ a ∈ (E.width A I c (T - L)).sects, ∃ b ∈ (E.width A I c (T - M)).sects, x = u * a + v * b
  triangle {E : Curve} {A : Type} [CommRing A] [Algebra ℚ A] [IsLocalRing A] (_ : E.Smooth A)
      {I : OptI A} {ι : Type} {c : ι → Color} {s : Finset ι}
      {T L M : HMat ι}
      (hT : T.Standard I.isSome c) (hL : L.Standard I.isSome c) (hM : M.Standard I.isSome c)
      (hTs : T.On s) (hLs : L.On s) (hMs : M.On s) (hpos : (T - L - M).PosDefOn s)
      (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
      {u v x : (E.powX A c).Fn}
      (hu : u ∈ (E.width A I c L).sects) (hv : v ∈ (E.width A I c M).sects)
      (hx : x ∈ (E.width A I c T).sects) :
      letI := (E.powX A c).commRing
      ∃ a ∈ (E.width A I c (T - L)).sects, ∃ b ∈ (E.width A I c (T - M)).sects, x = u * a + v * b

end Curve

/-- Literal multiplier sequence on a curve `E`. -/
abbrev LitMult (E : Curve) := ℕ → (E.powX KB colorOf).Fn

/-- Image containment predicate for literal multiplier pencils (EC/Jet/LitAPI.lean). -/
def ImgLE {E : Curve} (A : HMat ℕ) (_low _high : ℕ) {k : ℕ}
    (W : Fin k → HMat ℕ) (u : Fin k → LitMult E) : Prop :=
  letI := (E.powX KB colorOf).commRing
  ∀ᶠ D in Filter.atTop, ∀ x ∈ (E.dLine D A).sects,
    ∃ a : Fin k → (E.powX KB colorOf).Fn,
      (∀ i, a i ∈ (E.dLine D (A - W i)).sects) ∧ x = ∑ i, u i D * a i

/-- Place-local image containment predicate for literal multiplier pencils (EC/Jet/LitAPI.lean). -/
def ImgLEAt {E : Curve} {p : Nat.Primes} (w : Abs (some p)) (_b : ℝ) (A : HMat ℕ)
    (_low _high : ℕ) {k : ℕ} (W : Fin k → HMat ℕ) (u : Fin k → LitMult E) : Prop :=
  letI := (E.powX KB colorOf).commRing
  ∀ᶠ D in Filter.atTop, ∀ x ∈ (E.dLine D A).sects,
    ∃ a : Fin k → (E.powX KB colorOf).Fn,
      (∀ i, a i ∈ (E.dLine D (A - W i)).sects) ∧
      (∀ i, (E.dLine D (A - W i)).Small w (a i)) ∧
      x = ∑ i, u i D * a i

/-- Literal multiplier pencil cover API (mirrors OAI EC/Jet/LitAPI.lean class LitMult.Pencil). -/
class LitMultPencil : Prop where
  cover {E : Curve} {s : Finset ℕ} {A L M : HMat ℕ} {u v : LitMult E}
      (hA : A.Width s) (hL : L.Width s) (hM : M.Width s)
      (hpos : (A - L - M).PosDefOn s)
      (hu : ∀ᶠ D in Filter.atTop, u D ∈ (E.dLine D L).sects)
      (hv : ∀ᶠ D in Filter.atTop, v D ∈ (E.dLine D M).sects)
      (hb : ∀ᶠ D in Filter.atTop, ∀ _P : (E.powX KB colorOf).Pt,
        letI := (E.powX KB colorOf).commRing
        u D ≠ 0 ∨ v D ≠ 0) :
      ImgLE A 0 1 ![L, M] ![u, v]
  cover_at {E : Curve} {s : Finset ℕ} {A L M : HMat ℕ} {u v : LitMult E}
      {p : Nat.Primes} {w : Abs (some p)} (hg : E.Good p) (b : ℝ)
      (hA : A.Width s) (hL : L.Width s) (hM : M.Width s)
      (hpos : (A - L - M).PosDefOn s)
      (hu : ∀ᶠ D in Filter.atTop, (E.dLine D L).Small w (u D))
      (hv : ∀ᶠ D in Filter.atTop, (E.dLine D M).Small w (v D))
      (hb : ∀ᶠ D in Filter.atTop, ∀ P : (E.powX KB colorOf).Pt,
        (E.dLine D L).size w (u D) P = 1 ∨ (E.dLine D M).size w (v D) P = 1) :
      ImgLEAt w b A 0 1 ![L, M] ![u, v]

/-- Combined EC/Jet width-kernel and literal-pencil milestone. -/
class Curve.JetPencilStage : Prop where
  widthKernel : Curve.WidthKernel
  pencil : LitMultPencil

end Conjectures.Bsd.MegaEcMrp

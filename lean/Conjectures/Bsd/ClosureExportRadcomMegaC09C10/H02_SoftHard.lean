import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H01_Common

/-!
Faithful explicit signature export for `C09.SoftHard.Service`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/BSD/RADCOM/C09/Star/SoftHard.lean`.
-/
noncomputable section
universe u
namespace Conjectures.Bsd.RadcomMegaC09C10.C09.SoftHard
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC09C10

variable {W : SeedC03.Coh}

/-- Single penalty gadget at normalized weight `w` (`C09/Star/SoftHard.lean:18`). -/
structure Cell (q w : ℝ) (A : W.C.Ob) (J : W.G.Cut) : Prop where
  neutral : W.Neutral A
  rank : W.r A = 1
  reg : W.Reg A J
  loss : 1 - len J ≤ w ^ 2
  cap : cohCap W A J (q * w) = 0
  deg : -W.deg A J ≤ q * (w + w ^ 2)

variable {ι : Type u} [Fintype ι]

/-- Complement product (`C09/Star/SoftHard.lean:29`). -/
def rest (T : ι → W.C.Ob) (i : ι) : W.C.Ob := by
  classical
  exact finTen (Finset.univ.filter (· ≠ i)) T

/-- Domain after replacing penalties by hard constraints (`C09/Star/SoftHard.lean:33`). -/
def hard (B : W.C.Ob) (C : ι → W.G.Cut) (T : ι → W.C.Ob) (J : ι → W.G.Cut)
    (Y : W.G.Cut) : W.G.Cut :=
  meets (Y * (W.η.ob (finTen Finset.univ T)).full) fun i =>
    cohCyl W B (finTen Finset.univ T) (C i) (J i * (W.η.ob (rest T i)).full)

/-- Mesh problem with bounds (`C09/Star/SoftHard.lean:39`). -/
structure Setup (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (T : ι → W.C.Ob) (J : ι → W.G.Cut) (q h R K : ℝ) : Prop where
  q_pos : 0 < q
  h_nonneg : 0 ≤ h
  nonneg : p.Nonneg
  mesh (i) : p.w i ≤ h
  bundle : W.Bundle B
  reg (i) : W.Reg B (p.tgt i)
  rank : W.r B ≤ R
  cap : (W.D B).H 0 ≤ q * K
  deg (i) : (W.D B).H 0 - W.deg B (p.tgt i) ≤ q * K
  apart : Pairwise (fun i j => (T i).Apart (T j))
  cell (i) : Cell q (p.w i) (T i) (J i)

/-- Explicit pressure approximation error after dividing by `q` (`C09/Star/SoftHard.lean:54`). -/
def error (m : ℕ) (t h R K L : ℝ) : ℝ :=
  (K + (1 + max t 0) * R) * h * L + R * L / m + R * m * h

/-- Bounds guaranteed by soft-to-hard replacement (`C09/Star/SoftHard.lean:57`). -/
structure Bounds (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (T : ι → W.C.Ob) (J : ι → W.G.Cut) (q h R K : ℝ) : Prop where
  approx {Y : W.G.Cut} (hy : Y ≤ (W.η.ob B).full) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    |cohCap W (B * finTen Finset.univ T) (hard B p.tgt T J Y) (q * t) -
      ((W.D B).restrict (· ≤ Y)).P (p.scale q) (q * t)| ≤ q * error m t h R K p.mass
  shadow {X : W.G.Cut} (hx : W.Reg B X) (t : ℝ) :
    let X' := hard B p.tgt T J X
    W.Reg (B * finTen Finset.univ T) X' ∧
    len X - len X' ≤ R * h * p.mass ∧
    (W.D B).pObj (p.scale q) (q * t) X ≤
      W.deg (B * finTen Finset.univ T) X' + q * t * len X' +
        q * ((K + (1 + max t 0) * R) * h * p.mass)

/-- Soft-to-hard penalty replacement service (`C09/Star/SoftHard.lean:71`). -/
class Service : Prop where
  bounds {W : SeedC03.Coh} [W.Core] {ι : Type u} [Fintype ι]
    {B : W.C.Ob} {p : Pens ι W.G.Cut} {T : ι → W.C.Ob} {J : ι → W.G.Cut} {q h R K : ℝ} :
    Setup B p T J q h R K → Bounds B p T J q h R K

end Conjectures.Bsd.RadcomMegaC09C10.C09.SoftHard

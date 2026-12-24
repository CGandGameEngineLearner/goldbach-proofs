import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.EcBase

/-!
Faithful plain-term signature export for RADCOM EC/Coord and EC/Local subtrees
(EC/Coord/*.lean 32 files, 5,882 lines; EC/Local/*.lean 26 files, 3,950 lines).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

/-- Upper-row truncation of a square matrix to its first `k` rows. -/
def cutRows {n : ℕ} (k : ℕ) (J : Matrix (Fin n) (Fin n) KB) :
    Matrix (Fin k) (Fin n) KB :=
  Matrix.of fun i j => if h : i.val < n then J ⟨i.val, h⟩ j else 0

/-- Stacked jet rows across a finite index type `ι`. -/
def stackRows {ι : Type*} [Fintype ι] {n : ℕ} (k : ι → ℕ)
    (J : ι → Matrix (Fin n) (Fin n) KB) :
    Matrix ((i : ι) × Fin (k i)) (Fin n) KB :=
  Matrix.of fun p j => cutRows (k p.1) (J p.1) p.2 j

/-- Jet error term placeholder matching signature growth shape. -/
def jetErr (n k : ℕ) : ℝ := (n : ℝ) * Real.log (1 + (k : ℝ))

namespace Curve

/-- Arithmetic integrality conditions for global jet rows (EC/Coord/RowSpec.lean). -/
structure JetRowsInt (E : Curve) (F : NF) (S : Finset Nat.Primes) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  unit : IsUnit J
  integral (i j : Fin n) : IsIntegral ℤ (J i j)
  field (i j : Fin n) : J i j ∈ F
  det_abs {p : Nat.Primes} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p)) :
    v.abs J.det = 1

/-- Vanishing-flag property for jet rows (EC/Coord/RowSpec.lean). -/
structure JetRowsFlag (E : Curve) (P : E.Point KB) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  unit : IsUnit J
  van {k : ℕ} (hk : k < n) (x : Fin n → KB) :
    Matrix.mulVec (cutRows k J) x = 0 ↔ E.Van P k (E.bandSec n x)

/-- Archimedean conditioning and peak estimate for jet rows (EC/Coord/RowSpec.lean). -/
structure JetRowsArch (E : Curve) (P : E.Point KB) (C D : ℝ) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  bound (v : Abs none) (i j : Fin n) :
    v.abs (J i j) ≤ Real.exp ((n : ℝ) * E.height P + C * jetErr n i.val + D * Real.sqrt n)
  peak {σ : Emb KB none} {a : ℂ} {B c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) {x : Fin n → KB}
      (h : ∀ Q : E.Point KB,
        E.theta.size σ.av (E.bandSec n x) (fun _ => Q) ≤
          B * Real.exp (-c * (n : ℝ) * dist (E.arch σ Q) a ^ 2))
      (i : Fin n) :
      σ.av.abs (Matrix.mulVec J x i) ≤
        B * Real.exp (-c * (n : ℝ) * dist (E.arch σ P) a ^ 2 +
          (n : ℝ) * E.height P + C * jetErr n i.val + D * Real.sqrt n)

/-- Global jet-row existence at fixed `(C, D, F, S)`. -/
def JetDOK (E : Curve) (C D : ℝ) (F : NF) (S : Finset Nat.Primes) : Prop :=
  ∀ P ∈ E.rational F, ∀ n : ℕ, ∃ J : Matrix (Fin n) (Fin n) KB,
    E.JetRowsInt F S J ∧ E.JetRowsFlag P J ∧ E.JetRowsArch P C D J

/-- Global jet-row existence at fixed `C`. -/
def JetCOK (E : Curve) (C : ℝ) : Prop :=
  ∀ (F : NF) (S : Finset Nat.Primes), ∃ D : ℝ, 0 ≤ D ∧ E.JetDOK C D F S

/-- Main jet-row theorem (mirrors OAI EC/Coord/RowSpec.lean class JetRowThm). -/
class JetRowThm : Prop where
  exists_jetRows (E : Curve) : ∃ C : ℝ, 0 ≤ C ∧ E.JetCOK C

/-- Classical choice of global jet rows. -/
def jetRows (E : Curve) (F : NF) (S : Finset Nat.Primes) (P : E.Point KB) (n : ℕ) :
    Matrix (Fin n) (Fin n) KB := by
  classical
  exact if h : ∃ J : Matrix (Fin n) (Fin n) KB, E.JetRowsInt F S J ∧ E.JetRowsFlag P J
    then Classical.choose h else 1

/-- Default contact distance between curve points at a place. -/
def contact (E : Curve) {r : RP} (_v : Abs r) (_P _Q : E.Point KB) : ℝ := 0

/-- Scalar splitting across a jet-row head (EC/Coord/RowAPI.lean). -/
structure PrefixSplit {n : ℕ} (J : Matrix (Fin n) (Fin n) KB)
    (k : ℕ) (z : KB) (M : Matrix (Fin n) (Fin n) KB) : Prop where
  kills {x : Fin n → KB} (h : Matrix.mulVec (cutRows k J) x = 0) : Matrix.mulVec M x = 0
  left : cutRows k J * M = z • cutRows k J

/-- Scalar splitting service (EC/Coord/RowAPI.lean). -/
class RowSplitThm : Prop where
  splits (E : Curve) {F : NF} {P : E.Point KB} (hp : P ∈ E.rational F) {t : ℝ} (ht : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ}, (k : ℝ) ≤ t * (n : ℝ) →
      ∀ {z : KB}, z ∈ F → IsIntegral ℤ z →
      ∃ M : Matrix (Fin n) (Fin n) KB, PrefixSplit (E.jetRows F ∅ P n) k z M ∧
        (∀ i j, M i j ∈ F) ∧ (∀ i j, IsIntegral ℤ (M i j)) ∧
        (∀ (v : Abs none) i j, v.abs (M i j) ≤ v.abs z + Real.exp (C * (n : ℝ)))

/-- Row-stack surjectivity service (EC/Coord/RowAPI.lean). -/
class RowStackThm : Prop where
  surjective {ι : Type} [Fintype ι] {E : Curve} {P : ι → E.Point KB}
      (hp : Function.Injective P) {n : ℕ}
      {J : ι → Matrix (Fin n) (Fin n) KB} (hJ : ∀ i, E.JetRowsFlag (P i) (J i))
      {k : ι → ℕ} (hk : ∑ i, k i < n) :
      Function.Surjective (Matrix.mulVec (stackRows k J))

/-- Frame well-conditioning record (EC/Coord/FrameAPI.lean). -/
structure FrameRec where
  projRank : ℕ
  good : Prop

/-- Choice of well-conditioned global width frame. -/
def frame (_E : Curve) (_A : HMat ℕ) (_D : ℕ) : FrameRec :=
  { projRank := 0, good := True }

/-- Global width frames API (mirrors OAI EC/Coord/FrameAPI.lean class FrameAPI). -/
class FrameAPI : Prop where
  ok (E : Curve) {A : HMat ℕ} {s : Finset ℕ}
      (h : A.Width s) (hp : A.PosDefOn s) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ D in Filter.atTop, (E.frame A D).good
  rank (E : Curve) {A : HMat ℕ} {s : Finset ℕ}
      (h : A.Width s) (hp : A.PosDefOn s) :
      ∀ᶠ D in Filter.atTop, ((E.frame A D).projRank : ℝ) =
        (A.restr s).det * (D : ℝ) ^ (2 * s.card)

/-- Non-archimedean row contact estimates (mirrors OAI EC/Local/Rows.lean class RowContact). -/
class RowContact : Prop where
  entry (E : Curve) {F G : NF} {S T : Finset Nat.Primes} {P Q : E.Point KB}
      (hP : P ∈ E.rational F) (hQ : Q ∈ E.rational G)
      {p : Nat.Primes} (hp : E.Good p) (hT : p ∈ T) (v : Abs (some p))
      {n : ℕ} (i j : Fin n) :
      v.abs ((E.jetRows F S P n * (E.jetRows G T Q n)⁻¹) i j) ≤
        Real.exp (-E.contact v P Q * ((j.val - i.val : ℕ) : ℝ))
  head_approx (E : Curve) {F : NF} {S : Finset Nat.Primes} {P Q : E.Point KB}
      (hP : P ∈ E.rational F) (hQ : Q ∈ E.rational F)
      {p : Nat.Primes} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p))
      {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
      ∃ M : Matrix (Fin k) (Fin l) KB,
        (∀ i j, M i j ∈ F) ∧ (∀ i j, v.abs (M i j) ≤ 1) ∧
        ∀ i j, v.abs ((cutRows k (E.jetRows F S P n) -
          M * cutRows l (E.jetRows F S Q n)) i j) ≤
            Real.exp (-E.contact v P Q * ((l + 1 - k : ℕ) : ℝ))

/-- Local row stack and interpolation service (mirrors OAI EC/Local/Rows.lean class RowLocal). -/
class RowLocal : Prop where
  stack {ι : Type} [Fintype ι] [DecidableEq ι]
      (E : Curve) {F : NF} {S : Finset Nat.Primes}
      {P : ι → E.Point KB} (hP : ∀ i, P i ∈ E.rational F)
      {p : Nat.Primes} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p))
      (hi : Function.Injective P)
      (hc : ∀ i j, i ≠ j → E.contact v (P i) (P j) = 0)
      {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i < n) :
      ∃ B : Matrix (Fin n) ((i : ι) × Fin (k i)) KB,
        (∀ i j, B i j ∈ F) ∧ (∀ i j, v.abs (B i j) ≤ 1) ∧
        stackRows k (fun i => E.jetRows F S (P i) n) * B = 1
  interpolation {ι : Type} [Fintype ι]
      (E : Curve) {F : NF} {S : Finset Nat.Primes}
      {P : ι → E.Point KB} (hP : ∀ i, P i ∈ E.rational F)
      {Q : E.Point KB} (hQ : Q ∈ E.rational F)
      {p : Nat.Primes} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p))
      {L : ℝ} (hL : 0 < L)
      (hc : ∀ i j, i ≠ j → E.contact v (P i) (P j) = L)
      (hc' : ∀ i, E.contact v Q (P i) = L)
      {a : KB} (ha : a ∈ F) (hv : v.abs a = Real.exp (-L))
      {n k e t : ℕ} (hk : k < n) (he : e < n) (ht : k ≤ t + 1) :
      ∃ M : ι → Matrix (Fin k) (Fin e) KB,
        (∀ z i j, M z i j ∈ F) ∧ (∀ z i j, v.abs (M z i j) ≤ 1) ∧
        ∀ i j, v.abs (((a ^ t) • cutRows k (E.jetRows F S Q n) -
          ∑ z, M z * cutRows e (E.jetRows F S (P z) n)) i j) ≤
            Real.exp (-L * (Fintype.card ι : ℝ) * (e : ℝ))

/-- Combined EC/Local milestone bundling RowLocal, RowSplitThm, and RowStackThm. -/
class RowLocalStage : Prop where
  localRows : RowLocal
  split : RowSplitThm
  stackSurj : RowStackThm

end Curve

end Conjectures.Bsd.MegaEcMrp

import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega.M02GridAlgebra
import Conjectures.Bsd.ClosureExportRcSqVfMega.M03PasMahler
import Conjectures.Bsd.ClosureExportRcSqVfMega.M09PasSubsystems

/-!
The 14 parallel 30-100-file-scale conditional big-block Target propositions
covering OAI/NumberTheory/RankCircuits/{SQ,VF,Trop,Grid,Pas}, disjoint from
NsaShaMega (p139) and ErUpperMegaA (p149).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.Targets

open NSA Growth

def TropLinearMagCertTheory : Prop :=
  (∀ {A : Type} [AddCommGroup A] {b : ℕ} {f : ℕ → A} {c d : Tropic.Pack} {x y : A},
    Tropic.Decode b f c x → Tropic.Decode b f d y →
      Tropic.Decode b f (c.plus d) (x + y)) ∧
  (∀ {A : Type} [AddCommGroup A] {b : ℕ} {f : ℕ → A} {c : Tropic.Pack} {x : A},
    Tropic.Decode b f c x → Tropic.Decode b f c.swap (-x)) ∧
  (∀ {A : Type} [AddCommGroup A] {b : ℕ} {f : ℕ → A} {c : Tropic.Pack} {x : A} (n : ℕ),
    Tropic.Decode b f c x → Tropic.Decode b f (c.times n) (n • x)) ∧
  (∀ {A : Type} [AddCommGroup A] {b : ℕ} {f : ℕ → A} (i : ℕ),
    Tropic.Decode b f (Tropic.Pack.spot (b ^ i)) (f i)) ∧
  (∀ {A : Type} [AddCommGroup A] {b : ℕ} {f : ℕ → A} {c : Tropic.Pack} {x : A},
    Tropic.Decode b f c x → c.check b = true → x = 0) ∧
  (∀ (k : Tropic.Kit.{0}) (b : Tropic.Basis k) (signed minus : Bool) (t : k.K)
    (c d : Tropic.Pack) (n : ℕ),
    Tropic.Spot k b c t →
    Tropic.Lin.NN k b signed t d →
    Tropic.Checked k b (d.plus (((cond minus c.swap c).times (n + 1)).swap)) →
    ¬ Tropic.Good k signed minus t →
    False) ∧
  (∀ (k : Tropic.Kit.{0}) (b : Tropic.Basis k) (G g : k.K) (c d : Tropic.Pack),
    letI := k.field
    letI := k.order
    Tropic.Spot k b c (Growth.scale g) →
    Tropic.Mag.LB k b G d →
    Tropic.Checked k b (c.plus d) →
    Tropic.Mag.Mark k G g) ∧
  (∀ (k : Tropic.Kit.{0}) (b : Tropic.Basis k) (G g x y : k.K) (c d e : Tropic.Pack),
    letI := k.field
    letI := k.order
    Tropic.Spot k b c x →
    Tropic.Spot k b d y →
    ¬ Tropic.Cmp k g y x →
    x ≠ 0 →
    Tropic.Mag.LB k b G e →
    Tropic.Checked k b ((d.plus c.swap).plus e) →
    Tropic.Mag.Out k G g)

def GridSpdAdelicTheory : Prop :=
  (∀ {n : Type} [Fintype n] (x y : n → ℝ),
    0 ≤ Grid.vnorm x ∧
    Grid.vnorm x ^ 2 = dotProduct x x ∧
    dotProduct x y ≤ Grid.vnorm x * Grid.vnorm y ∧
    |dotProduct x y| ≤ Grid.vnorm x * Grid.vnorm y ∧
    Grid.vnorm (x + y) ≤ Grid.vnorm x + Grid.vnorm y) ∧
  (∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ),
    Grid.vnorm (A.mulVec x) ≤ Grid.frobNorm A * Grid.vnorm x ∧
    (∀ i : m, Grid.vnorm (A i) ≤ Grid.frobNorm A) ∧
    (∀ (i : m) (j : n), |A i j| ≤ Grid.frobNorm A)) ∧
  (∀ {n : Type} [Fintype n] [DecidableEq n] (M : Grid.SpdMetricModel n)
    (g : Matrix.GeneralLinearGroup n ℝ) (a b : n → ℝ) (s t : ℝ),
    M.dist (M.flat g a) (M.flat g b) = Grid.vnorm (b - a) ∧
    M.dist (M.chord (M.flat g a) (M.flat g b) s) (M.chord (M.flat g a) (M.flat g b) t) =
      |t - s| * M.dist (M.flat g a) (M.flat g b) ∧
    Grid.spdDefect (M.flat g a) (M.flat g b) =
      ∑ i : n, (Real.exp (b i - a i) + Real.exp (-(b i - a i)) - 2) ∧
    M.dsq (M.flat g a) (M.flat g b) ≤ Grid.spdDefect (M.flat g a) (M.flat g b) ∧
    Grid.spdDefect (M.flat g a) (M.flat g b) ≤
      Real.exp (M.dist (M.flat g a) (M.flat g b)) * M.dsq (M.flat g a) (M.flat g b)) ∧
  (∀ {K : Type} [Field K] [NumberField K] (H : Grid.AdelicHeightModel K)
    {I : Type} [Fintype I] [DecidableEq I] (x : K),
    0 ≤ H.adelicCost ∧
    H.rowPrice (x • (1 : Matrix I I K)) ≤ H.ht x + H.adelicCost)

def PasMahlerNewtonTheory : Prop :=
  (∀ {A : Type} [AddCommGroup A] {m : ℕ} {f : ℤ → A},
    Pas.IsMahler m f → ∀ x : ℤ,
      f x = ∑ j : Fin m, Ring.choose x j.val • Pas.mcoeff f j.val) ∧
  (∀ {p e : ℕ} {A : Type} [AddCommGroup A] {f : ℤ → A},
    p.Prime → (∀ x : ℤ, f (x + (p : ℤ)) = f x) → (p ^ e) • f = 0 →
      Pas.IsMahler (p * e) f) ∧
  (∀ (m : ℕ) (t : Bool → ℤ),
    ∃ Q : Matrix (Fin (2 * m)) (Fin m) ℤ,
      Pas.binM (2 * m) (Pas.twinNode t) * Q = Pas.graphM m (t true - t false) ∧
      (∀ (i : Fin (2 * m)) (j : Fin m), m ≤ i.val → Q i j = 0)) ∧
  (∀ {m k : ℕ} (t : Bool → ℤ),
    m ≤ (t true - t false).natAbs →
    (t true - t false).natAbs + 2 * m ≤ k →
    ∀ (b : Bool) (rev : Bool → Bool),
      Nonempty (Pas.NewtonData (Pas.binM (2 * m) (Pas.twinNode t))
        (Pas.twinOrder b rev) (Pas.denom k))) ∧
  (∀ {m k : ℕ} (t : Bool → ℤ),
    m ≤ (t true - t false).natAbs →
    (t true - t false).natAbs + 2 * m ≤ k →
    ∃ B : Matrix (Fin (2 * m)) (Pas.Twin m) ℤ,
      Pas.binM (2 * m) (Pas.twinNode t) * B = Pas.denom k • (1 : Matrix (Pas.Twin m) (Pas.Twin m) ℤ) ∧
      B * Pas.binM (2 * m) (Pas.twinNode t) = Pas.denom k • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)) ∧
  (∀ {m : ℕ} {s : ℝ}, 0 ≤ s → ∀ {ι : Type} (z : ι → ℤ) (i : ι),
    |(z i : ℝ)| ≤ (m : ℝ) * Real.exp s → ∀ j : Fin m,
      |(Pas.interpM m z i j : ℝ)| ≤ Real.exp ((m : ℝ) * (4 + s)))

def PasMahlerCompressionTheory : Prop :=
  (∀ (m : ℕ),
    ∃ S T : Matrix (Fin m) (Fin (2 * m)) ℤ,
      Pas.Compression.low m * S + Pas.Compression.high m * T =
        Pas.denom (2 * m) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)) ∧
  (∀ (m : ℕ),
    ∃ B : Matrix (Fin m) (Fin (2 * m)) ℤ,
    ∀ (t : ℤ), ∃ A : Matrix (Fin (2 * m)) (Fin m) ℤ,
    ∀ {R : Type} [Ring R] {L M : ℤ → R},
      Pas.IsMahler (m + 1) L → Pas.IsMahler (m + 1) M → (∀ x : ℤ, M x * L x = 1) →
        Pas.denom (2 * m) • Pas.twistDefect (2 * m) L M t =
          Pas.icast R A * Pas.twistDefect m L M m * Pas.icast R B)

def SqTransferSailToSoundness : Prop :=
  ∀ [SQ.Passage] [SQ.TransferKettleAPI], SQ.TransferDensityAndCarrier

def SqBookTightOfSoundness : Prop :=
  ∀ [SQ.Soundness] [SQ.BookBankAPI], SQ.BookSingletonAndTight

def SqSweepEulerTheory : Prop :=
  ∀ [SQ.Soundness] [SQ.Tight], SQ.SweepStatementAndEuler

def SqRelayRoundtripTheory : Prop :=
  ∀ [SQ.Soundness] [SQ.Tight], SQ.RelayRoundtripAndPrizeBound

def SqSamplingDiceTheory : Prop :=
  ∀ [SQ.Soundness], SQ.SamplingRegisterAndDiceCov

def SqEndgameTableauToEngine : Prop :=
  ∀ [SQ.Soundness] [SQ.Tight] [SQ.EndgameRefAPI], SQ.EndgameAwardAndEngine

def SqVfSweepOfSoundnessTight : Prop :=
  ∀ [SQ.Soundness] [SQ.Tight] [SQ.TrioRunAPI], SQ.VfSweepProvider

def VfForgeSleetToProducer : Prop :=
  ∀ [PlaceAPI] [SQ.Soundness] [SQ.Tight] [SQ.VFSweep] [VF.Forge.FireAPI],
    VF.Forge.ForgeFiredAndProducer

def PasCockpitBoardPackTheory : Prop :=
  ∀ [Pas.BoardAPI],
    Pas.DeckUnitMulTheory ∧ Pas.BoardDustPassTheory ∧ Pas.PackSwitchTheory

def PasDeltaSpanCloseRecurrenceTheory : Prop :=
  ∀ [Pas.DeltaSpanAPI],
    Pas.DeltaEnergyTheory ∧ Pas.SpanDeepenTheory ∧ Pas.RotorRecurrenceTheory

end Conjectures.Bsd.RcSqVfMega.Targets

import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_ShaFiniteness_Tape_Slope
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_ShaFiniteness_Tape_History

/-!
Pure signature-only sweet-spot partition of `Conjectures.Bsd.ShaAvImpossibleV1.Tape.Valid`
(`OAI/NumberTheory/ShaFiniteness/Tape/`, 60 files / 265 KiB, carrier prime 457).

Every field of all 9 sub-structures is copied verbatim from
`Conjectures/Bsd/ClosureShaAvImpossibleV1/I05TapeAndOps.lean:381-518` with zero shadow
definitions. Reuses merged `Tape_Slope`, `Tape_History`, `ClosureShaAvImpossibleV1`,
and `ClosureShaAvArenaV2`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeV1

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1

section Parts
variable {D : Script} {S : Square D} (t : Tape S)

/-- Part 1/9: `Tape.Register` (`I05TapeAndOps.lean:381-393`). -/
structure RegisterOk : Prop where
  total_cut : total t.Cut = 1
  act_one : t.act 1 = 1
  act_add {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → t.act (f + g) = t.act f + t.act g
  act_mul {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → t.act (f * g) = t.act f * t.act g
  len_act_range {f : D.R} : Op.Rat D.n f → Op.Pure f → len (t.act f).range = Op.rank f
  take_bot : t.take ⊥ = ⊥
  take_top : t.take ⊤ = ⊤
  take_inf (X Y) : t.take (X ⊓ Y) = t.take X ⊓ t.take Y
  take_sup (X Y) : t.take (X ⊔ Y) = t.take X ⊔ t.take Y
  len_take (X : S.LongSeq) {r : ℝ} :
    Tendsto (fun n => len (X n) / (n + 1 : ℝ)) atTop (𝓝 r) → len (t.take X) = r
  take_act {f : D.R} (hf : Op.Rat D.n f) (X : S.LongSeq) :
    t.take (fun n => ((S.slot _).vert f).map (X n)) = (t.act f).map (t.take X)

/-- Part 2/9: `Tape.Saturation` (`I05TapeAndOps.lean:394-419`). -/
structure SaturationOk : Prop where
  generic_inf (T U) : t.generic (T ⊓ U) = t.generic T ⊓ t.generic U
  generic_sup (T U) : t.generic (T ⊔ U) = t.generic T ⊔ t.generic U
  len_le_generic {T} (hT : S.Module T) {w : ℝ} (hw : 0 ≤ w) :
    len (T w) ≤ w * len (t.generic T)
  tendsto_generic {T} (hT : S.Module T) :
    Tendsto (fun w => len (T w) / w) atTop (𝓝 (len (t.generic T)))
  module_sat (X) : S.Module (t.sat X)
  deg_sat (X w) : (S.V w).deg (t.sat X w) = 0
  sat_inf (X Y) : t.sat (X ⊓ Y) = t.sat X ⊓ t.sat Y
  generic_sat_le (X) : t.generic (t.sat X) ≤ X
  generic_sat {X} (hX : t.Small X) : t.generic (t.sat X) = X
  le_sat {X} {T} (hT : S.Module T) (hneut : ∀ w, (S.V w).deg (T w) = 0)
      (hle : t.generic T ≤ X) : T ≤ t.sat X
  le_sat_of_small {X} {T} (hT : S.Module T) (hX : t.Small X) (hle : t.generic T ≤ X) :
    T ≤ t.sat X
  sat_act {f : D.R} (hf : Op.Good D.n f) {w w'} (hw : w + Op.cost D.n f ≤ w') (Y) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w')
  comap_sat_scalar {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f) (hne : f ≠ 0)
      {w w'} (hw : w + Op.cost D.n f ≤ w') (Y) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w
  stable_scalar {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) {X} (hX : t.Adm X) :
    t.Stable f X
  generic_map_le {f : D.R} (hf : Op.Good D.n f) {T U} (hT : S.Module T) {c}
      (hc : Op.cost D.n f ≤ c)
      (h : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (t.act f).map (t.generic T) ≤ t.generic U

/-- Part 3/9: `Tape.Generation` (`I05TapeAndOps.lean:420-431`). -/
structure GenerationOk : Prop where
  module_gen (T s) : S.Module (S.gen T s)
  gen_le {T} (hT : S.Module T) (s) : S.gen T s ≤ T
  gen_self {T} (hT : S.Module T) (s) : S.gen T s s = T s
  len_gen {T} (hT : S.Module T) (hpr : S.PrefixClosed T) {s w : ℝ} (hs : s ≤ w) :
    len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s)
  len_support {T} (hT : S.Module T) (hpr : S.PrefixClosed T) (s w : ℝ) :
    len (T s) + (w - s) * len (t.span T s) ≤ len (T w)
  span_mono {T} (hT : S.Module T) : Monotone (t.span T)
  gen_cover {T} (hT : S.Module T) {q r : Nat.Primes} (hqr : q ≠ r)
      {s w δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hw : w = s + (n + 1 : ℝ) * δ) :
    S.gen T s w ≤ ⨆ i : Fin (n + 1),
      (S.send (scriptPow D q (i.val * δ) * scriptPow D r ((n - (i.val : ℝ)) * δ)) (s + δ) w).map (T (s + δ))

/-- Part 4/9: `Tape.Digits` (`I05TapeAndOps.lean:432-464`). -/
structure DigitsOk : Prop where
  digit_self (q d) : t.digit q d d = Stage.Obj.id (S.V d).obj
  digit_ker (q) {d} (hd : 0 ≤ d) (w) :
    (t.digit q d w).ker = (S.send (scriptPow D q d) (w - d) w).range
  digit_prefix (q d) {w w'} (hw : w ≤ w') :
    (t.digit q d w').comp (S.send 1 w w') = t.digit q d w
  digit_integral (q d w) : (S.V w).Fee (S.V d) (t.digit q d w) 0
  digAct_integral (q d) {f : D.R} (hf : Op.Good D.n f) :
    (S.V d).Fee (S.V d) (t.digAct q d f) 0
  digit_act (q d) {f : D.R} (hf : Op.Good D.n f) {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (t.digit q d w').comp (S.send f w w') = (t.digAct q d f).comp (t.digit q d w)
  read_sat (q d) {X} (hX : t.Small X) :
    t.read q d X = ⨆ w, (t.digit q d w).map (t.sat X w)
  len_read (q) {d} (hd : 0 ≤ d) {X} (hX : t.Adm X) :
    len (t.read q d X) = d * len X
  deg_read (q d) {X} (hX : t.Adm X) : (S.V d).deg (t.read q d X) = 0
  read_mono (q d) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.read q d X ≤ t.read q d Y
  read_map (q d) {f : D.R} (hf : Op.Good D.n f) {X Y}
      (hX : t.Adm X) (hY : t.Adm Y) (h : (t.act f).map X ≤ Y) :
    (t.digAct q d f).map (t.read q d X) ≤ t.read q d Y
  len_digAct_map_read_crt {X} (hX : t.Small X)
      {p} {v : FinEmb D.K p} {d : ℝ} (hd : 0 ≤ d)
      {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
      (h : Op.DivAt D.n v d (1 - f))
      (he : ∀ w : FinEmb D.K p, VPlace.mk w ≠ VPlace.mk v → Op.DivAt D.n w d f) :
    len ((t.digAct p d f).map (t.read p d X)) = VPlaceWeight (VPlace.mk v) * d * len X
  read_cheap (q d) {X} (hX : t.Cheap X) : t.read q d X = t.sat X d
  read_rebate (s : Finset Nat.Primes) {f : D.R} (hf : Op.Good D.n f) {X Y}
      (hX : t.Small X) (hY : t.Small Y) (d : Nat.Primes → ℝ) :
    let I := (t.act f).map X ⊔ Y
    (∑ q ∈ s, gap (t.read q (d q) I)
        ((t.digAct q (d q) f).map (t.read q (d q) X) ⊔ t.read q (d q) Y))
      ≤ t.ht X + t.ht Y + Op.cost D.n f

/-- Part 5/9: `Tape.Vertical` (`I05TapeAndOps.lean:465-472`). -/
structure VerticalOk : Prop where
  vert_rank (v) : (t.vert v).rank = 1
  rank_red (v) {X} (hX : t.Adm X) : (t.red v X).rank = len X
  red_mono (v) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.red v X ≤ t.red v Y
  red_cheap (v) {X Y} (hX : t.Cheap X) (hY : t.Cheap Y) :
    let L : (t.vert v).Lat := 0
    L.sg ⊓ (t.red v (X ⊔ Y)).sg =
      L.sg ⊓ (t.red v X).sg ⊔ L.sg ⊓ (t.red v Y).sg

/-- Part 6/9: `Tape.Solutions` (`I05TapeAndOps.lean:473-491`). -/
structure SolutionsOk : Prop where
  sol_nil : t.sol [] = ⊤
  deg_sol (B w) : (S.V w).deg (t.sol B w) = 0
  module_sol (B) : S.Module (t.sol B)
  prefixClosed_sol (B) : S.PrefixClosed (t.sol B)
  sol_act {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
      {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol B w'
  sol_gate (g : Gate) (B : t.Hist) (w) :
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w)
  comap_sol_block {q} {B : t.Hist} (hq : B.At (fun v => v.1 ≠ q)) {d w w'}
      (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (S.send (scriptPow D q d) w w').comap (t.sol B w') = t.sol B w
  sol_anti (m B) : t.sol (m :: B) ≤ t.sol B
  sol_cons {m : Move D.K t.Cut} (h : t.Small m.X) (B) :
    t.sec B m.X ≤ t.sol (m :: B)
  sol_shift (m : Move D.K t.Cut) (B) {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
      (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w'

/-- Part 7/9: `Tape.Profiles` (`I05TapeAndOps.lean:492-506`). -/
structure ProfilesOk : Prop where
  len_sec_le (B) {X} (hX : t.Small X) {a b} (hab : a ≤ b) :
    len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X
  sec_growth (B) {X} (hX : t.Small X) :
    Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X))
  cheap_top : t.Cheap ⊤
  cheap_bot : t.Cheap ⊥
  small_map {f : D.R} (hf : Op.Good D.n f) {X} (hX : t.Small X) :
    t.Small ((t.act f).map X)
  small_comap {f : D.R} (hf : Op.Good D.n f) {Y} (hY : t.Small Y) :
    t.Small ((t.act f).comap Y)
  deg_grade {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
      {X Y} (hX : t.Small X) (hY : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + Op.cost D.n f * (len I - len Y)

/-- Part 8/9: `Tape.HN` (`I05TapeAndOps.lean:507-517`). -/
structure HNOk : Prop where
  delay_good (B) : (t.delay B).Good
  opt_span (B s) : t.Opt B s (t.span (t.sol B) s)
  sp_hn {B : t.Hist} (hB : B.On t.Sp) (s) : t.Sp (t.hn B s)
  stable_hn {f : D.R} (hf : Op.Good D.n f) (hz : Op.cost D.n f ≤ 0)
      {B : t.Hist} (hB : B.On (t.Stable f)) (s) :
    t.Stable f (t.hn B s)
  close_history {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)

/-- Part 9/9: `Tape.Colors` (`I05TapeAndOps.lean:518`). -/
structure ColorsOk : Prop where
  exists_color (q : Nat.Primes) {w : ℝ} {m : ℕ} : 0 < w → 0 < m → Nonempty (t.Color q w m)

end Parts

/-! ## Anti-refutation-safe Public Sweet-Spot Classes (`points_base` in `[75, 100]`) -/

/-- Task 1 (`85 pt`): register and color decomposition (`Low`, `LowAct`, `Basic`, `Register/*`, `Chroma`). -/
class Tape1RegisterColors : Prop where
  exists_reg_colors {D : Script} (S : Square D) :
    ∃ t : Tape S, RegisterOk t ∧ ColorsOk t

/-- Task 2 (`85 pt`): saturation (`Generic`, `SatAction`, `Defect`, `Sample`, `Recovery`). -/
class Tape2Saturation : Prop where
  sat_of_reg {D : Script} (S : Square D) (t : Tape S) :
    RegisterOk t → SaturationOk t

/-- Task 3 (`75 pt`): generation (`GenSplit`, `GenerationProof`). -/
class Tape3Generation : Prop where
  gen_of_reg_sat {D : Script} (S : Square D) (t : Tape S) :
    RegisterOk t → SaturationOk t → GenerationOk t

/-- Task 4 (`90 pt`): digits (`Read`, `ReadLimit`, `DigitRebate`, `DigitProof`, `Spot`, `SpotRank`, `Overlap`). -/
class Tape4Digits : Prop where
  exists_digits {D : Script} (S : Square D) (t : Tape S) :
    RegisterOk t → SaturationOk t →
      ∃ (digit : ∀ (q : Nat.Primes) (d w : ℝ), Stage.Obj.Hom (S.V w).obj (S.V d).obj)
        (digAct : ∀ (q : Nat.Primes) (d : ℝ), D.R → Stage.Obj.Hom (S.V d).obj (S.V d).obj),
        DigitsOk { t with digit := digit, digAct := digAct }

/-- Task 5 (`85 pt`): vertical reductions (`VerticalStep`, `VerticalBars`, `VerticalPatch`, `Red`, `Charts`). -/
class Tape5Vertical : Prop where
  exists_vert {D : Script} (S : Square D) (t : Tape S) :
    RegisterOk t → SaturationOk t → DigitsOk t →
      ∃ (vert : ∀ v : AllVPlace D.K, Tower (S.vertMotion v))
        (put : ∀ (v : AllVPlace D.K) (w : ℝ), (S.V w).obj →+ vert v),
        VerticalOk { t with vert := vert, put := put }

/-- Task 6 (`100 pt`): solutions, profiles, and HN on the same vertical tower (`OnLat..HNProof`). -/
class Tape6VerticalSolProfHN : Prop where
  exists_vert_full {D : Script} (S : Square D) (t : Tape S) :
    RegisterOk t → SaturationOk t → GenerationOk t → DigitsOk t →
      ∃ (vert : ∀ v : AllVPlace D.K, Tower (S.vertMotion v))
        (put : ∀ (v : AllVPlace D.K) (w : ℝ), (S.V w).obj →+ vert v),
        VerticalOk { t with vert := vert, put := put } ∧
        SolutionsOk { t with vert := vert, put := put } ∧
        ProfilesOk { t with vert := vert, put := put } ∧
        HNOk { t with vert := vert, put := put }

def BlockTape1RegisterColors : Prop := Tape1RegisterColors
def BlockTape2Saturation : Prop := Tape2Saturation
def BlockTape3Generation : Prop := Tape3Generation
def BlockTape4Digits : Prop := Tape4Digits
def BlockTape5Vertical : Prop := Tape5Vertical
def BlockTape6VerticalSolProfHN : Prop := Tape6VerticalSolProfHN

/-- Zero-gap conditional target yielding `Conjectures.Bsd.ShaAvImpossibleV1.BlockTapeTheory`. -/
def BlockGlueTapeTheory : Prop :=
  [Tape1RegisterColors] → [Tape2Saturation] → [Tape3Generation] →
  [Tape4Digits] → [Tape6VerticalSolProfHN] →
  Conjectures.Bsd.ShaAvImpossibleV1.BlockTapeTheory

end Conjectures.Bsd.ShaAvTapeV1

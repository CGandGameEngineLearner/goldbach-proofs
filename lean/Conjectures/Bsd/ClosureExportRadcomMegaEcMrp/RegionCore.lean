import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.HMatCore

/-!
Faithful plain-term signature export for RADCOM Region subtree
(Region/{Defs,Theory,CapacityProof,FramesProof,InverseProof,Proof,RayProof,SplitProof,Tangent}.lean;
9 source files, 2,284 lines).
Zero forbidden tokens; uses Classical.choose instead of black-box declarations.
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp.HMat

open Filter Topology

variable {ι κ : Type}

/-- Setup hypothesis on a region `I` and tangent cost `C`. -/
structure IsCost (I C : HMat ι) : Prop where
  ref_nonneg : 0 ≤ I
  nonneg : 0 ≤ C
  rowLE : C.mat.RowLE I.mat

/-- Strictly positive width relative to region `I`. -/
def Strict (I W : HMat ι) : Prop := ∃ ε : ℝ, 0 < ε ∧ ε • I ≤ W

/-- Strictly positive tangent width relative to `(I, C)`. -/
def TStrict (I C W : HMat ι) : Prop := ∃ s : ℝ, I.Strict (W + s • C)

/-- Width inequality on the tangent space of `C`. -/
def TLe (C W Z : HMat ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, C.mat * x = 0 → W.quad x ≤ Z.quad x

/-- Width equality on the tangent space of `C`. -/
def TEq (C W Z : HMat ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, C.mat * x = 0 → W.quad x = Z.quad x

/-- Frame of test columns for region `I`. -/
structure IsFrame (I : HMat ι) (X : QMat ι κ) : Prop where
  card : Nat.card κ = I.mat.rank
  posDef : (I.pull X).PosDef

/-- Frame of tangent test columns for `(I, C)`. -/
structure IsTFrame (I C : HMat ι) (Y : QMat ι κ) : Prop where
  card : Nat.card κ = I.mat.rank - C.mat.rank
  posDef : (I.pull Y).PosDef
  tangent : C.mat * Y = 0

/-- Arbitrary reference frame with supported columns (plain classical choice). -/
def refFrame (I : HMat ι) : QMat ι (Fin I.mat.rank) := by
  classical
  exact if h : ∃ X : QMat ι (Fin I.mat.rank), I.IsFrame X ∧ X.ColLE I.mat
    then Classical.choose h else 0

/-- Truncated determinant in region `I`, relative to reference. -/
def relDelta (I W : HMat ι) : ℝ :=
  (W.pull I.refFrame).detP / (I.pull I.refFrame).detP

/-- Capacity of width `W` on region `I` with cost `C`. -/
def capacity (I C W : HMat ι) : ℝ :=
  limUnder atTop (fun t : ℝ => I.relDelta (W + t • C) / t ^ C.mat.rank)

/-- Projector onto the tangent space within the support of `I`. -/
def tproj (I C : HMat ι) : QMat ι ι :=
  I.mat.rowProj - C.mat.rowProj

/-- Compression of `W` to the tangent space within the support of `I`. -/
def tcompress (I C W : HMat ι) : HMat ι := W.pull (I.tproj C)

/-- Tangent inverse of `W` on `(I, C)`. -/
def tinv (I C W : HMat ι) : HMat ι :=
  (I.tcompress C W).mat.pinv.herm

/-- Full faithful capacity calculus (mirrors OAI Region/Theory.lean class RegionTheory). -/
class RegionTheory : Prop where
  exists_frame {α : Type} {I : HMat α} (hi : 0 ≤ I) {β : Type} [Finite β]
      (card : Nat.card β = I.mat.rank) :
      ∃ X : QMat α β, I.IsFrame X ∧ X.ColLE I.mat
  exists_frame_in {α : Type} {I : HMat α} (hi : 0 ≤ I) {K : QField} (hiK : I.EntriesIn K)
      {β : Type} [Finite β] (card : Nat.card β = I.mat.rank) :
      ∃ X : QMat α β, I.IsFrame X ∧ X.ColLE I.mat ∧ X.EntriesIn K
  exists_tframe {α : Type} {I C : HMat α} (h : I.IsCost C)
      {β : Type} [Finite β] (card : Nat.card β = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat α β, I.IsTFrame C Y ∧ Y.ColLE I.mat
  exists_tframe_in {α : Type} {I C : HMat α} (h : I.IsCost C)
      {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K)
      {β : Type} [Finite β] (card : Nat.card β = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat α β, I.IsTFrame C Y ∧ Y.ColLE I.mat ∧ Y.EntriesIn K
  isTFrame_zero {α : Type} {I : HMat α} {β : Type} {Y : QMat α β} :
      I.IsTFrame 0 Y ↔ I.IsFrame Y
  hcat_frame {α : Type} {I C : HMat α} (h : I.IsCost C)
      {β γ : Type} [Finite β] [Finite γ]
      {X : QMat α β} {Y : QMat α γ}
      (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
      I.IsFrame (X.hcat Y)
  exists_separator_in {α : Type} {I J : HMat α} (hi : 0 ≤ I) (hj : 0 ≤ J)
      (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {K : QField} (hiK : I.EntriesIn K) (hjK : J.EntriesIn K) :
      ∃ M : QMat α α, I.mat * M = I.mat ∧ J.mat * M = 0 ∧
        M.ColLE (I + J).mat ∧ M.EntriesIn K
  exists_separated_tframe {α : Type} {I J C : HMat α} (h : I.IsCost C)
      (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {β : Type} [Finite β] (card : Nat.card β = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat α β, I.IsTFrame C Y ∧ J.mat * Y = 0 ∧ Y.ColLE (I + J).mat
  exists_separated_tframe_in {α : Type} {I J C : HMat α} (h : I.IsCost C)
      (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K) (hjK : J.EntriesIn K)
      {β : Type} [Finite β] (card : Nat.card β = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat α β, I.IsTFrame C Y ∧ J.mat * Y = 0 ∧ Y.ColLE (I + J).mat ∧
        Y.EntriesIn K
  sum_tframe {α : Type} {I J C D : HMat α} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {β γ : Type} [Finite β] [Finite γ]
      {X : QMat α β} {Y : QMat α γ}
      (hx : I.IsTFrame C X) (hy : J.IsTFrame D Y)
      (hx' : J.mat * X = 0) (hy' : I.mat * Y = 0) :
      (I + J).IsTFrame (C + D) (X.hcat Y)
  tframe_span {α : Type} {I C : HMat α} (h : I.IsCost C)
      {β γ : Type} [Finite β] {Y : QMat α β} (hy : I.IsTFrame C Y)
      {X : QMat α γ} (hx : C.mat * X = 0) :
      ∃ U : QMat β γ, I.mat * X = I.mat * Y * U
  tle_iff {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      {β : Type} [Finite β] {Y : QMat α β} (hy : I.IsTFrame C Y) :
      C.TLe W Z ↔ W.pull Y ≤ Z.pull Y
  teq_iff {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      {β : Type} [Finite β] {Y : QMat α β} (hy : I.IsTFrame C Y) :
      C.TEq W Z ↔ W.pull Y = Z.pull Y
  strict_iff_quad {α : Type} {I W : HMat α} (hi : 0 ≤ I)
      (hw : W.mat.RowLE I.mat) :
      I.Strict W ↔ ∀ x, 0 < I.quad x → 0 < W.quad x
  strict_iff_posDef {α : Type} {I W : HMat α} (hi : 0 ≤ I)
      (hw : W.mat.RowLE I.mat)
      {β : Type} [Finite β] {X : QMat α β} (hx : I.IsFrame X) :
      I.Strict W ↔ (W.pull X).PosDef
  tstrict_iff_quad {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) :
      I.TStrict C W ↔
        ∀ x : QCol α, C.mat * x = 0 → 0 < I.quad x → 0 < W.quad x
  tstrict_iff_posDef {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {β : Type} [Finite β] {Y : QMat α β} (hy : I.IsTFrame C Y) :
      I.TStrict C W ↔ (W.pull Y).PosDef
  tstrict_mono {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hz : Z.mat.RowLE I.mat) (hp : I.TStrict C W) (hle : C.TLe W Z) :
      I.TStrict C Z
  tstrict_mono_cost {α : Type} {I C D W : HMat α} (h : I.IsCost C)
      (k : I.IsCost D) (hle : C.mat.RowLE D.mat) (hp : I.TStrict C W) :
      I.TStrict D W
  eventually_le_padding {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      (hle : C.TLe W Z) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ t : ℝ in atTop, W ≤ Z + ε • I + t • C
  relDelta_nonneg {α : Type} (I : HMat α) (W : HMat α) : 0 ≤ I.relDelta W
  relDelta_self {α : Type} {I : HMat α} (hi : 0 ≤ I) : I.relDelta I = 1
  relDelta_pos {α : Type} {I W : HMat α} (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat) :
      0 < I.relDelta W ↔ I.Strict W
  relDelta_frame {α : Type} {I W : HMat α} (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat)
      {β : Type} [Finite β] {X : QMat α β} (hx : I.IsFrame X) :
      I.relDelta W = (W.pull X).detP / (I.pull X).detP
  relDelta_frame_supported {α : Type} {I : HMat α} (hi : 0 ≤ I) (W : HMat α)
      {β : Type} [Finite β] {X : QMat α β} (hx : I.IsFrame X) (hs : X.ColLE I.mat) :
      I.relDelta W = (W.pull X).detP / (I.pull X).detP
  tendsto_capacity {α : Type} {I C : HMat α} (h : I.IsCost C) (W : HMat α) :
      Tendsto (fun t : ℝ => I.relDelta (W + t • C) / t ^ C.mat.rank)
        atTop (nhds (I.capacity C W))
  capacity_zero_cost {α : Type} (I : HMat α) (W : HMat α) :
      I.capacity 0 W = I.relDelta W
  capacity_frame {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {β γ : Type} [Finite β] [Finite γ] {X : QMat α β} {Y : QMat α γ}
      (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
      I.capacity C W =
        (C.pull X).detP * (W.pull Y).detP / (I.pull (X.hcat Y)).detP
  capacity_tframe {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {β : Type} [Finite β] {Y : QMat α β} (hy : I.IsTFrame C Y) :
      I.capacity C W =
        I.capacity C I * (W.pull Y).detP / (I.pull Y).detP
  capacity_nonneg {α : Type} {I C : HMat α} (h : I.IsCost C) (W : HMat α) : 0 ≤ I.capacity C W
  capacity_pos {α : Type} {I C W : HMat α} (h : I.IsCost C) (hw : W.mat.RowLE I.mat) :
      0 < I.capacity C W ↔ I.TStrict C W
  capacity_self_pos {α : Type} {I C : HMat α} (h : I.IsCost C) : 0 < I.capacity C I
  capacity_tcompress {α : Type} {I C : HMat α} (h : I.IsCost C) (W : HMat α) :
      I.capacity C (I.tcompress C W) = I.capacity C W
  capacity_mono {α : Type} {I C W Z : HMat α} (h : I.IsCost C) (hle : W ≤ Z) :
      I.capacity C W ≤ I.capacity C Z
  capacity_mono_tle {α : Type} {I C W Z : HMat α} (h : I.IsCost C) (hle : C.TLe W Z) :
      I.capacity C W ≤ I.capacity C Z
  capacity_congr {α : Type} {I C W Z : HMat α} (h : I.IsCost C) (he : C.TEq W Z) :
      I.capacity C W = I.capacity C Z
  capacity_smul {α : Type} {I C : HMat α} (h : I.IsCost C) (W : HMat α) {s : ℝ} (hs : 0 ≤ s) :
      I.capacity C (s • W) =
        s ^ (I.mat.rank - C.mat.rank) * I.capacity C W
  capacity_smul_cost {α : Type} {I C : HMat α} (h : I.IsCost C) (W : HMat α) {s : ℝ} (hs : 0 < s) :
      I.capacity (s • C) W = s ^ C.mat.rank * I.capacity C W
  capacity_change_ref {α : Type} {I J C : HMat α} (h : I.IsCost C)
      (hj : 0 ≤ J) (hs : I.mat.rowSpace = J.mat.rowSpace) (W : HMat α) :
      I.capacity C W = I.relDelta J * J.capacity C W
  capacity_change_cost {α : Type} {I C D : HMat α} (h : I.IsCost C)
      (hd : 0 ≤ D) (hs : C.mat.rowSpace = D.mat.rowSpace) (W : HMat α) :
      I.capacity D W = C.relDelta D * I.capacity C W
  capacity_pull {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {β : Type} {X : QMat α β} (hx : (I.pull X).mat.rank = I.mat.rank) :
      (I.pull X).capacity (C.pull X) (W.pull X) = I.capacity C W
  tinv_tframe {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {β : Type} [Finite β] {Y : QMat α β} (hy : I.IsTFrame C Y) (hs : Y.ColLE I.mat) :
      I.tinv C W = (W.pull Y).inv.push Y
  tinv_nonneg {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) : 0 ≤ I.tinv C W
  tinv_mul {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      (I.tinv C W).mat * W.mat * I.tproj C = I.tproj C
  tinv_resolvent {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hq : 0 < I.capacity C Z) :
      (I.tinv C W).mat - (I.tinv C Z).mat =
        (I.tinv C W).mat * (Z.mat - W.mat) * (I.tinv C Z).mat
  tinv_antitone {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hle : C.TLe W Z) :
      I.tinv C Z ≤ I.tinv C W
  continuous_capacity {α : Type} {I C : HMat α} (h : I.IsCost C) :
      ∀ W : HMat α, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ Z : HMat α, (W - Z).frobNorm < δ → |I.capacity C W - I.capacity C Z| < ε
  lipschitz_capacity {α : Type} {I C : HMat α} (h : I.IsCost C)
      {R : ℝ} (hR : 0 < R) :
      ∃ K : NNReal, ∀ W Z : HMat α, W.frobNorm ≤ R → Z.frobNorm ≤ R →
        |I.capacity C W - I.capacity C Z| ≤ (K : ℝ) * (W - Z).frobNorm
  capacity_growth {α : Type} {I C : HMat α} (h : I.IsCost C) :
      ∃ K : ℝ, 0 < K ∧ ∀ (W : HMat α),
        I.capacity C W ≤ K * W.frobNorm ^ (I.mat.rank - C.mat.rank)
  capacity_sum {α : Type} {I J C D W Z : HMat α} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z) = I.capacity C W * J.capacity D Z
  capacity_schur {α : Type} {I J C D W Z : HMat α} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      {B : QMat α α} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm) =
        I.capacity C W * J.capacity D (Z - (I.tinv C W).pull B)
  tinv_sum_orthogonal {α : Type} {I J C D W Z : HMat α} (h : I.IsCost C)
      (k : J.IsCost D) (d : I.mat * J.mat = 0)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      (hp : 0 < I.capacity C W) (hq : 0 < J.capacity D Z) :
      (I + J).tinv (C + D) (W + Z) = I.tinv C W + J.tinv D Z
  capacity_point {α : Type} {I C : HMat α} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank) (W : HMat α) :
      I.capacity C W = I.relDelta C
  tinv_point {α : Type} {I C : HMat α} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank) (W : HMat α) :
      I.tinv C W = 0
  capacity_curve {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank) (hw : W.mat.RowLE I.mat)
      {x : QCol α} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
      I.capacity C W = I.capacity C I * max (W.quad x) 0 / I.quad x
  tinv_curve {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank) (hp : 0 < I.capacity C W)
      {x : QCol α} (hx : C.mat * x = 0) (hi : 0 < I.quad x) (hs : x.ColLE I.mat) :
      I.tinv C W = (W.quad x)⁻¹ • x.cov
  tendsto_capacity_add_cost {α : Type} {I C D : HMat α} (h : I.IsCost C)
      (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace) (W : HMat α) :
      Tendsto (fun t : ℝ => I.capacity C (W + t • D) / t ^ D.mat.rank)
        atTop (nhds (I.capacity (C + D) W))
  capacity_critical {α : Type} {I C D : HMat α} (h : I.IsCost C)
      (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace) :
      I.capacity C D = I.relDelta (C + D)
  capacity_ray_const {α : Type} {I C : HMat α} (h : I.IsCost C)
      (W : HMat α) {v : QRow α} (hv : v.RowLE C.mat) (t : ℝ) :
      I.capacity C (W + t • v.sq) = I.capacity C W
  capacity_slope {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow α} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      I.capacity (C + v.sq) W = I.capacity C W * (I.tinv C W).quad v.adj
  capacity_ray {α : Type} {I C : HMat α} (h : I.IsCost C)
      (W : HMat α) {v : QRow α} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • v.sq) =
        I.capacity (C + v.sq) W * max (a + t) 0
  capacity_ray_cut {α : Type} {I C : HMat α} (h : I.IsCost C)
      (W : HMat α) {v : QRow α} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      I.capacity C (W - s • v.sq) =
        max (I.capacity C W - I.capacity (C + s • v.sq) W) 0
  relDelta_diagId {α : Type} (s : Finset α) (W : HMat α) :
      (diagId s).relDelta W = (W.restr s).detP
  strict_diagId {α : Type} {W : HMat α} {s : Finset α} (hw : W.On s) :
      (diagId s).Strict W ↔ W.PosDefOn s
  relDelta_one {α : Type} [Finite α] (W : HMat α) : relDelta 1 W = W.detP
  strict_one {α : Type} {W : HMat α} [Finite α] : Strict 1 W ↔ W.PosDef

end Conjectures.Bsd.MegaEcMrp.HMat

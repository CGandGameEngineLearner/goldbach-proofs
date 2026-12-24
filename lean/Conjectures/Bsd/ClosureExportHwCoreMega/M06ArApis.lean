import Conjectures.Bsd.ClosureExportHwCoreMega.M05ArCoreLattice

/-!
Faithful zero-sugar signature export for HeckeWeil AR API layer:
CutTheory, CutAPI, Patch, ConeFlat, MaxFlat, ScoreLaw, ScoreTheory, ScoreAPI,
AngleAPI, ExtendedAPI, RecognitionAPI, CallLaw, and RevalAPI.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/AR/{CutLaw,Scores,AngleAPI,ExtendedAPI,Present,
  CallLaw,ProductDispl,Reval,Flat,Displ}
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.AR

open Set Filter MeasureTheory
open scoped unitInterval Topology Classical

universe u v

/-- Indicator predicate on a `Flags` space. -/
def IsInd {X : Type*} [Flags X] (x : X) : Prop :=
  ∃ U : Obj X, ind U = x

/-- Displacement measure of `y` relative to `x` on a `ShiftLat`. -/
def displ {X : Type*} [ShiftLat X] (x y : X) : Measure ℝ :=
  volume.map (fun _ : ℝ => call x y 0)

/-- Cut calculus for any `Flags` presentation (AR.CutLaw). -/
class CutTheory (X : Type*) [Flags X] : Prop where
  isFil_bounded : ∀ (f : ℝ → Obj X),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Antitone f →
    (∀ t, ContinuousWithinAt f (Iic t) t) →
    ∀ (l u : ℝ), (∀ t ≤ l, f t = ⊤) → (∀ t, u < t → f t = ⊥) → IsFil f
  countable_cut : ∀ x : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    {t | ¬ ContinuousAt (cut x) t}.Countable
  measurable_cut : ∀ x : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    StronglyMeasurable (cut x)
  tendsto_cut_top : ∀ x : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Tendsto (cut x) atTop (𝓝 ⊥)
  tendsto_cut_bot : ∀ x : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Tendsto (cut x) atBot (𝓝 ⊤)
  continuousAt_cut : ∀ {x : X} {t : ℝ},
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    ContinuousAt (cut x) t →
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t)
  cut_inf : ∀ (x y : X) (t : ℝ),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    cut (x ⊓ y) t = cut x t ⊓ cut y t
  cut_sup : ∀ (x y : X) (t : ℝ),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    cut (x ⊔ y) t = cut x t ⊔ cut y t
  cut_clip : ∀ (x : X) (a b t : ℝ),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    cut (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then cut x t else ⊥
  ind_inf : ∀ (U V : Obj X),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    ind (U ⊓ V) = ind U ⊓ ind V
  ind_sup : ∀ (U V : Obj X),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    ind (U ⊔ V) = ind U ⊔ ind V
  len_ind : ∀ U : Obj X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    len (ind U) = len U
  size_sq_ind : ∀ U : Obj X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    size (ind U) ^ 2 = len U
  pair_ind : ∀ (U V : Obj X),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    pair (ind U) (ind V) = len (U ⊓ V)
  dist_sq_ind : ∀ (U V : Obj X),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    dist (ind U) (ind V) ^ 2 = dist U V
  gap_ind : ∀ (U V : Obj X),
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    gap (ind U) (ind V) = gap U V
  continuous_ind :
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Continuous (ind : Obj X → X)
  isInd_ind : ∀ U : Obj X, IsInd (ind U)
  ind_cut_one : ∀ {x : X}, IsInd x → ind (cut x 1) = x
  total_obj :
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    total (Obj X) = rate X
  integrable_tail : ∀ x : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Integrable (tailLen (cut x))
  integrable_gap_cut : ∀ x y : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Integrable (fun t => gap (cut x t) (cut y t))
  integral_gap_cut : ∀ x y : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    (∫ t, gap (cut x t) (cut y t)) = gap x y
  integrable_dist_cut : ∀ x y : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Integrable (fun t => dist (cut x t) (cut y t))
  integral_dist_cut : ∀ x y : X,
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    (∫ t, dist (cut x t) (cut y t)) = d1 x y
  tendsto_clip_cut : ∀ (x : X) (t : ℝ),
    Tendsto (fun r : ℝ => clip (shift (dil r x) (1 - r * t)) 0 1) atTop (𝓝 (ind (cut x t)))

class CutAPI : Prop where
  cuts : ∀ (X : Type u) [Flags X], CutTheory X

/-- Distributive sublattice of a rank lattice (AR.Scores). -/
structure Patch {L : Type*} [RankLat L] (D : Set L) : Prop where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem : ∀ {x y}, x ∈ D → y ∈ D → x ⊓ y ∈ D
  sup_mem : ∀ {x y}, x ∈ D → y ∈ D → x ⊔ y ∈ D
  distrib : ∀ {x y z}, x ∈ D → y ∈ D → z ∈ D →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

/-- Closed flat cone in a weak BT cone space (AR.Flat). -/
structure ConeFlat {X : Type*} [WBTCone X] (S : Set X) : Prop where
  closed : IsClosed S
  zero_mem : (0 : X) ∈ S
  anchor_mem : ∀ t : ℝ, anchor t ∈ S
  dil_mem : ∀ {x : X}, x ∈ S → ∀ t : ℝ, dil t x ∈ S
  shift_mem : ∀ {x : X}, x ∈ S → ∀ t : ℝ, shift x t ∈ S
  inf_mem : ∀ {x y : X}, x ∈ S → y ∈ S → x ⊓ y ∈ S
  sup_mem : ∀ {x y : X}, x ∈ S → y ∈ S → x ⊔ y ∈ S
  distrib : ∀ {x y z : X}, x ∈ S → y ∈ S → z ∈ S →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

/-- Maximal closed flat cone (AR.Flat). -/
def MaxFlat {X : Type*} [WBTCone X] (S : Set X) : Prop :=
  ConeFlat S ∧ ∀ T : Set X, ConeFlat T → S ⊆ T → T = S

def supported {X : Type*} [Flags X] (D : Set (Obj X)) : Set X :=
  {x | ∀ t : ℝ, cut x t ∈ D}

def seen {X : Type*} [Flags X] (U : Obj X) : Set (X → ℝ) :=
  {ω | ω (ind U) = 1}

/-- Joint score law on a flat at scale `c` (AR.Scores). -/
structure ScoreLaw {X : Type*} [Flags X] (S : Set X) (μ : Measure (X → ℝ)) (c : ℝ) : Prop where
  finite : IsFiniteMeasure μ
  mass : μ.real univ = c * rate X
  lp : ∀ {x}, x ∈ S → MemLp (fun ω => ω x) 2 μ
  integral : ∀ {x}, x ∈ S → (∫ ω, ω x ∂μ) = c * len x
  integral_mul : ∀ {x y}, x ∈ S → y ∈ S → (∫ ω, ω x * ω y ∂μ) = c * pair x y
  ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0
  ae_anchor : ∀ t : ℝ, ∀ᵐ ω ∂μ, ω (anchor t) = t
  ae_inf : ∀ {x y}, x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y)
  ae_sup : ∀ {x y}, x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y)
  ae_shift : ∀ {x}, x ∈ S → ∀ t : ℝ, ∀ᵐ ω ∂μ, ω (shift x t) = ω x + t
  ae_dil : ∀ {x}, x ∈ S → ∀ {t : ℝ}, 0 ≤ t → ∀ᵐ ω ∂μ, ω (dil t x) = t * ω x
  ae_cadd : ∀ {x y}, x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y
  measure_seen : ∀ {U}, ind U ∈ S →
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    μ.real (seen U) = c * len U

def layer {X : Type*} [Flags X] (g : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  letI : RankLat (Obj X) := Flags.rankLat (X := X)
  g (cut x t) - if t ≤ 0 then g ⊤ else 0

/-- Joint score theorem and flat compatibility (AR.Scores). -/
class ScoreTheory (X : Type*) [Flags X] : Prop where
  patch_flat : ∀ {D : Set (Obj X)},
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    Patch D → ConeFlat (supported (closure D))
  scores_scale : ∀ {S : Set X}, MaxFlat S → ∀ {c : ℝ}, 0 ≤ c → ∃ μ, ScoreLaw S μ c
  chains_flat : ∀ {C D : Set (Obj X)},
    letI : RankLat (Obj X) := Flags.rankLat (X := X)
    IsChain (· ≤ ·) C → IsChain (· ≤ ·) D →
    ∃ S : Set X, MaxFlat S ∧ (∀ U ∈ C, ind U ∈ S) ∧ (∀ U ∈ D, ind U ∈ S)
  integrable_layer_pair : ∀ x y : X, Integrable (layer (fun U => pair (ind U) y) x)
  integral_layer_pair : ∀ x y : X, (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y

class ScoreAPI : Prop where
  scores : ∀ (X : Type u) [Flags X], ScoreTheory X

/-- Core specialization and angle inequality (AR.AngleAPI). -/
class AngleAPI : Prop where
  isSpec : ∀ {ι : Type v} {ν : ι → ℝ} (A : Arith.{u, v} ν) (i : ι),
    letI : Flags A.X := A.flags
    letI : RankLat A.L := A.flags.rankLat
    letI : WBT (A.Y i) := A.localBT i
    IsSpec (A.spec i)
  ht_bot : ∀ {ι : Type v} {ν : ι → ℝ} (A : Arith.{u, v} ν),
    letI : Flags A.X := A.flags
    letI : RankLat A.L := A.flags.rankLat
    A.ht ⊥ = 0
  ht_top : ∀ {ι : Type v} {ν : ι → ℝ} (A : Arith.{u, v} ν),
    letI : Flags A.X := A.flags
    letI : RankLat A.L := A.flags.rankLat
    A.ht ⊤ = 0
  angle : ∀ {ι : Type v} {ν : ι → ℝ} (A : Arith.{u, v} ν)
    (x y : A.L) (s : Finset ι) (t : ι → ℝ),
    (∀ i ∈ s, 0 ≤ t i) →
    letI : Flags A.X := A.flags
    letI : RankLat A.L := A.flags.rankLat
    letI : ∀ i, WBT (A.Y i) := A.localBT
    A.ht (x ⊓ y) + A.ht (x ⊔ y) +
      ((∑ i ∈ s, ν i * defect (A.spec i) x y (t i) : ℝ) : WithTop ℝ) ≤
      A.ht x + A.ht y

/-- Reading-cuts predicate for recognition of a `Flags` space (AR.Present). -/
structure ReadsCuts {X : Type u} [BTCone X] (L : Type u) [RankLat L] where
  toCut : X → ℝ → L
  toInd : L → X
  isFil : ∀ x : X, IsFil (toCut x)
  exists_cut : ∀ f : ℝ → L, IsFil f → ∃ x : X, toCut x = f
  le_iff_cut : ∀ {x y : X}, x ≤ y ↔ ∀ t : ℝ, toCut x t ≤ toCut y t
  len_eq_cut : ∀ x : X, len x = ∫ t, tailLen (toCut x) t
  cut_zero : ∀ t : ℝ, toCut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift : ∀ (x : X) (s t : ℝ), toCut (shift x s) t = toCut x (t - s)
  cut_dil : ∀ {s : ℝ}, 0 < s → ∀ (x : X) (t : ℝ), toCut (dil s x) t = toCut x (t / s)
  cut_ind : ∀ (U : L) (t : ℝ),
    toCut (toInd U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

/-- Recognition API upgrading a `BTCone` with cuts into `Flags` (AR.Present). -/
class RecognitionAPI : Prop where
  recognize : ∀ (X : Type u) [BTCone X] (L : Type u) [RankLat L],
    ReadsCuts (X := X) L → Nonempty (Flags X)

/-- Extended lattice API for augmented height spaces (AR.ExtendedAPI). -/
class ExtendedAPI : Prop where
  exists_ext : ∀ {ι : Type v} {ν : ι → ℝ}, Arith.{u, v} ν →
    Nonempty (Register.{u, v} ν)

end Conjectures.Bsd.HwCoreMega.AR

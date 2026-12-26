import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.PairLimit
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.LimitSpace

/- Centered points of a tight web have a simultaneous isometric
Gaussian realization. The centering is the only restriction on inputs.
The limit is first taken in the metric ultraproduct and then in its
closed tight part. -/

noncomputable section

namespace Conjectures.Bsd.BookModel.Repeat

open SeedC03.HeckeWeil AR G
open SeedC03.Transcendence.Schanuel.CAT
open Filter MeasureTheory
open scoped Topology

variable {F : Frame}

abbrev family (W : Web F) (A : F) (n : ℕ) := W (powReg A n)

instance bound (W : Web F) [Lat W] (A : F) :
    RateBound (hyperfilter ℕ) (family W A) := by
  refine ⟨1, ?_⟩
  exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun _ => (Lat.rate_one _).symm

abbrev Limit (W : Web F) (A : F) := Ultra (hyperfilter ℕ) (family W A)

abbrev Space (W : Web F) [Lat W] (A : F) := Region (tightSet (Limit W A))

variable {W : Web F} [Lat W] [Conic W] {A : F}

def normalized (x : W A) : Limit W A :=
  UL.point (hyperfilter ℕ) (0 : ∀ n, family W A n) (atScale x)

theorem normalized_limit {x : W A} (h : Center x) :
    UL.Lim (atScale x) (normalized x) := by
  apply UL.Near.lim_point
  refine ⟨dist x 0, ?_⟩
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop 0)] with n hn
  exact ((atScale_zero (W := W) A n) ▸ atScale_dist h center_zero hn).le

theorem normalized_zero (W : Web F) [Lat W] [Conic W] (A : F) :
    normalized (0 : W A) = 0 :=
  (normalized_limit center_zero).eq UL.lim_zero (atScale_zero A)

theorem normalized_dist {x y : W A} (hx : Center x) (hy : Center y) :
    dist (normalized x) (normalized y) = dist x y :=
  tendsto_nhds_unique_of_eventuallyEq ((normalized_limit hx).dist (normalized_limit hy))
    tendsto_const_nhds (Nat.hyperfilter_le_atTop
      ((eventually_gt_atTop 0).mono fun _ hn => atScale_dist hx hy hn))

theorem normalized_cadd {x y : W A} (hx : Center x) (hy : Center y) :
    normalized (cadd x y) = cadd (normalized x) (normalized y) :=
  (normalized_limit (hx.cadd hy)).eq
    ((normalized_limit hx).cadd (normalized_limit hy)) (atScale_cadd x y)

variable [AllTight W] [TrivialCenter W]
local instance : StrikeAPI := strikeAPI
local instance : DisplAPI.{1} := displAPI

theorem normalized_call {x y : W A} (hx : Center x) (hy : Center y) (s : ℝ) :
    call (normalized x) (normalized y) s = strike (gauss (dist x y)) s :=
  tendsto_nhds_unique
    ((normalized_limit hx).call (normalized_limit hy) (tendsto_const_nhds (x := s)))
    ((pair_limit hx hy s).mono_left Nat.hyperfilter_le_atTop)

theorem tight {x : W A} (hx : Center x) : Tight (normalized x) := by
  have h : displ 0 (normalized x) = gauss (dist (0 : W A) x) := by
    apply displ_unique (gauss_int _)
    intro s
    rw [← normalized_call center_zero hx, normalized_zero]
  rw [tight_iff_second, h, gauss_second, size, ← normalized_zero W A,
    normalized_dist hx center_zero, dist_comm x]

def realize (x : W A) (h : Center x) : Space W A := ⟨normalized x, tight h⟩

theorem realize_zero (W : Web F) [Lat W] [Conic W] [AllTight W] [TrivialCenter W] (A : F) :
    realize (0 : W A) center_zero = 0 := Region.ext (normalized_zero W A)

theorem realize_dist {x y : W A} (hx : Center x) (hy : Center y) :
    dist (realize x hx) (realize y hy) = dist x y := normalized_dist hx hy

theorem realize_cadd {x y : W A} (hx : Center x) (hy : Center y) :
    realize (cadd x y) (hx.cadd hy) = cadd (realize x hx) (realize y hy) := by
  apply Region.ext
  rw [Region.val_cadd]
  exact normalized_cadd hx hy

theorem realize_displ {x y : W A} (hx : Center x) (hy : Center y) :
    displ (realize x hx) (realize y hy) = gauss (dist x y) :=
  displ_unique (gauss_int _) (normalized_call hx hy)

end Conjectures.Bsd.BookModel.Repeat

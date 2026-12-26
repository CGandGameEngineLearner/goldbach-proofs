import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Directions
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Entropy2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Transverse

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.AR.TraSun -/
noncomputable section FromHWARTraSun

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

section
variable {X Y : Type*} [Cone X] [Cat Y]

def fee (R : X → Y) (d x : X) (t : ℝ) : ℝ :=
  charge R x (R (dil t d)) - t * pair x d

def Lit (R : X → Y) (d x : X) : Prop :=
  ∃ C, ∀ t : ℝ, 0 ≤ t → fee R d x t ≤ C

def corr (R : X → Y) (d x : X) : ℝ :=
  limUnder atTop (fee R d x)

variable {R : X → Y} (hR : IsSolar R) (d : X)

def sunGraph : Set (Tra (rad d) × Tra (hR.dir d)) :=
  closure {p | ∃ x s, Lit R d x ∧
    slide (proj (rad d) x) s = p.1 ∧
    slide (point (hR.dir d) (fun t => flow (hR.dir x) (R (dil t d)) 1)) s = p.2}

def sun (a : Tra (rad d)) : Tra (hR.dir d) := by
  classical
  exact if h : ∃ b, (a, b) ∈ sunGraph hR d then h.choose else 0

end

class LongitudeTheory {X : Type*} [Cat X] (D : Tits X) : Prop where
  longitude_lim {p : ℝ → X} {a : Tra D} (hp : Lim p a) :
    Tendsto (fun t => rayPair D (p t) - t * size (D 1) ^ 2) atTop (𝓝 (longitude a))
  longitude_proj (x : X) : longitude (proj D x) = rayPair D x
  longitude_slide (a : Tra D) (s : ℝ) :
    longitude (slide a s) = longitude a + s * size (D 1) ^ 2
  dist_sq_slide (a b : Tra D) (s : ℝ) :
    dist (slide a s) b ^ 2 =
      dist a b ^ 2 + 2 * s * (longitude a - longitude b) + s ^ 2 * size (D 1) ^ 2
  pair_slide (a b : Tra D) (s : ℝ) :
    pair (slide a s) b = pair a b + s * longitude b

export LongitudeTheory (longitude_lim longitude_proj longitude_slide dist_sq_slide pair_slide)

class SunTheory (X Y : Type*) [Cone X] [Cat Y] : Prop where
  gain_le {R : X → Y} (hR : IsSolar R) (d x : X) (y : Y) {s : ℝ} (hs : 0 ≤ s) :
      s * pair x d ≤ charge R x (flow (hR.dir d) y s) - charge R x y
  fee_nonneg {R : X → Y} (hR : IsSolar R) (d x : X) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fee R d x s
  fee_mono {R : X → Y} (hR : IsSolar R) (d x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      fee R d x s ≤ fee R d x t
  lit_dil {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) (r : ℝ) : Lit R d (dil r x)
  lit_zero {R : X → Y} (hR : IsSolar R) (d : X) : Lit R d 0
  lit_self {R : X → Y} (hR : IsSolar R) (d : X) : Lit R d d
  tendsto_fee {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) :
      Tendsto (fee R d x) atTop (𝓝 (corr R d x))
  corr_nonneg {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) : 0 ≤ corr R d x
  lim_sun {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) {s : ℝ} (hs : 0 ≤ s) :
      Lim (fun t => flow (hR.dir x) (R (dil t d)) s)
        (sun hR d (dil s (proj (rad d) x)))
  tendsto_charge {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x)
      {z : ℝ → Y} {b : Tra (hR.dir d)} (hz : Lim z b) :
      Tendsto (fun t => charge R x (z t) - t * pair x d)
        atTop (𝓝 (charge (sun hR d) (proj (rad d) x) b + corr R d x))
  isSolar_sun {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) : IsSolar (sun hR d)
  lim_sun_dense {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (x : X) {s : ℝ} (hs : 0 ≤ s) :
      Lim (fun t => flow (hR.dir x) (R (dil t d)) s)
        (sun hR d (dil s (proj (rad d) x)))
  sun_slide {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) (s : ℝ) :
      sun hR d (slide a s) = slide (sun hR d a) s
  longitude_sun {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) :
      longitude (sun hR d a) = longitude a
  charge_sun_slide {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) (s : ℝ) (b : Tra (hR.dir d)) :
      charge (sun hR d) (slide a s) b = charge (sun hR d) a b + s * longitude b
  charge_sun_slide_right {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) (b : Tra (hR.dir d)) (s : ℝ) :
      charge (sun hR d) a (slide b s) = charge (sun hR d) a b + s * longitude a

export SunTheory (gain_le fee_nonneg fee_mono lit_dil lit_zero lit_self
  tendsto_fee corr_nonneg lim_sun tendsto_charge isSolar_sun lim_sun_dense
  sun_slide longitude_sun charge_sun_slide charge_sun_slide_right)

end Tra

open Tra

universe v

class TransverseAPI : Prop where
  longitude {X : Type v} [Cat X] (D : Tits X) : LongitudeTheory D
  solar (X Y : Type v) [Cone X] [Cat Y] : SunTheory X Y
  axialSolar_sun {X Y : Type v} [AxialCone X] [Axial Y] {R : X → Y}
      (hR : AxialSolar R) {d : X} (hd : Dense {x | Lit R d x}) :
    AxialSolar (sun hR.toIsSolar d)
  slide_eq_cadd {X : Type v} [Cone X] {D : Tits X} (a : Tra D) (s : ℝ) :
    slide a s = cadd a (slide 0 s)
  tendsto_pair_tra {X : Type v} [Cone X] {d : X} {p : ℝ → X} {a : Tra (rad d)}
      (hp : Lim p a) (x : X) :
    Tendsto (fun t => pair x (p t) - t * pair x d) atTop (𝓝 (pair (proj (rad d) x) a))

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARTraSun

/- HW.AR.TraLongitude -/
noncomputable section FromHWARTraLongitude

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology
namespace Tra

variable {X : Type*}

section
variable [Cat X] {D : Tits X}

lemma longitude_origin : longitude (0 : Tra D) = 0 := pair_zero_left _

private lemma asymptote {x y : ℝ → X} {a b : Tra D} (hx : Lim x a) (hy : Lim y b)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => s * (rayPair D (y t) - rayPair D (x t))) atTop
      (𝓝 ((dist a b ^ 2 + (s * size (D 1)) ^ 2 - dist (slide a s) b ^ 2) / 2)) := by
  have h := ((hx.slide_flow hs).dist (hy.slide_flow hs)).pow 2
  rw [dist_slide] at h
  have k := ((hx.slide_flow hs).dist hy).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (((h.add_const _).sub k).div_const 2)
    (((((hx.dist hy).pow 2).add_const _).sub k).div_const 2) (fun t => ?_) (fun t => ?_)
  · have h := dist_sq_flow_le D (y t) (flow D (x t) s) hs
    rw [rayPair_flow _ _ hs, dist_comm, dist_comm (y t)] at h
    linarith
  · linarith [dist_sq_flow_le D (x t) (y t) hs]

lemma Lim.longitude_limit {p : ℝ → X} {a : Tra D} (hp : Lim p a) :
    Tendsto (fun t => rayPair D (p t) - t * AR.size (D 1) ^ 2) atTop (𝓝 (longitude a)) := by
  have hs : AR.size (Tra.slide (0 : Tra D) 1) = AR.size (D 1) := by
    simpa [dist_origin] using dist_slide_self (0 : Tra D) 1 0
  have h := asymptote lim_zero hp zero_le_one
  rw [dist_origin_left, one_mul, dist_comm] at h
  rw [longitude, pair, hs]
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [rayPair_self _ ht, one_mul]

lemma slide_distance (a b : Tra D) (s : ℝ) :
    dist (slide a s) b ^ 2 =
      dist a b ^ 2 + 2 * s * (longitude a - longitude b) + s ^ 2 * size (D 1) ^ 2 := by
  have aux (x y : Tra D) {s : ℝ} (hs : 0 ≤ s) :
      dist (slide x s) y ^ 2 =
        dist x y ^ 2 + 2 * s * (longitude x - longitude y) + s ^ 2 * size (D 1) ^ 2 := by
    have h := (y.lim_rep.longitude_limit.sub x.lim_rep.longitude_limit).const_mul s
    simp only [sub_sub_sub_cancel_right] at h
    linarith [tendsto_nhds_unique h (asymptote x.lim_rep y.lim_rep hs)]
  rcases le_total 0 s with hs | hs
  · exact aux a b hs
  rw [← dist_slide (slide a s) _ (-s), slide_slide, add_neg_cancel, slide_zero,
    dist_comm, aux b a (neg_nonneg.mpr hs), dist_comm]
  ring

lemma slide_size (a : Tra D) (s : ℝ) :
    size (slide a s) ^ 2 = size a ^ 2 + 2 * s * longitude a + s ^ 2 * size (D 1) ^ 2 := by
  simpa only [dist_origin, longitude_origin, sub_zero] using slide_distance a 0 s

lemma longitudeTheory (D : Tits X) : LongitudeTheory D where
  longitude_lim := Lim.longitude_limit
  longitude_proj x := by
    apply tendsto_nhds_unique (lim_proj D x).longitude_limit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [rayPair_flow _ _ ht, add_sub_cancel_right]
  longitude_slide a s := by
    apply tendsto_nhds_unique (a.lim_rep.slide s).longitude_limit
    exact (((a.lim_rep.longitude_limit).comp
      (tendsto_atTop_add_const_right _ s tendsto_id)).add_const _).congr fun _ => by
        simp only [Function.comp_apply, id_eq]
        ring
  dist_sq_slide := slide_distance
  pair_slide a b s := by
    rw [pair, pair, slide_size, slide_distance]
    ring

end

lemma rebase [Cat X] {D : Tits X} (B : Tits X) (E : Tits (Tra D))
    (he : ∀ s : ℝ, 0 ≤ s → Lim (fun t => flow B (D t) s) (E s))
    {p : ℝ → X} {a : Tra D} (hp : Lim p a) :
    Tendsto (fun t => rayPair B (p t) - rayPair B (D t)) atTop (𝓝 (rayPair E a)) := by
  rw [← sub_zero (rayPair E a), ← rayPair_origin E]
  apply tendsto_sub_of_flow
  · simpa only [dist_flow_self _ _ zero_le_one, one_mul] using (he 1 zero_le_one).size
  · intro s hs
    rw [flow_zero]
    exact (he s hs).dist hp

variable [Cone X] {D : Tits X}

local instance (E : Tits X) : LongitudeTheory E := longitudeTheory E

lemma slide_cone (a : Tra D) (s : ℝ) :
    slide a s = cadd a (slide 0 s) := by
  let z : Tra D := slide 0 s
  have h (b : Tra D) : pair (slide a s) b = pair a b + pair z b := by
    simp only [z, pair_slide, pair_zero_left, zero_add]
  have e : size (slide a s) ^ 2 = size (cadd a z) ^ 2 := by
    simp only [z, slide_size, size_sq_cadd, pair_comm a, pair_slide, pair_zero_left,
      size_zero, longitude_origin]
    ring
  have k := pair_cadd a z (slide a s)
  rw [← h, pair_self, pair_comm] at k
  exact eq_of_pair k (e.ge.trans k)

lemma tendsto_pair_proj {d : X} {p : ℝ → X} {a : Tra (rad d)}
    (hp : Lim p a) (x : X) :
    Tendsto (fun t => pair x (p t) - t * pair x d) atTop (𝓝 (pair (proj (rad d) x) a)) := by
  rw [← rayPair_rad _ a]
  apply (rebase (rad x) _ (fun s hs => ?_) hp).congr'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [rayPair_rad, rayPair_rad, rad_apply, pair_dil_right ht]
  · rw [rad_apply, dil_proj hs]
    refine (lim_proj ..).congr (.of_forall fun t => ?_)
    rw [flow_eq_cadd, flow_eq_cadd, cadd_comm]
    rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra

end
end
end FromHWARTraLongitude

/- HW.EN.Anchors -/
noncomputable section FromHWENAnchors

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open AR G

variable {s : Scale} {F : Frame}

structure Anchors (W : Web F) (r : Recode (frame s) F) (κ : ℝ) where

  line (A : Reg s) : ℝ → W (r A)
  zero (A) : line A 0 = 0
  center (A t) : Center (line A t)
  speed (A t u) : dist (line A t) (line A u) = κ * (|t - u| * Real.sqrt (Reg.rate A))
  act {A B : Reg s} (g : Gate A B) (t) : (Web.act _ (r.map g.up) (line A t)) = line B t
  ten (A B t) : (Web.act _ (r.zip A B) (((Web.ten _ (line A t) (line B t))))) = line ((Reg.prod A B)) t

  control {A B : Reg s} (f : ∀ i, A i → (B i ≃ B i)) {t u : ℝ} (h : u ≤ t) :
    (Web.act _ (r.map (Gate.ctrl (A := A) (B := B) (C := B) f).up)
      (Web.act _ (r.zip A B) (((Web.ten _ (line A t) (line B u)))))) =
      (Web.act _ (r.zip A B) (((Web.ten _ (line A t) (line B u)))))

variable {W : Web F} {r : Recode (frame s) F} {κ : ℝ}

structure Anchors.Fits (D : Anchors W r κ) {A : Reg s} (x : W (r A)) : Prop where
  center : Center x
  defect (t) : pair x (D.line A t) + pair x (D.line A (-t)) = 0

structure Decode (D : Anchors W r κ) (G : Geo s) where

  get {A : Reg s} : W (r A) → G A
  anchor (A t) : get (D.line A t) = AR.anchor t
  act {A B : Reg s} (g : Gate A B) {x : W (r A)} (hx : D.Fits x) :
    get ((Web.act _ (r.map g.up) x)) = g.act (get x)
  ten {A B : Reg s} {x : W (r A)} {y : W (r B)} (hx : D.Fits x) (hy : D.Fits y) :
    get ((Web.act _ (r.zip A B) (((Web.ten _ x y))))) = (tensor (get x) (get y))
  dist {A : Reg s} {x y : W (r A)} (hx : D.Fits x) (hy : D.Fits y) :
    dist (get x) (get y) = κ⁻¹ * dist x y

structure Total (D : Anchors W r κ) where

  G : Geo s
  [proj : ProjLaw G]

  d : Decode D G
  onto {A : Reg s} (y : G A) : ∃ x, D.Fits x ∧ d.get x = y

instance totalProjection {D : Anchors W r κ} (h : Total D) : ProjLaw h.G := h.proj

variable {A B : Reg s} {D : Anchors W r κ}

namespace Anchors

@[simp] lemma size (D : Anchors W r κ) (A) (t) :
    AR.size (D.line A t) = κ * (|t| * Real.sqrt (Reg.rate A)) := by
  rw [AR.size, ← D.zero, D.speed, sub_zero]

lemma pair (D : Anchors W r κ) (A) (t u) :
    AR.pair (D.line A t) (D.line A u) = t * u * κ ^ 2 * Reg.rate A := by
  simp [AR.pair, D.speed, mul_pow, Real.sq_sqrt (Reg.rate_nonneg A)]
  ring

@[simp] lemma fits_line (D : Anchors W r κ) (A) (t) : D.Fits (D.line A t) :=
  ⟨D.center .., fun u => by rw [D.pair, D.pair]; ring⟩

@[simp] lemma fits_zero (D : Anchors W r κ) : D.Fits (0 : W (r A)) := D.zero A ▸ D.fits_line A 0

lemma Fits.act {x : W (r A)} (hx : D.Fits x) (g : Gate A B) :
    D.Fits ((Web.act _ (r.map g.up) x)) := by
  refine ⟨hx.center.act _, fun t => ?_⟩
  rw [← D.act g t, ← D.act g (-t)]
  simpa using hx.defect t

lemma Fits.ten [CompleteCat W] {x : W (r A)} {y : W (r B)} (hx : D.Fits x)
    (hy : D.Fits y) : D.Fits ((Web.act _ (r.zip A B) (((Web.ten _ x y))))) := by
  refine ⟨(hx.center.ten hy.center).act _, fun t => ?_⟩
  change AR.pair _ (D.line ((Reg.prod A B)) t) + _ = 0
  rw [← D.ten A B t, ← D.ten A B (-t)]
  simp_rw [Web.pair_act, hx.center.pair_ten (D.center _ _)]
  linarith [hx.defect t, hy.defect t]

end Anchors

namespace Decode

variable {G : Geo s}

lemma zero (d : Decode D G) : d.get (0 : W (r A)) = 0 := by
  rw [← D.zero A, d.anchor, AR.anchor, Axis.shift_zero]

lemma size (d : Decode D G) {x : W (r A)} (hx : D.Fits x) :
    AR.size (d.get x) = κ⁻¹ * AR.size x := by
  unfold AR.size
  rw [← d.zero, d.dist hx D.fits_zero]

end Decode

variable {F' : Frame} {W' : Web F'} {r' : Recode (frame s) F'} {D' : Anchors W' r' κ}

structure AnchorInc (D : Anchors W r κ) (D' : Anchors W' r' κ) where

  i {A : Reg s} : W (r A) → W' (r' A)
  line (A : Reg s) (t) : i (D.line A t) = D'.line A t
  dist {A : Reg s} {x y : W (r A)} (hx : Center x) (hy : Center y) :
    dist (i x) (i y) = dist x y
  act {A B : Reg s} (g : Gate A B) {x : W (r A)} (hx : Center x) :
    i ((Web.act _ (r.map g.up) x)) = (Web.act _ (r'.map g.up) (i x))
  ten {A B : Reg s} {x : W (r A)} {y : W (r B)} (hx : Center x) (hy : Center y) :
    i ((Web.act _ (r.zip A B) (((Web.ten _ x y))))) = (Web.act _ (r'.zip A B) (((Web.ten _ (i x) (i y)))))

namespace AnchorInc

variable (j : AnchorInc D D')

lemma zero : j.i (0 : W (r A)) = 0 := by rw [← D.zero, j.line, D'.zero]

lemma size {x : W (r A)} (hx : Center x) : AR.size (j.i x) = AR.size x := by
  rw [AR.size, ← j.zero, j.dist hx center_zero]
  rfl

variable [CompleteCat W]

lemma center {x : W (r A)} (hx : Center x) : Center (j.i x) := by
  unfold Center
  rw [← Web.size_act W' (r'.zip A A) ((Web.ten _ _ _)), ← j.ten hx hx,
    j.size ((hx.ten hx).act _), Web.size_act, j.size hx]
  exact hx

lemma fits {x : W (r A)} (hx : D.Fits x) : D'.Fits (j.i x) := by
  refine ⟨j.center hx.center, fun t => ?_⟩
  rw [← j.line, ← j.line]
  simp_rw [AR.pair, j.size hx.center, j.size (D.center ..), j.dist hx.center (D.center ..)]
  exact hx.defect t

end AnchorInc

def Decode.pull [CompleteCat W] {G : Geo s} (d : Decode D' G) (j : AnchorInc D D') :
    Decode D G where
  get x := d.get (j.i x)
  anchor A t := by rw [j.line, d.anchor]
  act g _ hx := by rw [j.act g hx.center, d.act g (j.fits hx)]
  ten hx hy := by rw [j.ten hx.center hy.center, d.ten (j.fits hx) (j.fits hy)]
  dist hx hy := by rw [d.dist (j.fits hx) (j.fits hy), j.dist hx.center hy.center]

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENAnchors

/- HW.EN.Parallel -/
noncomputable section FromHWENParallel

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent.Extract

open Filter Topology AR

structure Line (X : Type*) [Cat X] (c : ℝ) where

  pt : ℝ → X
  zero : pt 0 = 0
  speed (t u) : dist (pt t) (pt u) = |t - u| * c

namespace Line
variable {X : Type*} [Cat X] {c : ℝ} (l : Line X c)

abbrev rev : Line X c where
  pt t := l.pt (-t)
  zero := by rw [neg_zero, l.zero]
  speed t u := by rw [l.speed, show -t - -u = -(t - u) by ring, abs_neg]

lemma size_pt (t : ℝ) : size (l.pt t) = |t| * c := by rw [size, ← l.zero, l.speed, sub_zero]

lemma half (t) : halfChord (l.pt t) (l.pt (-t)) = 0 := by
  have h := half_cn (l.pt t) (l.pt (-t)) 0
  simp only [dist_origin_left, size_pt, speed, mul_pow, sq_abs] at h
  rw [← size_eq_zero]
  nlinarith

lemma pair_nonpos (x : X) (t) : pair x (l.pt t) + pair x (l.pt (-t)) ≤ 0 := by
  have h := half_cn (l.pt t) (l.pt (-t)) x
  rw [half, dist_origin, speed, mul_pow, sq_abs] at h
  simp only [pair, size_pt, mul_pow, sq_abs]
  linarith

def dir : Tits X where
  path t := l.pt (max t 0)
  nonpos _ ht := by rw [max_eq_right ht, l.zero]
  isRay _ _ hs ht := by simp [hs, ht, speed]

lemma dir_apply {t : ℝ} (ht : 0 ≤ t) : l.dir t = l.pt t := congrArg _ (max_eq_left ht)

lemma size_dir : size (l.dir 1) = c := by simp [dir_apply, size_pt]

abbrev coord := rayPair l.dir

def window (x : X) := l.coord x + l.rev.coord x

lemma limit (x : X) :
    Tendsto (fun t => (pair x (l.pt t) + pair x (l.pt (-t))) / t) atTop (𝓝 (l.window x)) := by
  apply ((tendsto_pair_apply ..).add (tendsto_pair_apply ..)).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [dir_apply _ ht, dir_apply _ ht, pair_comm, pair_comm _ x, add_div]

lemma window_nonpos (x : X) : l.window x ≤ 0 :=
  le_of_tendsto (l.limit x) ((eventually_ge_atTop 0).mono fun _ ht =>
    div_nonpos_of_nonpos_of_nonneg (l.pair_nonpos ..) ht)

lemma window_le (x : X) (t : ℝ) :
    |t| * l.window x ≤ pair x (l.pt t) + pair x (l.pt (-t)) := by
  have h := add_le_add (rayPair_sandwich l.dir x (abs_nonneg t)).1
    (rayPair_sandwich l.rev.dir x (abs_nonneg t)).1
  rw [dir_apply _ (abs_nonneg _), dir_apply _ (abs_nonneg _), ← mul_add,
    pair_comm, pair_comm _ x] at h
  rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at h ⊢; exact h
  · rw [add_comm, e]
    nth_rw 1 [show l.pt t = l.rev.pt (-t) by simp]
    rwa [e] at h

def Fits (x : X) := ∀ t, pair x (l.pt t) + pair x (l.pt (-t)) = 0

lemma fits (x : X) : l.Fits x ↔ l.window x = 0 := by
  constructor
  · intro h; exact tendsto_nhds_unique (l.limit x) (by simp [h _])
  intro h t
  apply le_antisymm (l.pair_nonpos ..)
  simpa [h] using l.window_le x t

lemma closed : IsClosed {x | l.Fits x} := by
  simp_rw [fits]
  exact isClosed_eq ((continuous_rayPair _).add (continuous_rayPair _)) continuous_const

lemma convex {x y : X} (hx : l.Fits x) (hy : l.Fits y) (t) : l.Fits (chord x y t) := by
  rw [fits] at hx hy ⊢
  apply le_antisymm (l.window_nonpos ..)
  unfold window coord at *
  linarith [congrArg (fun z => (t : ℝ) * z) hx, congrArg (fun z => (t : ℝ) * z) hy,
    rayPair_chord l.dir x y t, rayPair_chord l.rev.dir x y t]

lemma coord_le {Y : Type*} [Cat Y] (k : Line Y c) {x : X} {y : Y}
    (h : ∀ t, dist y (k.pt t) ≤ dist x (l.pt t)) : l.coord x ≤ k.coord y := by
  apply le_of_tendsto_of_tendsto (tendsto_rayPair ..) (tendsto_rayPair ..)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [dir_apply _ ht, dir_apply _ ht, size_pt, size_pt, dist_comm, dist_comm _ y]
  gcongr
  exact h _

lemma fits_of_le {Y : Type*} [Cat Y] (k : Line Y c) {x : X} {y : Y}
    (h : ∀ t, dist y (k.pt t) ≤ dist x (l.pt t)) (hx : l.Fits x) : k.Fits y := by
  rw [fits] at hx ⊢
  exact le_antisymm (k.window_nonpos y)
    (hx ▸ add_le_add (l.coord_le k h) (l.rev.coord_le k.rev fun t => h (-t)))

def slide (x : X) (t : ℝ) := if 0 ≤ t then flow l.dir x t else flow l.rev.dir x (-t)

lemma slide_zero (t : ℝ) : l.slide 0 t = l.pt t := by
  unfold slide
  split
  · rw [flow_zero, dir_apply _ (by assumption)]
  · rw [flow_zero, dir_apply _ (by linarith)]
    simp

variable (full : ∀ x, l.Fits x)
include full

lemma neg_coord (x : X) : l.rev.coord x = -l.coord x :=
  eq_neg_of_add_eq_zero_left ((add_comm ..).trans ((l.fits x).mp (full x)))

lemma coord_slide (x : X) (t : ℝ) :
    l.coord (l.slide x t) = l.coord x + c ^ 2 * t := by
  unfold slide
  split
  · rw [coord, rayPair_flow _ _ (by assumption), size_dir, mul_comm]
  · rw [← neg_inj, neg_add, ← neg_coord l full, ← neg_coord l full, coord,
      rayPair_flow _ _ (by linarith), size_dir, neg_mul, mul_comm]

lemma upper (x y : X) (t : ℝ) :
    dist (l.slide x t) y ^ 2 ≤ dist x y ^ 2 + 2 * t * (l.coord x - l.coord y) + c ^ 2 * t ^ 2 := by
  unfold slide
  split
  · refine (dist_sq_flow_le _ _ _ (by assumption)).trans ?_
    rw [size_dir, mul_pow t, mul_comm (t ^ 2)]
  · refine (dist_sq_flow_le _ _ _ (by linarith)).trans ?_
    rw [size_dir, ← coord, neg_coord _ full, neg_coord _ full]
    exact le_of_eq (by ring)

lemma slide_slide (x : X) (s t) : l.slide (l.slide x s) t = l.slide x (s + t) := by
  have h := l.upper full (l.slide x s) (l.slide x (s + t)) t
  have g := l.upper full x (l.slide x (s + t)) s
  have f := l.upper full x x (s + t)
  rw [dist_self, dist_comm] at f
  simp only [coord_slide _ full] at g h
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith) (sq_nonneg _)

abbrev axial : Axial X where
  rate := c ^ 2
  rate_nonneg := sq_nonneg c
  len := l.coord
  len_zero := rayPair_origin _
  shift := l.slide
  shift_zero x := by simp [slide]
  shift_shift := l.slide_slide full
  len_shift := l.coord_slide full
  dist_sq_shift x y t := by
    apply le_antisymm (l.upper full ..)
    have h := l.upper full (l.slide x t) y (-t)
    rw [coord_slide _ full, slide_slide _ full, add_neg_cancel,
      show l.slide x 0 = x by simp [slide]] at h
    linarith

end Line

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent.Extract

end
end
end FromHWENParallel

/- HW.EN.Pith -/
noncomputable section FromHWENPith

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent.Extract

open AR G

variable {s : Scale} {A B : Reg s}
variable {F : Frame} {W : Web F} [CompleteCat W]
variable {r : Recode (frame s) F} {D : Anchors W r 1}

abbrev lineOf {κ : ℝ} (D : Anchors W r κ) (A : Reg s) :
    Line (W (r A)) (κ * √A.rate) where
  pt := D.line A
  zero := D.zero A
  speed _ _ := by rw [D.speed]; ring

lemma fits_closed (D : Anchors W r 1) (A : Reg s) :
    IsClosed {x : W (r A) | D.Fits x} := by
  convert isClosed_center.inter (lineOf D A).closed using 1
  ext x; exact ⟨fun h => ⟨h.center, h.defect⟩, fun h => ⟨h.1, h.2⟩⟩

lemma fits_chord {x y : W (r A)} (hx : D.Fits x) (hy : D.Fits y) (t) :
    D.Fits (chord x y t) :=
  ⟨hx.center.chord hy.center t, (lineOf D A).convex hx.defect hy.defect t⟩

lemma fits_factors {x : W (r A)} {y : W (r B)} (hx : Center x) (hy : Center y)
    (h : D.Fits ((Web.act _ (r.zip A B) (((Web.ten _ x y)))))) : D.Fits x ∧ D.Fits y := by
  refine ⟨⟨hx, fun t => ?_⟩, ⟨hy, fun t => ?_⟩⟩ <;>
    have e := h.defect t
  all_goals
    rw [← D.ten A B, ← D.ten A B, Web.pair_act, Web.pair_act,
      hx.pair_ten (D.center ..), hx.pair_ten (D.center ..)] at e
    linarith [(lineOf D A).pair_nonpos x t, (lineOf D B).pair_nonpos y t]

structure Pith (D : Anchors W r 1) where

  set (A : Reg s) : Set (W (r A))
  fits {A : Reg s} {x} (hx : x ∈ set A) : D.Fits x
  closed (A : Reg s) : IsClosed (set A)
  convex (A : Reg s) : Geoconvex (set A)
  line (A : Reg s) (t) : D.line A t ∈ set A
  act {A B : Reg s} (g : Gate A B) {x} (hx : x ∈ set A) :
    (Web.act _ (r.map g.up) x) ∈ set B
  ten {A B : Reg s} {x y} (hx : x ∈ set A) (hy : y ∈ set B) :
    (Web.act _ (r.zip A B) (((Web.ten _ x y)))) ∈ set ((Reg.prod A B))

def full (D : Anchors W r 1) : Pith D where
  set A := {x : W (r A) | D.Fits x}
  fits h := h
  closed := fits_closed D
  convex _ := fun _ hx _ hy => fits_chord hx hy
  line := D.fits_line
  act g _ hx := Anchors.Fits.act hx g
  ten := Anchors.Fits.ten

namespace Pith

variable (p : Pith D)

instance : Region.Geo (p.set A) := ⟨p.closed _, p.convex _⟩
instance : Region.Pointed (p.set A) := ⟨D.zero A ▸ p.line A 0⟩

def line' (A) : Line (Region (p.set A)) (√A.rate) where
  pt t := ⟨_, p.line A t⟩
  zero := Region.ext (D.zero A)
  speed t u := (D.speed A t u).trans (one_mul _)

abbrev axial (A) := (p.line' A).axial (fun x => (p.fits x.mem).defect)

lemma slide (A t) : ((p.line' A).slide 0 t).val = D.line A t := by rw [Line.slide_zero]; rfl

def geo : Geo s where
  Pt A := Region (p.set A)
  axial := p.axial
  rate_eq A := Real.sq_sqrt A.rate_nonneg
  on g x := ⟨_, p.act g x.mem⟩
  cross x y := ⟨_, p.ten x.mem y.mem⟩
  on_refl x := Region.ext ((W.pull r).act_id x.val)
  on_trans g h x := Region.ext ((W.pull r).act_seq g.up h.up x.val)
  dist_on g x y := W.dist_act _ x.val y.val
  dist_cross {A B} x x' y y' :=
    (congrArg (· ^ 2) (W.dist_act (r.zip A B) ((Web.ten _ x.val y.val)) _)).trans
      ((p.fits x.mem).center.dist_sq_ten (p.fits x'.mem).center _ _)
  on_prod g h x y := Region.ext ((W.pull r).act_par g.up h.up x.val y.val)
  on_swap x y := Region.ext ((W.pull r).act_swap x.val y.val)
  on_assoc x y z := Region.ext ((W.pull r).act_assoc x.val y.val z.val)
  on_anchor {A B} g t := Region.ext (by
    change (Web.act _ _ (((p.line' _).slide 0 _).val)) = ((p.line' _).slide 0 _).val
    rw [slide, slide, D.act])
  cross_anchor A B t := Region.ext (by
    change (Web.act _ _ (((Web.ten _ (((p.line' _).slide 0 _).val) (((p.line' _).slide 0 _).val))))) =
      ((p.line' _).slide 0 _).val
    rw [slide, slide, slide, D.ten])
  control {A B} f {t u} h := Region.ext (by
    let x := ((p.line' A).slide 0 t).val
    let y := ((p.line' B).slide 0 u).val
    change (Web.act _ _ (Web.act _ _ (((Web.ten _ x y))))) = (Web.act _ _ (((Web.ten _ x y))))
    unfold x y
    rw [slide, slide]
    exact D.control f h)

def val (x : p.geo A) : W (r A) := Region.val x
lemma mem (x : p.geo A) : p.val x ∈ p.set A := Region.mem x

def pack (x : W (r A)) (hx : x ∈ p.set A) : p.geo A := ⟨x, hx⟩

@[simp] lemma val_pack (x : W (r A)) (hx) : p.val (p.pack x hx) = x := rfl

@[simp] lemma dist_val (x y : p.geo A) : dist (p.val x) (p.val y) = dist x y := rfl
lemma iso : Isometry (p.val (A := A)) := Isometry.of_dist_eq p.dist_val
lemma ext {x y : p.geo A} : p.val x = p.val y → x = y := fun h => p.iso.injective h
@[simp] lemma val_zero : p.val (0 : p.geo A) = 0 := rfl
@[simp] lemma size_val (x : p.geo A) : size (p.val x) = size x := rfl
@[simp] lemma pair_val (x y : p.geo A) : pair (p.val x) (p.val y) = pair x y := rfl

@[simp] lemma val_anchor (t) : p.val (anchor t : p.geo A) = D.line A t := p.slide A t

@[simp] lemma val_act (g : Gate A B) (x : p.geo A) :
    p.val (g.act x) = (Web.act _ (r.map g.up) (p.val x)) := rfl

@[simp] lemma val_ten (x : p.geo A) (y : p.geo B) :
    p.val ((tensor x y)) = (Web.act _ (r.zip A B) (((Web.ten _ (p.val x) (p.val y))))) := rfl

open Classical in

def get (x : W (r A)) : p.geo A := if h : x ∈ p.set A then p.pack x h else 0

lemma val_get {x : W (r A)} (hx : x ∈ p.set A) : p.val (p.get x) = x := by simp [get, hx]

variable {F' : Frame} {W' : Web F'} [CompleteCat W']
variable {r' : Recode (frame s) F'} {D' : Anchors W' r' 1} (j : AnchorInc D' D)
variable (inside : ∀ {A : Reg s} {x : W' (r' A)}, D'.Fits x → j.i x ∈ p.set A)

include inside in

def decode : Decode D' p.geo where
  get x := p.get (j.i x)
  anchor A t := p.ext (by rw [j.line, p.val_get (p.line ..), p.val_anchor])
  act g x hx := p.ext (by rw [p.val_get (inside (hx.act g)), p.val_act,
    p.val_get (inside hx), j.act _ hx.center])
  ten hx hy := p.ext (by rw [p.val_get (inside (hx.ten hy)), p.val_ten, p.val_get (inside hx),
    p.val_get (inside hy), j.ten hx.center hy.center])
  dist hx hy := by
    rw [← p.dist_val, p.val_get (inside hx), p.val_get (inside hy),
      j.dist hx.center hy.center, inv_one, one_mul]

lemma val_decode {x : W' (r' A)} (hx : D'.Fits x) :
    p.val ((p.decode j inside).get x) = j.i x := p.val_get (inside hx)

end Pith

abbrev identity (D : Anchors W r 1) : AnchorInc D D where
  i x := x
  line _ _ := rfl
  dist _ _ := rfl
  act _ _ _ := rfl
  ten _ _ := rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent.Extract

end
end
end FromHWENPith

/- HW.EN.Host -/
noncomputable section FromHWENHost

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open G

variable {s : Scale} {P : Type} {ν : P → ℝ} {F : Frame}

structure Site (G : Geo s) (W : Web F) (r : Recode (frame s) F) where

  apply {A : Reg s} : G A → W (r A)
  dist {A} (x y : G A) : dist (apply x) (apply y) = dist x y
  zero {A} : apply (0 : G A) = 0
  act {A B} (g : Gate A B) (x : G A) :
    apply (g.act x) = (Web.act _ (r.map g.up) (apply x))
  tensor {A B} (x : G A) (y : G B) :
    apply ((tensor x y)) = (Web.act _ (r.zip A B) (((Web.ten _ (apply x) (apply y)))))

instance {G : Geo s} {W : Web F} {r} :
    CoeFun (Site G W r) (fun _ => ∀ {A : Reg s}, G A → W (r A)) := ⟨Site.apply⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENHost

/- C02.Sound -/
noncomputable section FromC02Sound

section
noncomputable section

namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil AR G

variable {σ : Type*} {X : σ → Type*} [∀ i, WBT (X i)]

structure Sound (x : ∀ i : σ, ℝ → X i) : Prop where
  zero (i) : x i 0 = 0
  ray (i) : IsRay (x i)
  speed : ∃ C, ∀ i, size (x i 1) ≤ C
  len_eq (i j) : len (x i 1) = len (x j 1)
  tails (ε : ℝ) (_ : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, dist (clip (x i 1) (-C) C) (x i 1) ≤ ε

section Metric
variable {Z : Type*} [WBT Z]

lemma heading_apply {Z' : Type*} [Cat Z'] {p : ℝ → Z'} (hp : IsRay p) (h0 : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    heading p t = p t := by
  rw [hp.rayed.heading.ray_eq hp ht, h0, flow_zero]

private lemma clip_heading_bd (D : Tits Z) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (h : 2 * size (D 1) * dist (clip (D 1) (-c) c) (D 1) ≤ ε ^ 2) :
    dist (clip D (-c) c) D ≤ ε := by
  let E := clip D (-c) c
  have p := (projects_clip D (neg_le_self hc)).sq_le
    (show InCap (-c) c (0 : Tits Z) from
      ⟨anchor_nonpos (neg_nonpos.mpr hc), anchor_nonneg hc⟩)
  rw [dist_origin, dist_origin] at p
  have eq : E 1 = clip (D 1) (-c) c :=
    Tits.axialSolar_evalOne.map_clip (fun _ _ e => e 1) _ _ _
  rw [← eq, ← Tits.size_eq] at h
  have q : size D - size E ≤ dist (E 1) (D 1) := by
    rw [D.size_eq, E.size_eq, dist_comm]
    exact (le_abs_self _).trans (abs_size_sub ..)
  rw [dist_comm]
  suffices dist D E ^ 2 ≤ ε ^ 2 from le_of_sq_le_sq this hε
  have p' : dist D E ^ 2 + size E ^ 2 ≤ size D ^ 2 := p
  linarith [mul_le_mul_of_nonneg_left q (mul_nonneg zero_le_two (size_nonneg _) : 0 ≤ 2 * size D),
    sq_nonneg (size D - size E)]

lemma clip_tits_apply (D : Tits Z) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    clip (D t) (t * a) (t * b) = (clip D a b) t := by
  have he (E : Tits Z) : Tits.evalOne (dil t E) = E t := by
    rw [Tits.evalOne, Tits.dil_apply ht, mul_one]
  rw [← he D, ← he (clip D a b), dil_clip ht,
    Tits.axialSolar_evalOne.map_clip (fun _ _ e => e 1)]

lemma dist_clip_minimal (z : Z) {a b : ℝ} (h : a ≤ b)
    {y : Z} (hy : InCap a b y) : dist (clip z a b) z ≤ dist y z := by
  rw [dist_comm _ z, dist_comm y]
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
    ((projects_clip z h).sq_le hy)) dist_nonneg

end Metric

namespace Sound

variable {x : ∀ i : σ, ℝ → X i} (hx : Sound x)

include hx

lemma size_apply (i) {t : ℝ} (ht : 0 ≤ t) : size (x i t) = t * size (x i 1) := by
  simpa only [heading_apply (hx.ray i) (hx.zero i) ht,
    heading_apply (hx.ray i) (hx.zero i) zero_le_one]
    using (heading (x i)).size_apply ht

lemma len_apply (i) {t : ℝ} (ht : 0 ≤ t) : len (x i t) = t * len (x i 1) := by
  simpa only [Tits.len_eq, Tits.dil_apply ht, mul_one,
    heading_apply (hx.ray i) (hx.zero i) ht, heading_apply (hx.ray i) (hx.zero i) zero_le_one]
    using len_dil ht (heading (x i))

lemma tails_all (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i {t : ℝ}, 0 ≤ t →
      dist (clip (x i t) (-(t * C)) (t * C)) (x i t) ≤ t * ε := by
  obtain ⟨v, hv⟩ := hx.speed
  let K := max v 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨C, hC, ep⟩ := hx.tails (ε ^ 2 / (2 * K)) (by positivity)
  refine ⟨C, hC, fun i t ht => ?_⟩
  rw [← heading_apply (hx.ray i) (hx.zero i) ht, ← mul_neg, clip_tits_apply _ _ _ ht]
  refine (Tits.apply_dist _ _ ht).trans (mul_le_mul_of_nonneg_left
    (clip_heading_bd _ hC hε.le ?_) ht)
  rw [heading_apply (hx.ray i) (hx.zero i) zero_le_one, mul_comm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hv i).trans (le_max_left ..)) zero_le_two) dist_nonneg).trans
    ((le_div_iff₀ (by positivity)).mp (ep i))

lemma tails_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ C in Filter.atTop, ∀ i, dist (clip (x i 1) (-C) C) (x i 1) ≤ ε := by
  obtain ⟨c, hc, b⟩ := hx.tails ε hε
  filter_upwards [Filter.eventually_ge_atTop c] with C hC i
  have d := inCap_clip (x i 1) (neg_le_self hc)
  exact (dist_clip_minimal _ (neg_le_self (hc.trans hC))
    ⟨(anchor_mono (neg_le_neg hC)).trans d.1, d.2.trans (anchor_mono hC)⟩).trans (b i)

lemma accel {c : ℝ} (hc : 0 < c) : Sound (fun i t => x i (t * c)) where
  zero i := by rw [zero_mul, hx.zero]
  ray i := by
    refine isRay_of_dist (v := c * dist (x i 0) (x i 1)) (fun s t hs ht => ?_)
    rw [hx.ray i (mul_nonneg hs hc.le) (mul_nonneg ht hc.le),
      ← sub_mul, abs_mul, abs_of_pos hc, mul_assoc]
  speed := by
    obtain ⟨v, hv⟩ := hx.speed
    exact ⟨c * v, fun i => by rw [one_mul, hx.size_apply i hc.le]; gcongr; exact hv i⟩
  len_eq i j := by rw [one_mul, hx.len_apply i hc.le, hx.len_apply j hc.le, hx.len_eq i j]
  tails ε hε := by
    obtain ⟨b, hb, u⟩ := hx.tails_all (ε / c) (by positivity)
    refine ⟨c * b, by positivity, fun i => ?_⟩
    rw [one_mul]
    exact (u i hc.le).trans (by field_simp; exact le_rfl)

end Sound

variable {F : Frame} {A B : F}

lemma ray_act {W : Web F} (g : (Frame.Gate _ A B)) {x : ℝ → W A} (hx : IsRay x) :
    IsRay (fun t => (Web.act _ g (x t))) := by
  intro s t hs ht
  rw [Web.dist_act, Web.dist_act]
  exact hx hs ht

lemma ray_ten {W : Web F} [CompleteCat W]
    {x : ℝ → W A} {y : ℝ → W B} (hx : IsRay x) (hy : IsRay y) :
    IsRay (fun t => (Web.ten _ (x t) (y t))) :=
  isRay_of_radial fun _ _ _ hs ht => by
    rw [← ten_chord, hx.chord_fraction hs ht, hy.chord_fraction hs ht]

end Conjectures.Bsd.BookModel.C02

end
end
end FromC02Sound

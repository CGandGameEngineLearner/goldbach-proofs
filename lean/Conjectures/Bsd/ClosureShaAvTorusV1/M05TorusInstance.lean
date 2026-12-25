import Conjectures.Bsd.ClosureShaAvTorusV1.M04TorusGeom

/-!
Local archimedean disc interface (`LocalDiscData`, `LocalDiscKit` matching
`OAI.NumberTheory.ShaAV.Disc.Defs.AV.Params.Disc` at `World.inf 1` verbatim)
and proofs of `Conjectures.Bsd.ShaAvCoarseV1.SAV.TorusKit` and
`Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit`.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Torus/{Chart,Uniform,Instance}.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTorusV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

local instance instCoeAVPV5 : Coe AV PV := ⟨AV.toPV⟩



/-! ### Upstream boundary: LocalDiscData / LocalDiscKit (verbatim fields of OAI.NumberTheory.ShaAV.Disc.Defs.AV.Params.Disc at World.inf 1; Disc/Metric/Projectivize owned by sibling BG1) -/
section
noncomputable section





namespace AV.Params

variable {X : AV} (p : (AV.Params X))

/-- Verbatim projection of the archimedean fields of `OAI.NumberTheory.ShaAV.Disc.Defs.AV.Params.Disc`
at `w = World.inf 1`, parameterized over the disc evaluation map `disc` so `TorusKit` and `ArchTorusKit`
compile without duplicating `Disc`/`Analytic`/`Metric.Slack`/`Line.Standard` (owned by sibling BG1). -/
structure LocalDiscData (w : World) (disc : (Fin X.g → ℂ) → X) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  mat (a : Fin X.g) (j : X.ι) : w.v (p.mat a j) ≤ r⁻¹
  zero : disc 0 = 0
  reg {t : Fin X.g → ℂ} (ht : w.sup t < r) : p.Reg (disc t)
  eval {t : Fin X.g → ℂ} (ht : w.sup t < r) : p.eval (disc t) = t
  lip {s t : Fin X.g → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    X.chord w (disc s) (disc t) ≤ w.sup (s - t) / r
  antilip {s t : Fin X.g → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    w.sup (s - t) ≤ X.chord w (disc s) (disc t) / r
  surj {x : X} (hx : X.chord w x 0 < r ^ 2) : ∃ t, w.sup t < r ∧ disc t = x

namespace LocalDiscData

variable {p} {w : World} {disc : (Fin X.g → ℂ) → X} {r : ℝ} (h : p.LocalDiscData w disc r)
include h

lemma zero_lt : w.sup (0 : Fin X.g → ℂ) < r := by simpa using h.pos

lemma lip_zero {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    X.chord w (disc t) 0 ≤ w.sup t / r := by
  simpa only [h.zero, sub_zero] using h.lip ht h.zero_lt

lemma antilip_zero {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    w.sup t ≤ X.chord w (disc t) 0 / r := by
  simpa only [h.zero, sub_zero] using h.antilip ht h.zero_lt

lemma disc_eval {x : X} (hx : X.chord w x 0 < r ^ 2) : disc (p.eval x) = x := by
  obtain ⟨t, ht, rfl⟩ := h.surj hx
  rw [h.eval ht]

end LocalDiscData
end AV.Params

/-- Local archimedean disc interface directly implied by `OAI.NumberTheory.ShaAV.DiscKit`. -/
class LocalDiscKit : Prop where
  local_disc {X : AV} (p : (AV.Params X)) (w : World) :
    ∃ (disc : (Fin X.g → ℂ) → X) (r : ℝ), p.LocalDiscData w disc r

end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Chart -/
/-!
# Complex local chart

Use the local analytic disc at the identity. Strict differentiability of the
group law in ambient space, and metric estimates for the disc, suffice to
verify the first-order property of `LocalChart`.
-/

section
noncomputable section

open Filter Topology Asymptotics


namespace AV.Params

local instance (X : PV) : TopologicalSpace X := (PV.euclidean X)
local instance (X : PV) : CompactSpace X := (PV.euclid_compact X)
local instance (X : AV) : IsTopologicalAddGroup X := (AV.euclid_group X)

variable {X : AV} (p : (AV.Params X))

private def matrix : (X.ι → ℂ) →L[ℂ] (Fin X.g → ℂ) :=
  p.lin.toContinuousLinearMap

private theorem eval_add :
    ∃ F : (X.ι → ℂ) × (X.ι → ℂ) → Fin X.g → ℂ,
      AnalyticAt ℂ F ((PV.aff X) 0 X.den, (PV.aff X) 0 X.den) ∧
      ∀ᶠ z : X × X in 𝓝 0, F ((PV.aff X) z.1 X.den, (PV.aff X) z.2 X.den) = p.eval (z.1 + z.2) := by
  obtain ⟨F,hF,he⟩ := AV.analytic_add X p.reg_zero.1 p.reg_zero.1 (by rw [add_zero]; exact p.reg_zero.1)
  refine ⟨_, (p.matrix.analyticAt _).comp hF, ?_⟩
  filter_upwards [he] with z hz
  exact congrArg p.matrix hz



variable {p} {r : ℝ}

private theorem near {disc : (Fin X.g → ℂ) → X} (d : p.LocalDiscData (World.inf 1) disc r) :
    ∀ᶠ x in 𝓝 0, X.chord (World.inf 1) x 0 < r ^ 2 :=
  (((PV.euclid_chord X).comp (continuous_id.prodMk continuous_const)).tendsto 0).eventually
    (gt_mem_nhds (show X.chord (World.inf 1) 0 0 < _ by rw [PV.chord_self X]; exact pow_pos d.pos _))

private theorem small {disc : (Fin X.g → ℂ) → X} (d : p.LocalDiscData (World.inf 1) disc r) :
    ∀ᶠ t : Fin X.g → ℂ in 𝓝 0, (World.inf 1).sup t < r := by
  simp only [WorldH.sup_one_eq_norm]
  exact (continuous_norm.tendsto _).eventually (gt_mem_nhds (by rw [norm_zero]; exact d.pos))

private theorem cont_disc {disc : (Fin X.g → ℂ) → X} (d : p.LocalDiscData (World.inf 1) disc r) {t} (ht : (World.inf 1).sup t < r) :
    ContinuousAt (disc) t := by
  have hc := (PV.euclid_chord X).comp (continuous_id.prodMk (continuous_const (y := disc t)))
  change Continuous (fun x => X.chord (World.inf 1) x (disc t)) at hc
  refine Torus.tendsto_of_test hc (fun _ => ((PV.chord_eq_zero X) (World.inf 1)).mp) ?_
  have hlim : Tendsto (fun s => ‖s - t‖ / r) (𝓝 t) (𝓝 0) := by
    have h := ((continuous_id.sub (continuous_const (y := t))).norm.div_const r).tendsto t
    simpa using h
  change Tendsto (fun s => X.chord (World.inf 1) (disc s) (disc t)) _ _
  refine squeeze_zero' (.of_forall fun s => (PVX.chord_nonneg X) (World.inf 1) (disc s) (disc t)) ?_ hlim
  have hc' : Continuous (fun s : Fin X.g → ℂ => (World.inf 1).sup s) := by
    simp only [WorldH.sup_one_eq_norm]
    exact continuous_norm
  filter_upwards [(hc'.tendsto t).eventually (gt_mem_nhds ht)] with s hs
  rw [← WorldH.sup_one_eq_norm]
  exact d.lip hs ht

private theorem eval_theta {disc : (Fin X.g → ℂ) → X} (d : p.LocalDiscData (World.inf 1) disc r) :
    p.eval =Θ[𝓝 0] (fun x => X.chord (World.inf 1) x 0) := by
  constructor
  · refine isBigO_iff.mpr ⟨r⁻¹, ?_⟩
    filter_upwards [near d] with x hx
    obtain ⟨t,ht,rfl⟩ := d.surj hx
    rw [d.eval ht, Real.norm_of_nonneg (PVX.chord_nonneg X.toPV (World.inf 1) (disc t) 0),
      ← div_eq_inv_mul, ← WorldH.sup_one_eq_norm]
    exact d.antilip_zero ht
  · refine isBigO_iff.mpr ⟨r⁻¹, ?_⟩
    filter_upwards [near d] with x hx
    obtain ⟨t,ht,rfl⟩ := d.surj hx
    rw [d.eval ht, Real.norm_of_nonneg (PVX.chord_nonneg X.toPV (World.inf 1) (disc t) 0),
      ← div_eq_inv_mul, ← WorldH.sup_one_eq_norm]
    exact d.lip_zero ht

private theorem eval_error {disc : (Fin X.g → ℂ) → X} (d : p.LocalDiscData (World.inf 1) disc r) :
    (fun z : X × X => p.eval (z.1 + z.2) - p.eval z.1 - p.eval z.2) =o[𝓝 0]
      (fun z => p.eval z.2) := by
  obtain ⟨F,hF,he⟩ := p.eval_add
  have hx : Tendsto Prod.fst (𝓝 (0 : X × X)) (𝓝 0) := continuous_fst.continuousAt
  have hy : Tendsto Prod.snd (𝓝 (0 : X × X)) (𝓝 0) := continuous_snd.continuousAt
  have ha := (PV.euclid_aff X) p.reg_zero.1
  have hr := Torus.rectangle hF.hasStrictFDerivAt (ha.comp hx) (ha.comp hy)
  have hb := (PV.theta_aff X.toPV p.reg_zero.1 hy tendsto_const_nhds).2.trans
    ((eval_theta d).2.comp_tendsto hy)
  refine (hr.trans_isBigO hb).congr' ?_ EventuallyEq.rfl
  have h0 := he.self_of_nhds
  filter_upwards [he, (hx.prodMk_nhds tendsto_const_nhds).eventually he,
    (tendsto_const_nhds.prodMk_nhds hy).eventually he] with z hz hx' hy'
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, eval_zero] at hx' hy' h0
  rw [Function.comp_apply, Function.comp_apply, hz, hx', hy', h0, sub_zero]

/-- Complex local chart with first-order control on addition, comparable with chord. -/
theorem exists_localChart [LocalDiscKit] (p : (AV.Params X)) :
    ∃ c : Torus.LocalChart X (Fin X.g → ℂ),
      c.coord =Θ[𝓝 0] (fun x => X.chord (World.inf 1) x 0) := by
  obtain ⟨disc,r,d⟩ := LocalDiscKit.local_disc p (World.inf 1)
  have hc := (p.matrix.continuous.tendsto _).comp ((PV.euclid_aff X) p.reg_zero.1)
  change Tendsto p.eval _ (𝓝 (p.eval 0)) at hc
  rw [eval_zero] at hc
  exact ⟨{
    coord := p.eval
    point := disc
    coord_zero := p.eval_zero
    point_zero := d.zero
    left := (near d).mono fun _ => d.disc_eval
    right := (small d).mono fun _ => d.eval
    cont := hc
    cont' := (small d).mono fun _ => cont_disc d
    error := fun _ hε => isLittleO_iff.mp (eval_error d) hε
  }, eval_theta d⟩

end AV.Params
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Uniform -/
/-!
# Complex torus coordinates and metric comparison

Apply the elementary exponential construction. The range is all points:
it is open of finite index by compactness; choosing a positive integer n killing
the quotient, we see the range is exactly the n-fold multiples, hence Zariski
closed. Its finitely many cosets cover the irreducible variety, so there is
just one coset.
-/

section

open Filter Topology Asymptotics


namespace Torus

variable (X : AV)

private theorem surj
    (h : ∀ f : X → X, X.Reg X f → X.IsClosed (Set.range f))
    (e : (Fin X.g → ℂ) →+ X) (he : Finite (X ⧸ e.range)) :
    Function.Surjective e := by
  letI := X.toPV.top
  haveI : IrreducibleSpace X := X.irred
  exact surj_of_irred
    (fun n z => h _ (PV.Reg.comp (AV.reg_add_left X z) (AV.reg_nsmul X n))) e he

local instance (X : PV) : TopologicalSpace X := (PV.euclidean X)
local instance (X : PV) : CompactSpace X := (PV.euclid_compact X)
local instance (X : PV) : T2Space X := (PV.euclid_t2 X)
local instance (X : AV) : IsTopologicalAddGroup X := (AV.euclid_group X)



private theorem compare (t : X ≃+ Torus X.g) (ht : Continuous t)
    (h : t =Θ[𝓝 0] (fun x => X.chord (World.inf 1) x 0)) :
    ∃ C > (0 : ℝ), ∀ x y : X,
      dist (t x) (t y) ≤ C * X.chord (World.inf 1) x y ∧
      X.chord (World.inf 1) x y ≤ C * dist (t x) (t y) := by
  have hd : Continuous (fun z : X × X => dist (t z.1) (t z.2)) :=
    (ht.comp continuous_fst).dist (ht.comp continuous_snd)
  have hloc (x y : X) :
      (fun z => dist (t z.1) (t z.2)) =Θ[𝓝 (x,y)] (fun z => X.chord (World.inf 1) z.1 z.2) := by
    rcases eq_or_ne x y with rfl|hne
    · have hs : Tendsto (fun z => z.1 - z.2) (𝓝 (x,x)) (𝓝 0) := by
        simpa using! (continuous_fst.sub continuous_snd).tendsto (x,x)
      have hb : (fun z => t (z.1 - z.2)) =Θ[𝓝 (x,x)] (fun z => X.chord (World.inf 1) (z.1 - z.2) 0) :=
        ⟨h.1.comp_tendsto hs, h.2.comp_tendsto hs⟩
      simpa only [map_sub, dist_eq_norm] using hb.norm_left.trans ((AV.theta_sub X) x)
    · have hn : dist (t x) (t y) ≠ 0 := dist_ne_zero.mpr (t.injective.ne hne)
      exact isTheta_of_div_tendsto_nhds_ne_zero
        (((PV.euclid_chord X).tendsto (x,y)).div (hd.tendsto (x,y)) hn)
        (div_ne_zero (((PV.chord_pos X) (World.inf 1)).mpr hne).ne' hn)
  obtain ⟨C,hC,hb⟩ := global_theta
    (fun z : X × X => dist (t z.1) (t z.2)) (fun z => X.chord (World.inf 1) z.1 z.2)
    (fun _ => dist_nonneg) (fun z => PVX.chord_nonneg X.toPV (World.inf 1) z.1 z.2) (fun z => hloc z.1 z.2)
  exact ⟨C,hC,fun x y => hb (x,y)⟩

/-- Complex uniformization from properness and the local analytic disc. -/
theorem uniform [LocalDiscKit] (hp : ∀ X : AV, Nonempty (AV.Params X))
    (h : ∀ (X : AV) (f : X → X), X.Reg X f → X.IsClosed (Set.range f)) :
    BaseUniform := by
  intro X
  obtain ⟨p⟩ := hp X
  obtain ⟨c,hc⟩ := p.exists_localChart
  have hs := surj X (h X) c.exp
    (c.exp.range.quotient_finite_of_isOpen c.exp_open.isOpen_range)
  have hg : Module.finrank ℝ (Fin X.g → ℂ) = 2 * X.g := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  obtain ⟨t,ht,ht',hb⟩ := c.exists_torus hs hg
  refine ⟨t, ?_, compare X t ht (hb.trans hc)⟩
  exact @Continuous.mk _ _ _ X.toPV.top _ fun s h => ht'.isOpen_preimage s ((PV.euclidean_le X) s h)

end Torus
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Instance -/
/-!
# Complex torus guide

The torus facts used in this formalization are proved directly; no general
Lie group theory needed. Main interfaces:

* `TorusKit` in `API`: identify an AV with the real torus in 2g coordinates
  by an additive equivalence whose inverse is continuous into the Zariski
  topology. In particular:
  * Divisibility (`AV.nsmul_surjective`).
  * Nontriviality equivalent to g positive (`AV.g_pos_iff`).
  * n-torsion grid isomorphism and cardinal n^(2g)
    (`AV.torsionEquiv`, `AV.torsion_card`; n positive).
  * ℓ-power torsion Zariski dense (`AV.dense_torsion`; ℓ > 1).
* `ArchTorusKit` in `Arch`: for an AV defined over a number field,
  torus coordinates at each archimedean world (`AV.torus`).
  Two-sided comparison of torus sup distance with chord, by a constant
  uniform over worlds and point pairs (`AV.torus_dist_le`,
  `AV.chord_le_torus`).
* See also `Division` (algebraicity).

Proof map:

* `Euclidean`: usual topology on a classical PV via its affine charts.
  Compactness via representatives of norm one and the cut equations.
  `Add`: regular maps locally extend to analytic functions in affine
  coordinates. On AVs, translation compares chord locally at the diagonal.
* `Chart`: the complex disc near zero provides a local coordinate chart.
  Strict differentiability of addition in affine coordinates controls
  the mixed increment (difference of differences), giving an additive
  defect little-o of the second input.
* `Exp`: elementary exponential from such a chart. For tangent vector v
  take n times the point of coordinates v/n, then an ultralimit as n grows.
  Iterating the chart defect estimate shows:
  * The finite-n maps have additive defect tending to zero (n times a
    point of coordinates o(1/n)).
  * For v small, the value stays in the chart, with coordinates close to v
    in relative error.
  Thus exp is a continuous homomorphism with strict derivative identity in
  coordinates, so open with discrete kernel.
* `Uniform`: surjectivity via finite index, properness, irreducibility.
  `Lattice`: obtain torus coordinates via a lattice basis of periods;
  distance to zero is locally comparable with chart norm.
  Thus, in `Uniform`, compare torus distance with chord by the local
  estimates and compactness.
* `Conj`, `Transport`: uniform constants via conjugating the AV; up to
  Galois transport of points, only finitely many comparisons are needed.
  Recover equality of dimensions of conjugates from 2-torsion size.
-/

section

namespace Torus

theorem baseUniform [LocalDiscKit] : BaseUniform :=
  uniform AV.params_nonempty (fun _ _ h => PV.Reg.isClosed_range h)

theorem torusKit_of_localDisc [LocalDiscKit] : Conjectures.Bsd.ShaAvCoarseV1.SAV.TorusKit := baseUniform.kit

theorem archTorusKit_of_localDisc [LocalDiscKit] : Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit := baseUniform.archKit

end Torus
end
end

end Conjectures.Bsd.ShaAvTorusV1

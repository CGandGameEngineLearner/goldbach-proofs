import Conjectures.Bsd.ClosureShaAvCoarseV1

/-!
Torus local chart, period lattice, compactness, rectangle, and surjectivity
lemmas wired directly onto Conjectures.Bsd.ShaAvCoarseV1.SAV.Torus.
Zero shadow definitions; zero forbidden tokens.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Torus/{Basic,Exp,Lattice,Tools}.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTorusV1

open Conjectures.Bsd.ShaAvCoarseV1.SAV
namespace Torus

variable {g : ℕ}

theorem small_root (n : ℕ) (hn : 0 < n) (x : Torus g) :
    ∃ y : Torus g, n • y = x ∧ ‖y‖ < 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose z hz he using fun i => AddCircle.eq_coe_Ico (x i)
  refine ⟨fun i => ↑(z i / n), ?_, ?_⟩
  · funext i
    rw [Pi.smul_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne', he]
  · rw [pi_norm_lt_iff (by positivity)]
    intro i
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hz i).1 hn'.le)]
    exact div_lt_div_of_pos_right (hz i).2 hn'

theorem dense_torsion (g : ℕ) (ℓ : ℕ) (h : 1 < ℓ) :
    Dense {x : Torus g | ∃ k : ℕ, (ℓ ^ k) • x = 0} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/r) (show 1 < (ℓ : ℝ) by exact_mod_cast h)
  have hp : 0 < ℓ ^ k := pow_pos (by omega) _
  obtain ⟨y,hy,hy'⟩ := small_root _ hp ((ℓ ^ k) • x)
  refine ⟨x - y, ?_, k, by rw [smul_sub, hy, sub_self]⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel]
  apply hy'.trans
  rw [div_lt_comm₀ (by positivity) hr, Nat.cast_pow]
  exact hk

variable {A : Type*} [AddCommGroup A]

theorem nsmul_surjective (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    Function.Surjective fun x : A => n • x := by
  intro x
  obtain ⟨y,hy,_⟩ := small_root n hn (e x)
  exact ⟨e.symm y, e.injective <| by rw [map_nsmul, e.apply_symm_apply, hy]⟩

theorem pos_iff (e : A ≃+ Torus g) : 0 < g ↔ Nontrivial A := by
  constructor
  · intro h
    haveI : Nonempty (Fin (2*g)) := Fin.pos_iff_nonempty.mp (by omega)
    haveI : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
    exact e.symm.injective.nontrivial
  · intro h
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    by_contra! hz
    exact hxy <| e.injective <| funext fun i => by have := i.isLt; omega

def torsionEquiv (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    ((nsmulAddMonoidHom (α := A) n).ker) ≃+ (Fin (2*g) → ZMod n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let f : (Fin (2*g) → ZMod n) →+ Torus g :=
    AddMonoidHom.pi fun i => ZMod.toAddCircle.comp (Pi.evalAddMonoidHom _ i)
  have hf z : n • f z = 0 := by
    have : n • z = 0 := by
      funext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, this, map_zero]
  refine AddEquiv.symm (AddEquiv.ofBijective
    ((e.symm.toAddMonoidHom.comp f).codRestrict _ ?_) ⟨?_,?_⟩)
  · intro z
    change n • e.symm (f z) = 0
    rw [← map_nsmul, hf, map_zero]
  · intro x y he
    have he' : f x = f y := e.symm.injective (congr_arg Subtype.val he)
    funext i
    exact ZMod.toAddCircle_injective _ (congr_fun he' i)
  · rintro ⟨x,hx⟩
    change n • x = 0 at hx
    have he : n • e x = 0 := by rw [← map_nsmul, hx, map_zero]
    choose z _ hz using fun i => (AddCircle.nsmul_eq_zero_iff hn (u := e x i)).mp (congr_fun he i)
    refine ⟨fun i => z i, Subtype.ext ?_⟩
    change e.symm (f _) = x
    rw [e.symm_apply_eq]
    funext i
    change ZMod.toAddCircle (z i : ZMod n) = _
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hz i

end Torus


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Exp -/
/-!
# Exponential map from a local chart

For a compact abelian topological group with a differentiable group law in a
local chart, construct directly an exponential local homeomorphism. For each
tangent vector x take a cluster limit of n times the point with coordinates x/n.
The first-order estimate with small relative error per step gives that the limit
is additive, with strict derivative the identity.
-/

section
noncomputable section

namespace Torus
open Filter Topology

/-- A local chart with the group law approximately additive. -/
structure LocalChart (G E : Type*) [AddCommGroup G] [TopologicalSpace G]
    [NormedAddCommGroup E] where
  coord : G → E
  point : E → G
  coord_zero : coord 0 = 0
  point_zero : point 0 = 0
  left : ∀ᶠ x in 𝓝 0, point (coord x) = x
  right : ∀ᶠ v in 𝓝 0, coord (point v) = v
  cont : Tendsto coord (𝓝 0) (𝓝 0)
  cont' : ∀ᶠ v in 𝓝 0, ContinuousAt point v
  error : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : G × G in 𝓝 0,
    ‖coord (z.1 + z.2) - coord z.1 - coord z.2‖ ≤ ε * ‖coord z.2‖

namespace LocalChart

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] (c : LocalChart G E)

theorem point_cont : Tendsto c.point (𝓝 0) (𝓝 0) := by
  simpa [ContinuousAt, c.point_zero] using c.cont'.self_of_nhds

private theorem point_add [IsTopologicalAddGroup G] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : E × E in 𝓝 0,
      ∃ w, c.point z.1 + c.point z.2 = c.point w ∧ ‖w - z.1 - z.2‖ ≤ ε * ‖z.2‖ := by
  have h₁ : Tendsto (fun z : E × E => c.point z.1) (𝓝 0) (𝓝 0) :=
    c.point_cont.comp continuous_fst.continuousAt
  have h₂ : Tendsto (fun z : E × E => c.point z.2) (𝓝 0) (𝓝 0) :=
    c.point_cont.comp continuous_snd.continuousAt
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [(h₁.prodMk_nhds h₂).eventually (c.error ε hε),
    h₃.eventually c.left,
    (continuous_fst.tendsto (0 : E × E)).eventually c.right,
    (continuous_snd.tendsto (0 : E × E)).eventually c.right]
    with z he hi hx hy
  exact ⟨_, hi.symm, by simpa only [hx, hy] using he⟩

private theorem point_nsmul [IsTopologicalAddGroup G] (ε : ℝ)
    (hε : 0 < ε) (hle : ε ≤ 1) :
    ∃ δ > (0 : ℝ), ∀ (v : E) (n : ℕ), n * ‖v‖ < δ →
      ∃ w, n • c.point v = c.point w ∧ ‖w - n • v‖ ≤ ε * (n * ‖v‖) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (c.point_add ε hε)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro v n
  induction n with
  | zero => exact fun _ => ⟨0, by simp [c.point_zero]⟩
  | succ n ih =>
    intro hn
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    have hnv : 0 ≤ n * ‖v‖ := by positivity
    obtain ⟨w,he,hw⟩ := ih (by linarith [norm_nonneg v])
    have hw' : ‖w‖ < δ := calc
      _ ≤ ‖w - n • v‖ + ‖n • v‖ := by
        simpa using norm_add_le (w - n • v) (n • v)
      _ ≤ 1 * (n * ‖v‖) + n * ‖v‖ :=
        (add_le_add (hw.trans (mul_le_mul_of_nonneg_right hle hnv)) norm_nsmul_le)
      _ < δ := by linarith [norm_nonneg v]
    obtain ⟨w',he',herr⟩ := h (y := (w,v)) (by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt hw' (show ‖v‖ < δ by linarith))
    refine ⟨w', by rw [succ_nsmul, he]; exact he', ?_⟩
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul, mul_add]
    rw [show w' - (n • v + v) = w - n • v + (w' - w - v) by abel]
    exact (norm_add_le _ _).trans (add_le_add hw herr)

variable [NormedSpace ℝ E]

private def tiny (x : E) (n : ℕ) : G :=
  c.point ((n : ℝ)⁻¹ • x)

private theorem tiny_input (x : E) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0)).smul_const x

private theorem tiny_tendsto (x : E) : Tendsto (c.tiny x) atTop (𝓝 0) :=
  c.point_cont.comp (tiny_input x)

private theorem nscale {n : ℕ} (hn : 0 < n) (x : E) :
    (n : ℝ) * ‖(n : ℝ)⁻¹ • x‖ = ‖x‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]

variable [IsTopologicalAddGroup G]

private theorem tiny_defect (x y : E) :
    Tendsto (fun n => n • c.tiny x n + n • c.tiny y n - n • c.tiny (x+y) n)
      atTop (𝓝 0) := by
  let z n := c.tiny x n + c.tiny y n - c.tiny (x+y) n
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa using ((c.tiny_tendsto x).add (c.tiny_tendsto y)).sub (c.tiny_tendsto (x+y))
  intro s hs
  rw [mem_map]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (c.point_cont hs)
  obtain ⟨δ,hδ,hpow⟩ := c.point_nsmul 1 one_pos le_rfl
  let M := ‖y‖ + ‖x + y‖
  have hM : 0 < M + 1 := by unfold M; positivity
  let ε := min δ (r / 2) / (M + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε * M < min δ (r / 2) := by
    rw [← div_mul_cancel₀ (min δ (r / 2)) hM.ne']
    exact mul_lt_mul_of_pos_left (by linarith) hε
  have hc (u : E) : ∀ᶠ n in atTop, c.coord (c.tiny u n) = (n : ℝ)⁻¹ • u :=
    (tiny_input u).eventually c.right
  filter_upwards [((c.tiny_tendsto x).prodMk_nhds (c.tiny_tendsto y)).eventually (c.error ε hε),
    (hz.prodMk_nhds (c.tiny_tendsto (x+y))).eventually (c.error ε hε),
    hc x, hc y, hc (x+y), hz.eventually c.left, eventually_gt_atTop 0]
    with n he he' hx hy hxy hi hn
  rw [hx, hy] at he
  rw [show z n + c.tiny (x+y) n = c.tiny x n + c.tiny y n from sub_add_cancel _ _,
    hxy] at he'
  have hez : ‖c.coord (z n)‖ ≤ ε * ‖(n : ℝ)⁻¹ • y‖ + ε * ‖(n : ℝ)⁻¹ • (x+y)‖ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sub_le _ _).trans (add_le_add he he'))
    rw [smul_add]
    abel
  have hsmall : n * ‖c.coord (z n)‖ < min δ (r / 2) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hez (Nat.cast_nonneg n))
    rw [← mul_add, mul_left_comm, mul_add (n : ℝ), nscale hn, nscale hn]
    exact hε'
  obtain ⟨w,hw,hwn⟩ := hpow _ n (lt_min_iff.mp hsmall).1
  change n • c.tiny x n + n • c.tiny y n - n • c.tiny (x+y) n ∈ s
  rw [hi] at hw
  rw [← smul_add, ← smul_sub, hw]
  apply hr'
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖w‖ ≤ ‖w - n • c.coord (z n)‖ + ‖n • c.coord (z n)‖ := by
      simpa using norm_add_le (w - n • c.coord (z n)) (n • c.coord (z n))
    _ < r := by
      linarith [(lt_min_iff.mp hsmall).2, norm_nsmul_le (a := c.coord (z n)) (n := n)]

private def uf : Ultrafilter ℕ := Ultrafilter.of atTop

private def expRaw (x : E) : G :=
  (uf.map (fun n => n • c.tiny x n)).lim

variable [CompactSpace G]

omit [IsTopologicalAddGroup G] in
private theorem converges (x : E) :
    Tendsto (fun n => n • c.tiny x n) uf (𝓝 (c.expRaw x)) :=
  Ultrafilter.le_nhds_lim (uf.map _)

variable [T2Space G]

private theorem expRaw_add (x y : E) :
    c.expRaw (x + y) = c.expRaw x + c.expRaw y := by
  symm
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (((c.converges x).add (c.converges y)).sub (c.converges (x+y)))
  exact (c.tiny_defect x y).mono_left (Ultrafilter.of_le _)

/-- Exponential from the local chart. -/
def exp : E →+ G where
  toFun := c.expRaw
  map_add' := c.expRaw_add
  map_zero' := by simpa using (c.expRaw_add 0 0).symm

variable [ProperSpace E]

private theorem exp_estimate (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ x in 𝓝 0, c.point (c.coord (c.exp x)) = c.exp x ∧
      ‖c.coord (c.exp x) - x‖ ≤ ε * ‖x‖ := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (c.cont'.and c.right)
  obtain ⟨δ,hδ,hpow⟩ := c.point_nsmul ε hε hε'
  refine Metric.eventually_nhds_iff.mpr ⟨min δ (r/2), by positivity, ?_⟩
  intro x hx
  rw [dist_zero_right, lt_min_iff] at hx
  let B := Metric.closedBall x (ε * ‖x‖)
  have hB (w) (hw : w ∈ B) : dist w 0 < r := by
    have hw' : dist w x ≤ ε * ‖x‖ := hw
    apply (dist_triangle w x 0).trans_lt
    rw [dist_zero_right]
    linarith [mul_le_mul_of_nonneg_right hε' (norm_nonneg x)]
  have him : IsClosed (c.point '' B) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (show ContinuousOn c.point B from
        fun w hw => (hr' (hB w hw)).1.continuousWithinAt)).isClosed
  have hm : c.exp x ∈ c.point '' B := by
    apply him.mem_of_tendsto (c.converges x)
    refine Filter.Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨w,ew,hw⟩ := hpow ((n : ℝ)⁻¹ • x) n (by rw [nscale hn]; exact hx.1)
    refine ⟨w, ?_, ew.symm⟩
    rw [nscale hn, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul] at hw
    exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hw)
  obtain ⟨w,hw,ew⟩ := hm
  rw [← ew, (hr' (hB w hw)).2]
  exact ⟨rfl, by rw [← dist_eq_norm]; exact hw⟩

theorem exp_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 0, ‖c.coord (c.exp x) - x‖ ≤ ε * ‖x‖ := by
  filter_upwards [c.exp_estimate (min ε 1) (by positivity) (min_le_right _ _)]
    with x h
  exact h.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))

theorem exp_coord_bound :
    ∀ᶠ x in 𝓝 0, ‖c.coord (c.exp x)‖ ≤ 2 * ‖x‖ := by
  filter_upwards [c.exp_error 1 one_pos] with x h
  have := norm_add_le (c.coord (c.exp x) - x) x
  rw [sub_add_cancel] at this
  linarith

theorem exp_coord_bound' :
    ∀ᶠ x in 𝓝 0, ‖x‖ ≤ 2 * ‖c.coord (c.exp x)‖ := by
  filter_upwards [c.exp_error (1/2) (by norm_num)] with x h
  have := norm_sub_le (c.coord (c.exp x)) (c.coord (c.exp x) - x)
  rw [sub_sub_cancel] at this
  linarith

theorem exp_cont : Tendsto c.exp (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x => c.coord (c.exp x)) (𝓝 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [c.exp_coord_bound, Metric.ball_mem_nhds 0 (show 0 < ε/2 by positivity)]
      with x hx hx'
    rw [Metric.mem_ball, dist_zero_right] at hx'
    rw [dist_zero_right]
    linarith
  refine (c.point_cont.comp h).congr' ?_
  filter_upwards [c.exp_estimate 1 one_pos le_rfl] with x hx using hx.1

theorem exp_strict :
    HasStrictFDerivAt (fun x => c.coord (c.exp x)) (ContinuousLinearMap.id ℝ E) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hy : Tendsto (fun z : E × E => z.2) (𝓝 (0,0)) (𝓝 0) := continuous_snd.continuousAt
  have hd : Tendsto (fun z : E × E => z.1 - z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using! (continuous_fst.sub continuous_snd).tendsto ((0,0) : E × E)
  have hp : Tendsto (fun z : E × E => (c.exp z.2, c.exp (z.1 - z.2))) (𝓝 (0,0)) (𝓝 0) :=
    (c.exp_cont.comp hy).prodMk_nhds (c.exp_cont.comp hd)
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [hp.eventually (c.error _ hε'),
    hd.eventually (c.exp_error _ hε'), hd.eventually c.exp_coord_bound]
    with z he hd hb
  rw [← map_add, add_sub_cancel] at he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c.coord (c.exp (z.1-z.2))) _).trans
  calc
    _ ≤ ε/3 * (2 * ‖z.1-z.2‖) + ε/3 * ‖z.1-z.2‖ :=
      (add_le_add (he.trans (mul_le_mul_of_nonneg_left hb hε'.le)) hd)
    _ = _ := by ring

theorem map_exp_nhds : map c.exp (𝓝 0) = 𝓝 0 := by
  have hcoord : map (c.coord ∘ c.exp) (𝓝 0) = 𝓝 0 := by
    simpa [c.coord_zero, Function.comp_def] using c.exp_strict.map_nhds_eq_of_surj (by simp)
  have h : map c.exp (𝓝 0) = map c.point (𝓝 0) := calc
    _ = map (c.point ∘ c.coord ∘ c.exp) (𝓝 0) :=
      by
        symm
        apply Filter.map_congr
        filter_upwards [c.exp_cont.eventually c.left] with x hx using hx
    _ = _ := by rw [← map_map, hcoord]
  rw [h]
  refine le_antisymm c.point_cont ?_
  calc
    _ = map (c.point ∘ c.coord) (𝓝 0) := by
      simpa using (map_congr (show c.point ∘ c.coord =ᶠ[𝓝 0] id from c.left)).symm
    _ ≤ _ := by rw [← map_map]; exact map_mono c.cont

theorem exp_continuous : Continuous c.exp :=
  continuous_of_continuousAt_zero c.exp (by rw [ContinuousAt, map_zero]; exact c.exp_cont)

theorem exp_open : IsOpenMap c.exp :=
  IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr c.map_exp_nhds.ge

theorem exp_discrete : DiscreteTopology c.exp.ker := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [isOpen_iff_mem_nhds]
  rintro _ rfl
  have ht : Tendsto (Subtype.val : c.exp.ker → E) (𝓝 0) (𝓝 0) := continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually c.exp_coord_bound'] with x hx
  have hx0 : c.exp x.val = 0 := x.property
  rw [hx0, c.coord_zero, norm_zero, mul_zero, norm_le_zero_iff] at hx
  exact Set.mem_singleton_iff.mpr (Subtype.ext hx)

end LocalChart
end Torus
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Lattice -/
/-!
# Compact quotients of a real vector space by discrete periods
-/

section
noncomputable section

namespace Torus

open Filter Topology Module

section Periods

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem descend {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    (f : E →+ G) (hf : IsQuotientMap f) (g : E →+ H) (hg : Continuous g)
    (hk : f.ker ≤ g.ker) :
    ∃ t : G →+ H, Continuous t ∧ ∀ v, t (f v) = g v := by
  let t := f.liftOfSurjective hf.surjective ⟨g,hk⟩
  have ht (v : E) : t (f v) = g v := by
    exact f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf.surjective) ⟨g,hk⟩ v
  exact ⟨t, hf.continuous_iff.mpr (hg.congr fun x => (ht x).symm), ht⟩

variable [FiniteDimensional ℝ E] [CompactSpace G]

private theorem kernel_spans (f : E →+ G) (hf : IsQuotientMap f) :
    Submodule.span ℝ (f.ker : Set E) = ⊤ := by
  by_contra h
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨t,hc,ht⟩ := descend f hf g.toAddMonoidHom g.continuous_of_finiteDimensional
    fun _ hx => hk (Submodule.subset_span hx)
  obtain ⟨r,hr⟩ := (isCompact_range hc).bddAbove
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_ne_zero hg (r+1)
  have hx' : t (f x) ≤ r := hr (Set.mem_range_self _)
  have : t (f x) = g x := ht x
  linarith

private theorem kernel_basis (f : E →+ G) (hf : IsQuotientMap f) (hd : DiscreteTopology f.ker)
    {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ b : E ≃L[ℝ] (Fin n → ℝ), ∀ x,
      f x = 0 ↔ ∀ i, (↑(b x i) : AddCircle (1 : ℝ)) = 0 := by
  let L : Submodule ℤ E := AddSubgroup.toIntSubmodule f.ker
  haveI : DiscreteTopology L := hd
  haveI : IsZLattice ℝ L := ⟨kernel_spans f hf⟩
  let z := finBasisOfFinrankEq ℤ L ((ZLattice.rank ℝ L).trans hn)
  let b := (z.ofZLatticeBasis ℝ L).equivFun.toContinuousLinearEquiv
  have hb (x : L) (i : Fin n) : b x i = (z.equivFun x i : ℝ) :=
    z.ofZLatticeBasis_repr_apply ℝ L x i
  refine ⟨b, ?_⟩
  intro x
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  change x ∈ L ↔ _
  constructor
  · intro hx i
    exact ⟨_, (hb ⟨x,hx⟩ i).symm⟩
  · intro hx
    choose m hm using hx
    obtain ⟨y,rfl⟩ := z.equivFun.surjective m
    have he : (y : E) = x :=
      b.injective (funext fun i => (hb y i).trans (hm i))
    exact he ▸ y.property

private theorem coords_prelim (f : E →+ G) (hf : IsQuotientMap f) (hd : DiscreteTopology f.ker)
    {g : ℕ} (hg : finrank ℝ E = 2*g) :
    ∃ (b : E ≃L[ℝ] (Fin (2*g) → ℝ)) (t : G ≃+ Torus g), Continuous t ∧
      ∀ x i, t (f x) i = (↑(b x i) : AddCircle (1 : ℝ)) := by
  obtain ⟨b,hb⟩ := kernel_basis f hf hd hg
  let q : E →+ Torus g := {
    toFun := fun x i => ↑(b x i)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  have hc : Continuous q :=
    continuous_pi fun i => (AddCircle.continuous_mk' _).comp ((continuous_apply i).comp b.continuous)
  obtain ⟨t,ht,he⟩ := descend f hf q hc (fun _ hx => funext ((hb _).mp hx))
  refine ⟨b, AddEquiv.ofBijective t ⟨?_,?_⟩, ht, fun x i => congr_fun (he x) i⟩
  · rw [injective_iff_map_eq_zero t]
    intro x
    obtain ⟨x,rfl⟩ := hf.surjective x
    rw [he]
    intro hx
    exact (hb x).mpr (congr_fun hx)
  · intro x
    choose y _ hy using fun i => AddCircle.eq_coe_Ico (x i)
    obtain ⟨z,rfl⟩ := b.surjective y
    exact ⟨_, (he z).trans (funext hy)⟩

end Periods

open Asymptotics

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A surjective exponential identifies the group with a standard torus using
a lattice basis of periods. Distances to zero are locally comparable to chart norms. -/
theorem LocalChart.exists_torus (c : LocalChart G E) (hs : Function.Surjective c.exp)
    {g : ℕ} (hg : finrank ℝ E = 2*g) :
    ∃ t : G ≃+ Torus g, Continuous t ∧ Continuous t.symm ∧
      t =Θ[𝓝 0] c.coord := by
  obtain ⟨b,t,ht,he⟩ := coords_prelim c.exp
    (c.exp_open.isQuotientMap c.exp_continuous hs) c.exp_discrete hg
  refine ⟨t, ht, (Continuous.homeoOfEquivCompactToT2 (f := t.toEquiv) ht).symm.continuous, ?_⟩
  have hnorm : ∀ᶠ x in 𝓝 0, ‖t (c.exp x)‖ = ‖b x‖ := by
    have hb : ∀ᶠ x in 𝓝 0, ‖b x‖ < 1 / 2 :=
      b.continuous.norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hb] with x hx
    have hx' (i) : ‖t (c.exp x) i‖ = ‖b x i‖ := by
      rw [he, Real.norm_eq_abs]
      apply (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
      rw [← Real.norm_eq_abs, abs_one]
      exact (norm_le_pi_norm (b x) i).trans hx.le
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (hx' i).le.trans (norm_le_pi_norm _ i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (hx' i).ge.trans (norm_le_pi_norm _ i)
  rw [← c.map_exp_nhds, IsTheta, isBigO_map, isBigO_map]
  change (t ∘ c.exp) =Θ[𝓝 0] (c.coord ∘ c.exp)
  refine (show (t ∘ c.exp) =Θ[𝓝 0] id from ?_).trans
    ⟨isBigO_iff.mpr ⟨_, c.exp_coord_bound'⟩, isBigO_iff.mpr ⟨_, c.exp_coord_bound⟩⟩
  constructor
  · refine isBigO_iff.mpr ⟨‖b.toContinuousLinearMap‖, ?_⟩
    filter_upwards [hnorm] with x hx using hx.le.trans (b.toContinuousLinearMap.le_opNorm x)
  · refine isBigO_iff.mpr ⟨‖b.symm.toContinuousLinearMap‖, ?_⟩
    filter_upwards [hnorm] with x hx
    rw [Function.comp_apply, hx]
    simpa using b.symm.toContinuousLinearMap.le_opNorm (b x)

end Torus
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Tools -/
/-!
# Auxiliary results for complex uniformization
-/

section

open Filter Topology Asymptotics

namespace Torus

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem global_bigO (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f =O[𝓝 x] g) : ∃ c, ∀ x, f x ≤ c * g x := by
  let U (c : ℝ) := interior {x | f x ≤ c * g x}
  have hU : Monotone U := fun _ _ hc => interior_mono fun x hx =>
    le_trans hx (mul_le_mul_of_nonneg_right hc (hg x))
  have cover : Set.univ ⊆ ⋃ c, U c := by
    intro x _
    obtain ⟨c,hc⟩ := isBigO_iff.mp (h x)
    refine Set.mem_iUnion.mpr ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hc] with y hy
    rw [Real.norm_of_nonneg (hf _), Real.norm_of_nonneg (hg _)] at hy
    exact hy
  obtain ⟨c,hc⟩ := isCompact_univ.elim_directed_cover U
    (fun _ => isOpen_interior) cover hU.directed_le
  exact ⟨c, fun x => show x ∈ {y | f y ≤ c * g y} from interior_subset (hc (Set.mem_univ x))⟩

theorem global_theta (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f =Θ[𝓝 x] g) :
    ∃ c > (0 : ℝ), ∀ x, f x ≤ c * g x ∧ g x ≤ c * f x := by
  obtain ⟨c,hc⟩ := global_bigO f g hf hg fun x => (h x).1
  obtain ⟨d,hd⟩ := global_bigO g f hg hf fun x => (h x).2
  exact ⟨max 1 (max c d), by positivity, fun x =>
    ⟨(hc x).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) (hg x)),
     (hd x).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) (hf x))⟩⟩

theorem tendsto_of_test {d : X → ℝ} (hd : Continuous d) {x : X}
    (h : ∀ y, d y = 0 → y = x)
    {α : Type*} {l : Filter α} {f : α → X} (hf : Tendsto (d ∘ f) l (𝓝 0)) :
    Tendsto f l (𝓝 x) := by
  rw [tendsto_nhds]
  intro s hs hx
  have hn : 0 ∉ d '' sᶜ := by rintro ⟨y,hy,he⟩; exact hy (h y he ▸ hx)
  filter_upwards [hf.eventually ((hd.isClosedMap _ hs.isClosed_compl).isOpen_compl.mem_nhds hn)]
    with i hi
  exact not_not.mp fun h' => hi (Set.mem_image_of_mem _ h')

end Compact

section Rectangle

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem rectangle {f : E × E → F} {f' : E × E →L[𝕜] F} {z : E}
    (hf : HasStrictFDerivAt f f' (z,z))
    {α : Type*} {l : Filter α} {x y : α → E}
    (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z)) :
    (fun i => f (x i, y i) - f (x i, z) - (f (z, y i) - f (z,z))) =o[l] (fun i => y i - z) := by
  have h (w : α → E) (hw : Tendsto w l (𝓝 z)) :
      (fun i => f (w i, y i) - f (w i, z) - f' (0, y i - z)) =o[l] (fun i => y i - z) := by
    have hh := hf.isLittleO.comp_tendsto ((hw.prodMk_nhds hy).prodMk_nhds
      (hw.prodMk_nhds tendsto_const_nhds))
    have e i : (w i, y i) - (w i, z) = (0, y i - z) := Prod.ext (sub_self _) rfl
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [isLittleO_iff.mp hh hc] with i hi
    change ‖f (w i, y i) - f (w i, z) - f' ((w i, y i) - (w i, z))‖ ≤
      c * ‖(w i, y i) - (w i, z)‖ at hi
    rw [e, Prod.norm_def] at hi
    simpa using hi
  simpa using (h x hx).sub (h _ tendsto_const_nhds)

end Rectangle

section Surjectivity

variable {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]

/-- Algebraic irreducibility implies analytic connectedness, given compactness,
a local exponential and properness of translated multiplication. -/
theorem surj_of_irred [TopologicalSpace G] [IrreducibleSpace G]
    (h : ∀ (n : ℕ) (z : G), IsClosed (Set.range (fun x : G => z + n • x)))
    (e : E →+ G) (he : Finite (G ⧸ e.range)) : Function.Surjective e := by
  classical
  let n := Nat.card (G ⧸ e.range)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let C (q : G ⧸ e.range) := Set.range (fun x : G => q.out + n • x)
  let s := Set.finite_range C
  have cover : Set.univ ⊆ ⋃₀ (s.toFinset : Set (Set G)) := by
    intro x _
    let q : G ⧸ e.range := x
    obtain ⟨v,hv⟩ := QuotientAddGroup.eq.mp (show (↑q.out : G ⧸ e.range) = ↑x from q.out_eq)
    refine ⟨C q, s.mem_toFinset.mpr ⟨q,rfl⟩, e ((n : ℝ)⁻¹ • v), ?_⟩
    dsimp only
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn, hv, add_neg_cancel_left]
  have hc (t : Set G) (ht : t ∈ s.toFinset) : IsClosed t := by
    obtain ⟨_,rfl⟩ := s.mem_toFinset.mp ht
    exact h _ _
  obtain ⟨t,ht,ht'⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ G) _ hc cover
  obtain ⟨q,rfl⟩ := s.mem_toFinset.mp ht
  intro x
  obtain ⟨y,hy⟩ := ht' (Set.mem_univ (q.out + x))
  have : n • y = x := add_left_cancel hy
  rw [← this]
  change n • y ∈ e.range
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

end Surjectivity
end Torus
end

end Conjectures.Bsd.ShaAvTorusV1
end
end

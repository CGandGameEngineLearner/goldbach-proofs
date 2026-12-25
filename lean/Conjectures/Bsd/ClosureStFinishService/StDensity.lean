import Conjectures.Bsd.ClosureStFinishService.StCore
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
Joint density of time and phase in closed subgroups with integral traces.

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/ST/Shape/{RealParts,Triple,Density,Statement}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.StFinishDensity

open MeasureTheory Function Filter Topology Set Real Metric
open scoped Quaternion
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.StFinishCore

/-! ### Real parts in infinite phase groups -/

lemma qgroup_re_le_one {G : QGroup} (g : G) : (g : ℍ).re ≤ 1 :=
  le_trans (le_abs_self _) (by simpa using qRe_le (g : ℍ))

lemma qgroup_re_lt_one {G : QGroup} (g : G) (h : g ≠ 1) : (g : ℍ).re < 1 := by
  have hp : 0 < ‖(g : ℍ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (Subtype.ext e))
  have hp' := sq_pos_of_pos hp
  rw [norm_sub_sq_real, qRe_inner, QGroup.norm_coe, norm_one] at hp'
  linarith

private lemma continuous_quat_re : Continuous (fun q : ℍ => q.re) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun q : ℍ => q.re
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : ℍ →ₗ[ℝ] ℝ)

lemma qgroup_inv_coe_eq_star {G : QGroup} (g : G) : (g : ℍ)⁻¹ = star (g : ℍ) := by
  rw [Quaternion.inv_def, QGroup.normSq_coe, inv_one, one_smul]

lemma qgroup_re_mul_pair {G : QGroup} (x : ℍ) (g : G) :
    (x * (g : ℍ)).re + (x * (g : ℍ)⁻¹).re = 2 * (g : ℍ).re * x.re := by
  rw [qgroup_inv_coe_eq_star g]
  simp
  ring

lemma qgroup_exists_re_mul {G : QGroup} [Infinite G] (x : ℍ) {a : ℝ} (ha : 0 ≤ a) (hx : a ≤ x.re) :
    ∃ g : G, (x * (g : ℍ)).re = a := by
  let f (g : G) := (x * (g : ℍ)).re
  have hf : Continuous f :=
    continuous_quat_re.comp (continuous_const.mul continuous_subtype_val)
  obtain ⟨g, hg, hmin⟩ := (isClosed_le continuous_const hf).isCompact.exists_isMinOn
    (show {g | a ≤ f g}.Nonempty from ⟨1, by simpa [f]⟩) hf.continuousOn
  refine ⟨g, ?_⟩
  by_contra h
  have hlt : a < f g := lt_of_le_of_ne hg (Ne.symm h)
  let U := {k : G | a < f (g * k) ∧ a < f (g * k⁻¹)}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const (hf.comp (continuous_const.mul continuous_id))).inter
      (isOpen_lt continuous_const (hf.comp (continuous_const.mul continuous_inv)))
  have eq : U = {1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (by simp [U, hlt]))
    rintro k ⟨h₁, h₂⟩
    by_contra hk
    have p : f (g * k) + f (g * k⁻¹) = 2 * (k : ℍ).re * f g := by
      have hp' := qgroup_re_mul_pair (x * (g : ℍ)) k
      change (x * ((g : ℍ) * (k : ℍ))).re + (x * ((g : ℍ) * (k : ℍ)⁻¹)).re =
        2 * (k : ℍ).re * (x * (g : ℍ)).re
      simpa only [mul_assoc] using hp'
    have H₁ : f g ≤ f (g * k) := hmin h₁.le
    have H₂ : f g ≤ f (g * k⁻¹) := hmin h₂.le
    linarith [mul_lt_mul_of_pos_right (qgroup_re_lt_one k hk) (lt_of_le_of_lt ha hlt)]
  have : DiscreteTopology G := discreteTopology_iff_isOpen_singleton_one.mpr (eq ▸ ho)
  exact (not_finite_iff_infinite.mpr ‹Infinite G›) finite_of_compact_of_discrete

lemma qgroup_exists_re_mul_zero {G : QGroup} [Infinite G] (x : ℍ) :
    ∃ g : G, (x * (g : ℍ)).re = 0 := by
  rcases le_total 0 x.re with h | h
  · exact qgroup_exists_re_mul x le_rfl h
  · obtain ⟨g, hg⟩ := qgroup_exists_re_mul (G := G) (-x) le_rfl (by simpa)
    refine ⟨g, ?_⟩
    rwa [neg_mul, Quaternion.re_neg, neg_eq_zero] at hg

lemma qgroup_sq_of_re_zero {G : QGroup} (g : G) (h : (g : ℍ).re = 0) : (g : ℍ) ^ 2 = -1 := by
  have e := Quaternion.star_mul_self (g : ℍ)
  rw [Quaternion.star_eq_neg.mpr h, neg_mul, ← pow_two, QGroup.normSq_coe,
    Quaternion.coe_one, neg_eq_iff_eq_neg] at e
  exact e

/-! ### Triple collisions from divergence of prime reciprocals -/

private lemma summable_dummy {ι κ : Type*} [Finite κ] {w : ι → ℝ} (hw : Summable w)
    (hw0 : 0 ≤ w) : Summable (fun p : ι × κ => w p.1) := by
  let := Fintype.ofFinite κ
  have hu : Summable (fun _ : κ => (1 : ℝ)) := (hasSum_fintype _).summable
  simpa using hw.mul_of_nonneg hu hw0 (fun _ => zero_le_one)

private lemma collision {ι κ : Type*} [LinearOrder ι] {v : ι → ℝ} {w : κ → ℝ}
    (hv : ¬ Summable v) (hv0 : 0 ≤ v) (hw : Summable w) (hw0 : 0 ≤ w)
    (f : ι → κ) (h : ∀ i, v i ≤ w (f i)) :
    ∃ i j k, i < j ∧ j < k ∧ f i = f j ∧ f i = f k := by
  classical
  by_contra! hn
  let tag i := ∃ x, x < i ∧ f x = f i
  let g i := (f i, decide (tag i))
  have hne {i j} (hij : i < j) (e : g i = g j) : False := by
    simp only [g, Prod.mk.injEq, decide_eq_decide] at e
    obtain ⟨x, hx, ex⟩ := e.2.mpr ⟨i, hij, e.1⟩
    exact hn _ _ _ hx hij ex (ex.trans e.1)
  have hinj : Function.Injective g := by
    intro i j e
    by_contra hij
    rcases lt_or_gt_of_ne hij with p | p
    · exact hne p e
    · exact hne p e.symm
  exact hv (((summable_dummy hw hw0).comp_injective hinj).of_nonneg_of_le hv0 h)

private def intWeight (a : ℤ) : ℝ :=
  if a = 0 then 1 else (|(a : ℝ)| / 2) ^ (-(3 / 2 : ℝ))

private lemma summable_iw : Summable intWeight := by
  have h := Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)
  apply (h.div_const ((2 : ℝ) ^ (-(3 / 2 : ℝ)))).congr_cofinite
  filter_upwards [eventually_cofinite_ne 0] with a ha
  simp [intWeight, ha, div_rpow]

private lemma intWeight_bound {a : ℤ} {p : Nat.Primes}
    (ha : |(a : ℝ)| ≤ 2 * Real.sqrt p.val) :
    exp (-3 / 4 * logPrime p) ≤ intWeight a := by
  unfold intWeight
  split
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (logPrime_pos p).le)
  · rename_i h
    have hpos : 0 < |(a : ℝ)| / 2 :=
      div_pos (abs_pos.mpr (by exact_mod_cast h)) (by norm_num)
    apply le_trans _ (rpow_le_rpow_of_nonpos hpos
      (show _ ≤ Real.sqrt p.val by linarith) (by norm_num))
    rw [sqrt_eq_rpow, ← rpow_mul (by positivity),
      rpow_def_of_pos (by exact_mod_cast p.property.pos), logPrime]
    exact le_of_eq (by congr 1; ring)

private def wt (d : ℝ) (i : ℕ × ℤ) : ℝ :=
  exp (-d / 4) ^ i.1 * intWeight i.2

private lemma intWeight_nonneg (a : ℤ) : 0 ≤ intWeight a := by
  unfold intWeight
  split <;> positivity

private lemma summable_wt {d : ℝ} (hd : 0 < d) : Summable (wt d) :=
  (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))).mul_of_nonneg
    summable_iw (fun _ => pow_nonneg (exp_pos _).le _) intWeight_nonneg

private lemma wt_bound {d : ℝ} (hd : 0 < d) {a : ℤ} {p : Nat.Primes}
    (ha : |(a : ℝ)| ≤ 2 * Real.sqrt p.val) :
    1 / (p.val : ℝ) ≤ wt d (⌊logPrime p / d⌋₊, a) := by
  have hw : exp (-logPrime p / 4) ≤ exp (-d / 4) ^ ⌊logPrime p / d⌋₊ := by
    have hf := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (logPrime_pos p).le hd.le))
    rw [← exp_nat_mul, exp_le_exp]
    linarith
  apply le_trans _ (mul_le_mul hw (intWeight_bound ha) (exp_pos _).le (by positivity))
  rw [← exp_add, show _ + _ = -logPrime p by ring, exp_neg, logPrime,
    exp_log (by exact_mod_cast p.property.pos), one_div]

private lemma divergence {s : Set Nat.Primes} (h : s ∈ cofinite) :
    ¬ Summable (fun i : s => 1 / (i.val.val : ℝ)) := by
  intro hn
  apply Nat.Primes.not_summable_one_div
  apply ((summable_subtype_iff_indicator (f := fun p : Nat.Primes =>
    1 / (p.val : ℝ))).mp hn).congr_cofinite
  filter_upwards [h] with i hi using indicator_of_mem hi _

private lemma log_strict :
    let : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {n : ℕ // n.Prime})
    StrictMono logPrime :=
  fun p _ h => Real.log_lt_log (by exact_mod_cast p.property.pos) (Nat.cast_lt.mpr h)

private lemma log_dist {d : ℝ} (hd : 0 < d) {p q : Nat.Primes} (hpq : p.val < q.val)
    (h : ⌊logPrime p / d⌋₊ = ⌊logPrime q / d⌋₊) :
    dist (logPrime q) (logPrime p) < d := by
  have hf := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (logPrime_pos p).le hd.le))
  have hf' := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (logPrime q / d))
  rw [h] at hf
  have hlt : logPrime p < logPrime q :=
    Real.log_lt_log (by exact_mod_cast p.property.pos) (Nat.cast_lt.mpr hpq)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
  linarith

private lemma re_eq {G : QGroup} {p : Nat.Primes} {z : Z G} {a : ℤ} (ht : z.t = logPrime p)
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    (z.g : ℍ).re = (a / 2 : ℝ) * exp (-z.t / 2) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← ha, ht, neg_div, exp_neg, logPrime,
    show Real.log p.val / 2 = Real.log p.val * (1 / 2) by ring,
    ← rpow_def_of_pos hp, ← sqrt_eq_rpow]
  field_simp

private lemma trace_bound {G : QGroup} {p : Nat.Primes} {z : Z G} {a : ℤ}
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    |(a : ℝ)| ≤ 2 * Real.sqrt p.val := by
  rw [← ha, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt p.val)]
  exact mul_le_of_le_one_right (by positivity) (by simpa using qRe_le (z.g : ℍ))

lemma triple {G : QGroup} {H : Subgroup (Z G)}
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a)
    {d : ℝ} (hd : 0 < d) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, Z.t x < Z.t y ∧ Z.t y < Z.t z ∧
      dist y x < d ∧ dist z x < d ∧
      ∃ c : ℝ,
        (x.g : ℍ).re = c * exp (-x.t / 2) ∧
        (y.g : ℍ).re = c * exp (-y.t / 2) ∧
        (z.g : ℍ).re = c * exp (-z.t / 2) := by
  let : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {n : ℕ // n.Prime})
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp h
  choose z hz ht hh using (fun i : s => hs' i i.property)
  choose a ha using hh
  obtain ⟨t, -, htfin, htcover⟩ := (isCompact_univ (X := G)).finite_cover_balls (half_pos hd)
  have hcov (i : s) : ∃ g : t, dist (z i).g g.val < d / 2 := by
    obtain ⟨g, hg, hg'⟩ := mem_iUnion₂.mp (htcover (mem_univ (z i).g))
    exact ⟨⟨g, hg⟩, hg'⟩
  choose g hg using hcov
  let f (i : s) := ((⌊logPrime i / d⌋₊, a i), g i)
  have := htfin.fintype
  have hw : 0 ≤ wt d := fun i => mul_nonneg (pow_nonneg (exp_pos _).le _) (intWeight_nonneg _)
  obtain ⟨i, j, k, hij, hjk, eij, eik⟩ := collision (divergence hs)
    (fun i => by simp only [Pi.zero_apply]; positivity)
    (summable_dummy (summable_wt hd) hw) (fun _ => hw _) f
    (fun i => wt_bound hd (trace_bound (ha i)))
  have htime : StrictMono (fun l => (z l).t) := by
    intro i j h
    dsimp only
    rw [ht, ht]
    exact Real.log_lt_log (by exact_mod_cast i.val.property.pos) (Nat.cast_lt.mpr h)
  have hdist {i j : s} (h : i < j) (e : f i = f j) : dist (z j) (z i) < d := by
    simp only [f, Prod.mk.injEq] at e
    rw [z_dist_eq, ht, ht, max_lt_iff]
    refine ⟨log_dist hd h e.1.1, (dist_triangle_right _ _ (g i).val).trans_lt ?_⟩
    have he := hg j
    rw [← e.2] at he
    linarith [hg i]
  refine ⟨_, hz i, _, hz j, _, hz k, htime hij, htime hjk, hdist hij eij,
    hdist (hij.trans hjk) eik, _, re_eq (ht i) (ha i), ?_, ?_⟩
  · rw [show a i = a j from congrArg (fun p => p.1.2) eij]
    exact re_eq (ht j) (ha j)
  · rw [show a i = a k from congrArg (fun p => p.1.2) eik]
    exact re_eq (ht k) (ha k)

/-! ### Joint density theorem -/

private def integralTraces {G : QGroup} (H : Subgroup (Z G)) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
    ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a

private lemma small_shift {G : QGroup} {H : Subgroup (Z G)}
    (hi : integralTraces H) {s : Set (Z G)} (hs : s ∈ 𝓝 1) :
    ∃ v ∈ H, v ∈ s ∧ 0 < v.t := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨x, hx, y, hy, -, -, hxy, -, hd, -⟩ := triple hi hd
  refine ⟨_, H.mul_mem (H.inv_mem hx) hy, hsub ?_, by simpa [Z.t_mul, z_t_inv] using hxy⟩
  simpa [z_dist_trans] using hd

private def rp {G : QGroup} (z : Z G) : ℝ := (z.g : ℍ).re

private lemma continuous_rp {G : QGroup} : Continuous (rp (G := G)) :=
  continuous_quat_re.comp (continuous_subtype_val.comp Z.continuous_g)

private lemma rp_pair {G : QGroup} (z v : Z G) :
    rp (z * v) + rp (z * v⁻¹) = 2 * rp v * rp z :=
  qgroup_re_mul_pair z.g v.g

private def dgap {G : QGroup} (x : Z G) (c : ℝ) (z : Z G) : ℝ :=
  (rp z / c - exp (-z.t / 2)) / rp (x⁻¹ * z)

private lemma exp_pair_lt {G : QGroup} (z v : Z G) (hv : 0 < v.t) :
    2 * rp v * exp (-z.t / 2) <
      exp (-(z * v).t / 2) + exp (-(z * v⁻¹).t / 2) := by
  simp only [Z.t_mul, z_t_inv, neg_add, add_div, neg_neg, exp_add]
  rw [← mul_add, mul_comm]
  apply mul_lt_mul_of_pos_left _ (exp_pos _)
  have h : rp v ≤ 1 := qgroup_re_le_one _
  linarith [add_one_lt_exp (show v.t / 2 ≠ 0 by positivity), add_one_le_exp (-v.t / 2)]

private lemma dgap_pair {G : QGroup} (x : Z G) (c : ℝ) (z v : Z G)
    (h : 0 < rp (x⁻¹ * z))
    (hp : 0 < rp (x⁻¹ * (z * v)))
    (hn : 0 < rp (x⁻¹ * (z * v⁻¹)))
    (hv : 0 < v.t)
    (mp : dgap x c z ≤ dgap x c (z * v))
    (mn : dgap x c z ≤ dgap x c (z * v⁻¹)) : False := by
  have e : dgap x c z * rp (x⁻¹ * z) = rp z / c - exp (-z.t / 2) :=
    div_mul_cancel₀ _ h.ne'
  have sum := add_le_add ((le_div_iff₀ hp).mp mp) ((le_div_iff₀ hn).mp mn)
  rw [← mul_add, ← mul_assoc x⁻¹ z v, ← mul_assoc x⁻¹ z v⁻¹, rp_pair,
    mul_left_comm, e, sub_add_sub_comm, ← add_div, rp_pair] at sum
  rw [mul_sub, ← mul_div_assoc] at sum
  linarith only [sum, exp_pair_lt z v hv]

private lemma dgap_zero {G : QGroup} {x z : Z G} {c : ℝ} (hc : c ≠ 0)
    (h : (z.g : ℍ).re = c * exp (-z.t / 2)) : dgap x c z = 0 := by
  simp [dgap, rp, h, hc]

private lemma no_min {G : QGroup} {H : Subgroup (Z G)}
    (hi : integralTraces H) {s : Set (Z G)} {x z : Z G} {c : ℝ}
    (hz : z ∈ H) (hs : s ∈ 𝓝 z)
    (hpos : ∀ w ∈ (H : Set (Z G)) ∩ s, 0 < rp (x⁻¹ * w))
    (hmin : IsMinOn (dgap x c) ((H : Set (Z G)) ∩ s) z) : False := by
  let := isTopologicalGroup_Z G
  have he : ∀ᶠ v : Z G in 𝓝 1, z * v ∈ s ∧ z * v⁻¹ ∈ s := by
    apply Eventually.and
    · exact (continuous_const.mul continuous_id).continuousAt.eventually (by simpa)
    · exact (continuous_const.mul continuous_id.inv).continuousAt.eventually (by simpa)
  obtain ⟨v, hvs, ⟨hp, hn⟩, hv⟩ := small_shift hi he
  have hp' : z * v ∈ (H : Set (Z G)) ∩ s := ⟨H.mul_mem hz hvs, hp⟩
  have hn' : z * v⁻¹ ∈ (H : Set (Z G)) ∩ s := ⟨H.mul_mem hz (H.inv_mem hvs), hn⟩
  exact dgap_pair x c z v (hpos _ ⟨hz, mem_of_mem_nhds hs⟩) (hpos _ hp') (hpos _ hn') hv
    (hmin hp') (hmin hn')

private def isolated {G : QGroup} (H : Subgroup (Z G)) : Prop :=
  ∀ᶠ z in 𝓝 (1 : Z G), z ∈ H → Z.t z = 0 → z = 1

private lemma branch {G : QGroup} {H : Subgroup (Z G)}
    (hc : IsClosed (H : Set (Z G))) (hi : isolated H) :
    ∃ r > 0, ∃ δ > 0,
      (∀ u : Z G, dist u 1 ≤ r → 0 < rp u) ∧
      (∀ x : Z G, Set.InjOn Z.t ((H : Set (Z G)) ∩ closedBall x r)) ∧
      (∀ u ∈ H, dist u 1 ≤ r → |Z.t u| < δ → dist u 1 < r) := by
  let := isTopologicalGroup_Z G
  have hp : ∀ᶠ u : Z G in 𝓝 1, 0 < rp u :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_rp).mem_nhds
      (show (0 : ℝ) < rp (1 : Z G) by simp [rp])
  obtain ⟨a, ha, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hi hp)
  let r := a / 2
  have hr : 0 < r := half_pos ha
  have hra : r ≤ a := half_le_self ha.le
  have hs := ((isCompact_sphere (1 : Z G) r).inter_left hc).image Z.continuous_t
  have hn : 0 ∉ Z.t '' ((H : Set (Z G)) ∩ sphere 1 r) := by
    rintro ⟨u, ⟨hu, he⟩, ht⟩
    rw [mem_sphere] at he
    have := (h (he.le.trans hra)).1 hu ht
    exact hr.ne (by simpa [this] using he)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp (hs.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨r, hr, δ, hδ, fun u hu => (h (hu.trans hra)).2, ?_, ?_⟩
  · rintro x y ⟨hy, dy⟩ z ⟨hz, dz⟩ he
    have hd : dist (y⁻¹ * z) 1 ≤ a := by
      rw [z_dist_trans]
      rw [mem_closedBall] at dy dz
      exact (dist_triangle_right z y x).trans (by dsimp [r] at *; linarith)
    have e := (h hd).1 (H.mul_mem (H.inv_mem hy) hz) (by simp [Z.t_mul, z_t_inv, he])
    exact inv_mul_eq_one.mp e
  · intro u hu hd ht
    refine hd.lt_of_ne fun he => ?_
    exact hδ' (show u.t ∈ ball 0 δ by simpa) ⟨u, ⟨hu, he⟩, rfl⟩

private lemma near_pair {G : QGroup} {H : Subgroup (Z G)}
    (hc : IsClosed (H : Set (Z G))) (hi : integralTraces H)
    (hiso : isolated H) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ H, ∃ z ∈ H, Z.t z - Z.t x ∈ Ioo 0 ε ∧
      (x.g : ℍ).re = 0 ∧ (z.g : ℍ).re = 0 := by
  let := isTopologicalGroup_Z G
  obtain ⟨r, hr, δ, hδ, hpos, hinj, hbd⟩ := branch hc hiso
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, dy, dz, c, ex, ey, ez⟩ :=
    triple hi (lt_min hr (lt_min hδ hε))
  have hshort : z.t - x.t < min δ ε :=
    lt_of_le_of_lt (le_abs_self _) (by
      simpa [z_dist_eq, Real.dist_eq] using
        lt_of_le_of_lt (show dist z.t x.t ≤ dist z x by rw [z_dist_eq]; exact le_max_left _ _)
          (lt_min_iff.mp dz).2)
  refine ⟨x, hx, z, hz, ⟨sub_pos.mpr (hxy.trans hyz), (lt_min_iff.mp hshort).2⟩, ?_⟩
  by_cases hzero : c = 0
  · simp [ex, ez, hzero]
  exfalso
  let s := closedBall x r ∩ (Z.t ⁻¹' Icc x.t z.t)
  let K := (H : Set (Z G)) ∩ s
  have hp (w : Z G) (hw : w ∈ K) := hpos (x⁻¹ * w) (by rw [z_dist_trans]; exact hw.2.1)
  have bad (w : Z G) (hw : w ∈ K) (hm : IsMinOn (dgap x c) K w)
      (hl : x.t < w.t) (hu : w.t < z.t) : False := by
    have d : dist w x < r := by
      rw [← z_dist_trans]
      apply hbd _ (H.mul_mem (H.inv_mem hx) hw.1) (by rw [z_dist_trans]; exact hw.2.1)
      rw [Z.t_mul, z_t_inv, abs_lt]
      constructor <;> linarith only [hl, hu, hδ, (lt_min_iff.mp hshort).1]
    exact no_min hi hw.1 (inter_mem (closedBall_mem_nhds_of_mem d)
      (Z.continuous_t.continuousAt (Icc_mem_nhds hl hu))) hp hm
  have hy' : y ∈ K := ⟨hy, (lt_min_iff.mp dy).1.le, hxy.le, hyz.le⟩
  apply bad y hy' _ hxy hyz
  have hK : IsCompact K := ((isCompact_closedBall x r).inter_right
    (isClosed_Icc.preimage Z.continuous_t)).inter_left hc
  have hgap : ContinuousOn (dgap x c) K := by
    unfold dgap
    exact ContinuousOn.div
      (((continuous_rp.div_const c).sub
        (Real.continuous_exp.comp (Z.continuous_t.neg.div_const 2))).continuousOn)
      (continuous_rp.comp (continuous_const.mul continuous_id)).continuousOn
      (fun w hw => (hp w hw).ne')
  obtain ⟨w, hw, hm⟩ := hK.exists_isMinOn ⟨y, hy'⟩ hgap
  have ew : dgap x c w = 0 := by
    rcases hw.2.2.1.eq_or_lt with he | hl
    · rw [← hinj x ⟨hx, mem_closedBall_self hr.le⟩ ⟨hw.1, hw.2.1⟩ he]
      exact dgap_zero hzero ex
    rcases hw.2.2.2.eq_or_lt with he | hu
    · rw [hinj x ⟨hw.1, hw.2.1⟩ ⟨hz, (lt_min_iff.mp dz).1.le⟩ he]
      exact dgap_zero hzero ez
    exact (bad _ hw hm hl hu).elim
  intro v hv
  rw [dgap_zero hzero ey, ← ew]
  exact hm hv

private lemma tau_four {G : QGroup} {H : Subgroup (Z G)}
    {z : Z G} (hz : z ∈ H) (he : (z.g : ℍ).re = 0) :
    Z.tau (4 * z.t) ∈ H := by
  have h := H.mul_mem hz hz
  convert H.mul_mem h h using 1
  refine z_ext ?_ (Subtype.ext ?_)
  · simp only [z_tau_t, Z.t_mul]; ring
  · simp only [z_tau_g, Z.g_mul]
    change (1 : ℍ) = (z.g : ℍ) * z.g * (z.g * z.g)
    rw [show (z.g : ℍ) * z.g * (z.g * z.g) = (z.g : ℍ) ^ 2 * (z.g : ℍ) ^ 2 by
      simp only [pow_two], qgroup_sq_of_re_zero _ he]
    simp

private lemma isolated_case {G : QGroup} {H : Subgroup (Z G)}
    (hc : IsClosed (H : Set (Z G))) (hi : integralTraces H)
    (hiso : isolated H) (t : ℝ) : Z.tau t ∈ H := by
  let S : AddSubgroup ℝ :=
    { carrier := {x | Z.tau x ∈ H}, zero_mem' := H.one_mem, add_mem' := fun {x y} hx hy => by
        change Z.tau x ∈ H at hx; change Z.tau y ∈ H at hy
        change Z.tau (x + y) ∈ H; rw [z_tau_add]; exact H.mul_mem hx hy
      neg_mem' := fun {x} hx => by
        change Z.tau x ∈ H at hx; change Z.tau (-x) ∈ H
        rw [z_tau_neg]; exact H.inv_mem hx }
  have hd : Dense (S : Set ℝ) := by
    apply S.dense_of_not_isolated_zero
    intro ε hε
    obtain ⟨x, hx, z, hz, ⟨hl, hu⟩, ex, ez⟩ := near_pair hc hi hiso (show 0 < ε / 4 by positivity)
    exact ⟨4 * z.t - 4 * x.t, S.sub_mem (tau_four hz ez) (tau_four hx ex), by linarith, by linarith⟩
  have hs : IsClosed (S : Set ℝ) :=
    hc.preimage (continuous_z_mk continuous_id continuous_const)
  exact hs.closure_subset (hd t)

theorem density {G : QGroup} {H : Subgroup (Z G)}
    (hc : IsClosed (H : Set (Z G)))
    (ht : ∀ t : ℝ, ∃ z ∈ H, Z.t z = t)
    (hg : ∀ K : QGroup, (∀ z ∈ H, (z.g : ℍ) ∈ K) → G ≤ K)
    (hi : ∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    H = ⊤ := by
  let inj : G →* Z G :=
    { toFun := Z.mk 0
      map_one' := rfl
      map_mul' := fun _ _ => z_ext (by simp [Z.t_mul]) rfl }
  have hc' : IsClosed (H.comap inj : Set G) :=
    hc.preimage (continuous_z_mk continuous_const continuous_id)
  let K := qgroup_ofClosed (H.comap inj) hc'
  have hk (g : G) : (g : ℍ) ∈ K ↔ Z.mk 0 g ∈ H := qgroup_coe_mem_ofClosed _ hc' g
  suffices pure : ∀ t, Z.tau t ∈ H by
    have le : G ≤ K := by
      apply hg
      intro z hz
      apply (hk _).mpr
      convert H.mul_mem (pure (-z.t)) hz using 1
      exact z_ext (by simp [Z.t_mul, z_tau_t]) (by simp [Z.g_mul, z_tau_g])
    apply top_unique
    intro z _
    convert H.mul_mem (pure z.t) ((hk z.g).mp (le z.g.property)) using 1
    exact z_ext (by simp [Z.t_mul, z_tau_t]) (by simp [Z.g_mul, z_tau_g])
  cases finite_or_infinite K with
  | inl hf =>
    apply isolated_case hc hi
    have hp : IsOpen ((K : Set ℍ) \ {1})ᶜ :=
      ((Set.toFinite _).sdiff).isClosed.isOpen_compl
    have hev : ∀ᶠ z : Z G in 𝓝 1, (z.g : ℍ) ∈ ((K : Set ℍ) \ {1})ᶜ :=
      (continuous_subtype_val.comp Z.continuous_g).continuousAt (hp.mem_nhds (by simp))
    filter_upwards [hev] with z hz hm he
    refine z_ext he (Subtype.ext ?_)
    by_contra hn
    exact hz ⟨(hk _).mpr (by rwa [← he]), hn⟩
  | inr _ =>
    intro t
    obtain ⟨z, hz, he⟩ := ht (t / 4)
    obtain ⟨k, hk0⟩ := qgroup_exists_re_mul_zero (G := K) z.g
    rcases k with ⟨_, g, h, rfl⟩
    change Z.mk 0 g ∈ H at h
    have hp := tau_four (H.mul_mem hz h) hk0
    simpa [Z.t_mul, he, show 4 * (t / 4) = t by ring] using hp

end Conjectures.Bsd.StFinishDensity

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.FlagCodes.HighProbability
import GaussianModel.Foundations.Motives.PolynomialValues.Defs
import GaussianModel.Foundations.Motives.Averages.Basic
import GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity
import GaussianModel.Foundations.Motives.Reductions.Automorphisms
import GaussianModel.Foundations.Motives.Reductions.Order
import GaussianModel.Foundations.Motives.FlagCodes.LimitGroup

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set Galois GaussianFoundations.Flag
open Integers (PrimePlace placesOver Acts locDist)
variable {L : Lin} [World L] {Z : Flow} {N : SubField L} (ρ : Acts Z N) {y z : L.SubspaceFlag} {u u' : Z} {ε : ℝ}

open Classical in
def move (u : Z) (y : L.SubspaceFlag) : L.SubspaceFlag := if h : y.In (N ·) then ⟨fun t => ρ u (y t), fun _ _ l => (ρ u).mono (h _) (h _) (y.antitone l),
  y.law, inferInstance, y.law_univ, fun t => (y.law_Ici t).trans ((ρ u).rk_eq (h t)).symm, y.memLp⟩ else y

variable {ρ}

theorem move_apply (h : y.In (N ·)) (t) : move ρ u y t = ρ u (y t) := by rw [move, dif_pos h]; rfl
theorem move_in (h : y.In (N ·)) : (move ρ u y).In (N ·) := fun t => move_apply h t ▸ ρ.mem u (h t)

theorem move_move (h : y.In (N ·)) : move ρ u' (move ρ u y) = move ρ (u * u') y :=
  Flag.ext fun t => by rw [move_apply (move_in h), move_apply h, move_apply h, ρ.mul_apply _ _ (h t)]

theorem law_move (h : y.In (N ·)) : (move ρ u y).law = y.law := law_eq _ fun t => by rw [move_apply h, law_Ici]; exact ((ρ u).rk_eq (h t)).symm

theorem d2_move (h : y.In (N ·)) (k : z.In (N ·)) : d2 (move ρ u y) (move ρ u z) = d2 y z := by
  rw [d2, d2, joint_eq _ _ (J := joint y z) fun s t => ?_]
  rw [joint_quadrant, move_apply h, move_apply k]
  exact ((ρ u).rk_eq (N.inf (h s) (k t))).symm.trans (congrArg rk ((ρ u).map_inf (h s) (k t)))

theorem exists_steps (ρ : Acts Z N) (h : y.In (N ·)) (e : 0 < ε) : ∃ z : L.SubspaceFlag, z.In (N ·) ∧ z.IsFinite ∧ d2 z y ≤ ε ∧ ∃ b > 0, z.LawSupportedIn (Icc (-b) b) ∧
    ∃ δ > 0, ∀ (u) (d : L.Sub Unit → L.Sub Unit → ℝ), (∀ X Y, d X Y ≤ dist X Y) → (∀ t, d (z t) (ρ u (z t)) ≤ δ) →
      (b - -b) * (2 * ∫ t, d (z t) (move ρ u z t)) ≤ ε ^ 2 := by
  obtain ⟨z, f, d, -, -, i⟩ := exists_isFinite y e
  have n := i _ (isLat_class N.toClass) h
  obtain ⟨S, s⟩ := f.exists_finset_lawSupportedIn
  obtain ⟨b, p, l⟩ := S.finite_toSet.isBounded.subset_closedBall_lt 0 0
  have s : z.LawSupportedIn (Icc (-b) b) := s.mono (by simpa [Real.closedBall_eq_Icc] using l)
  refine ⟨z, n, f, d, b, p, s, ε ^ 2 / (8 * b ^ 2), by positivity, fun u d l k => ?_⟩
  suffices ∫ t, d (z t) (move ρ u z t) ≤ (b + b) * (ε ^ 2 / (8 * b ^ 2)) by rw [sub_neg_eq_add]; grw [this]; field_simp; norm_num
  by_cases i : Integrable fun t => d (z t) (move ρ u z t)
  swap; · rw [integral_undef i]; positivity
  refine (integral_mono (g := (Icc (-b) b).indicator fun _ => ε ^ 2 / (8 * b ^ 2)) i (by simp [integrable_indicator_iff]) fun t => ?_).trans_eq
    (by simp [p.le])
  rw [lawSupportedIn_Icc_iff] at s
  simp only [move_apply n, indicator_apply]; split_ifs with m
  · exact k t
  refine (l ..).trans ?_
  obtain m | m := not_and_or.1 m
  · simp [top_unique (s.1 ▸ z.antitone (le_of_not_ge m))]
  · simp [s.2 t (not_le.1 m)]

theorem lawSupportedIn_move {S} (h : y.In (N ·)) (s : y.LawSupportedIn S) : (move ρ u y).LawSupportedIn S := by rwa [LawSupportedIn, law_move h]

theorem continuous_move (h : y.In (N ·)) : Continuous fun u => Sq.mk (move ρ u y) := Metric.continuous_iff'.2 fun a ε e => by
  obtain ⟨z, n, f, d, b, p, s, δ, q, k⟩ := exists_steps ρ (move_in (ρ := ρ) (u := a) h) (ε := ε / 4) (by positivity)
  filter_upwards [((continuous_const_mul a⁻¹).tendsto' a 1 (by simp)).eventually ((f.eventually_all (p := fun X u => dist (ρ u X) X < δ)).2 (forall_mem_range.2 fun t =>
    Metric.tendsto_nhds.1 ((ρ.continuous (n t)).tendsto' 1 _ (ρ.one_apply (n t))) δ q))] with u c
  have l := k (a⁻¹ * u) dist (fun _ _ => le_rfl) fun t => (dist_comm ..).trans_le (c _ ⟨t, rfl⟩).le
  rw [(integrates_dist ..).eq] at l
  have := le_of_sq_le_sq ((d2_sq_le_dist s (lawSupportedIn_move (ρ := ρ) (u := a⁻¹ * u) n s)).trans (by nlinarith : _ ≤ (ε / 4) ^ 2)) (by positivity)
  have m := d2_move (ρ := ρ) (u := a⁻¹ * u) n (move_in (ρ := ρ) (u := a) h)
  rw [move_move h, mul_inv_cancel_left] at m
  have t := dist_triangle4 (Sq.mk (move ρ a y)) ⟨z⟩ ⟨move ρ (a⁻¹ * u) z⟩ ⟨move ρ u y⟩
  rw [dist_comm]; simp only [Sq.dist_eq] at t ⊢; linarith [d2_comm z (move ρ a y)]

variable (Z) in
structure Line where
  toFun : ℝ → Z
  continuous : Continuous toFun
  add (s t) : toFun (s + t) = toFun s * toFun t
  pos (ξ) : Z.pos (toFun ξ) = ξ

namespace Line
variable (l : Line Z)

def colours : Z →* Z.ker × Z.ker :=
  let c : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  c.prod (c.comp (.mk' (fun z => l.toFun (Z.pos z)) (by simp [l.add])))

def group : Subgroup (Z.ker × Z.ker) := l.colours.range.topologicalClosure

instance : CompactSpace l.group := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

def hom : Z →ₜ* l.group := ⟨l.colours.codRestrict _ fun z => subset_closure ⟨z, rfl⟩, .subtype_mk (.prodMk (Z.continuous_phase.subtype_mk _)
  ((Z.continuous_phase.comp (l.continuous.comp Z.continuous_pos)).subtype_mk _)) _⟩

variable (ρ) in
def Holds (Y : ℝ → L.SubspaceFlag) : Prop := (Y 0).In (N ·) ∧ ∀ ξ, move ρ (l.toFun ξ) (Y 0) = Y ξ

end Line

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {F : Frobenii D} (T : CurveInverseLimit F ρ) {l : Line Z} {γ : GalQ →* Aut L}

variable (D) in
def smallThicknessLargePrimeFilter : Filter ((ℝ × Nat.Primes) × L.Place) := probably ((𝓝[>] 0).curry cofinite) (placesOver D ·.2)

variable (D) in
abbrev thinDist (x : (ℝ × Nat.Primes) × L.Place) : L.SubspaceFlag → L.SubspaceFlag → ℝ := rampDist x.2 (x.1.1 * Real.log x.1.2 * D.ord x.1.2 x.2)

variable [Averages L]

theorem abs_rampDist_sub (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ rampDist v a y y' + rampDist v a z z' := by
  have t := rampDist_triangle (L := L) v a; have c := rampDist_comm (L := L) v a
  rw [abs_le]; constructor <;> linarith [t y y' z, t y' z' z, t y' y z', t y z z', c y y', c z z']

theorem abs_rampDist_sub_le (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ d2 y y' + d2 z z' :=
  (abs_rampDist_sub ..).trans (add_le_add (rampDist_le_l2Dist ..) (rampDist_le_l2Dist ..))

variable [Stepanov L]

end GaussianFoundations.Motives.Arms

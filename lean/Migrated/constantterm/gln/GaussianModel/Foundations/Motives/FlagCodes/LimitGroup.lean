-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Reductions.Tower
import GaussianModel.Foundations.Motives.Reductions.Order
import GaussianModel.Foundations.Motives.PolynomialValues.Defs
import GaussianModel.Foundations.Motives.FlagCodes.HighProbability
import GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set Galois
open Integers (PrimePlace placesOver window most HoldsForMostPlaces primesIn mem_primesIn window_apply weight_pos most_iff Acts locDist)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {Q : PrimePlace L → Prop} {θ : PrimePlace L → Z}

theorem Arms.exists_near (pos : ∀ ω, Z.pos (θ ω) = Real.log ω.1) (e : Equidistributed D θ) (h : ∀ᶠ ω in most D, Q ω) {U : Set Z} (o : IsOpen U) {u} (m : u ∈ U) :
    ∀ᶠ t in atTop, ∃ ω, Q ω ∧ Z.real (-t) * θ ω ∈ U := by
  obtain ⟨f, one, zero, c, b⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := u))
    (o.inter ((isOpen_Ioo (a := Z.pos u - 1) (b := Z.pos u + 1)).preimage Z.continuous_pos)).isClosed_compl (by simpa)
  have p : 0 < ∫ z, f z := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c (fun z => (b z).1) (x := u) (by simp [one rfl])
  filter_upwards [(((most_iff.2 h 2).comp (tendsto_atTop_add_const_right _ (Z.pos u - 1) tendsto_id)).eventually_lt
    (ENNReal.tendsto_ofReal (e f f.continuous c)) (by simpa))] with t l
  by_contra! n
  have k ω (h : f (Z.real (-t) * θ ω) ≠ 0) : ¬Q ω ∧ Z.pos (θ ω) ∈ Ico (t + (Z.pos u - 1)) (t + (Z.pos u - 1) + 2) := by
    obtain ⟨a, b, c⟩ := not_not.1 (mt (@zero _) h)
    simp only [Z.pos_mul, Z.pos_real] at b c
    exact ⟨fun q => n ω q a, by linarith, by linarith⟩
  refine l.not_ge ?_
  rw [Function.comp, window_apply, tsum_eq_sum (s := primesIn 2 (t + (Z.pos u - 1))) fun p m => ?_]
  · refine (Finset.le_sum_of_subadditive _ (by simp) (fun _ _ => ENNReal.ofReal_add_le) ..).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [ENNReal.ofReal_mul (weight_pos p).le]
    exact mul_le_mul_right (integral_le_measure (fun _ _ => (b _).2) fun v q => (not_not.1 fun h => q (k _ h).1).le) _
  · have this v : f (Z.real (-t) * θ (p, v)) = 0 := not_not.1 fun h => m (mem_primesIn.2 (pos (p, v) ▸ (k _ h).2))
    simp [this]

variable (D) in
def Spreads (θ : PrimePlace L → Z) : Prop := ∀ Q ∈ most D, ∀ V ∈ 𝓝 1, ∀ᶠ t in atTop, ∀ z, Z.pos z = t → ∃ ω ∈ Q, z⁻¹ * θ ω ∈ V

theorem Equidistributed.spreads (e : Equidistributed D θ) (pos : ∀ ω, Z.pos (θ ω) = Real.log ω.1) : Spreads D θ := fun Q q V v => by
  obtain ⟨ε, p, b⟩ := Metric.mem_nhds_iff.1 v
  obtain ⟨s, -, fin, net⟩ := Z.isCompact_ker.finite_cover_balls (half_pos p)
  filter_upwards [fin.eventually_all.2 fun g _ => Arms.exists_near pos e q Metric.isOpen_ball (Metric.mem_ball_self (x := g) (half_pos p))]
  rintro _ h z rfl
  obtain ⟨g, m, d⟩ := mem_iUnion₂.1 (net (Z.pos_phase z))
  refine (h g m).imp fun ω => .imp_right fun l => b ?_
  rw [Metric.mem_ball, ← dist_mul_left (Z.phase z), mul_one]; nth_rw 1 [Z.phase_apply]; rw [mul_assoc, mul_inv_cancel_left]
  linarith [dist_triangle_right (Z.real (-Z.pos z) * θ ω) (Z.phase z) g, l.out, d.out]

theorem Spreads.near (s : Spreads D θ) (h : ∀ᶠ ω in most D, Q ω) {U : Set Z} (o : IsOpen U) {u} (m : u ∈ U) :
    ∀ᶠ t in atTop, ∃ ω, Q ω ∧ Z.real (-t) * θ ω ∈ U :=
  ((tendsto_atTop_add_const_right _ (Z.pos u) tendsto_id).eventually (s _ h _ ((o.preimage (continuous_const_mul u)).mem_nhds (by simpa)))).mono
    fun t k => (k (Z.real t * u) (by simp)).imp fun _ => .imp_right (by simp [mul_assoc, Z.real_neg])

structure CurveInverseLimit (F : Frobenii D) {N : SubField L} (ρ : Acts Z N) where
  frob : PrimePlace L → Z
  measurable_frob : Measurable frob
  pos_frob (x) : Z.pos (frob x) = Real.log x.1
  spreads : Spreads D frob
  isCode {X : L.Sub Unit} : N X → IsCode D frob fun z => ρ z X
  curves {V : Set Z} : V ∈ 𝓝 1 → ∃ (Z' : Flow) (q : Onto Z Z') (C : Curve D Z'), (∀ u, q u = 1 → u ∈ V) ∧
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, C.frob (p, v) = q (frob (p, v))
  galois : Z →ₜ* GalQ
  galois_frob {U : Set GalQ} : U ∈ 𝓝 1 → ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, galois (frob (p, v)) / F (p, v) ∈ U

variable {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} {X : L.Sub Unit} {ε : ℝ}

omit [Sheaves L] [Places L] in
theorem Arms.near_fixed (ρ : Acts Z N) (q : Onto Z Z') (n : N X) (h : ∀ u, q u = 1 → dist X (ρ u X) ≤ ε) :
    ∃ Y, N Y ∧ dist X Y ≤ 2 * ε ∧ ∀ u, q u = 1 → ρ u Y = Y := by
  have : CompactSpace q.hom.toMonoidHom.ker := isCompact_iff_compactSpace.1 (q.isProperMap.isCompact_preimage isCompact_singleton)
  let α : Action q.hom.toMonoidHom.ker N.lin := ⟨fun g => (N.toLin.comp (ρ g) fun _ _ _ => ρ.mem g).toSitedFieldEmbedding, by simp [ρ.one_apply],
    by intros; simp [ρ.mem], fun X => N.toLin.continuous (fun _ => ρ.mem _ (N.incl_mem X)) ((ρ.continuous (N.incl_mem X)).comp continuous_subtype_val)⟩
  have e g (X : N.lin.Sub Unit) : N.incl (α g X) = ρ g (N.incl X) := by simp [α, ρ.mem]
  obtain ⟨X, rfl⟩ := N.exists_incl n
  obtain ⟨Y, y, d⟩ := α.near_fixed (X := X) (ε := ε) fun g => by simpa [← e] using h g g.2
  exact ⟨N.incl Y, N.incl_mem Y, by simpa, fun u k => by rw [← e ⟨u, k⟩, α.fixed_apply.1 y]⟩

namespace CurveInverseLimit
variable (T : CurveInverseLimit F ρ)

end CurveInverseLimit
end GaussianFoundations.Motives

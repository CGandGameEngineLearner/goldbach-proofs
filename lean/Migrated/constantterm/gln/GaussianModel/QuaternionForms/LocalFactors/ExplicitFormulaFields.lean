-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.LocalFactors.Stabilisers
import GaussianModel.QuaternionForms.LocalFactors.FunctionalEquation
import GaussianModel.QuaternionForms.Cone.StandardRepresentation.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone
open GaussianFoundations (Flow)
variable {K L G V : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {α : Translations K Flow.line}
  {β : Translations L (Flow.line × G)} {i : K →ₒ L} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : Representation ℂ G V}

theorem IsUnitaryRep.integral_trace (u : IsUnitaryRep π) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∫ g, (π g).trace ℂ V ∂μ = Module.finrank ℂ π.invariants := by
  have i := Factors.integrable μ (continuous_clm_apply (f := fun g => (π g).toContinuousLinearMap) |>.2 u.continuous)
  refine ((LinearMap.trace ℂ V ∘ₗ ContinuousLinearMap.coeLM ℂ).toContinuousLinearMap.integral_comp_comm i).trans (LinearMap.IsProj.trace ⟨fun x g => ?_, fun x m => ?_⟩)
  all_goals simp only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.integral_apply i]
  · exact ((π g).toContinuousLinearMap.integral_comp_comm (i.apply_continuousLinearMap x)).symm.trans (.trans (by simp) (integral_mul_left_eq_self _ g))
  · simp [m _]

theorem IsUnitaryRep.exists_matrices (u : IsUnitaryRep π) : ∃ (n : ℕ) (m : Module.End ℂ V ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (H : Type) (_ : Group H)
    (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : TopologicalSpace.MetrizableSpace H) (f : G →ₜ* H)
    (r : H →ₜ* Matrix.unitaryGroup (Fin n) ℂ), Surjective f ∧ ∀ g, r (f g) = m (π g) := by
  obtain ⟨n, ⟨B⟩⟩ : ∃ n, Nonempty (OrthonormalBasis (Fin n) ℂ V) := ⟨_, ⟨stdOrthonormalBasis ℂ V⟩⟩
  obtain ⟨f, e⟩ : ∃ f : G →* Matrix.unitaryGroup (Fin n) ℂ, ∀ g, f g = (π g).toMatrixAlgEquiv B.toBasis :=
    ⟨((LinearMap.toMatrixAlgEquiv B.toBasis).toMonoidHom.comp π).codRestrict _ fun g =>
      (LinearIsometry.toLinearIsometryEquiv ⟨π g, u.norm g⟩ rfl).toMatrix_mem_unitaryGroup B B, fun _ => rfl⟩
  have c : Continuous f := continuous_induced_rng.2 (continuous_matrix fun a b => by
    simpa [e, LinearMap.toMatrixAlgEquiv_apply, B.repr_apply_apply] using continuous_const.inner (𝕜 := ℂ) (u.continuous (B b)))
  have : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → ℂ))
  exact ⟨n, _, f.range, _, _, inferInstance, isCompact_iff_compactSpace.1 (isCompact_range c), (IsEmbedding.subtypeVal.comp .subtypeVal).metrizableSpace,
    ⟨f.rangeRestrict, c.subtype_mk _⟩, ⟨f.range.subtype, continuous_subtype_val⟩, f.rangeRestrict_surjective, e⟩

namespace Translations

theorem Extends.exists_rep (x : β.Extends α i (.fst _ G)) (u : IsUnitaryRep π) : ∃ (Z : Flow) (q : _ →ₜ* Z) (_ : Level α β i q) (ρ : GaussianFoundations.Zeros.URep Z),
    (∀ σ, ρ.char (q σ) = (π σ.2).trace ℂ V) ∧ ∫ g, ρ.char g ∂GaussianFoundations.Zeros.haar Z = Module.finrank ℂ π.invariants := by
  obtain ⟨n, m, H, _, _, _, _, _, f, r, onto, eq⟩ := u.exists_matrices
  let Z := Flow.prod H
  let q : Flow.line × G →ₜ* Z := .prodMap (.id _) f
  let ρ : GaussianFoundations.Zeros.URep Z := ⟨Fin n, (Submonoid.subtype _).comp (r.1.comp (Flow.snd H).1), continuous_subtype_val.comp (r.2.comp continuous_snd),
    fun z => congrArg Subtype.val (map_inv r z.2), fun _ => congrArg Subtype.val (map_one r)⟩
  let π' : Representation ℂ Z.ker V := m.symm.toMonoidHom.comp (ρ.hom.comp Z.ker.subtype)
  have e (g) : π' ⟨q (1, g), rfl⟩ = π g := m.symm_apply_eq.2 (eq g)
  have s : Surjective fun g => (⟨q (1, g), rfl⟩ : Z.ker) := fun z => (onto z.1.2).imp fun _ e => Subtype.ext (Prod.ext z.2.symm e)
  have tr (σ) : ρ.char (q σ) = (π σ.2).trace ℂ V := (congrArg Matrix.trace (eq σ.2)).trans
    ((Matrix.trace_toLin'_eq _).symm.trans (LinearMap.trace_map (m.trans Matrix.toLinAlgEquiv') _))
  refine ⟨Z, q, (x.exists_fixed q (surjective_id.prodMap onto) fun _ => rfl).choose, ρ, tr, ?_⟩
  rw [show π.invariants = π'.invariants by ext; simp only [Representation.mem_invariants, s.forall, e],
    ← IsUnitaryRep.integral_trace (π := π') ⟨s.forall.2 fun g => e g ▸ u.norm g, fun y =>
      (LinearMap.applyₗ (R := ℂ) y ∘ₗ m.symm.toLinearMap).continuous_of_finiteDimensional.comp (ρ.continuous.comp continuous_subtype_val)⟩ (GaussianFoundations.Zeros.haar Z)]
  exact congrArg _ (funext (s.forall.2 fun g => e g ▸ tr (1, g)))

theorem Place.exists_spot [α.Integral] (o : α.Place) : ∃ v, o.IsOver v := α.arithmetic.choose_spec.exists_spot o

namespace Hypothesis
variable [α.Integral] (H : α.Hypothesis) {o : α.Place} {C : o.Completion} {p : Nat.Primes}
include H

theorem largest (C : o.Completion) (h : o.IsOver p) : Nonempty (Largest C) := H.nonempty_largest C h (H.infinity.exists_half_prime C h)

theorem exists_product (T : Largest C) (h : o.IsOver p) : ∃ w : T.M.G ≃ₜ* WeilGroup p × S3, ∀ σ, (w σ).2 = T.Y.rot σ ∧ WeilGroup.weilToQuaternion (w σ) = T.Y.u σ :=
  let ⟨X, k⟩ := H.eventually_product C h
  let ⟨w, _, e, _⟩ := k _ (T.localisation X) _ _ T.obeys T.bot; ⟨w, fun σ => ⟨(e σ).1, (e σ).2.1⟩⟩

theorem localGroups : α.LocalGroups := by
  obtain ⟨κ, A⟩ := α.arithmetic
  have := A.closed
  refine ⟨fun z n => (A.curve.some.exists_place n).imp fun o e => ⟨e, ?_⟩, ?_, fun p => ?_, A.nonempty_completion,
    fun C => ⟨C.disc.exists_disc_agrees.nonempty, fun M => let ⟨Δ, _⟩ := exists_obeys M; ⟨Δ.exists_disc_agrees.nonempty, ⟨Δ⟩⟩⟩, fun {o} C => ?_, fun C h => ?_, fun C p h => ?_⟩
  · obtain ⟨_ | p, h⟩ := o.exists_spot; exacts [.inl h, .inr ⟨p, h⟩]
  · obtain ⟨o, h⟩ := A.exists_place none
    refine ⟨o, h, fun o' k => ?_⟩
    obtain ⟨t, rfl⟩ := A.conjugate h k
    obtain ⟨σ, rfl⟩ := Spot.line h t
    exact Place.ext fun a => (Place.smul_apply ..).trans (σ.2 a)
  · obtain ⟨o, h⟩ := A.exists_place p
    exact ⟨o, fun o' => ⟨A.conjugate h, fun ⟨t, e⟩ => e ▸ h.smul t⟩⟩
  · suffices ∃ M : C.S.Covering, M.HasHalf from this.imp fun M h N l _ _ => h.bot l
    obtain ⟨_ | p, h⟩ := o.exists_spot; exacts [H.infinity.exists_half C h, H.infinity.exists_half_prime C h]
  · obtain ⟨T, w, -, e⟩ := exists_largest_infinity C H.infinity h
    exact ⟨T.M, w, T.top, ⟨_, _, T.obeys, T.bot, e⟩, T.M.algClosed ⟨Place.pos_injective _, Spot.line h⟩ T.top⟩
  obtain ⟨T⟩ := H.largest C h
  obtain ⟨w, e⟩ := H.exists_product T h
  exact ⟨T.M, w, T.top, _, _, T.obeys, T.bot, fun σ => (e σ).2⟩

theorem injective [AlgClosed L] {T : Largest C} (f : Embedding β i T) {v} (h : o.IsOver v) (k : α.HasSpin v) : Injective f.ι :=
  (injective_iff_map_eq_one _).2 fun σ e => by
    obtain ⟨Z, X, κ, c, N, A, form, w, bad⟩ := k
    have rot := Shape.rot_eq_one ((T.localisation X).image_ker h T.obeys A form w bad) (f.eq_one e _)
    obtain _ | p := v
    · obtain ⟨per, im⟩ := T.holds (eventually_image C h)
      obtain ⟨g, im⟩ := im _ _ T.obeys
      exact T.obeys.eq_one (Spot.line per) (im ▸ Spin.conjBy_pin_ne g) (by rw [← (T.localisation X).r.pos_map, f.eq_one e, pos_one]) (rot ▸ one_mem _)
    obtain ⟨X, k⟩ := H.eventually_product C h
    obtain ⟨-, -, -, one⟩ := k _ (T.localisation X) _ _ T.obeys T.bot
    exact one σ (f.eq_one e _) rot

end Hypothesis
end QuaternionForms.Translations

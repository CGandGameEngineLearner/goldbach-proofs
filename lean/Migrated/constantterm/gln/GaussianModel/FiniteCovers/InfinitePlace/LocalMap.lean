-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.InfinitePlace.LocalGroup
import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places
import GaussianModel.FiniteCovers.InfinitePlace.CrossingMeasureUnique
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import GaussianModel.QuaternionForms.LocalFactors.ThetaCodeField

namespace FiniteCoverTheory.Infinity
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Laurent MeasureTheory Set Filter
open QuaternionForms (CField OpsIn Translations Special WeilReal HasValue)
open QuaternionForms.Cone (Arithmetic)
open LanglandsGroupTheory (frob)
open Maass.Legs (CoverPoint)
open scoped ENNReal
variable {L L' Ω : Lin} [World L] [Large L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z}
  {K : Type} [CField K] {α : Translations K Flow.line} {X : α.Extension Z} {ψ : OpsIn X.L L} {κ : Measure Z} (k : ψ.PresentsCover N X.β)
include k

theorem exists_arithmetic : ∃ (L' : Lin) (_ : World L') (R : Realisation N L') (κ : Measure Z), R.curve.square.energy.Crosses κ ∧ Arithmetic X.β κ := by
  obtain ⟨L', _, R, κ, c, G⟩ := k.globalCurve
  obtain ⟨_, S, s, -⟩ := Motives.GaloisCurveConstruction.exists_spectrum (Motives.GaloisCurveConstruction.arithmetic R)
  exact ⟨L', _, R, κ, c, k.algClosed N.act.constants_le, G, S, ⟨_, c, s.gives⟩, s.integral⟩

theorem arithmetic (lie : Z.Lie) (R : Realisation N L') (c : R.curve.square.energy.Crosses κ) : Arithmetic X.β κ :=
  have ⟨_, _, R', _, c', A⟩ := exists_arithmetic k
  crosses_eq lie R' R c' c ▸ A

theorem unramified (lie : Z.Lie) : ∀ᶠ p : Nat.Primes in cofinite, ∀ o : X.β.Place, o.IsOver p → ∀ σ ∈ o.D, Z.pos σ = 0 → σ = 1 := by
  obtain ⟨_, _, R, κ, c, A⟩ := exists_arithmetic k
  let f : Z →ₜ* Z.ker := ⟨Z.phase.codRestrict _ Z.pos_phase, Z.continuous_phase.subtype_mk _⟩
  refine (ae_slice R c f (lie_iff.1 lie)).mono fun p h o l σ m z => ?_
  have : Z.phase σ = 1 := congrArg Subtype.val ((A.stabiliser f h l).1 σ m z)
  simpa [Z.phase_apply, z] using this
omit k in private theorem char_of_unitary_conj (ρ : Zeros.URep Z) {x z : Z} {j : ℕ} (h : IsConj ((toUnitary ρ x) ^ j) (toUnitary ρ z)) : ρ.char z = ρ.char (x ^ j) := by
  rw [← map_pow] at h; obtain ⟨u, c⟩ := isConj_iff.1 h
  change (toUnitary ρ z).1.trace = (toUnitary ρ (x ^ j)).1.trace; rw [← c, Submonoid.coe_mul, Matrix.trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]
set_option maxHeartbeats 450000 in
theorem isInfinite_of_isLocalMap [α.Integral] (H : α.Hypothesis) {ι : WeilReal →ₜ* Z} (h : α.IsLocalMap X.β X.i ⊤ (·.1.1) ι) : IsInfinite N ι := by
  obtain ⟨I, g, e⟩ := AtInfinity.exists_of_isLocalMap h
  obtain ⟨_, _, R, κ, c, A⟩ := exists_arithmetic k
  refine ⟨frob N, LanglandsGroupTheory.isFrobenius_frob N, .of_equation (by simp [e, I.pos_ι]) (fun ρ gamma f => ?_)
    (.of_forall fun p => (LanglandsGroupTheory.isFrobenius_frob N p).pos)⟩
  obtain ⟨a, t⟩ := A.crossing.choose_spec.exists_terms ρ
  obtain ⟨M, r, q, usual, eq⟩ := I.equation A H t (gamma := gamma) (by simpa only [e, ρ.char_comm _ g⁻¹, inv_mul_cancel_left] using f)
  have cross : QuaternionForms.Cone.CrossesAt κ ρ (fun p => if h : p.Prime then frob N ⟨p, h⟩ else 1) :=
    (eventually_prime (ae_slice R c (toUnitary ρ) Motives.Local.noSmall_unitary)).mono fun p h hp j z => (h hp j z).mono fun y hy => by
      simp only [dif_pos hp]
      exact char_of_unitary_conj ρ hy
  have large := t.large A.full cross
  refine ⟨M, r, q, usual, (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ large)).mono fun p h s l => ?_⟩
  refine (eq p s l).trans (congrArg Complex.exp (tsum_congr fun j => ?_))
  rw [h p.2 j j.2, dite_eq_left p.2]

end FiniteCoverTheory.Infinity

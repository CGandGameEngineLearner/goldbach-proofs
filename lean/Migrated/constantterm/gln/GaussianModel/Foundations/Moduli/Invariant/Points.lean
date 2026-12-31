-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Moduli.Invariant.Defs
import GaussianModel.Foundations.Moduli.Integers.CurvesMeet
import GaussianModel.Foundations.Nullstellensatz.Shadow.Limit

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Tripod
open Nullstellensatz (SitedUltraproduct)
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {c : SmoothCurve L} {α β ι I : Type} [Finite α] [Finite β] [Finite ι]
  {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] {ε : ℝ}

abbrev InvariantExpression.value (r : InvariantExpression L ι) (x : c.Valued Ω) : InvariantExpression Ω ι := ⟨r.p, x r.rel, r.S, r.countable⟩

theorem Invariants.tendsto_type {V : ∀ i, Rough (K i) β} {W} (h : SpecZ.Tends Λ V W) (p : Pattern α) (l : W.HasLeg p.t) {Y : ∀ i, (K i).Sub α}
    (y : Families.supported K Y) : Tendsto (fun i => (V i).type p (Y i)) 𝒰 (𝓝 (W.type p (Λ.lim Y))) := by
  obtain ⟨R, r, w, v⟩ := h.on
  obtain ⟨S, s, o⟩ := id y
  obtain ⟨g, d⟩ := Site.exists_disjoint s r
  replace o i := On.compl (On.image (o i) g) d
  have y' := Families.perm_mem _ g y
  have inf {X X' : ∀ i, (K i).Sub β} {Z Z'} (a : Families.supported K X ∧ Λ.lim X = Z) (b : Families.supported K X' ∧ Λ.lim X' = Z') :
      Families.supported K (fun i => X i ⊓ X' i) ∧ Λ.lim (fun i => X i ⊓ X' i) = Z ⊓ Z' := ⟨Families.inf _ a.1 b.1, by rw [Λ.lim_inf a.1 b.1, a.2, b.2]⟩
  have k a := inf (inf (inf (h.A (p.step a).1) (h.x (p.step a).2.1)) (h.m (p.step a).2.2)) (h.A p.t)
  have m : Families.supported K fun i => (V i).steps p := ⟨R, r, fun i => (v i).steps p⟩
  have e : Λ.lim (fun i => (V i).steps p) = W.steps p := (Λ.lim_pi fun a => (k a).1).trans (congrArg _ (funext fun a => (k a).2))
  have := ((Λ.tendsto_rk (Families.inf _ m (Families.left _ y'))).sub ((Λ.tendsto_rk y').mul (Λ.tendsto_rk h.zero.1))).div (Λ.tendsto_excess₂ (h.A p.t).1 h.zero.1)
  rw [Λ.lim_inf m (Families.left _ y'), Λ.lim_left y', e, h.zero.2, (h.A _).2, ← w.type_eq p (Λ.on_lim y' (.of_forall o)), Λ.lim_perm g y, W.type_perm] at this
  exact (this l.pos.ne').congr fun i => ((v i).type_eq p (o i)).symm.trans ((V i).type_perm ..)

namespace SmoothCurve
variable [Complete Ω] [∀ i, Complete (K i)] [Tripod.Theory] [Converges] (c)

theorem eventually_approx (p : Pattern α) (e : 0 < ε) :
    ∀ᶠ s in c.stages, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃x : c.Valued Ω⦄, Moved c x → (c.tripod s x).Approx (c.tangentType x) p ε := by
  obtain ⟨δ, d, a⟩ := Rough.exists_approx p e
  filter_upwards [((SpecZ.allOrbits c).uniform d).curry] with s h Ω _ _ x m
  exact .of_tendsto (m.cauchy.tendsto_type p) (h.mono fun _ h => a (by simpa only [SpecZ.slab_value_eq_tripod] using h m))

variable {x : ∀ i, c.Valued (K i)} (m : ∀ i, Moved c (x i)) (n : Moved c (c.limit Λ x))
include m n

theorem tendsto_tangentType (p : Pattern α) {Y : ∀ i, (K i).Sub α} (y : Families.supported K Y) :
    Tendsto (fun i => c.tangentType (x i) p (Y i)) 𝒰 (𝓝 (c.tangentType (c.limit Λ x) p (Λ.lim Y))) := Metric.tendsto_nhds.2 fun ε e => by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨s, a, v⟩ := ((c.eventually_approx p e).and c.eventually_validStage).exists
  have t := (SpecZ.slab_over_of_tame c v.tame).tends Λ x
  simp only [SpecZ.slab_value_eq_tripod] at t
  filter_upwards [Metric.tendsto_nhds.1 (Invariants.tendsto_type Λ t p (a n).1 y) _ e] with i h
  exact abs_lt.2 (by constructor <;> linarith [abs_lt.1 h, abs_le.1 ((a (m i)).near (Y i)), abs_le.1 ((a n).near (Λ.lim Y))])

end SmoothCurve
end GaussianFoundations.Moduli

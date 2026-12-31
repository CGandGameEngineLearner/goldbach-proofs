-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Defs.Representation
import GaussianModel.Foundations.Integers.Main
import GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace Maass.Representation
open GaussianFoundations GaussianFoundations.Integers Filter Topology Set Places
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {Q R : ℕ → Z → Prop} {d : ℕ}

theorem obeys_iff : FrobeniusObeys N Q ↔ ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ Q x.1 u := by
  rw [likely_iff]; rfl

def periodGroup (N : Cover Θ Z) (v : L.Place) : Subgroup Z where
  carrier := N.act.periods v
  one_mem' _ _ _ m := by rw [N.act.one_apply m]
  mul_mem' a b _ _ _ m := (N.act.val_mul b m _).trans (a _ _ m)
  inv_mem' {u} a _ _ _ m := by rw [← N.act.val_mul a m, inv_mul_cancel, N.act.one_apply m]

variable [Integers.Large L]

theorem exists_lie (ρ : Z →ₜ* Matrix (Fin d) (Fin d) ℝ) {P : ℕ → Matrix (Fin d) (Fin d) ℝ → Prop} (h : FrobeniusObeys N fun p u => P p (ρ u)) :
    ∃ (Z' : Flow) (M : Cover Θ Z') (f : Z.Hom Z') (ρ' : Z' →ₜ* Matrix (Fin d) (Fin d) ℝ),
      Z'.Lie ∧ (∀ z, ρ' (f z) = ρ z) ∧ FrobeniusObeys M fun p u => P p (ρ' u) := by
  obtain ⟨Z', q, π, lie, e, -, real⟩ := Motives.Onto.exists_lie (G := (Matrix (Fin d) (Fin d) ℝ)ˣ)
    ⟨ρ.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨ρ.continuous, ρ.continuous.comp continuous_inv⟩⟩
    (open scoped Matrix.Norms.Frobenius in Galois.noSmallSubgroups_of_injective (Units.coeHom _) Units.continuous_val Units.val_injective)
  let f : Z.Hom Z' := ⟨q.hom, q.surjective, q.pos_hom, real⟩
  let ρ' : Z' →ₜ* Matrix (Fin d) (Fin d) ℝ := .comp ⟨Units.coeHom _, Units.continuous_val⟩ π
  have e z : ρ' (f z) = ρ z := congrArg Units.val (e z)
  obtain ⟨M, field, act⟩ := N.exists_quotient f
  refine ⟨Z', M, f, ρ', lie, e, obeys_iff.2 ((obeys_iff.1 h).mono fun x ⟨u, m, p, k⟩ => ⟨f u, fun ι _ B b => ?_, by simpa, by rwa [e]⟩)⟩
  rw [act u b]
  exact m ι B (field.1 b).1

variable (N) in
theorem period_unique (lie : Z.Lie) : ∀ᶠ x in likely Θ.primes, InjOn Z.pos (N.act.periods x.2) := by
  obtain ⟨A, m, -, i⟩ := N.exists_primitive
  obtain ⟨V, n, small⟩ := lie
  filter_upwards [N.asymptotic m i le_rfl (θ := fun _ => 1) (by simpa [N.act.one_apply m] using tendsto_const_nhds) n] with x h u a w b e
  have := small (periodGroup N x.2 ⊓ Z.ker) fun g k => by simpa using h g k.1 (by simpa using k.2)
  rw [← inv_mul_eq_one, ← Subgroup.mem_bot, ← this]
  exact ⟨(periodGroup N x.2).mul_mem ((periodGroup N x.2).inv_mem a) b, by simp [e]⟩

end Maass.Representation

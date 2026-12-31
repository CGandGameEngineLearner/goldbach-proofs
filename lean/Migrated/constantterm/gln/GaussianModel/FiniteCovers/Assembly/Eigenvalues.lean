-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Assembly.LinearQuotients
import GaussianModel.FiniteCovers.Statement.AlgebraicCovers
import GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums
import GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory FiniteCoverTheory.Statement Polynomial
open Maass.Legs (primesAbove eventually_primesAbove)
open QuaternionForms (WeilReal)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z} {F : Type}
  [Field F] [NumberField F] {H H' : Subgroup Z} {d a : ℕ} {ι : WeilReal →ₜ* Z} {α β : Ideles.Place F → Multiset ℂ}

abbrev Unitary (H : Subgroup Z) (d : ℕ) := H →ₜ* Matrix.unitaryGroup (Fin d) ℂ

def Still (ρ : Unitary H d) : Prop := ∀ (t : ℝ) (x : H), x.1 = Z.real t → ρ x = 1

def toRep (o : IsOpen (H : Set Z)) {ρ : Unitary H d} (s : Still ρ) (a : ℕ) : Rep Z := ⟨⟨H, o⟩, d, ρ, fun t _ => s t _ rfl, a⟩

variable {Λ : Labels N F} {ρ : Unitary Λ.group d}

theorem charpoly_frob (s : Still ρ) (a) {v u} (f : Λ.IsFrob v u) (e : (ρ u).1.charpoly.roots = α v) :
    ((toRep Λ.isOpen s a).Θ u).charpoly = polynomial α a v := by
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _), roots_of_mem (toRep Λ.isOpen s a) u.2,
    size_eq (x := v.asIdeal.absNorm) (by simpa [Nat.pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using v.ne_bot) f.pos, Multiset.map_map,
    polynomial, ← e, Complex.ofReal_pow]
  rfl

theorem charpoly_of_weilAt {R : Rep Z} {E z} (m : z ∈ R.H) (h : ∀ r > 0, WeilAt R E (z ^ (r : ℕ))) : (∀ i, (R.Θ z).charpoly.coeff i ∈ E) ∧
    ∀ x ∈ (R.Θ z).charpoly.roots, IsIntegral ℤ x ∧ ∀ y ∈ (minpoly ℚ x).aroots ℂ, ‖y‖ = size R.a z := by
  refine ⟨SlidingFunctions.Traces.coeff_mem (F := E.toSubring) (Matrix.charpoly_monic _) (SlidingFunctions.Traces.esymm_mem (F := E) fun k => ?_), fun x i => ?_⟩
  · obtain rfl | pos := k.eq_zero_or_pos
    · simp
    · exact (congrArg (· ∈ E) (tr_pow R m k)).mp (h k pos).1
  · rw [← norm_root R m i]; exact (pow_one z ▸ h 1 one_pos).2 x i

variable [Integers.Large L]

theorem WeilOn.isWeil {s : Still ρ} (h : WeilOn N (toRep Λ.isOpen s a)) (e : HasEigenvalues Λ ρ α) : IsWeil α a := by
  refine h.imp fun E => .imp_right fun h => eventually_primesAbove.1 ?_
  filter_upwards [h, eventually_primesAbove.2 (Λ.eventually_exists.and e)] with p h e v above
  obtain ⟨⟨u, frob⟩, e⟩ := e v above
  obtain ⟨q, z, m, f, pow⟩ := frob.power
  obtain rfl := eq_of_primesAbove above m
  replace h r (pos : 0 < r) : WeilAt (toRep Λ.isOpen s a) E (u.1 ^ r) := by rw [pow, ← pow_mul]; exact h z f _ (mul_pos (primeDegree_pos v) pos)
  rw [← charpoly_frob s a frob (e u frob),
    ← size_eq (x := v.asIdeal.absNorm) (by simpa [Nat.pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using v.ne_bot) frob.pos]
  exact charpoly_of_weilAt (R := toRep Λ.isOpen s a) u.2 h

theorem hasEigenvalues_of_exists (h : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ (ρ u).1.charpoly.roots = α v) : HasEigenvalues Λ ρ α := by
  filter_upwards [h, Λ.eventually_conj ρ Motives.Local.noSmall_unitary] with v ⟨u, f, e⟩ conj u' f'
  obtain ⟨g, c⟩ := conj u u' f f'
  rw [c, ← e, map_mul, Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]

variable (ρ) in
theorem exists_eigenvalues : ∃ α, HasEigenvalues Λ ρ α :=
  ⟨fun v => (ρ (Classical.epsilon (Λ.IsFrob v))).1.charpoly.roots,
    hasEigenvalues_of_exists (Λ.eventually_exists.mono fun _ h => ⟨_, Classical.epsilon_spec h, rfl⟩)⟩

end FiniteCoverTheory.Join


import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Parahoric



namespace LFInfra.BruhatTits
namespace Tree
noncomputable section
open Matrix
open scoped Matrix
open IsLocalRing
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

def shear (a : R) : G R :=
  ⟨!![1,a;0,1], !![1,-a;0,1], by simp [one_fin_two], by simp [one_fin_two]⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- From a nonstandard direction the ray has one additional edge.
The last shear is integral even when m = 0. -/
theorem turn (t : R) (m : ℕ) :
    embed F (cell t) * ray F hp 1 * embed F (swap R) * ray F hp (m+1) *
      embed F (shear (-t * π^m)) = central (uniform F hp) * ray F hp m := by
  apply GeneralLinearGroup.ext
  intro i j
  have hc : (central (uniform F hp)).val =
      diagonal (fun _ => algebraMap R F π) := rfl
  simp only [Units.val_mul, ray_val, hc, Matrix.mul_apply, Fin.sum_univ_two,
    GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [cell, swap, shear, pow_succ] <;> ring

theorem step_other (g : G F) (a : ResidueField R) (m : ℕ) :
    dist hp (step hp g (some a)) (point R (g * ray F hp m)) = m + 1 := by
  let t := Function.surjInv residue_surjective a
  let k := embed F (cell t) * ray F hp 1
  refine (dist_eq hp).mpr ⟨g * k * embed F (swap R), ?_, ?_⟩
  · rw [point_mul]; rfl
  · rw [← point_mul (g * k * _ * _) (shear (-t * π ^ m)), mul_assoc g, mul_assoc g, mul_assoc g,
      turn hp t m, ← mul_assoc, ← central_comm, mul_assoc,
      point_central]

theorem step_first (g : G F) (m : ℕ) :
    dist hp (step hp g none) (point R (g * ray F hp (m+1))) = m := by
  rw [step_none, Nat.add_comm, ray_add, ← mul_assoc, dist_ray]

theorem adj_symm {x y : Vertex R F} (h : Adj hp x y) : Adj hp y x :=
  (dist_symm hp _ _).trans h

/-- At positive distance there is one inward edge, and all others point out. -/
theorem branch {x y : Vertex R F} {m : ℕ} (h : dist hp x y = m+1) :
    ∃ z, Adj hp x z ∧ dist hp z y = m ∧
      ∀ w, Adj hp x w → w ≠ z → dist hp w y = m+2 := by
  obtain ⟨g,rfl,rfl⟩ := (dist_eq hp).mp h
  refine ⟨_,step_dist hp g none, step_first hp g m, ?_⟩
  intro w hw hn
  obtain ⟨_|a,rfl⟩ := step_surj hp g hw
  · exact (hn rfl).elim
  · exact step_other hp g a _

theorem closer_unique {x y z w : Vertex R F} {m : ℕ} (h : dist hp x y = m+1)
    (hz : Adj hp x z) (ez : dist hp z y = m)
    (hw : Adj hp x w) (ew : dist hp w y = m) : z = w := by
  obtain ⟨a,_,_,ha⟩ := branch hp h
  have he (b : Vertex R F) (hb : Adj hp x b) (eb : dist hp b y = m) : b = a := by
    by_contra hn
    have := ha b hb hn
    omega
  exact (he z hz ez).trans (he w hw ew).symm

theorem next_away {x y z w : Vertex R F} {m : ℕ} (h : dist hp x y = m+1)
    (hz : Adj hp x z) (ez : dist hp z y = m) (hw : Adj hp x w) (hne : w ≠ z) :
    dist hp w y = m+2 := by
  obtain ⟨a,ha,ea,ho⟩ := branch hp h
  exact ho w hw (by rwa [closer_unique hp h ha ea hz ez])

end
end Tree
end LFInfra.BruhatTits

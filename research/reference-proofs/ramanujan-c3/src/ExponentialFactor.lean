import Conjectures.GeneralizedRamanujan.FullMatchCriterion
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}


theorem exp_unit_factor (X : Module.End ℂ V) (h : IsNilpotent X)
    (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    ∃ U : Module.End ℂ V, IsUnit U ∧ Commute X U ∧ truncated n X z - 1 = X * U := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
  induction m with
  | zero =>
    refine ⟨z • 1,?_,(Commute.one_right _).smul_right _,?_⟩
    · simpa only [Algebra.algebraMap_eq_smul_one] using
        (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (Module.End ℂ V))
    · simp [truncated,Finset.sum_range_succ]
  | succ m ih =>
    obtain ⟨U,hu,hc,he⟩ := ih (by omega)
    let a := z^(m+2) / ((m+2).factorial : ℂ)
    have hp : IsNilpotent (X^(m+1)) := by
      obtain ⟨k,hk⟩ := h
      exact ⟨k,by rw [← pow_mul,mul_comm,pow_mul,hk,zero_pow (by omega)]⟩
    refine ⟨a • X^(m+1) + U,(hp.smul a).isUnit_add_right_of_commute hu
      ((hc.pow_left _).smul_left _),((Commute.refl X).pow_right _ |>.smul_right _).add_right hc,?_⟩
    change truncated (m+2+1) X z - 1 = _
    rw [mul_add,mul_smul_comm,← pow_succ',← he]
    unfold truncated
    rw [Finset.sum_range_succ]
    unfold a
    abel

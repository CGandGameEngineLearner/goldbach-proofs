import Conjectures.LanglandsBridges.Assembly.Core.AffineDescent
noncomputable section
namespace LiuTrace
variable (k K : Type) [Field k] [Fintype k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K]

def geomUnit : Kˣ →* Kˣ :=
  Units.map (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm.toMonoidHom

theorem scale_exists [IsAlgClosed K] (t : Kˣ) : ∃ c : Kˣ, geomUnit k K c = c * t := by
  have hp : 1 < Fintype.card k := Fintype.one_lt_card
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((t⁻¹ : Kˣ) : K)
    (show 0 < Fintype.card k - 1 by omega)
  have hn : z ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega)] at hz
    exact (t⁻¹).ne_zero hz.symm
  let a : Kˣ := Units.mk0 z hn
  have ha : a ^ (Fintype.card k - 1) = t⁻¹ := Units.ext (by rw [← show ∀ n : ℕ, a.val ^ n = (a ^ n : Kˣ).val from fun n => (map_pow (Units.coeHom K) a n).symm]; exact hz)
  refine ⟨a ^ Fintype.card k,?_⟩
  have e : geomUnit k K (a ^ Fintype.card k) = a := by
    apply Units.ext
    rw [show (geomUnit k K (a ^ Fintype.card k) : K) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm ((a ^ Fintype.card k : Kˣ) : K) from rfl,
      ← show ∀ n : ℕ, a.val ^ n = (a ^ n : Kˣ).val from fun n => (map_pow (Units.coeHom K) a n).symm]
    exact (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm_apply_apply a.val
  rw [e,show a ^ Fintype.card k = a * a ^ (Fintype.card k - 1) by
    rw [← pow_succ',Nat.sub_add_cancel hp.le],ha,mul_assoc,inv_mul_cancel,mul_one]

variable {R : Type} [CommRing R] [Algebra k R]
structure Scaling where
  act : Kˣ →* Equiv.Perm (R →ₐ[k] K)
  compat : ∀ c x, geo k (act c x) = act (geomUnit k K c) (geo k x)

variable {k K}
theorem Scaling.untwist [IsAlgClosed K] (A : Scaling k K (R := R))
    (t : Kˣ) (x : R →ₐ[k] K) (hx : A.act t (geo k x) = x) :
    ∃ (c : Kˣ) (y : R →ₐ[k] k), geomUnit k K c = c * t ∧
      A.act c x = basePoint k K y ∧ geo k (basePoint k K y) = basePoint k K y := by
  obtain ⟨c,hc⟩ := scale_exists k K t
  have h : geo k (A.act c x) = A.act c x := by
    rw [A.compat,hc,map_mul,Equiv.Perm.mul_apply,hx]
  obtain ⟨y,hy⟩ := rational_point k _ h
  exact ⟨c,y,hc,hy.symm,by rw [hy,h]⟩
end LiuTrace
#print axioms LiuTrace.Scaling.untwist

import Conjectures.LanglandsBridges.Assembly.SmoothJets
noncomputable section
namespace V1Assembly
open PowerSeries
variable (k : Type) [Field k] (n : ℕ)
abbrev JetRing := PowerSeries k ⧸ (tIdeal k)^(n+1)
abbrev truncJet : PowerSeries k →+* JetRing k n := Ideal.Quotient.mk _
def jetRed : JetRing k (n+1) →+* JetRing k n :=
  Ideal.Quotient.factorPowSucc (tIdeal k) (n+1)
def topLayer : k →ₗ[k] JetRing k (n+1) :=
  (Ideal.Quotient.mkₐ k ((tIdeal k)^(n+2))).toLinearMap.comp
    ((LinearMap.id (R:=k) (M:=k)).smulRight ((X : PowerSeries k)^(n+1)))

theorem top_eq (a : k) : topLayer k n a = truncJet k (n+1) (C a * X^(n+1)) := by
  change truncJet k (n+1) (a • (X : PowerSeries k)^(n+1)) = _
  rw [Algebra.smul_def,PowerSeries.algebraMap_eq]

theorem trunc_zero (a : PowerSeries k) :
    truncJet k n a = 0 ↔ X^(n+1) ∣ a := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  unfold tIdeal
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem top_inj : Function.Injective (topLayer k n) := by
  intro a b h
  have hz : topLayer k n (a-b) = 0 := by rw [map_sub,h,sub_self]
  rw [top_eq,trunc_zero,X_pow_dvd_iff] at hz
  have z := hz (n+1) (by omega)
  rw [coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one] at z
  exact sub_eq_zero.mp z

theorem top_sq (a b : k) : topLayer k n a * topLayer k n b = 0 := by
  rw [top_eq,top_eq,← map_mul,trunc_zero,mul_mul_mul_comm,← pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem top_range (x : JetRing k (n+1)) :
    jetRed k n x = 0 ↔ ∃ a, topLayer k n a = x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  change truncJet k n y = 0 ↔ ∃ a, topLayer k n a = truncJet k (n+1) y
  rw [trunc_zero]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨constantCoeff z,?_⟩
    rw [top_eq,← sub_eq_zero,← map_sub,trunc_zero,mul_comm (C _),← mul_sub,pow_succ X (n+1)]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simp))
  · rintro ⟨a,h⟩
    rw [← trunc_zero]
    change jetRed k n (truncJet k (n+1) y) = 0
    rw [← h,top_eq]
    change truncJet k n _ = 0
    rw [trunc_zero]
    exact dvd_mul_left _ _

def jetFrob (σ : k →+* k) : JetRing k n →+* JetRing k n :=
  Ideal.Quotient.lift _ ((truncJet k n).comp (PowerSeries.map σ)) (by
    intro x hx
    rw [RingHom.comp_apply,trunc_zero]
    have h : (X : PowerSeries k)^(n+1) ∣ x :=
      (trunc_zero k n x).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    simpa using map_dvd (PowerSeries.map σ) h)

theorem top_frob (σ : k →+* k) (a : k) :
    jetFrob k (n+1) σ (topLayer k n a) = topLayer k n (σ a) := by
  rw [top_eq,top_eq]
  change truncJet k (n+1) (PowerSeries.map σ _) = _
  simp
#print axioms top_inj
#print axioms top_range
#print axioms top_sq
#print axioms top_frob
end V1Assembly

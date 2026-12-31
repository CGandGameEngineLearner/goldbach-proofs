import Conjectures.LanglandsBridges.Assembly.KernelPeriods
namespace V1Assembly
set_option maxHeartbeats 4200000
variable {M T : Type} [Group M] [CommRing T]

theorem iwasawaWeight (K B : Subgroup M) (b : M → B) (ω : B →* T)
    (dec : ∀ x, (b x).val⁻¹*x ∈ K) (unit : ∀ y : B, y.val ∈ K → ω y = 1) :
    let ψ := fun x : M ⧸ K => ω (b x.out)
    (∀ x : M, ψ ↑x = ω (b x)) ∧
    (∀ y : B, ∀ m : M, ψ ↑(y.val*m) = ω y * ψ ↑m) ∧
    (∀ (n : ℕ) (a : Fin n → M),
      (∀ k ∈ K, ∃ e : Equiv.Perm (Fin n), ∀ j, (↑(k*a j) : M ⧸ K) = ↑(a (e j))) →
      ∀ m : M, (∑ l, ψ ↑(m*a l)) = ψ ↑m * ∑ l, ψ ↑(a l)) := by
  intro ψ
  have unique (x : M) (y : B) (hy : y.val⁻¹*x ∈ K) : ω (b x) = ω y := by
    have h : (y⁻¹*b x).val ∈ K := by
      simpa [mul_assoc] using K.mul_mem hy (K.inv_mem (dec x))
    have e := unit _ h
    calc
      ω (b x) = ω (y*(y⁻¹*b x)) := by rw [mul_inv_cancel_left]
      _ = ω y := by rw [map_mul,e,mul_one]
  have at_mk (x : M) : ψ ↑x = ω (b x) := by
    apply unique
    obtain ⟨j,hj⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hj,← mul_assoc]
    exact K.mul_mem (dec x) j.property
  have cov (y : B) (m : M) : ψ ↑(y.val*m) = ω y * ψ ↑m := by
    rw [at_mk,at_mk,← map_mul]
    exact unique _ _ (by simpa [mul_assoc] using dec m)
  refine ⟨at_mk,cov,?_⟩
  intro n a perm m
  let k := (b m).val⁻¹*m
  obtain ⟨e,he⟩ := perm k (dec m)
  rw [at_mk m,Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun l => ω (b m) * ψ ↑(a l)))
  apply Finset.sum_congr rfl
  intro l _
  rw [← he,← cov,← mul_assoc,show (b m).val*k = m from mul_inv_cancel_left _ _]
#print axioms iwasawaWeight
end V1Assembly

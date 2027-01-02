import Mathlib

namespace HCF

universe u

theorem span_top (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F]
    (r n : ℕ) (χ : Fin n → Fin r → ℤ)
    (hinj : ∀ (A : Type u) [CommRing A] [Algebra F A],
      Function.Injective (fun t : Fin r → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j))) :
    Submodule.span ℤ (Set.range χ) = ⊤ := by
  classical
  let S := Submodule.span ℤ (Set.range χ)
  let Q := (Fin r → ℤ) ⧸ S
  let μ := (AddMonoidAlgebra.of F Q).toHomUnits
  let e : Fin r → Fin r → ℤ := fun j => Pi.single j 1
  let t : Fin r → (AddMonoidAlgebra F Q)ˣ :=
    fun j => μ (Multiplicative.ofAdd (S.mkQ (e j)))
  have hexp (x : Fin r → ℤ) :
      μ (Multiplicative.ofAdd (S.mkQ x)) = ∏ j, (t j) ^ (x j) := by
    have hx : ∑ j, x j • e j = x := by
      funext i
      simp [Finset.sum_apply, e, Pi.single_apply, smul_eq_mul]
    conv => lhs; rw [← hx]
    simp only [map_sum, map_zsmul, ofAdd_sum, ofAdd_zsmul, map_prod, map_zpow, t]
  have ht : t = fun _ => 1 := by
    apply hinj (AddMonoidAlgebra F Q)
    funext i
    change ∏ j, (t j) ^ (χ i j) = ∏ j, (1 : (AddMonoidAlgebra F Q)ˣ) ^ (χ i j)
    have hv : S.mkQ (χ i) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_range_self i))
    rw [← hexp, hv]
    simp
  apply top_unique
  intro x _
  change x ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ x = 0
  apply Multiplicative.ofAdd.injective
  apply (show Function.Injective (AddMonoidAlgebra.of F Q) from AddMonoidAlgebra.of_injective)
  change (μ (Multiplicative.ofAdd (S.mkQ x))).val = (μ (Multiplicative.ofAdd 0)).val
  rw [hexp, ht]
  simp

end HCF

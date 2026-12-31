
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerAction
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerExtension
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Schur


/-!
# Casselman–Shalika from the GLₙ spherical Hecke equations

No assumptions on the ratios of Satake parameters are needed. In
particular, the formula with the prescribed Jacquet seed also covers
the locus where that seed vanishes.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {lift : Fin q → F} {Q : ℂ} {z : Fin n → ℂ}
  {ψ : F → ℂ} {W : GroupOf n F → ℂ}

def Eigen (O : Subring F) (hπ : π ≠ 0) (Q : ℂ) (z : Fin n → ℂ)
    (W : GroupOf n F → ℂ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ n → ∀ g, operator O (torus hπ (column (front n r))) W g =
    Q ^ (r * (n-r)) * CS.e z r * W g

/-- Actual double-coset equations imply the formula on all diagonal
uniformizer powers, including negative and non-dominant weights. -/
theorem formula (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hW : Spherical O ψ W) (he : Eigen O hπ Q z W) (μ : Fin n → ℤ) :
    W (torus hπ μ) = CS.halfModulus Q μ * W 1 * CS.χ z μ := by
  have H := CS.hecke_formula hn hQ' hz (W := fun ν => W (torus hπ ν))
    (support hπ R.uniformizer detect hW)
    (fun ν hν r hr hr' => (radial_operator hπ R hr' triv hW hQ hν).symm.trans
      (he r hr hr' (torus hπ ν)))
  simpa only [CS.twist, torus_zero, mul_assoc] using congrFun H μ

/-- The Gindikin–Karpelevich normalization, with no division by the seed. -/
theorem casselman_shalika (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hW : Spherical O ψ W) (he : Eigen O hπ Q z W) (h0 : W 1 = CS.gk (Q ^ 2) z)
    (μ : Fin n → ℤ) : W (torus hπ μ) = CS.cs Q z μ := by
  rw [formula hn hπ R triv detect hQ hQ' hz hW he, h0, CS.cs_value]

/-- Conversely the radial equations give genuine eigenrelations at every
group element. Support is applied a second time, now to the convolution. -/
theorem eigen_of_radial (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hW : Spherical O ψ W)
    (hr : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      CS.hecke Q r (fun ν => W (torus hπ ν)) μ =
        Q ^ (r * (n-r)) * CS.e z r * W (torus hπ μ)) :
    Eigen O hπ Q z W := by
  intro r hr₁ hr₂
  let t := torus hπ (column (front n r))
  let c := Q ^ (r * (n-r)) * CS.e z r
  have hf : Fintype (Fiber O t) := Fintype.ofEquiv _
    (Equiv.ofBijective _ (toFiber_bijective hπ R hr₂))
  have hT := operator_spherical hW hf
  have H : operator O t W = fun g => c * W g := by
    apply ext_torus hπ R.uniformizer R.nonunit hd hT (scalar_spherical hW c)
    intro μ
    by_cases hm : Antitone μ
    · exact (radial_operator hπ R hr₂ triv hW hQ hm).trans (hr μ hm r hr₁ hr₂)
    · exact (support hπ R.uniformizer detect hT μ hm).trans
        (support hπ R.uniformizer detect (scalar_spherical hW c) μ hm).symm
  exact congrFun H

theorem unique (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {V : GroupOf n F → ℂ} (hW : Spherical O ψ W) (hV : Spherical O ψ V)
    (he : Eigen O hπ Q z W) (he' : Eigen O hπ Q z V) (h0 : W 1 = V 1) : W = V := by
  apply ext_torus hπ R.uniformizer R.nonunit hd hW hV
  intro μ
  rw [formula hn hπ R triv detect hQ hQ' hz hW he,
    formula hn hπ R triv detect hQ hQ' hz hV he', h0]

/-- Every seed gives exactly one group eigenfunction. -/
theorem exists_unique (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0) (c : ℂ) :
    ∃! W : GroupOf n F → ℂ, Spherical O ψ W ∧ Eigen O hπ Q z W ∧ W 1 = c := by
  have hoff : ∀ μ, ¬Antitone μ → CS.twist Q (CS.χ z) μ = 0 := by
    intro μ hm
    rw [CS.twist, CS.χ_off hz μ hm, mul_zero]
  obtain ⟨V, hv, hv'⟩ := extend hπ R.uniformizer R.nonunit hd add triv hoff
  have he : Eigen O hπ Q z (fun g => c * V g) := by
    apply eigen_of_radial hπ R hd triv detect hQ (scalar_spherical hv c)
    intro μ hm r _ _
    simp_rw [hv', CS.hecke]
    have H := CS.unit_eigen hQ' hz μ hm r
    unfold CS.hecke at H
    rw [mul_left_comm _ c, ← H, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have h0 : c * V 1 = c := by
    rw [← torus_zero (n := n) hπ, hv', CS.unit_seed Q hz, mul_one]
  refine ⟨_, ⟨scalar_spherical hv c, he, h0⟩, ?_⟩
  rintro W ⟨hW,he',hw⟩
  exact unique hn hπ R hd triv detect hQ hQ' hz hW (scalar_spherical hv c) he' he (hw.trans h0.symm)

/-- The normalized eigenfunction exists and is unique on GLₙ itself.
On every Iwasawa decomposition its value is the product of the generic
character, the half modulus, the root product and the Schur character. -/
theorem casselman_shalika_full (hn : n ≠ 0) (hπ : π ≠ 0)
    (R : Residues O π lift) (hd : discrete O π)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0) :
    ∃! W : GroupOf n F → ℂ, Spherical O ψ W ∧ Eigen O hπ Q z W ∧
      W 1 = CS.gk q z ∧ ∀ u, unipotent u → ∀ (μ : Fin n → ℤ) k, k ∈ compact O n →
        W (u * torus hπ μ * k) =
          ψ (simpleSum u) * (CS.halfModulus Q μ * CS.gk q z * CS.χ z μ) := by
  obtain ⟨V, ⟨hV, he, h0⟩, uniq⟩ := exists_unique hn hπ R hd add triv detect hQ hQ' hz (CS.gk q z)
  refine ⟨V, ⟨hV, he, h0, ?_⟩, ?_⟩
  · intro u hu μ k hk
    rw [hV.right _ _ hk, hV.left _ _ hu, formula hn hπ R triv detect hQ hQ' hz hV he, h0]
  · rintro W ⟨hw, hw', hw₀, _⟩
    exact uniq W ⟨hw, hw', hw₀⟩

/-- A zero normalization forces the entire eigenfunction to vanish,
even though the unit-seed eigenfunction still exists. -/
theorem zero_seed (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hW : Spherical O ψ W) (he : Eigen O hπ Q z W) (h0 : W 1 = 0) : W = 0 := by
  funext g
  obtain ⟨u,hu,m,k,hk,rfl⟩ := iwasawa hπ R.uniformizer R.nonunit hd g
  rw [hW.right _ _ hk, hW.left _ _ hu, formula hn hπ R triv detect hQ hQ' hz hW he,
    h0, mul_zero, zero_mul, mul_zero, Pi.zero_apply]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker

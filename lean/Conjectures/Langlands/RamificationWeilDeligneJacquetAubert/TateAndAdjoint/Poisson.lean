
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.PoissonLattice

/-!
# Poisson summation on the additive adeles

The algebraic interface for Bruhat–Schwartz integration records the compact-open
generators, translation invariance, the modulus, and the volumes of lattices.
A linear extension of the integral off the test space is immaterial. Every use of
a change of variables or a volume takes place on test functions. In particular no
Fourier formula, inversion or Poisson identity is an input.
-/

noncomputable section

namespace LanglandsAutomorphic.TateAndAdjoint

variable (F A : Type*) [Field F] [CommRing A] [Algebra F A]

/-- The additive annihilator of K for the given character. -/
def annihilatorCell {A : Type*} [CommRing A] (ψ : AddChar A ℂ) (K : AddSubgroup A) : A → ℂ :=
  {y : A | ∀ x ∈ K, ψ (x * y) = 1}.indicator (fun _ => 1)

/-- An algebraic presentation of the additive integration data on adelic test
functions. The lattice family can be any generating cofinal family for which
the stated finiteness, volume, and separation properties are known. -/
structure AdelicData where
  ψ : AddChar A ℂ
  nontriv : ∃ z : A, ψ z ≠ 1
  triv : ∀ z : F, ψ (algebraMap F A z) = 1
  lattices : Set (AdelicLattice F A ψ)
  S : Submodule ℂ (A → ℂ)
  generated : S = Submodule.span ℂ
    {f | ∃ L ∈ lattices, ∃ x : A, f = L.cell x}
  dual_mem : ∀ L ∈ lattices, annihilatorCell ψ L.K ∈ S
  modulate : ∀ {f : A → ℂ}, f ∈ S → ∀ y : A, (fun x => f x * ψ (x * y)) ∈ S
  dilate : ∀ {f : A → ℂ}, f ∈ S → ∀ a : Aˣ, (fun x => f ((a : A) * x)) ∈ S
  integral : (A → ℂ) →ₗ[ℂ] ℂ
  modulus : Aˣ →* ℂ
  haar : ∀ {f : A → ℂ}, f ∈ S → ∀ z : A, integral (fun x => f (x - z)) = integral f
  change : ∀ {f : A → ℂ}, f ∈ S → ∀ a : Aˣ,
    integral (fun x => f ((a : A) * x)) = (modulus a)⁻¹ * integral f
  mass : ∀ L ∈ lattices, integral (L.cell 0) = L.volume

variable {F A}

namespace AdelicData

variable (D : AdelicData F A)

/-- Fourier transform with the convention ψ(xy). -/
def fourier : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f y := D.integral (fun x => f x * D.ψ (x * y))
  map_add' f g := by
    ext y
    change D.integral _ = D.integral _ + D.integral _
    rw [← map_add]
    congr 1
    ext x
    simp [add_mul]
  map_smul' c f := by
    ext y
    change D.integral _ = c • D.integral _
    rw [← map_smul]
    congr 1
    ext x
    simp [mul_assoc]

theorem cell_mem {L : AdelicLattice F A D.ψ} (hL : L ∈ D.lattices) (x : A) :
    L.cell x ∈ D.S := by
  rw [D.generated]
  exact Submodule.subset_span ⟨L, hL, x, rfl⟩

theorem fourier_translate {f : A → ℂ} (hf : f ∈ D.S) (z y : A) :
    D.fourier (fun x => f (x - z)) y = D.ψ (z * y) * D.fourier f y := by
  change D.integral _ = _ * D.integral (fun x => f x * D.ψ (x * y))
  rw [← D.haar (D.modulate hf y) z, ← smul_eq_mul, ← map_smul]
  congr 1
  ext x
  change f (x - z) * D.ψ (x * y) = D.ψ (z * y) * (f (x - z) * D.ψ ((x - z) * y))
  have he : D.ψ (x * y) = D.ψ (z * y) * D.ψ ((x - z) * y) := by
    rw [← D.ψ.map_add_eq_mul, ← add_mul, add_sub_cancel]
  rw [he, mul_left_comm]

theorem fourier_dilate {f : A → ℂ} (hf : f ∈ D.S) (a : Aˣ) (y : A) :
    D.fourier (fun x => f ((a : A) * x)) y =
      (D.modulus a)⁻¹ * D.fourier f ((↑a⁻¹ : A) * y) := by
  change D.integral _ = _ * D.integral (fun x => f x * D.ψ (x * ((↑a⁻¹ : A) * y)))
  rw [← D.change (D.modulate hf _) a]
  congr 1
  ext x
  rw [mul_comm (a : A) x, mul_assoc, ← mul_assoc (a : A), Units.mul_inv, one_mul]
  rw [mul_comm x (a : A)]

theorem fourier_cell_translate {L : AdelicLattice F A D.ψ} (hL : L ∈ D.lattices)
    (z y : A) : D.fourier (L.cell z) y = D.ψ (z * y) * D.fourier (L.cell 0) y := by
  have he : L.cell z = fun x => L.cell 0 (x - z) := by
    ext x
    classical
    simp [AdelicLattice.cell, Set.indicator_apply]
  rw [he, D.fourier_translate (D.cell_mem hL 0)]

/-- The annihilator criterion comes from Haar invariance, including the
vanishing of the transform at every character nontrivial on K. -/
theorem fourier_lattice {L : AdelicLattice F A D.ψ} (hL : L ∈ D.lattices)
    (y : A) : D.fourier (L.cell 0) y = L.volume * annihilatorCell D.ψ L.K y := by
  classical
  by_cases hy : ∀ x ∈ L.K, D.ψ (x * y) = 1
  · have he : (fun x => L.cell 0 x * D.ψ (x * y)) = L.cell 0 := by
      ext x
      by_cases hx : x ∈ L.K
      · rw [hy x hx, mul_one]
      · simp [AdelicLattice.cell, hx]
    change D.integral (fun x => L.cell 0 x * D.ψ (x * y)) = _
    rw [he, D.mass L hL]
    rw [annihilatorCell, Set.indicator_of_mem hy, mul_one]
  push Not at hy
  obtain ⟨x, hx, hxy⟩ := hy
  have he := D.fourier_cell_translate hL x y
  rw [L.cell_fixed hx] at he
  have hz : D.fourier (L.cell 0) y = 0 := by
    by_contra hn
    exact hxy (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
  rw [hz, annihilatorCell, Set.indicator_of_notMem, mul_zero]
  exact fun h => hxy (h x hx)

theorem fourier_mem {f : A → ℂ} (hf : f ∈ D.S) : D.fourier f ∈ D.S := by
  rw [D.generated] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨L, hL, x, rfl⟩ := h
    have he : D.fourier (L.cell x) =
        L.volume • (fun y => annihilatorCell D.ψ L.K y * D.ψ (y * x)) := by
      ext y
      rw [D.fourier_cell_translate hL, D.fourier_lattice hL, mul_comm x y,
        mul_comm (D.ψ _), mul_assoc]
      rfl
    rw [he]
    exact D.S.smul_mem _ (D.modulate (D.dual_mem L hL) _)
  | zero => simp
  | add f g _ _ hf hg => rw [map_add]; exact D.S.add_mem hf hg
  | smul c f _ hf => rw [map_smul]; exact D.S.smul_mem c hf

/-- Restriction to the diagonal is summable on the entire test space. -/
theorem summable_diag {f : A → ℂ} (hf : f ∈ D.S) :
    Summable (fun t : F => f (algebraMap F A t)) := by
  classical
  rw [D.generated] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨L, _, x, rfl⟩ := h
    exact (L.count x).1
  | zero => exact summable_zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.mul_left c

theorem summable {f : A → ℂ} (hf : f ∈ D.S) (a : Aˣ) :
    Summable (fun x : F => f ((a : A) * algebraMap F A x)) :=
  D.summable_diag (D.dilate hf a)

/-- Restricting a transformed cell to the diagonal cuts the Fourier sum
down to a finite character sum on T. -/
theorem fourier_cell_sum {L : AdelicLattice F A D.ψ} (hL : L ∈ D.lattices) (z : A)
    [Fintype L.T] :
    (∑' t : F, D.fourier (L.cell z) (algebraMap F A t)) =
      L.volume * ∑ t : L.T, D.ψ (z * algebraMap F A t.val) := by
  classical
  have he : (fun t : F => D.fourier (L.cell z) (algebraMap F A t)) =
      (L.T : Set F).indicator (fun t => L.volume * D.ψ (z * algebraMap F A t)) := by
    ext t
    rw [D.fourier_cell_translate hL, D.fourier_lattice hL, annihilatorCell]
    by_cases ht : t ∈ L.T
    · rw [Set.indicator_of_mem ((L.dual t).mp ht),
          Set.indicator_of_mem (show t ∈ (L.T : Set F) from ht), mul_one, mul_comm]
    · rw [Set.indicator_of_notMem (show t ∉ (L.T : Set F) from ht),
          Set.indicator_of_notMem (mt (L.dual t).mpr ht), mul_zero, mul_zero]
  rw [he, ← tsum_subtype, tsum_fintype, Finset.mul_sum]
  rfl

theorem poisson_cell {L : AdelicLattice F A D.ψ} (hL : L ∈ D.lattices) (z : A) :
    (∑' t : F, L.cell z (algebraMap F A t)) =
      ∑' t : F, D.fourier (L.cell z) (algebraMap F A t) := by
  classical
  let _ := L.dualFinite
  let _ := Fintype.ofFinite L.T
  rw [(L.count z).2, D.fourier_cell_sum hL, L.dual_sum D.triv, ← Nat.card_eq_fintype_card,
    L.dual_count D.triv D.nontriv, ← L.covolume, mul_ite, mul_zero]

/-- Poisson on the diagonal, by linearity with all convergence conditions proved. -/
theorem poisson_diag {f : A → ℂ} (hf : f ∈ D.S) :
    (∑' t : F, f (algebraMap F A t)) =
      ∑' t : F, D.fourier f (algebraMap F A t) := by
  rw [D.generated] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨L, hL, x, rfl⟩ := h
    exact D.poisson_cell hL x
  | zero => simp
  | add f g h₁ h₂ hf hg =>
    rw [← D.generated] at h₁ h₂
    simp only [map_add, Pi.add_apply]
    rw [(D.summable_diag h₁).tsum_add (D.summable_diag h₂),
      (D.summable_diag (D.fourier_mem h₁)).tsum_add (D.summable_diag (D.fourier_mem h₂)),
      hf, hg]
  | smul c f _ hf =>
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, tsum_mul_left, hf]

/-- Global adelic Poisson summation with the inverse modulus and inverse idele. -/
theorem poisson {f : A → ℂ} (hf : f ∈ D.S) (a : Aˣ) :
    (∑' x : F, f ((a : A) * algebraMap F A x)) =
      (D.modulus a)⁻¹ * ∑' x : F, D.fourier f ((↑a⁻¹ : A) * algebraMap F A x) := by
  rw [D.poisson_diag (D.dilate hf a)]
  simp_rw [D.fourier_dilate hf, tsum_mul_left]

end AdelicData

end LanglandsAutomorphic.TateAndAdjoint

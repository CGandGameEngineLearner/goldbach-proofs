
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.HermiteOrbit
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Zeta
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerExtension


/-!
# Spherical averages over genuine K-double cosets

The quotient is discrete with K given volume one. Its finite K-orbits
therefore have uniform mass. We average the principal-series section over
each orbit, then sum with the number of right K-cosets as multiplicity.
-/

noncomputable section
open Finset Matrix
namespace LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
open Whittaker
variable {F : Type*} [Field F] {n : ℕ} (D : DVR F)

/-- Valuations of the diagonal in the canonical upper triangular representative. -/
def exponents (g : GroupOf n F) : Fin n → ℤ := (D.normal_exists g).choose

theorem exponents_eq {g h : GroupOf n F} {m : Fin n → ℤ}
    (a : D.Normal m h.val) (b : h⁻¹ * g ∈ compact D.O n) : D.exponents g = m := by
  obtain ⟨k,hk,hg⟩ := (D.normal_exists g).choose_spec
  exact (hk.unique a (by simpa [mul_assoc] using
    (compact D.O n).mul_mem hg ((compact D.O n).inv_mem b))).1

theorem exponents_right (g : GroupOf n F) {k : GroupOf n F} (hk : k ∈ compact D.O n) :
    D.exponents (g*k) = D.exponents g := by
  obtain ⟨h,ha,hb⟩ := (D.normal_exists g).choose_spec
  exact D.exponents_eq ha (by rw [← mul_assoc]; exact (compact D.O n).mul_mem hb hk)

/-- Agreement with any Iwasawa decomposition, with no reduction
condition on the upper unipotent coordinates. -/
theorem exponents_iwasawa {g u : GroupOf n F} (hu : unipotent u) (m : Fin n → ℤ)
    (h : (u * torus D.π_ne m)⁻¹ * g ∈ compact D.O n) : D.exponents g = m := by
  obtain ⟨a,ha,hg⟩ := (D.normal_exists g).choose_spec
  let v := a * (torus D.π_ne (D.exponents g))⁻¹
  have hv : unipotent v := by
    constructor
    · intro i
      change (a.val * diagonal (fun j => (D.π ^ D.exponents g j)⁻¹)) i i = 1
      rw [mul_diagonal, ha.diag]
      exact mul_inv_cancel₀ (zpow_ne_zero _ D.π_ne)
    · intro i j hij
      change (a.val * diagonal (fun j => (D.π ^ D.exponents g j)⁻¹)) i j = 0
      rw [mul_diagonal, ha.lower _ _ hij, zero_mul]
  have hab : (v * torus D.π_ne (D.exponents g))⁻¹ * (u * torus D.π_ne m) ∈ compact D.O n := by
    rw [show v * torus D.π_ne (D.exponents g) = a from inv_mul_cancel_right _ _]
    simpa [mul_assoc] using (compact D.O n).mul_mem hg ((compact D.O n).inv_mem h)
  exact le_antisymm (weight_le D.π_ne D.res.uniformizer D.res.nonunit hv hu hab)
    (weight_le D.π_ne D.res.uniformizer D.res.nonunit hu hv
      (by simpa using (compact D.O n).inv_mem hab))

def sectionOn (b : ℂ) (z : Fin n → ℂ) (g : GroupOf n F) :=
  sectionValue D.q b z (D.exponents g)

theorem sectionOn_iwasawa (b : ℂ) (z : Fin n → ℂ) {u k : GroupOf n F}
    (hu : unipotent u) (m : Fin n → ℤ) (hk : k ∈ compact D.O n) :
    D.sectionOn b z (u * torus D.π_ne m * k) = sectionValue D.q b z m := by
  rw [sectionOn, D.exponents_iwasawa hu m (by rw [inv_mul_cancel_left]; exact hk)]

theorem sectionOn_rep (b : ℂ) (z : Fin n → ℂ) (d : ℕ) (x : Hermite n D.q d) :
    D.sectionOn b z (D.representative d x) = flatSection D.q b z d x := by
  have he := D.exponents_eq (g := D.representative d x) (D.representative_normal d x)
    (by rw [inv_mul_cancel]; exact (compact D.O n).one_mem)
  have hd : (∑ i, (x.1.val i : ℤ)) = ↑d := by
    rw [← Nat.cast_sum, (in_degree _ _).mp x.1.property]
  have hu : upperDegree (fun i => (x.1.val i : ℤ)) = ↑(digits x.1.val) := by
    simp [upperDegree, digits]
  simp only [sectionOn, he, sectionValue, hd, hu, zpow_natCast, weight, monomial, flatSection]

/-- The value on the integral shell of degree d, evaluated by the
normalized K-average on the finite orbit of gK. -/
def omega (b : ℂ) (z : Fin n → ℂ) (d : ℕ) (g : GroupOf n F) : ℂ :=
  (∑ x ∈ D.block d g, D.sectionOn b z (D.representative d x)) / (D.block d g).card

theorem omega_bi (b : ℂ) (z : Fin n → ℂ) (d : ℕ) (g : GroupOf n F)
    {k l : GroupOf n F} (hk : k ∈ compact D.O n) (hl : l ∈ compact D.O n) :
    D.omega b z d (k * g * l) = D.omega b z d g := by
  have h : k * g * l ∈ doubleCoset D.O g := ⟨k,hk,l,hl,rfl⟩
  rw [omega, omega, D.block_eq h]

theorem omega_one (b : ℂ) (z : Fin n → ℂ) : D.omega b z 0 1 = 1 := by
  have h : D.Shell 0 (1 : GroupOf n F) :=
    ⟨(compact D.O n).one_mem.1, 1, D.O.one_mem, by simp, by simp⟩
  have hne : ((D.block 0 (1 : GroupOf n F)).card : ℂ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr (D.block_nonempty h)
  have h1 (x : Hermite n D.q 0) : D.sectionOn b z (D.representative 0 x) = 1 := by
    have hc : compositions n 0 = {0} := by simp [compositions]
    have hm : x.1.val = 0 := by simpa [hc] using x.1.property
    simp [D.sectionOn_rep, flatSection, hm, monomial, digits]
  simp only [omega, h1, sum_const, nsmul_eq_mul, mul_one, div_self hne]

def orbitAverage (b : ℂ) (z : Fin n → ℂ) (d : ℕ) (B : Finset (Hermite n D.q d)) : ℂ :=
  (∑ x ∈ B, flatSection D.q b z d x) / B.card

theorem average_eq (b : ℂ) (z : Fin n → ℂ) (d : ℕ) (g : GroupOf n F) :
    D.orbitAverage b z d (D.block d g) = D.omega b z d g := by
  simp only [orbitAverage, omega, D.sectionOn_rep]

/-- Degree-d contribution prior to the determinant twist. -/
def mass (b : ℂ) (z : Fin n → ℂ) (d : ℕ) :=
  ∑ B ∈ D.blocks n d, (B.card : ℂ) * D.orbitAverage b z d B

theorem mass_eq (b : ℂ) (z : Fin n → ℂ) (d : ℕ) :
    D.mass b z d = ∑ x : Hermite n D.q d, flatSection D.q b z d x := by
  rw [mass, ← sum_fiberwise_of_maps_to (s := univ) (t := D.blocks n d)
    (g := fun x => D.block d (D.representative d x))
    (fun x _ => mem_image_of_mem _ (mem_univ x)) (flatSection D.q b z d)]
  refine sum_congr rfl fun B hB => ?_
  have hne : (B.card : ℂ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (D.blocks_nonempty hB)
  rw [D.block_fibre hB, orbitAverage, mul_div_cancel₀ _ hne]

theorem mass_spherical (b : ℂ) (z : Fin n → ℂ) (d : ℕ) :
    D.mass b z d = ∑ x : Hermite n D.q d, D.omega b z d (D.representative d x) := by
  simp_rw [← D.average_eq]
  rw [mass, ← sum_fiberwise_of_maps_to' (s := univ) (t := D.blocks n d)
    (g := fun x => D.block d (D.representative d x))
    (fun x _ => mem_image_of_mem _ (mem_univ x)) (D.orbitAverage b z d)]
  refine sum_congr rfl fun B hB => ?_
  rw [D.block_fibre hB, sum_const, nsmul_eq_mul]

theorem mass_formula (b : ℂ) (z : Fin n → ℂ) (d : ℕ) :
    D.mass b z d = (b ^ (n - 1)) ^ d * homogeneous z d := by
  classical
  have hq : D.q ≠ 0 := by
    obtain ⟨i,_⟩ := D.res.exists_rep _ D.O.zero_mem
    exact Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
  rw [D.mass_eq, Fintype.sum_sigma, homogeneous, mul_sum,
    ← sum_attach (compositions n d), attach_eq_univ]
  refine sum_congr rfl fun m _ => ?_
  simp only [flatSection, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hn : (D.q : ℂ) ≠ 0 := by exact_mod_cast hq
  field_simp

theorem shell_series {b : ℂ} (hb : b ≠ 0) (z : Fin n → ℂ) (u : ℂ) (hu : ∀ i, ‖z i * u‖ < 1) :
    HasSum (fun d => D.mass b z d * ((b ^ (n - 1))⁻¹ * u) ^ d) (principal z u) := by
  refine (graded z u hu).congr_fun fun d => ?_
  rw [D.mass_formula, mul_pow, inv_pow]
  field_simp

end LanglandsAutomorphic.GodementJacquetCS.GJ.DVR

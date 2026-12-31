
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Section
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Smith
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Sorted


/-!
# Cartan expansion indexed by partitions

Hermite forms parametrize individual right cosets. Sorting the elementary
divisors labels their double cosets. The fibres are identified as sets in
the actual quotient, so their cardinalities use vol(K)=1.
-/
noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier.Uniformizer
open GJ Whittaker
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  (U : Uniformizer F)

def power (l : Fin n → ℕ) : GroupOf n F :=
  torus (norm_pos_iff.mp U.norm_pos) (fun i => (l i : ℤ))

omit [IsUltrametricDist F] in
theorem power_det (l : Fin n → ℕ) :
    (U.power l).val.det = U.π ^ (∑ i, l i) := by
  change (Matrix.diagonal fun i => U.π ^ (l i : ℤ)).det = _
  simp only [Matrix.det_diagonal, zpow_natCast, prod_pow_eq_pow_sum]

theorem power_shell {l : Fin n → ℕ} {d : ℕ} (h : ∑ i, l i = d) :
    U.dvr.Shell d (U.power l) := by
  refine ⟨(U.integral_iff (g := U.power l) (μ := fun i => (l i : ℤ))
    (U.dvr.double_self _)).mpr (fun i => Int.natCast_nonneg _),
    1, U.dvr.O.one_mem, by simp, ?_⟩
  rw [U.power_det, h, mul_one]
  rfl

theorem cartan (g : GroupOf n F) (hg : Whittaker.integral (integers F) g) :
    ∃! l : Fin n → ℕ, Antitone l ∧ g ∈ doubleCoset (integers F) (U.power l) := by
  obtain ⟨m, hm⟩ := U.smith g hg
  obtain ⟨l, hl, _, he⟩ := U.sort_torus m
  have hh : g ∈ doubleCoset U.dvr.O (U.power l) := by
    rw [power, ← U.dvr.double_eq he]
    exact hm
  exact ⟨l, ⟨hl,hh⟩,fun _ h => U.unique_label h.1 hl h.2 hh⟩

theorem label_exists (d : ℕ) (x : Hermite n U.q d) :
    ∃ l : ↥(partitions n d),
      U.dvr.representative d x ∈ doubleCoset (integers F) (U.power l.val) := by
  classical
  obtain ⟨l,⟨hl,he⟩,_⟩ := U.cartan _ (U.dvr.representative_integral d x)
  have hh : U.dvr.Shell d (U.power l) :=
    (U.dvr.representative_shell d x).double U.dvr
      (by rw [U.dvr.double_eq he]; exact U.dvr.double_self _)
  have hs : ∑ i, l i = d := hh.degree (U.power_det l)
  exact ⟨⟨l,mem_filter.mpr ⟨(in_degree l d).mpr hs,hl⟩⟩,he⟩

def label (n : ℕ) : Cartan n U.q := fun d x => (U.label_exists d x).choose

theorem fibre {d : ℕ} {l : Fin n → ℕ} (hl : Antitone l) :
    orbit (U.label n) d l = U.dvr.block d (U.power l) := by
  ext x
  have he := (U.label_exists d x).choose_spec
  rw [orbit, mem_filter, and_iff_right (mem_univ _)]
  refine Iff.trans ?_ (U.dvr.block_mem (d := d) (g := U.power l) (x := x)).symm
  constructor
  · intro h
    rw [← h]
    exact he
  · intro h
    exact U.unique_label (mem_filter.mp ((U.label n d x).property)).2 hl he h

def multiplicity (l : Fin n → ℕ) : ℕ :=
  ((QuotientGroup.mk (s := compact (integers F) n)) ''
    doubleCoset (integers F) (U.power l)).ncard

theorem count {d : ℕ} {l : Fin n → ℕ} (h : ∑ i, l i = d) :
    U.multiplicity l = (U.dvr.block d (U.power l)).card := by
  have he := congrArg Set.ncard (U.dvr.block_image (U.power_shell h))
  rw [Set.ncard_image_of_injective _ (U.dvr.toRight_injective _ _), Set.ncard_coe_finset] at he
  exact he.symm

theorem cartan_value {d : ℕ} {l : Fin n → ℕ} (hl : Antitone l)
    (b : ℂ) (z : Fin n → ℂ) :
    GJ.spherical (U.label n) b z d l = U.dvr.omega b z d (U.power l) := by
  rw [GJ.spherical, U.fibre hl, ← U.dvr.average_eq]
  rfl

theorem cartan_count (b : ℂ) (z : Fin n → ℂ) (d : ℕ) :
    cartanMass (U.label n) b z d =
      ∑ l ∈ partitions n d, (U.multiplicity l : ℂ) * U.dvr.omega b z d (U.power l) := by
  unfold cartanMass
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨h,ha⟩ := mem_filter.mp hl
  rw [U.cartan_value ha, U.fibre ha, U.count ((in_degree _ _).mp h)]
  rfl

theorem cartan_principal {b u : ℂ} (hb : b ≠ 0) (z : Fin n → ℂ) (h : ∀ i, ‖z i * u‖ < 1) :
    HasSum (fun d => (∑ l ∈ partitions n d,
      (U.multiplicity l : ℂ) * U.dvr.omega b z d (U.power l)) * ((b ^ (n-1))⁻¹ * u) ^ d)
      (∏ i, (1 - z i * u)⁻¹) := by
  simp_rw [← U.cartan_count]
  exact cartan_series (U.label n) (Nat.zero_lt_one.trans U.q_gt).ne' hb z u h

theorem godement_jacquet [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [ProperSpace F] (D : Data F n)
    {b u : ℂ} (hb : b ≠ 0) (z : Fin n → ℂ) (h : ∀ i, ‖z i * u‖ < 1) :
    HasSum (fun d => (∑ l ∈ partitions n d,
      (U.multiplicity l : ℂ) * U.dvr.omega b z d (U.power l)) * ((b ^ (n-1))⁻¹ * u) ^ d)
      (zeta D b z u D.standard) := by
  rw [zeta, (standard_series D hb h).tsum_eq]
  exact U.cartan_principal hb z h

end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier.Uniformizer

import Mixed149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

theorem value_cont : Continuous (fun X : DoubleMat m => ‖value X‖) := by
  unfold value
  fun_prop

theorem value_norm (z : ℂ) (X : DoubleMat m) :
    ‖value (z • X)‖ = ‖z‖ ^ 2 * ‖value X‖ := by
  simp [value,Matrix.trace_smul,pow_two,mul_assoc]

def shell : Set (DoubleMat m) := Metric.sphere (0 : DoubleMat m) 1 ∩ ↑(tri C)

theorem shell_compact : IsCompact (shell C) :=
  (isCompact_sphere _ _).inter_right (tri C).isClosed_of_finiteDimensional

theorem shell_mem {X} (h : X ∈ tri C) (hn : X ≠ 0) :
    ((‖X‖ : ℂ)⁻¹ • X) ∈ shell C := by
  refine ⟨?_,(tri C).smul_mem _ h⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem coercive {X} (h : X ∈ tri C) (hn : X ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tri C, Y ≠ 0 → c * ‖Y‖ ^ 2 ≤ ‖value Y‖ := by
  obtain ⟨Z,hz,k⟩ := (shell_compact C).exists_isMinOn ⟨_,shell_mem C h hn⟩ value_cont.continuousOn
  have he : Z ≠ 0 := by
    have a := hz.1
    rw [Metric.mem_sphere,dist_zero_right] at a
    exact norm_ne_zero_iff.mp (by rw [a];norm_num)
  refine ⟨_,norm_pos_iff.mpr (value_nonzero C hz.2 he),?_⟩
  intro Y hy hy'
  have e : ‖value Z‖ ≤ ‖value ((‖Y‖ : ℂ)⁻¹ • Y)‖ := k (shell_mem C hy hy')
  rw [value_norm,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_pow,inv_mul_eq_div] at e
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hy') 2)).mp e

#print axioms coercive

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type} {A B : E →L[ℝ] E}

variable (E) in
def someBasis : HilbertBasis (exists_hilbertBasis ℝ E).choose ℝ E := (exists_hilbertBasis ℝ E).choose_spec.choose

def IsHilbertSchmidt₃ (A : E →L[ℝ] E) : Prop := Summable fun i => ‖A (someBasis E i)‖ ^ 2
def hs (A : E →L[ℝ] E) : ℝ := √(∑' i, ‖A (someBasis E i)‖ ^ 2)
def hsInner (A B : E →L[ℝ] E) : ℝ := ∑' i, ⟪A (someBasis E i), B (someBasis E i)⟫

theorem hs_nonneg (A : E →L[ℝ] E) : 0 ≤ hs A := Real.sqrt_nonneg _

theorem hasSum_inner_sq (b : HilbertBasis ι ℝ E) (v : E) : HasSum (fun i => ⟪v, b i⟫ ^ 2) (‖v‖ ^ 2) := by
  simpa only [real_inner_comm v, ← sq, real_inner_self_eq_norm_sq] using b.hasSum_inner_mul_inner v v

theorem hasSum_adjoint {κ : Type} {b : HilbertBasis ι ℝ E} (c : HilbertBasis κ ℝ E) {s} (h : HasSum (fun i => ‖A (b i)‖ ^ 2) s) :
    HasSum (fun j => ‖A.adjoint (c j)‖ ^ 2) s := by
  have a i := hasSum_inner_sq c (A (b i))
  have S : Summable fun p : ι × κ => ⟪A (b p.1), c p.2⟫ ^ 2 :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun i => (a i).summable, h.summable.congr fun i => (a i).tsum_eq.symm⟩
  rw [h.unique (S.hasSum.prod_fiberwise a)]
  refine ((Equiv.prodComm κ ι).hasSum_iff.2 S.hasSum).prod_fiberwise fun j => ?_
  simpa [A.adjoint_inner_left, real_inner_comm (c j)] using hasSum_inner_sq b (A.adjoint (c j))

theorem hasSum_adjoint_iff {κ : Type} (b : HilbertBasis ι ℝ E) (c : HilbertBasis κ ℝ E) {s} :
    HasSum (fun j => ‖A.adjoint (c j)‖ ^ 2) s ↔ HasSum (fun i => ‖A (b i)‖ ^ 2) s :=
  ⟨fun h => by simpa using hasSum_adjoint b h, hasSum_adjoint c⟩

theorem isHilbertSchmidt_iff (b : HilbertBasis ι ℝ E) : IsHilbertSchmidt₃ A ↔ Summable fun i => ‖A (b i)‖ ^ 2 :=
  exists_congr fun _ => (hasSum_adjoint_iff _ b).symm.trans (hasSum_adjoint_iff b b)
theorem hs_sq (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E) : hs A ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 :=
  (Real.sq_sqrt (by positivity)).trans (tsum_eq_tsum_of_hasSum_iff_hasSum ((hasSum_adjoint_iff _ b).symm.trans (hasSum_adjoint_iff b b)))
theorem IsHilbertSchmidt₃.hasSum (h : IsHilbertSchmidt₃ A) (b : HilbertBasis ι ℝ E) : HasSum (fun i => ‖A (b i)‖ ^ 2) (hs A ^ 2) := hs_sq b A ▸ ((isHilbertSchmidt_iff b).1 h).hasSum
theorem isHilbertSchmidt_iff_memℓp : IsHilbertSchmidt₃ A ↔ Memℓp (fun i => A (someBasis E i)) 2 := by simp [memℓp_gen_iff, IsHilbertSchmidt₃]
theorem isHilbertSchmidt_zero : IsHilbertSchmidt₃ (0 : E →L[ℝ] E) := isHilbertSchmidt_iff_memℓp.2 zero_memℓp
theorem IsHilbertSchmidt₃.add (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : IsHilbertSchmidt₃ (A + B) := isHilbertSchmidt_iff_memℓp.2 ((isHilbertSchmidt_iff_memℓp.1 h).add (isHilbertSchmidt_iff_memℓp.1 k))
theorem IsHilbertSchmidt₃.sub (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : IsHilbertSchmidt₃ (A - B) := isHilbertSchmidt_iff_memℓp.2 ((isHilbertSchmidt_iff_memℓp.1 h).sub (isHilbertSchmidt_iff_memℓp.1 k))
theorem IsHilbertSchmidt₃.smul (h : IsHilbertSchmidt₃ A) (c : ℝ) : IsHilbertSchmidt₃ (c • A) := isHilbertSchmidt_iff_memℓp.2 ((isHilbertSchmidt_iff_memℓp.1 h).const_smul c)

variable (E) in
theorem exists_embedding : ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (j : (E →L[ℝ] E) →ₗ[ℝ] F),
    ∀ A, IsHilbertSchmidt₃ A → ‖j A‖ = hs A ∧ ∀ B, IsHilbertSchmidt₃ B → ⟪j A, j B⟫ = hsInner A B := by
  let S : Submodule ℝ (E →L[ℝ] E) := ⟨⟨⟨{A | IsHilbertSchmidt₃ A}, IsHilbertSchmidt₃.add⟩, isHilbertSchmidt_zero⟩, fun c _ h => IsHilbertSchmidt₃.smul h c⟩
  let f : S →ₗ[ℝ] lp (fun _ : (exists_hilbertBasis ℝ E).choose => E) 2 := ⟨⟨fun A => ⟨_, isHilbertSchmidt_iff_memℓp.1 A.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨j, e⟩ := f.exists_extend
  have k A (a : IsHilbertSchmidt₃ A) B (b : IsHilbertSchmidt₃ B) : ⟪j A, j B⟫ = hsInner A B := congr(⟪$e ⟨A, a⟩, $e ⟨B, b⟩⟫)
  exact ⟨_, _, _, j, fun A a => ⟨by rw [norm_eq_sqrt_real_inner, k A a A a]; simp [hs, hsInner], k A a⟩⟩

theorem IsHilbertSchmidt₃.adjoint (h : IsHilbertSchmidt₃ A) : IsHilbertSchmidt₃ A.adjoint := (hasSum_adjoint _ (h.hasSum (someBasis E))).summable
theorem hs_adjoint (A : E →L[ℝ] E) : hs A.adjoint = hs A := congrArg Real.sqrt (tsum_eq_tsum_of_hasSum_iff_hasSum (hasSum_adjoint_iff ..))
theorem IsHilbertSchmidt₃.of_le (h : IsHilbertSchmidt₃ A) {c : ℝ} (n : 0 ≤ c) (l : ∀ v, ‖B v‖ ≤ c * ‖A v‖) : IsHilbertSchmidt₃ B ∧ hs B ≤ c * hs A := by
  have l v : ‖B v‖ ^ 2 ≤ c ^ 2 * ‖A v‖ ^ 2 := by grw [l, mul_pow]
  have k : IsHilbertSchmidt₃ B := .of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => l _) (Summable.mul_left _ h)
  refine ⟨k, le_of_sq_le_sq ?_ (mul_nonneg n (hs_nonneg _))⟩
  rw [mul_pow]; exact hasSum_le (fun _ => l _) (k.hasSum (someBasis E)) ((h.hasSum _).mul_left _)

theorem IsHilbertSchmidt₃.mul_left (h : IsHilbertSchmidt₃ A) (B) : IsHilbertSchmidt₃ (B * A) := (h.of_le (norm_nonneg B) fun _ => B.le_opNorm _).1
theorem IsHilbertSchmidt₃.mul_right (h : IsHilbertSchmidt₃ A) (B) : IsHilbertSchmidt₃ (A * B) := by simpa [ContinuousLinearMap.mul_def] using (h.adjoint.mul_left B.adjoint).adjoint
theorem IsHilbertSchmidt₃.norm_le (h : IsHilbertSchmidt₃ A) : ‖A‖ ≤ hs A := A.opNorm_le_bound (hs_nonneg A) fun v => by
  refine le_of_sq_le_sq ?_ (mul_nonneg (hs_nonneg _) (norm_nonneg _))
  rw [mul_pow, ← hs_adjoint, mul_comm]
  refine hasSum_le (fun i => ?_) (hasSum_inner_sq (someBasis E) _) ((h.adjoint.hasSum (someBasis E)).mul_left _)
  grw [← A.adjoint_inner_right, ← sq_abs, abs_real_inner_le_norm, mul_pow]

theorem IsHilbertSchmidt₃.tendsto (h : IsHilbertSchmidt₃ A) {l : Filter ι} {T : ι → E →L[ℝ] E} {C : ℝ} (b : ∀ i, ‖T i‖ ≤ C) (t : ∀ v, Tendsto (T · v) l (𝓝 (B v))) :
    Tendsto (fun i => hs (T i * A - B * A)) l (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (Summable.mul_left ((C + ‖B‖) ^ 2) h)
    (fun k => (tendsto_iff_norm_sub_tendsto_zero.1 (t (A (someBasis E k)))).pow 2) (.of_forall fun i k => by
      grw [norm_pow, norm_norm, norm_sub_le, (T i).le_opNorm, B.le_opNorm, b, ← add_mul, mul_pow])
  simpa [hs] using this.sqrt

theorem IsHilbertSchmidt₃.isCompactOperator (h : IsHilbertSchmidt₃ A) : IsCompactOperator A := by
  classical
  let U (s : Finset E) := Submodule.span ℝ (s : Set E)
  have t := h.tendsto (B := 1) (l := atTop) (fun s => (U s).starProjection_norm_le) fun v => tendsto_atTop_of_eventually_const (i₀ := {v})
    fun s m => Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span (by simpa using m))
  refine isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun s => ((h.mul_left _).sub h).norm_le) t)) (.of_forall fun s => ?_)
  exact (isCompactOperator_of_locallyCompactSpace_dom ((U s).orthogonalProjectionOnto ∘L A)).clm_comp (U s).subtypeL

end Maass.Adelic
